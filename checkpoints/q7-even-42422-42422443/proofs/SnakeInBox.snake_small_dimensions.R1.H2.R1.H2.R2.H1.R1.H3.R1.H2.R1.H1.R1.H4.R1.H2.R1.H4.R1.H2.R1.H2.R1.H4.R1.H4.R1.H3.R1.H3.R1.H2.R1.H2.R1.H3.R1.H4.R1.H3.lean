import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s41818 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 8560117997202043240474) (lf 90117)) (node (lf 127005338443943) (lf 112155286749189) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624729795) (lf 8412697181293080428596) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 140754334040102) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 3408183) (lf 1153049058962374692) (lf 1138699)) (node (lf 97318390292621) (lf 1144027564110495822) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 8412634134196832010298) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501029) (lf 17181728856) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 3539301) (lf 7674728341350577111096) (lf 1812111379)) (node (lf 1080961229026295952) (lf 6862999537914772619308) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12396716465226405969936) (lf 9371981930616901648462) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818464106941382832) (lf 855768601125404686) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684845197) (lf 918828891043889196) (lf 12684845197) (lf 12684845197)) (node (lf 136351858458792) (lf 9150395804158429397038) (lf 136351858458792) (lf 136351858458792)) (node (lf 14967070927) (lf 140752723230734) (lf 14967070927) (lf 14967070927)) (node (lf 136905775456441) (lf 999880487445659668) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1204363) (lf 3195149) (lf 6936768493214165762080) (lf 1204363)) (node (lf 7046832169) (lf 138547525812278) (lf 7046832169) (lf 7046832169)) (node (lf 1630279) (lf 9298239976024551850036) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 846777891659677752) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3522881) (lf 6936804530807277813808) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1035953265466703877) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 9298140900131284402234) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 6493974566855176880140) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268876947) (lf 3375473) (lf 104466221826108) (lf 10268876947)) (node (lf 33538930286613) (lf 1080958476085542956) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 9372026973210245202010) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 6936768483318561112078) (lf 2007267) (lf 2007267))) (node (node (lf 6375612431) (lf 1135001673158066220) (lf 6375612431) (lf 6375612431)) (node (lf 105015911276699) (lf 8855355985369596788782) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752388227232) (lf 846759199962005526) (lf 140752388227232) (lf 140752388227232)) (node (lf 2056411) (lf 8191075027137100775446) (lf 2056411) (lf 2056411)))) (node (node (node (lf 122887) (lf 3408159) (lf 8191201133424225517600) (lf 122887)) (node (lf 3959791659) (lf 1135009369739460666) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 1117004865827602486) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052578913616040) (lf 104466221916220) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5301985295) (lf 3539277) (lf 891817191635730480) (lf 5301985295)) (node (lf 131404458762415) (lf 1135033558256893957) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465358) (lf 9372080998813587701818) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 828739303156154380) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 3473785) (lf 17181425752) (lf 2214797335)) (node (lf 134702322458773) (lf 9150503889449974857772) (lf 134702322458773) (lf 134702322458773)) (node (lf 189121973256216) (lf 9372026979807314968678) (lf 189121973256216) (lf 189121973256216)) (node (lf 16712114405) (lf 104463134818318) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476967587) (lf 1116988374160179246) (lf 11476967587) (lf 11476967587)) (node (lf 8389107757) (lf 927840484519755828) (lf 8389107757) (lf 8389107757)) (node (lf 107598382910851810972958756) (lf 1022407286104293408) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 1139548161054703804) (lf 1153022669743390742) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 335897) (lf 3506477) (lf 1153043561135718432) (lf 335897)) (node (lf 33538393350187) (lf 1135019265344110668) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 1080989262411497526) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 140750105632828) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 3342681) (lf 1153049059767681072) (lf 5435957261)) (node (lf 3288703017) (lf 1144052852273938437) (lf 3288703017) (lf 3288703017)) (node (lf 8781587041621250719886) (lf 9371981929517390020684) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141303419363537) (lf 140746884317196) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269787) (lf 3506559) (lf 1044949469739319376) (lf 1269787)) (node (lf 3825655861) (lf 9150611975841031946284) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 1022420478901846028) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114800375) (lf 1153018271562596372) (lf 17114800375) (lf 17114800375))) (node (node (lf 125906229502117) (lf 1026919680147488820) (lf 125906229502117) (lf 125906229502117)) (node (lf 17047216314) (lf 9371783757939645825076) (lf 17047216314) (lf 17047216314)) (node (lf 108203214782563297027211302) (lf 1022418281489170468) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 9445881521099197104318) (lf 855771900465643546) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 155659) (lf 3449251) (lf 1153024869035114522) (lf 155659)) (node (lf 1035920284480454790) (lf 125351036895237) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11953832472922519257092) (lf 9298140896832749518900) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500754985) (lf 1130506872374657072) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5033271307) (lf 3277113) (lf 8191147093527231856678) (lf 5033271307)) (node (lf 97318390243469) (lf 1035947767908483077) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 9298077849736501100602) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 140752723886174) (lf 8389500973) (lf 8389500973))) (node (node (lf 10134659219) (lf 3457383) (lf 936849883737489464) (lf 10134659219)) (node (lf 3959857203) (lf 8412526040109193527340) (lf 3959857203) (lf 3959857203)) (node (lf 16174948559) (lf 9372062995410194464846) (lf 16174948559) (lf 16174948559)) (node (lf 958547) (lf 6493974567954688507918) (lf 958547) (lf 958547))) (node (node (lf 12684796045) (lf 1026915279751708677) (lf 12684796045) (lf 12684796045)) (node (lf 1116994424494424216) (lf 1026916379263418414) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587343) (lf 1022407285298987028) (lf 17114587343) (lf 17114587343)) (node (lf 1153058410315284712) (lf 6789095455934860443670) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1597587) (lf 3162383) (lf 8191147090228696973344) (lf 1597587)) (node (lf 12416524455) (lf 139647037456438) (lf 12416524455) (lf 12416524455)) (node (lf 12027736542807803314182) (lf 9372080995515052818484) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136904835915945) (lf 104465953480760) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887797121270128132100) (lf 3227973) (lf 8191183127821809025072) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 1080989263955099748) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697804) (lf 9150611983537613340730) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211023) (lf 6789140486433576091660) (lf 7584211023) (lf 7584211023))) (node (node (lf 12147957909) (lf 3482023) (lf 882808887232200764) (lf 12147957909)) (node (lf 93091568025198314593337380) (lf 7527109346167288709164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1998996) (lf 8855473108646722584676) (lf 1998996) (lf 1998996)) (node (lf 2023603) (lf 6936804512115580141582) (lf 2023603) (lf 2023603))) (node (node (lf 6375530511) (lf 1144008872412823596) (lf 6375530511) (lf 6375530511)) (node (lf 9224227824150619963546) (lf 8855419035764380090414) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 827491) (lf 124804636803094) (lf 827491) (lf 827491)) (node (lf 68726792364093) (lf 1153012774138593302) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1171591) (lf 3195173) (lf 104464342777888) (lf 1171591)) (node (lf 3959775267) (lf 927853678659469317) (lf 3959775267) (lf 3959775267)) (node (lf 7047028805) (lf 1026933971449659446) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 891816086956720188) (lf 892971) (lf 892971))) (node (node (lf 783705509597364358) (lf 3490127) (lf 999903582692818992) (lf 783705509597364358)) (node (lf 105015105872015) (lf 1144040758250029158) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 8412697194487219961932) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 855787292689137676) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 3375485) (lf 140753059168360) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 8855364991469339918380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549304248486395928) (lf 9298276037806919712880) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2072821) (lf 1153030365788028942) (lf 2072821) (lf 2072821))) (node (node (lf 12013887651) (lf 98959670804485) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021045) (lf 1080962874132054068) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644037) (lf 846764697520144416) (lf 134705812644037) (lf 134705812644037)) (node (lf 1720444884832141406) (lf 999903580947988502) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1187975) (lf 3440943) (lf 855780697229885476) (lf 1187975)) (node (lf 26941055082509) (lf 981897977524863054) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 1080990361923141686) (lf 13893214411) (lf 13893214411)) (node (lf 1958059) (lf 138003609010270) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3539291) (lf 846777890921480248) (lf 9731956877)) (node (lf 7583703057) (lf 6641611587432091074604) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 9298276018015710412876) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 1153002877996924942) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627475) (lf 126452897726469) (lf 122052099670104) (lf 12550627475)) (node (lf 8120639543) (lf 9298194935630231552044) (lf 8120639543) (lf 8120639543)) (node (lf 1126021967331803290) (lf 1044959917515800588) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2089207) (lf 828743701471100948) (lf 2089207) (lf 2089207))) (node (node (lf 8412526040113556504708) (lf 1080962875676033076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094107697) (lf 8486421107193269551156) (lf 4094107697) (lf 4094107697)) (node (lf 135805324288167) (lf 1022431475628900388) (lf 135805324288167) (lf 135805324288167)) (node (lf 141304358969585) (lf 6936723453919357091866) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 8191291202118238208026) (lf 548899)) (node (lf 2751782949) (lf 131948911968261) (lf 2751782949) (lf 2751782949)) (node (lf 13758931139) (lf 9150611980239078457396) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738633) (lf 999895880944042032) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476770955) (lf 3473723) (lf 8560118003799113007142) (lf 11476770955)) (node (lf 103915460010125) (lf 1117012562409111557) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827885064449117683724) (lf 8486430117691059191866) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177933) (lf 5903597691702104670220) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 3260777) (lf 140749837107256) (lf 12013723795)) (node (lf 12550840499) (lf 9297969755648862617644) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 9298185953719744233562) (lf 132505178579145) (lf 132505178579145)) (node (lf 974931) (lf 720654011879129102) (lf 974931) (lf 974931))) (node (node (lf 103364831690892) (lf 1035922481355735084) (lf 103364831690892) (lf 103364831690892)) (node (lf 11585104750433446215706) (lf 7600896323561772761134) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 17114587343) (lf 1022420479438716948) (lf 17114587343) (lf 17114587343)) (node (lf 1153058410315186360) (lf 1153006177068728342) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 172037) (lf 3195157) (lf 7305739403486046912544) (lf 172037)) (node (lf 15637749925) (lf 1035930177937129530) (lf 15637749925) (lf 15637749925)) (node (lf 15503794375) (lf 1035930175722176566) (lf 15503794375) (lf 15503794375)) (node (lf 136904835899593) (lf 124806918504504) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 3211591) (lf 7231970450385677025328) (lf 112711552835723)) (node (lf 11142328842871013457934) (lf 1135032458745249797) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 44535523139655) (lf 9150620990736868098106) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 6936768482219049484300) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 3391859) (lf 140750105542716) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 8855274919476792344620) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14966907031) (lf 9150666049822886068324) (lf 14966907031) (lf 14966907031)) (node (lf 2007157) (lf 828740402667782158) (lf 2007157) (lf 2007157))) (node (node (lf 1288081172622131214) (lf 918829986595848197) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 4094124085) (lf 9150666020136072118318) (lf 4094124085) (lf 4094124085)) (node (lf 1876195) (lf 1022407285701640218) (lf 1876195) (lf 1876195)) (node (lf 14020088513050138345532) (lf 1153018271696814102) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 139271) (lf 3227943) (lf 140750240350240) (lf 139271)) (node (lf 12550774955) (lf 1035940073541779532) (lf 12550774955) (lf 12550774955)) (node (lf 13490512069) (lf 1144027563506122806) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 103360737509436) (lf 811083) (lf 811083))) (node (node (lf 927837190347636870) (lf 3244369) (lf 1153030368069730352) (lf 927837190347636870)) (node (lf 8781442908838841073806) (lf 1135039055815114759) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945487) (lf 9298140910026889052236) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510992464) (lf 140750240186380) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5973155865) (lf 3473789) (lf 936857580050448454) (lf 5973155865)) (node (lf 65424767508503) (lf 8412697176895033917484) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398278171) (lf 138001326563388) (lf 51133398278171) (lf 51133398278171)) (node (lf 2007221) (lf 140747018567694) (lf 2007221) (lf 2007221))) (node (node (lf 55528894341157) (lf 918833285130780677) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 7527109350565335220276) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229092) (lf 1022431475360464928) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358953183) (lf 1153035863883120662) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1646725) (lf 3244337) (lf 8191183121224739258404) (lf 1646725)) (node (lf 90671650296583557193433100) (lf 1035941173053407310) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 1117024657037197366) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 124807858028614) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 3342685) (lf 1153024871048380472) (lf 10805715085)) (node (lf 132503030849709) (lf 7600842279266732589100) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434513) (lf 9298140911126400680014) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314385) (lf 6789077437138304417806) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14698373275) (lf 139647037456389) (lf 140753058463832) (lf 14698373275)) (node (lf 3825639449) (lf 9372026947921477763116) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846287716428) (lf 1022407284896333838) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 66527500640313) (lf 7231970434992514236436) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 30239724216359) (lf 1116991672695062580) (lf 30239724216359) (lf 30239724216359)) (node (lf 175925887434800) (lf 9371864822732938641460) (lf 175925887434800) (lf 175925887434800)) (node (lf 135805189808295) (lf 1022418281623388198) (lf 135805189808295) (lf 135805189808295)) (node (lf 17249050873) (lf 1153018271965249562) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138823) (lf 3260681) (lf 1153043560733065242) (lf 1138823)) (node (lf 3288670245) (lf 136347495350279) (lf 3288670245) (lf 3288670245)) (node (lf 125907840344261) (lf 9150620987438333214772) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 140749300326448) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3375425) (lf 1153030367398641702) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 1135026961925505114) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 9371873833230728282170) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 6789068428839538032652) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182836929063844724740) (lf 3391851) (lf 8560289150480558047288) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 927836086473244716) (lf 12550824083) (lf 12550824083)) (node (lf 16174948553) (lf 9298194960918998990938) (lf 16174948553) (lf 16174948553)) (node (lf 679987) (lf 1153011674090078222) (lf 679987) (lf 679987))) (node (node (lf 2214813711) (lf 1116987273641295879) (lf 2214813711) (lf 2214813711)) (node (lf 105016045559979) (lf 8855274920576303972398) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248690337) (lf 1044959918052671508) (lf 17248690337) (lf 17248690337)) (node (lf 1007707) (lf 6936696430122569564182) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1220741) (lf 3326229) (lf 8191183119025716002848) (lf 1220741)) (node (lf 8560118009301034123428) (lf 1080966174210916410) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 1144016568389681206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063144) (lf 1044959920468590648) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 846773493143404592) (lf 7527046280383705464964)) (node (lf 105015240155303) (lf 1080990361923141637) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 9298239979323086733370) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194343) (lf 855785093665849356) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893331) (lf 3375481) (lf 1153049060572987452) (lf 10268893331)) (node (lf 103916265447573) (lf 8043699245025388494892) (lf 103916265447573) (lf 103916265447573)) (node (lf 14899789974) (lf 9372063007504822370404) (lf 14899789974) (lf 14899789974)) (node (lf 8389566565) (lf 1153022669206519822) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319065) (lf 981880385338818606) (lf 1319065) (lf 1319065)) (node (lf 68723570860085) (lf 9372062977818008420398) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 1022425977399590938) (lf 1876069) (lf 1876069)) (node (lf 1153060609606975724) (lf 7674674279463350894614) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 335877) (lf 3375405) (lf 140748226494496) (lf 335877)) (node (lf 11745452171) (lf 1117004865827602439) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 1117012562409111606) (lf 15638012101) (lf 15638012101)) (node (lf 1958125) (lf 999902478013808700) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 3211609) (lf 140749300236336) (lf 3288473615)) (node (lf 1450033) (lf 1135043453861691397) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 9371972922318135263308) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488242360368) (lf 1153029266142167052) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805780629) (lf 3383707) (lf 1153043563685855302) (lf 10805780629)) (node (lf 93696104703966975552176150) (lf 9298140892434703007788) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608357357961242) (lf 1022407284762116108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 6789122476433113088020) (lf 8121147447) (lf 8121147447))) (node (node (lf 99517413499043) (lf 981883680853491717) (lf 99517413499043) (lf 99517413499043)) (node (lf 1135011022429913260) (lf 8486340042399976734772) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 57731273252903) (lf 1044959918857977888) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358756543) (lf 1153043560464629782) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1384601) (lf 3424565) (lf 140750240383012) (lf 1384601)) (node (lf 90673421238057828838834188) (lf 1117005966346223694) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 1144050653250650166) (lf 14698504331) (lf 14698504331)) (node (lf 7584194661) (lf 1044959922079203408) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 3391845) (lf 104465953423416) (lf 14027071633)) (node (lf 132503030833297) (lf 9150368781461153497132) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396576851988690042896) (lf 9371972923417646891086) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9445818464107210014928) (lf 8191029986742780477454) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10805797005) (lf 837764092583575557) (lf 10805797005) (lf 10805797005)) (node (lf 94300641405253634983526424) (lf 6862999539014284247086) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6376087631) (lf 1022425976594284558) (lf 6376087631) (lf 6376087631)) (node (lf 13872496543862660726840) (lf 882786896999645204) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88859811120682653817520134) (lf 1144013269854748677) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441184869865881632) (lf 8855364995867386429492) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076843046387410583718) (lf 1022431475763118118) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162371) (lf 7674674281662374150170) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 1153022670011826202) (lf 286725)) (node (lf 127005338427555) (lf 112159246352438) (lf 127005338427555) (lf 127005338427555)) (node (lf 1017924579749298371) (lf 8486484157588052852788) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 66528037642343) (lf 1022418282294476848) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1006739467) (lf 3424567) (lf 6789194543922755797030) (lf 1006739467)) (node (lf 95119232770189) (lf 1026940568519524357) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458688581) (lf 8486421110491804434490) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693645) (lf 124809468690524) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812127763) (lf 3359079) (lf 882806688208945208) (lf 1812127763)) (node (lf 1080961228892078224) (lf 7527082324569524437036) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14027448525) (lf 9150666037728258162766) (lf 14027448525) (lf 14027448525)) (node (lf 9445818463007429755056) (lf 693632414114856974) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805747853) (lf 927836086473162757) (lf 10805747853) (lf 10805747853)) (node (lf 136351858458776) (lf 9297969756748374245422) (lf 136351858458776) (lf 136351858458776)) (node (lf 17114587355) (lf 140754333843470) (lf 17114587355) (lf 17114587355)) (node (lf 141303956283625) (lf 140747421220884) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1335435) (lf 3244301) (lf 855780696961450016) (lf 1335435)) (node (lf 7046897705) (lf 139646432886789) (lf 7046897705) (lf 7046897705)) (node (lf 56630151028807) (lf 9372026952319524274228) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404873) (lf 1022420481854636088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 855785096081768496) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1035953267681312868) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 9371927876426256826426) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 6789122472035066576908) (lf 1957999) (lf 1957999))) (node (node (lf 12147925139) (lf 3408241) (lf 104466221858876) (lf 12147925139)) (node (lf 31339638464533) (lf 1116987273641377836) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 9298276025712291807322) (lf 16443285653) (lf 16443285653)) (node (lf 2007219) (lf 855780695753490446) (lf 2007219) (lf 2007219))) (node (node (lf 1812127759) (lf 1144008871808172037) (lf 1812127759) (lf 1812127759)) (node (lf 105015911211163) (lf 8855364992568851546158) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752388227232) (lf 1022420479572934678) (lf 140752388227232) (lf 140752388227232)) (node (lf 2056379) (lf 1153009475603660822) (lf 2056379) (lf 2056379)))) (node (node (node (lf 188423) (lf 3490079) (lf 1153024869437767712) (lf 188423)) (node (lf 3020251147) (lf 1144016568389681157) (lf 3020251147) (lf 3020251147)) (node (lf 7047028807) (lf 1135019264605519926) (lf 7047028807) (lf 7047028807)) (node (lf 909421) (lf 124807321976892) (lf 909421) (lf 909421))) (node (node (lf 81605370723237347941498886) (lf 3408207) (lf 936853187909517360) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 1135033558995271782) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 8043708269816829296716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 828739303424589836) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410071) (lf 3539321) (lf 122058542137436) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 9298077842039919706156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 189124053770264) (lf 9298276032309361573990) (lf 189124053770264) (lf 189124053770264)) (node (lf 2040053) (lf 999903580411117582) (lf 2040053) (lf 2040053))) (node (node (lf 12013838499) (lf 1135002771930857477) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810925) (lf 981883680853508148) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 1022408385615937568) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 2089087) (lf 855787293360226326) (lf 2089087) (lf 2089087)))) (node (node (node (lf 598041) (lf 3522861) (lf 1153012775078117412) (lf 598041)) (node (lf 33538124898341) (lf 1144026463994478597) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107537483) (lf 1117018059967332406) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 140752723607612) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 3359067) (lf 855787295641927736) (lf 3288604689)) (node (lf 3288702993) (lf 1144052852743716988) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 9150666036628746534988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363505) (lf 140746884349964) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6107127827) (lf 3539327) (lf 140751447752784) (lf 6107127827)) (node (lf 66524279136309) (lf 9298185928430976794668) (lf 66524279136309) (lf 66524279136309)) (node (lf 137453853434058) (lf 1022425976460066828) (lf 137453853434058) (lf 137453853434058)) (node (lf 16712130791) (lf 6936804515414115024916) (lf 16712130791) (lf 16712130791))) (node (node (lf 6641602578041397330052) (lf 1035926877187244037) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796044462) (lf 7600977391653600460852) (lf 139650796044462) (lf 139650796044462)) (node (lf 131407277777095) (lf 846766896543399972) (lf 131407277777095) (lf 131407277777095)) (node (lf 9408965512754617893054) (lf 720660608948895770) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 999903581216423962) (lf 548875)) (node (lf 1035923583082487942) (lf 125353386082358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681079912863791333380) (lf 9371927873127721943092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642341) (lf 124807321878576) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812062219) (lf 3359035) (lf 8560081975002093977638) (lf 1812062219)) (node (lf 130304007577765) (lf 1080983764853276677) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140365) (lf 9371864826031473524794) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 140754334498910) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403094675) (lf 3539303) (lf 8191291218610912624696) (lf 10403094675)) (node (lf 3557187603) (lf 8486313016404165951532) (lf 3557187603) (lf 3557187603)) (node (lf 14027448465) (lf 9372081009808703979598) (lf 14027448465) (lf 14027448465)) (node (lf 958515) (lf 6789122473134578204686) (lf 958515) (lf 958515))) (node (node (lf 846764701211852940) (lf 1026915279751708679) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1531963) (lf 1080959575597170734) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 1022408384810631188) (lf 14967070927) (lf 14967070927)) (node (lf 9445854497302812360888) (lf 855768601662275606) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597603) (lf 3211535) (lf 1153018272367902752) (lf 1597603)) (node (lf 15637749927) (lf 927843786880041018) (lf 15637749927) (lf 15637749927)) (node (lf 12027736546106405347334) (lf 918836583665713206) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 136905372803301) (lf 124807321944120) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797121270329483268) (lf 3260741) (lf 8560118009296671146032) (lf 9887797121270329483268)) (node (lf 25841409253391) (lf 1117018059967332357) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 9298185936127558189114) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 6936714439023520940044) (lf 7584210991) (lf 7584210991))) (node (node (lf 1253525) (lf 3506545) (lf 1153029269363392572) (lf 1253525)) (node (lf 93091568025198314593337364) (lf 7600896322462261133356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16376168596) (lf 9150621013826612281444) (lf 16376168596) (lf 16376168596)) (node (lf 2056371) (lf 855785093800067086) (lf 2056371) (lf 2056371))) (node (node (lf 1288047087359016974) (lf 810743599498428462) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 9224218816401005428890) (lf 9298140893534214635566) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843875) (lf 124804636835862) (lf 843875) (lf 843875)) (node (lf 14020088513050675347548) (lf 6789194535126662774806) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1237127) (lf 3260709) (lf 104464342810656) (lf 1237127)) (node (lf 3959775243) (lf 927853682484691020) (lf 3959775243) (lf 3959775243)) (node (lf 5973352521) (lf 1080977167783411766) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 1022425979681292348) (lf 909411) (lf 909411))) (node (node (lf 927820697673220230) (lf 3539279) (lf 1044939578966605872) (lf 927820697673220230)) (node (lf 131404458745999) (lf 1117024657909678192) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609573945543) (lf 8486484170782192386124) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040714415) (lf 1153024868095590412) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893717) (lf 3391869) (lf 891820484265033796) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 9150512896649229615148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 9372063014101892137072) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 1153035863346249742) (lf 16980549813) (lf 16980549813))) (node (node (lf 8338730055520019054755) (lf 98959670804487) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12685107373) (lf 1116991671687888948) (lf 12685107373) (lf 12685107373)) (node (lf 134705812644005) (lf 1022420480244023328) (lf 134705812644005) (lf 134705812644005)) (node (lf 1720444884832075870) (lf 1044939577221775382) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 1253511) (lf 3457327) (lf 1153018272636338212) (lf 1253511)) (node (lf 33538393350157) (lf 1026933971449659397) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 1117019159478976566) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 127558584090728) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3195229) (lf 846777891189915704) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 783720896786710572) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434573) (lf 9372062994310682837068) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347153) (lf 5682272792713718054926) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14698111123) (lf 131950455947269) (lf 127550328897624) (lf 14698111123)) (node (lf 66524279136297) (lf 9371981911925203976236) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605901) (lf 1022399588314824718) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023655) (lf 8191183112428646236180) (lf 2023655) (lf 2023655))) (node (node (lf 8412526040113757855876) (lf 1116991671687872517) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4094107681) (lf 8855355988668131672116) (lf 4094107681) (lf 4094107681)) (node (lf 128108608413863) (lf 124805576327204) (lf 128108608413863) (lf 128108608413863)) (node (lf 17249067257) (lf 6789194537325686030362) (lf 17249067257) (lf 17249067257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 1153035864151556122) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 131950321729590) (lf 3288670247) (lf 3288670247)) (node (lf 125907840311491) (lf 9298185932829023305780) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500738601) (lf 1022439173015715888) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624254603) (lf 3506491) (lf 1153022670817132582) (lf 13624254603)) (node (lf 130303739076749) (lf 1117012563415990362) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 8855364999165921312826) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177901) (lf 6493893502061884063756) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 3309929) (lf 999900278654992440) (lf 12013756563)) (node (lf 12148170915) (lf 9371756731943835041836) (lf 12148170915) (lf 12148170915)) (node (lf 16174948557) (lf 9371972930014716657754) (lf 16174948557) (lf 16174948557)) (node (lf 974899) (lf 8191075022739054264334) (lf 974899) (lf 974899))) (node (node (lf 103364428988556) (lf 1080958476085460997) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178115550791936065562) (lf 8043618181331607306286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248805073) (lf 1022425976996937748) (lf 17248805073) (lf 17248805073)) (node (lf 1153058410180968632) (lf 6125039690877872898070) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 303109) (lf 3227925) (lf 7674674284960909033504) (lf 303109)) (node (lf 12416589993) (lf 1080966172666970117) (lf 12416589993) (lf 12416589993)) (node (lf 13893165251) (lf 1080966172666970166) (lf 13893165251) (lf 13893165251)) (node (lf 136905372803273) (lf 101161714286648) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11611021453) (lf 3227975) (lf 7305757426680649449520) (lf 11611021453)) (node (lf 11142328842871013425166) (lf 1135032459483644004) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 44535523139599) (lf 9298194943326812946490) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735119) (lf 7674638245168773726220) (lf 8523735119) (lf 8523735119))) (node (node (lf 3691192343) (lf 3424627) (lf 999902477678247996) (lf 3691192343)) (node (lf 101716973740197) (lf 9150422824656682041388) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577716375) (lf 9298240002412830916708) (lf 16577716375) (lf 16577716375)) (node (lf 8389599349) (lf 828740402936217614) (lf 8389599349) (lf 8389599349))) (node (node (lf 1318945) (lf 918829990555516974) (lf 1318945) (lf 1318945)) (node (lf 4094124077) (lf 9298239972726016966702) (lf 4094124077) (lf 4094124077)) (node (lf 1892579) (lf 1022418280818081818) (lf 1892579) (lf 1892579)) (node (lf 114852565098911132447113276) (lf 6936804516513626652694) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204807) (lf 3260711) (lf 1153029267484344352) (lf 204807)) (node (lf 11611234443) (lf 1080976068271767557) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1026940568519524406) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 124807186939964) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 3260753) (lf 8191291214212866113584) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1135039056553410672) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813078204559) (lf 9371927886321861476428) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992432) (lf 882782498684698636) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893333) (lf 3506557) (lf 8560226107782356140102) (lf 10268893333)) (node (lf 11437233557518980268054) (lf 8486484153190006341676) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 51133398212635) (lf 1022399588180606988) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023543) (lf 1153043559927758862) (lf 2023543) (lf 2023543))) (node (node (lf 88253503491431971867082756) (lf 918833285130780679) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971885) (lf 7600896326860307644468) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003056068993060733092) (lf 124805307891744) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304358953151) (lf 140747555405846) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1253521) (lf 3309873) (lf 1153022670682914852) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 1080977169192976462) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 1135039055815114806) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 1044959921408114758) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 3318163) (lf 891817192172601400) (lf 11879456909)) (node (lf 132503030849705) (lf 8043564137036567134252) (lf 132503030849705) (lf 132503030849705)) (node (lf 62127843418185) (lf 8855464089352839921742) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419314353) (lf 6936651389728249266190) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 120409073868947) (lf 783720902222528556) (lf 140752387293276) (lf 120409073868947)) (node (lf 8120639541) (lf 9298276000423524368428) (lf 8120639541) (lf 8120639541)) (node (lf 191323345494092) (lf 1022418280012775438) (lf 191323345494092) (lf 191323345494092)) (node (lf 13872496543863466164312) (lf 1153024868632461332) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 56628540203047) (lf 1135006070465789957) (lf 56628540203047) (lf 56628540203047)) (node (lf 175925887434784) (lf 8043708256622689763380) (lf 175925887434784) (lf 175925887434784)) (node (lf 9076870068535266394310) (lf 846767996055027750) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 17249050865) (lf 6936804518712649908250) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 6789140497428692369440) (lf 1204359)) (node (lf 3825541157) (lf 136348502523958) (lf 3825541157) (lf 3825541157)) (node (lf 15369576645) (lf 9298194940028278063156) (lf 15369576645) (lf 15369576645)) (node (lf 108807751456828358694338600) (lf 140752723509296) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3408193) (lf 1153035864956862502) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 1144034160575987717) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 8486484160886587736122) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 8559955859918876213260) (lf 16980484301) (lf 16980484301))) (node (node (lf 1243006692703223812) (lf 3457387) (lf 1153043562746331192) (lf 1243006692703223812)) (node (lf 837768498751226002) (lf 981879282806997036) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16174948497) (lf 9371981937213971415130) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 6789149494732342476814) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375612443) (lf 1116987274648551468) (lf 6375612443) (lf 6375612443)) (node (lf 105016045559963) (lf 9150422825756193669166) (lf 105016045559963) (lf 105016045559963)) (node (lf 17181688016) (lf 1022401787874983958) (lf 17181688016) (lf 17181688016)) (node (lf 1007675) (lf 855771900197208086) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1351813) (lf 3162391) (lf 1153022670414479392) (lf 1351813)) (node (lf 1400875) (lf 1116994970222804997) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 981896874993221686) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 140749837197368) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1171471) (lf 3440973) (lf 8191201142220318539824) (lf 1171471)) (node (lf 97318524477583) (lf 1080990363466727526) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104501263) (lf 9372026955618059157562) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734831) (lf 7231952416195958210572) (lf 17114734831) (lf 17114734831))) (node (node (lf 83573018345606) (lf 3408249) (lf 140750777466950) (lf 83573018345606)) (node (lf 101716973625493) (lf 8412634126500250615852) (lf 101716973625493) (lf 101716973625493)) (node (lf 16510599318) (lf 9372081021903331885156) (lf 16510599318) (lf 16510599318)) (node (lf 8389566517) (lf 855787292823355406) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319057) (lf 1026916381612605486) (lf 1319057) (lf 1319057)) (node (lf 68723570860077) (lf 9372080992216517935150) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 1022431474957811738) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445872513900345131196) (lf 828744800714293270) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 598021) (lf 3391789) (lf 999887084515459104) (lf 598021)) (node (lf 12550758563) (lf 1117004866834595916) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 1135026961187029046) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 1022439173821022268) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 3227993) (lf 999895880608481328) (lf 5435957263)) (node (lf 3288719405) (lf 1135043454599921784) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491791) (lf 8855473095452583051340) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312604388730732592) (lf 1153030365653811212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416393365) (lf 3408255) (lf 1153049061244076102) (lf 12416393365)) (node (lf 11437512781245968597014) (lf 9371927868729675431980) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 104576584825608357357895706) (lf 1022413881831981068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800679) (lf 855774099086278676) (lf 8523800679) (lf 8523800679))) (node (node (lf 125905692565667) (lf 981883683873701940) (lf 125905692565667) (lf 125905692565667)) (node (lf 140200551866543) (lf 8855274923874838855732) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 140752723378208) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 9445881521099734106334) (lf 1153049058022850582) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1646745) (lf 3473717) (lf 1153029267752779812) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 1135020364117164037) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8043708269824413548682) (lf 1144052852273938486) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389533805) (lf 140752723771472) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027202705) (lf 3424613) (lf 999903583229689912) (lf 14027202705)) (node (lf 797232803100295312) (lf 9297942734051098345516) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901283135817486237712) (lf 8855473096552094679118) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107210014896) (lf 1153003977508569102) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12684894363) (lf 837764092583575559) (lf 12684894363) (lf 12684894363)) (node (lf 136901614280873) (lf 8043591159733843034158) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523604059) (lf 1022431474152505358) (lf 8523604059) (lf 8523604059)) (node (lf 13872496542763149099064) (lf 1153029266679037972) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88859811120685952419553286) (lf 1144013270325116980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4765294659) (lf 9150512901047276126260) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 124805710544934) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3219847) (lf 828746999737548826) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3326211) (lf 855787293628661786) (lf 548869)) (node (lf 783718705347707014) (lf 113258757996598) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1613893) (lf 8855419039062914973748) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 846773493613166640) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812045835) (lf 3473719) (lf 6936768496512700645414) (lf 1812045835)) (node (lf 103915460059277) (lf 1026940570734198874) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688525) (lf 8855355991966666555450) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315693613) (lf 127558583386204) (lf 7315693613) (lf 7315693613))) (node (node (lf 5570256915) (lf 3408231) (lf 1153029269094957112) (lf 5570256915)) (node (lf 1466419) (lf 7600869300864496861228) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 9298239990318203011150) (lf 132505178595533) (lf 132505178595533)) (node (lf 974965) (lf 8191048001141289992206) (lf 974965) (lf 974965))) (node (node (lf 12684894357) (lf 927836090298646572) (lf 12684894357) (lf 12684894357)) (node (lf 1116994424494424216) (lf 9371756733043346669614) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1827023) (lf 1022399588717477908) (lf 1827023) (lf 1827023)) (node (lf 141303956283577) (lf 5903651740395191353366) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597579) (lf 3260685) (lf 7674638256163890004000) (lf 1597579)) (node (lf 11342766245) (lf 139646903238710) (lf 11342766245) (lf 11342766245)) (node (lf 56630151012419) (lf 9298276004821570879540) (lf 56630151012419) (lf 56630151012419)) (node (lf 132506789404841) (lf 846777893270290488) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9887797105876965343236) (lf 3178821) (lf 7674674293757002055728) (lf 9887797105876965343236)) (node (lf 26941189349415) (lf 1080989262411497477) (lf 26941189349415) (lf 26941189349415)) (node (lf 936861435992506508) (lf 8486529196882861523002) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211047) (lf 6936696424625011425292) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220755) (lf 3441009) (lf 999903583498125372) (lf 1220755)) (node (lf 33538661720085) (lf 1135001672419295276) (lf 33538661720085) (lf 33538661720085)) (node (lf 1999044) (lf 9372063002007264231514) (lf 1999044) (lf 1999044)) (node (lf 2056439) (lf 8191147080333092323342) (lf 2056439) (lf 2056439))) (node (node (lf 6375563287) (lf 1144008872278605868) (lf 6375563287) (lf 6375563287)) (node (lf 9224227824150620029098) (lf 9298086850338686091310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17181573280) (lf 1022425977131155478) (lf 17181573280) (lf 17181573280)) (node (lf 2072701) (lf 6789149499130388987926) (lf 2072701) (lf 2072701)))) (node (node (node (lf 319495) (lf 3522847) (lf 891817190561988640) (lf 319495)) (node (lf 3154468899) (lf 1144016568389681159) (lf 3154468899) (lf 3154468899)) (node (lf 5436416069) (lf 1144026463994478646) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 138001461510204) (lf 893027) (lf 893027))) (node (node (lf 96216999387275) (lf 3440975) (lf 104465416519728) (lf 96216999387275)) (node (lf 105015105904807) (lf 1144040757645852677) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300615) (lf 9150512914241415659596) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 8191183108030599725068) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 3187075) (lf 17181425756) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 9371864818334892130348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549304248486395928) (lf 9372063008604333998182) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16712114357) (lf 140750240202766) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476983971) (lf 1135002772669693998) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 1026919677798301748) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132933) (lf 1022413883174158368) (lf 130307766132933) (lf 130307766132933)) (node (lf 14093884496544902529118) (lf 8191201127926667378710) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598057) (lf 3359023) (lf 6789194542823244169252) (lf 598057)) (node (lf 33538124898317) (lf 1144026463994478599) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107553867) (lf 1135032458745249846) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 140754334220348) (lf 2056431) (lf 2056431))) (node (node (lf 5436088337) (lf 3391835) (lf 7305757431078695960632) (lf 5436088337)) (node (lf 7583703085) (lf 1144052852273938439) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125265038) (lf 9298239989218691383372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 1153049057351761932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6107127819) (lf 112159246352389) (lf 1153043564356943952) (lf 6107127819)) (node (lf 3825655849) (lf 9371972904725949218860) (lf 3825655849) (lf 3825655849)) (node (lf 137453853434010) (lf 1022431474018287628) (lf 137453853434010) (lf 137453853434010)) (node (lf 2040055) (lf 855785094202720276) (lf 2040055) (lf 2040055))) (node (node (lf 8412490009117514285188) (lf 1035926879402246196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17047216302) (lf 8043699249423435006004) (lf 17047216302) (lf 17047216302)) (node (lf 131407277777063) (lf 1022420480512458788) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002353) (lf 8191075029336124031002) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 1044939577490210842) (lf 286739)) (node (lf 1035923583015338118) (lf 126450682740741) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940559313576148996) (lf 8486529193584326639668) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227529) (lf 1022431476434206768) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3391803) (lf 1153018272770555942) (lf 9597722763)) (node (lf 103915728511117) (lf 1080983764853276679) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458639373) (lf 8043708259921224646714) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175177957) (lf 140753059471464) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 3178857) (lf 1153035866164822072) (lf 12013707411)) (node (lf 3959873587) (lf 8855247897879028072492) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595473) (lf 8855464095949909688410) (lf 132505178595473) (lf 132505178595473)) (node (lf 1007735) (lf 6936696425724523053070) (lf 1007735) (lf 1007735))) (node (node (lf 87971266199692) (lf 1026915282100977708) (lf 87971266199692) (lf 87971266199692)) (node (lf 11585104750433446281258) (lf 1135002771930923054) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 17114587355) (lf 1022418280415428628) (lf 17114587355) (lf 17114587355)) (node (lf 1153058410315284664) (lf 693636812161368086) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 7158066364012550996100) (lf 3490067) (lf 6936804522011184791584) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 981886982408585274) (lf 11879653541) (lf 11879653541)) (node (lf 12027736546106338197510) (lf 981886979388424246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789388489) (lf 1022425979412856888) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11610988683) (lf 3342661) (lf 1153022671488221232) (lf 11610988683)) (node (lf 11142328842871013457958) (lf 1117018059967332359) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1062963875027648652) (lf 9371972912422530613306) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735143) (lf 1153011673955860492) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147957909) (lf 3539313) (lf 1153030368875036732) (lf 12147957909)) (node (lf 93091568007182266614972436) (lf 8412553061706957799468) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16376168596) (lf 9298194966416557129828) (lf 16376168596) (lf 16376168596)) (node (lf 1859763) (lf 7305739393590442262542) (lf 1859763) (lf 1859763))) (node (node (lf 1288081172622163990) (lf 95666571755566) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 9224227823600260169882) (lf 9371972905825460846638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 811075) (lf 140752723296278) (lf 811075) (lf 811075)) (node (lf 14020088513050675347516) (lf 6936768487716607623190) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1368199) (lf 3309861) (lf 999903581619077152) (lf 1368199)) (node (lf 11745468587) (lf 1026932871938015237) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 1117005965339246646) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 936852083230507068) (lf 909387) (lf 909387))) (node (node (lf 7600842263877932630150) (lf 3178833) (lf 140750240481328) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 1117024658043895920) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967751) (lf 8855419052257054507084) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 104463000600588) (lf 1974385) (lf 1974385))) (node (node (lf 3825475609) (lf 3416479) (lf 1153035866970128452) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 9298086849239174463532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52233044189267) (lf 9372081028500401651824) (lf 52233044189267) (lf 52233044189267)) (node (lf 2007269) (lf 140747018534926) (lf 2007269) (lf 2007269))) (node (node (lf 1351717) (lf 98965106638900) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 1135006070465806388) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108474179749) (lf 124807321747488) (lf 128108474179749) (lf 128108474179749)) (node (lf 14093884496544902529118) (lf 140750240268310) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1384583) (lf 3522863) (lf 6936804524210208047140) (lf 1384583)) (node (lf 59927477755949) (lf 1026933973798649934) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698520779) (lf 1135033558256894006) (lf 14698520779) (lf 14698520779)) (node (lf 1859755) (lf 17181728958) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3244381) (lf 8191201146618365050936) (lf 11879456911)) (node (lf 97318524526761) (lf 6862972516317008347180) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523155985) (lf 9372081008709192351820) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419347121) (lf 5903633721598635327502) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12550627467) (lf 136348502523909) (lf 17180622936) (lf 12550627467)) (node (lf 66524279136281) (lf 9150666019036560490540) (lf 66524279136281) (lf 66524279136281)) (node (lf 191321265094732) (lf 1022401787338113038) (lf 191321265094732) (lf 191321265094732)) (node (lf 2039929) (lf 1153022669609173012) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 1116991672560844852) (lf 1368103) (lf 1368103)) (node (lf 4094042145) (lf 9150503893848021368884) (lf 4094042145) (lf 4094042145)) (node (lf 135805726941351) (lf 1044959919126413348) (lf 135805726941351) (lf 135805726941351)) (node (lf 17249067249) (lf 6936768489915630878746) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 999883785980543002) (lf 1138821)) (node (lf 3825541159) (lf 131948911968263) (lf 3825541159) (lf 3825541159)) (node (lf 15369543875) (lf 9371972909123995729972) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642313) (lf 1044959919931719728) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403045515) (lf 3522875) (lf 846767995585265702) (lf 10403045515)) (node (lf 130304812884109) (lf 1135026961187028997) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082885) (lf 9150512904345811009594) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 6789041407241773760524) (lf 16980484325) (lf 16980484325))) (node (node (lf 801725406134829203) (lf 3342697) (lf 1044936275599786040) (lf 801725406134829203)) (node (lf 12148170899) (lf 837764092583657516) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 8855473103149164445786) (lf 14027432081) (lf 14027432081)) (node (lf 811091) (lf 1153009475066789902) (lf 811091) (lf 811091))) (node (node (lf 103364831641740) (lf 1080958477629521964) (lf 103364831641740) (lf 103364831641740)) (node (lf 11585104749883086422042) (lf 8412553062806469427246) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14966988961) (lf 1022431474555158548) (lf 14966988961) (lf 14966988961)) (node (lf 1024123) (lf 6493974572352735019030) (lf 1024123) (lf 1024123)))) (node (node (node (lf 565253) (lf 3277077) (lf 828750298272432160) (lf 565253)) (node (lf 15637815465) (lf 1080966174076698682) (lf 15637815465) (lf 15637815465)) (node (lf 15503777987) (lf 1116994970222805046) (lf 15503777987) (lf 15503777987)) (node (lf 136905372803241) (lf 124806918537272) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13758505101) (lf 3260743) (lf 7674692308155511570480) (lf 13758505101)) (node (lf 105015240155307) (lf 1144039658134208517) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232238784583) (lf 9371981919621785370682) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 1153018271025725452) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691175955) (lf 3539315) (lf 140750105575484) (lf 3691175955)) (node (lf 103915996995749) (lf 9297996777246626889772) (lf 103915996995749) (lf 103915996995749)) (node (lf 16577519767) (lf 9372026978707803340900) (lf 16577519767) (lf 16577519767)) (node (lf 8121131109) (lf 8191183109130111352846) (lf 8121131109) (lf 8121131109))) (node (node (lf 270361) (lf 927837185984806917) (lf 270361) (lf 270361)) (node (lf 8389107771) (lf 9372026949020989390894) (lf 8389107771) (lf 8389107771)) (node (lf 1859779) (lf 846761398985261082) (lf 1859779) (lf 1859779)) (node (lf 141304224719037) (lf 855785094336938006) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 335879) (lf 3309863) (lf 1153030366995988512) (lf 335879)) (node (lf 11745452195) (lf 1080976069815566412) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 1035947767908483126) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 103360737542204) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3342673) (lf 1153035865627951152) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 1144046255204073477) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 9150611993433217990732) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225344864161882050265136) (lf 882782498953134092) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10805780631) (lf 3539325) (lf 1153035867104346182) (lf 10805780631)) (node (lf 11437512781245968695334) (lf 8855419034664868462636) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 52232909905947) (lf 1022401787203895308) (lf 52232909905947) (lf 52232909905947)) (node (lf 8523817079) (lf 1153049057485979662) (lf 8523817079) (lf 8523817079))) (node (node (lf 88255274378863047984037892) (lf 918833289090400308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 8043618184630142189620) (lf 16980091061) (lf 16980091061)) (node (lf 9003074083391570215076) (lf 124805307924512) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358887647) (lf 999881586957320214) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1384593) (lf 3375413) (lf 855787294299750436) (lf 1384593)) (node (lf 90673421184014633310388236) (lf 1080977169327194190) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13893197963) (lf 1144046255204073526) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 140754334302278) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940557) (lf 3514795) (lf 936853188446388280) (lf 14026940557)) (node (lf 132503030849681) (lf 8412499018511429255212) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843418129) (lf 9150611994532729618510) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 855766402102116366) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983751221386) (lf 810742499986800684) (lf 140753058463836) (lf 981886983751221386)) (node (lf 8120639529) (lf 9372062976718496792620) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 846754801915494414) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164280) (lf 104463537471508) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88858040197222780681601030) (lf 1135006070465789959) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175925887369248) (lf 8412643138097551884340) (lf 175925887369248) (lf 175925887369248)) (node (lf 9076870068535266394278) (lf 1022420480646676518) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 17249018097) (lf 855785094605373466) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 6789149504627947126816) (lf 1335431)) (node (lf 7046766629) (lf 138546787041285) (lf 7046766629) (lf 7046766629)) (node (lf 15369609413) (lf 9371981916323250487348) (lf 15369609413) (lf 15369609413)) (node (lf 132506789404901) (lf 140749300523056) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624369291) (lf 3440961) (lf 999890383050342438) (lf 13624369291)) (node (lf 8707709976289488486540) (lf 1144034160575987719) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 8855419042361449857082) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 6789077436038792790028) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182836929063844724740) (lf 3539307) (lf 1153049060304551992) (lf 10182836929063844724740)) (node (lf 1482805) (lf 1026915279751790636) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 9150666044325327929434) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023669) (lf 1153012773601722382) (lf 2023669) (lf 2023669))) (node (node (lf 2214780943) (lf 1135001672419213317) (lf 2214780943) (lf 2214780943)) (node (lf 103916399648923) (lf 9297996778346138517550) (lf 103916399648923) (lf 103916399648923)) (node (lf 14899871904) (lf 1022405086409916438) (lf 14899871904) (lf 14899871904)) (node (lf 2072827) (lf 720658409657204758) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1613957) (lf 3211543) (lf 855787294031314976) (lf 1613957)) (node (lf 3154485291) (lf 1116994971229945914) (lf 3154485291) (lf 3154485291)) (node (lf 4899528773) (lf 1026932871938015286) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 140752723574840) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5301739535) (lf 3457357) (lf 8560136023695180660784) (lf 5301739535)) (node (lf 131403519221927) (lf 1117019159478976517) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465414) (lf 9298276008120105762874) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 7305739392490930634764) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 3424633) (lf 999913479236993104) (lf 1253401)) (node (lf 134702591025317) (lf 8486421102795223040044) (lf 134702591025317) (lf 134702591025317)) (node (lf 16510402710) (lf 9150666050922397696102) (lf 16510402710) (lf 16510402710)) (node (lf 7852564533) (lf 8191201123528620867598) (lf 7852564533) (lf 7852564533))) (node (node (lf 2617548835) (lf 1035923578652311557) (lf 2617548835) (lf 2617548835)) (node (lf 4094074925) (lf 837768490630168628) (lf 4094074925) (lf 4094074925)) (node (lf 107598678076773038304280644) (lf 124804905238554) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1153060609606975676) (lf 828744800982728726) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 335889) (lf 3440941) (lf 1044923081460252704) (lf 335889)) (node (lf 12550758539) (lf 1135019264605519877) (lf 12550758539) (lf 12550758539)) (node (lf 1044949476249747652) (lf 1144034160575987766) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2056429) (lf 1044938474623098940) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 3277145) (lf 140749300269104) (lf 2214731789)) (node (lf 62125695688749) (lf 1144050653250650117) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125297862) (lf 9150621000632472748108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419363561) (lf 8191291194421656813580) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416458905) (lf 3441023) (lf 1044949469739286608) (lf 12416458905)) (node (lf 11437512780695877238806) (lf 8486529189186280128556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 1022418279878557708) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523800631) (lf 6936768486617095995412) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413531813) (lf 1026919677798285317) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819316910) (lf 9150422829054728552500) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563847118798886) (lf 1022408385884373028) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9445881521099734106302) (lf 6493974574551758274586) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1646761) (lf 3522869) (lf 1153030367264423972) (lf 1646761)) (node (lf 97318390292645) (lf 1135020364721520718) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 7600977394952135344186) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 122052435230808) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 3457381) (lf 1044939579503476792) (lf 1204243)) (node (lf 1080961229026328744) (lf 9371729710346070769708) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12396716465226540220432) (lf 9150621001731984375886) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8892402629997261095088) (lf 5903651735997144842254) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403094669) (lf 837764097751072812) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280857) (lf 8486313017503677579310) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523604047) (lf 124804099932174) (lf 8523604047) (lf 8523604047)) (node (lf 141303956300009) (lf 1153030366190682132) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 96218610196643) (lf 1144013269854748679) (lf 96218610196643) (lf 96218610196643)) (node (lf 13356277955) (lf 9298086853637220974644) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 1044959919260631078) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 828747000005984282) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 8191201130125690634266) (lf 155655)) (node (lf 8486285992611741450374) (lf 119852807667717) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530505183301) (lf 9150566944242804670516) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 1022420481317765168) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2885787659) (lf 3522871) (lf 855780697364103206) (lf 2885787659)) (node (lf 103915728511141) (lf 1026940570868416602) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 9150503897146556252218) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 140752387334238) (lf 8389501005) (lf 8389501005))) (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 1153030368606601272) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 8043591158634331406380) (lf 3691421747) (lf 3691421747)) (node (lf 14027448521) (lf 9298276019115222040654) (lf 14027448521) (lf 14027448521)) (node (lf 958563) (lf 1153006176531857422) (lf 958563) (lf 958563))) (node (node (lf 12684894349) (lf 981879285827190828) (lf 12684894349) (lf 12684894349)) (node (lf 136351858360472) (lf 837765192095285294) (lf 136351858360472) (lf 136351858360472)) (node (lf 2089183) (lf 1022405086275698708) (lf 2089183) (lf 2089183)) (node (lf 141303956185273) (lf 6493947550754970746902) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1335443) (lf 3326221) (lf 792721501521838112) (lf 1335443)) (node (lf 11879653543) (lf 139646432886791) (lf 11879653543) (lf 11879653543)) (node (lf 12027628456416746422278) (lf 9372062981116543303732) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136904835915977) (lf 1130506872911527992) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 828759094633889840) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 1080989262411497479) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707800064226900869260) (lf 8855464078357723643962) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 7674566187574735667212) (lf 8523751535) (lf 8523751535))) (node (node (lf 12147925139) (lf 3457393) (lf 140750240579644) (lf 12147925139)) (node (lf 93089501971846011145191444) (lf 1144008871808253996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1605780) (lf 9372081016405773746266) (lf 1605780) (lf 1605780)) (node (lf 2023651) (lf 1153018271159943182) (lf 2023651) (lf 2023651))) (node (node (lf 6375563279) (lf 1144008871808172039) (lf 6375563279) (lf 6375563279)) (node (lf 9224227824150620029082) (lf 9371873826633658515502) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859683) (lf 1022431474689376278) (lf 1859683) (lf 1859683)) (node (lf 68727329235005) (lf 7305658333195195957270) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 581639) (lf 3178789) (lf 936853186835775520) (lf 581639)) (node (lf 3959808043) (lf 1144016568994218042) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 981897974504865846) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 882808887701962812) (lf 893003) (lf 893003))) (node (node (lf 113811198697611) (lf 3457359) (lf 104465416552496) (lf 113811198697611)) (node (lf 105015105904783) (lf 1144040758115811430) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609573945547) (lf 9298086866831360507980) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718415) (lf 1153022669072302092) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797333) (lf 3219847) (lf 140752388079710) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 8412643133699505373228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549304248486395928) (lf 9372081023002843512934) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16980549861) (lf 1153029266276384782) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013854883) (lf 1144009971924451374) (lf 12013854883) (lf 12013854883)) (node (lf 12685107381) (lf 1035926877187260468) (lf 12685107381) (lf 12685107381)) (node (lf 130307766132901) (lf 1022418281220735008) (lf 130307766132901) (lf 130307766132901)) (node (lf 1720444884832141422) (lf 1153024868766679062) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 79791760605869320014184452) (lf 3408175) (lf 6936768495413189017636) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 1144026464598868044) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 1144039658134208566) (lf 6107521091) (lf 6107521091)) (node (lf 1958091) (lf 12751495256) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3490139) (lf 7674692312553558081592) (lf 5436219409)) (node (lf 7583703081) (lf 1144052852877934716) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 9372026965513663807564) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 6789068429939049660430) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6107389979) (lf 119855827861509) (lf 1153049061915164752) (lf 6107389979)) (node (lf 3825655833) (lf 8855473077860397006892) (lf 3825655833) (lf 3825655833)) (node (lf 137453651968154) (lf 1022439170599796748) (lf 137453651968154) (lf 137453651968154)) (node (lf 17114783975) (lf 7674674278363839266836) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412526037914533249156) (lf 1080962874132037637) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796044462) (lf 8412634130898297126964) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288199) (lf 1022425978070679588) (lf 135805324288199) (lf 135805324288199)) (node (lf 17249067261) (lf 1153009475872096282) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 140750240301082) (lf 548883)) (node (lf 1384489) (lf 126452897726518) (lf 1384489) (lf 1384489)) (node (lf 11953940561512800755716) (lf 8855464075059188760628) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454227497) (lf 124806381666352) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403029131) (lf 3440955) (lf 6936804525309719674918) (lf 10403029131)) (node (lf 130304812916909) (lf 1080983766396960858) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947140) (lf 8412643141396086767674) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980517101) (lf 140754334580840) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403111059) (lf 3211625) (lf 101161244491832) (lf 10403111059)) (node (lf 3691405347) (lf 9150395803058917769260) (lf 3691405347) (lf 3691405347)) (node (lf 14027432137) (lf 9150612001129799385178) (lf 14027432137) (lf 14027432137)) (node (lf 974947) (lf 855771899660337166) (lf 974947) (lf 974947))) (node (node (lf 103364831690900) (lf 1035922479140667397) (lf 103364831690900) (lf 103364831690900)) (node (lf 11585104750433446281242) (lf 7527109347266800336942) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 140202699612367) (lf 846758100450377748) (lf 140202699612367) (lf 140202699612367)) (node (lf 1121531563521933496) (lf 8191048005539336503318) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 106501) (lf 3178773) (lf 855785095008026656) (lf 106501)) (node (lf 12416524453) (lf 1035930177802911802) (lf 12416524453) (lf 12416524453)) (node (lf 13893181639) (lf 1026922976333217846) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388457) (lf 1022431476971077688) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13758472331) (lf 3162439) (lf 855787295105056816) (lf 13758472331)) (node (lf 91277957880799342247591950) (lf 1117018060974129252) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1695823) (lf 8855473085556978401338) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 6789194529629104635916) (lf 7449927759) (lf 7449927759))) (node (node (lf 1482901) (lf 3359091) (lf 1153035866433257532) (lf 1482901)) (node (lf 93091568025196665124454420) (lf 8486340038001930223660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16577716423) (lf 9371981942711529554020) (lf 16577716423) (lf 16577716423)) (node (lf 1126035163149254834) (lf 7674674275065304383502) (lf 1126035163149254834) (lf 1126035163149254834))) (node (node (lf 1288081172622163982) (lf 837765197262700590) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 1548349) (lf 9298194936729743179822) (lf 1548349) (lf 1548349)) (node (lf 811043) (lf 1022405086678351898) (lf 811043) (lf 811043)) (node (lf 14020088513050675216444) (lf 8191147084731138834454) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1630343) (lf 3162407) (lf 1044939577892864032) (lf 1630343)) (node (lf 11611234467) (lf 1035940071326973957) (lf 11611234467) (lf 11611234467)) (node (lf 7047159881) (lf 1135020364117164086) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 1022431477239513148) (lf 909355) (lf 909355))) (node (node (lf 927837190414786694) (lf 3211601) (lf 1153029268558086192) (lf 927837190414786694)) (node (lf 8781505959783715651750) (lf 1135039055815114757) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858267791) (lf 9150566957436944203852) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129454063665) (lf 999903580276899852) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972959257) (lf 3441021) (lf 140750642446404) (lf 5972959257)) (node (lf 31339772698647) (lf 9371873825534146887724) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189211) (lf 9372081032898448162936) (lf 52233044189211) (lf 52233044189211)) (node (lf 16443547829) (lf 999877188910809102) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894308389) (lf 837768495797583924) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091067) (lf 1144013269854765108) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229124) (lf 1022425977802244128) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358953199) (lf 1153030366324899862) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1646727) (lf 3211569) (lf 855785095276462116) (lf 1646727)) (node (lf 33538124849165) (lf 1035941170838618117) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 1144040757645852726) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 17181925566) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 3277149) (lf 8560136028093227171896) (lf 14026940559)) (node (lf 97318524526737) (lf 7527055302971760164908) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843434569) (lf 9150566958536455831630) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 6493929531958414721038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698111115) (lf 138547525812229) (lf 140752387293272) (lf 14698111115)) (node (lf 3825639465) (lf 9298239971626505338924) (lf 3825639465) (lf 3825639465)) (node (lf 191323345494106) (lf 1022405085873045518) (lf 191323345494106) (lf 191323345494106)) (node (lf 66528306077785) (lf 855787293226008596) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 56627600613411) (lf 1116991671687872519) (lf 56627600613411) (lf 56627600613411)) (node (lf 3825606689) (lf 9298077846437966217268) (lf 3825606689) (lf 3825606689)) (node (lf 131407143297191) (lf 140752723410980) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751857) (lf 8191147086930162090010) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 999883785980575770) (lf 1204357)) (node (lf 7046766631) (lf 131950455947318) (lf 7046766631) (lf 7046766631)) (node (lf 13758963909) (lf 8855473082258443518004) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642281) (lf 1044931878828441648) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3350935) (lf 1153024869840420902) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 1135026961187028999) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 9298086856935755857978) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 1152999579327774732) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 3359083) (lf 140749837140024) (lf 1220629)) (node (lf 12550824099) (lf 918828887084285996) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579089) (lf 9150621008329054142554) (lf 132505178579089) (lf 132505178579089)) (node (lf 811059) (lf 6789140487533087719438) (lf 811059) (lf 811059))) (node (node (lf 2214813719) (lf 1116987273641295877) (lf 2214813719) (lf 2214813719)) (node (lf 105016045559987) (lf 8486340039101441851438) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248805025) (lf 124804502585364) (lf 17248805025) (lf 17248805025)) (node (lf 1040507) (lf 6789122477532624715798) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3293461) (lf 828750298540867616) (lf 1155205)) (node (lf 15637881001) (lf 1080966172666970119) (lf 15637881001) (lf 15637881001)) (node (lf 15503843527) (lf 1135009369000722486) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063176) (lf 999900278990553144) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13758734477) (lf 3342663) (lf 846773492874969136) (lf 13758734477)) (node (lf 97318524510351) (lf 1144039658738401380) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523106831) (lf 9150666026733141884986) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 6936804511016068513804) (lf 7449731119) (lf 7449731119))) (node (node (lf 10256632912558071889926) (lf 3252619) (lf 1153043563014766652) (lf 10256632912558071889926)) (node (lf 103915996995733) (lf 9371783753541599313964) (lf 103915996995733) (lf 103915996995733)) (node (lf 16510599366) (lf 9298276031209849946212) (lf 16510599366) (lf 16510599366)) (node (lf 8121131061) (lf 8560117990604973473806) (lf 8121131061) (lf 8121131061))) (node (node (lf 270353) (lf 927837189810274350) (lf 270353) (lf 270353)) (node (lf 33539064504365) (lf 9298276001523035996206) (lf 33539064504365) (lf 33539064504365)) (node (lf 1859747) (lf 124807321698330) (lf 1859747) (lf 1859747)) (node (lf 141304224653501) (lf 7305739397988488773654) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 598023) (lf 3326247) (lf 1153035864554209312) (lf 598023)) (node (lf 12550791339) (lf 1117004865827602437) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 1080983764853276726) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 124807186972732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214731791) (lf 3178841) (lf 999895880608448560) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 1144046255808168048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609439662223) (lf 9298185946023162839116) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510795824) (lf 8560172032700990390284) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416393367) (lf 3359103) (lf 1044943972181147718) (lf 12416393367)) (node (lf 11437512781245968695318) (lf 9150566939844758159404) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 104576584825608357357961290) (lf 1022405085738827788) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147495) (lf 6789095454835348815892) (lf 8121147495) (lf 8121147495))) (node (node (lf 88255274414891845003001860) (lf 927840488345157684) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 8412553066105004310580) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 1022439171941974048) (lf 1892455) (lf 1892455)) (node (lf 141304358887615) (lf 140747555438614) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1646737) (lf 3391797) (lf 1153024869706203172) (lf 1646737)) (node (lf 90673421238059478307651596) (lf 1117005965339246597) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 1135043453861691446) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 124808529117264) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 3375461) (lf 104465953390648) (lf 11879587985)) (node (lf 132503030833321) (lf 8855220876281263800364) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396716465226540220488) (lf 9298185947122674466894) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419117745) (lf 675618015605342222) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805797013) (lf 94561624227845) (lf 1153049062854688862) (lf 10805797013)) (node (lf 8120639513) (lf 9372080991117006307372) (lf 8120639513) (lf 8120639513)) (node (lf 69825364451407) (lf 124807321600014) (lf 69825364451407) (lf 69825364451407)) (node (lf 13872496543863466033208) (lf 140750240251924) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88859811084653856798556166) (lf 1135006071204577332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175925618933792) (lf 8486430114392524308532) (lf 175925618933792) (lf 175925618933792)) (node (lf 8781695141208057757862) (lf 124807321796646) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 1157564759124410608) (lf 7305739400187512029210) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 6789194540624220913696) (lf 1597575)) (node (lf 3825606697) (lf 138546787041287) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 9150666023434607001652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 140754334122032) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 1153043561538371622) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 1144034161180262490) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 9150566947541339553850) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 6789095450437302304780) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243022086067363844) (lf 3285391) (lf 936853188714823740) (lf 1243022086067363844)) (node (lf 33538930286629) (lf 1035922479140749356) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586627) (lf 9298239996915272777818) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 6789194530728616263694) (lf 2056437) (lf 2056437))) (node (node (lf 6375612439) (lf 1135001672419213319) (lf 6375612439) (lf 6375612439)) (node (lf 103916399583387) (lf 9371783754641110941742) (lf 103916399583387) (lf 103916399583387)) (node (lf 17181687968) (lf 1022408384944848918) (lf 17181687968) (lf 17181687968)) (node (lf 2089211) (lf 720658409925640214) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3277079) (lf 7674692299359418548256) (lf 1105927)) (node (lf 3020251171) (lf 1135009369000722437) (lf 3020251171) (lf 3020251171)) (node (lf 5436416071) (lf 1080976068271767606) (lf 5436416071) (lf 5436416071)) (node (lf 9150666052579047833768) (lf 140754334187576) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5301723147) (lf 3490125) (lf 1153024870511509552) (lf 5301723147)) (node (lf 105015240155279) (lf 1117019160485757030) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364581849158054887438) (lf 9372062984415078187066) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194287) (lf 7674674273965792755724) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 3449251) (lf 140751448555600) (lf 1677910037)) (node (lf 103915996881045) (lf 8855355984270085161004) (lf 103915996881045) (lf 103915996881045)) (node (lf 189124053770312) (lf 9298240003512342544486) (lf 189124053770312) (lf 189124053770312)) (node (lf 16980582645) (lf 1153024868229808142) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 1080959577141149742) (lf 11208532131) (lf 11208532131)) (node (lf 8389107765) (lf 918833285130797108) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076773038304280612) (lf 1044959918455324698) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1153060609606910140) (lf 8191183113528157863958) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 598033) (lf 3457325) (lf 140748226527264) (lf 598033)) (node (lf 1417261) (lf 1135019264605519879) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1035953265466703926) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 1044959920737026108) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 3293529) (lf 1153043562209460272) (lf 3288473613)) (node (lf 7583703087) (lf 1144050653854679160) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 9298194953222417596492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 1153035863212032012) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 828750302635278484) (lf 3473791) (lf 999913472794525776) (lf 828750302635278484)) (node (lf 1515577) (lf 8855464070661142249516) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 846753702403866636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798647) (lf 8191147083631627206676) (lf 7986798647) (lf 7986798647))) (node (node (lf 125905692598437) (lf 1026919677798285319) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796044462) (lf 9297996781644673400884) (lf 139650796044462) (lf 139650796044462)) (node (lf 108202919607636519910162470) (lf 1022413883442593828) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 9445881521099733975230) (lf 6789122479731647971354) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7379454317793767374980) (lf 3359031) (lf 1153035864822644772) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 1135020364855738446) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 8043699252721969889338) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194605) (lf 127558583386200) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 3506533) (lf 140750240546872) (lf 1543675923)) (node (lf 1080961229026328720) (lf 810742494550982700) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12396716465226540187664) (lf 9298194954321929224270) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464107209818288) (lf 6789095451536813932558) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12684845205) (lf 918828887084204037) (lf 12684845205) (lf 12684845205)) (node (lf 101716906541208) (lf 8855247898978539700270) (lf 101716906541208) (lf 101716906541208)) (node (lf 1827035) (lf 1044959917650018318) (lf 1827035) (lf 1827035)) (node (lf 141303956299961) (lf 1153035863748902932) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 127004935774371) (lf 1144013270459334708) (lf 127004935774371) (lf 127004935774371)) (node (lf 13624713411) (lf 9371873829932193398836) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 140752723427366) (lf 62129454243941) (lf 62129454243941)) (node (lf 3252619) (lf 8191183115727181119514) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p41818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d460886850b521a8c0f686c70d761b243608bfb183e2e0460c823d05ba48c470b886510ce21a440888071012248448c89070daa195c25885de9c2f1b245c086c717f61a8c0f680c1055d07fe1538225045648d460886850b52089c35181ed03fe309c36386bb0d921b045fd8c1f1702306411e82dd2462385c2ee8903120a241c40888071012248448c88690daa195c25982ae83ff07fc9208c1f0f2e0a9c112822b246a304434286a305ca1f1c4ab895f1022202c490886b0da646742ff8b8104023062446c797247907fe3cb82a7044a08ac91a8c110b521a8c0f687cd12ba257c404880b120e21ac0ff8b8104021afc60c8c1f246217720ffc1ff13e20a8c8ce820d0d72307a0ffd249183e490435d8c270f2e0a9c0fe8b81179607fc60c875f0d4619a432c81ed111a2f74925923d161d492e1e69208911b1e5c3e6895d1012220c4ad8807111a091c186924f071a0fa41aa52418d7a2fec35d8c270aee49046035249854e07f45c08bcb03fe30643af8225045648d460885a90d4607b4918919d245f17744349221927e241a8cec2a70d4619a432c81ed0bda2c3c90483cd245d17b611e82dd05590a9e0f69221037e17b460382a71702080c36586bf0d922fec6138577233948ce91985dca46317f42ff92351821467660f8c190eb616ac35187c512ba202448385dd0bfe30443a6919c87070e0c32b42a785460a9c61389f10d82082a153c5ed180e1e640f69251054e15d42bb8bfb0d861af460c8c1f05be16ac35186670f8e255c4ae895f102220244058921120e21ac2f082ad0566108432480bb09be13a436b42a7a44249442f68c070f3206fc35181ed054e2fec35e8c1f2492492c32a9230a493307c15186a30cd2196492487c512be202c43582ad047a2c3c14c829f24a703cc18052498cd2196416c82dd249149463ae8bcaa4970ebc2f68c070f3248840df86a30cd219640f6925117ba091c3e6895b12be201c405888d123221ac1c682ad0e2e0b6432b924b161e0f5c14d8c25016e1a1c5f652518bda301c1e58b0f03da1e64351923c854f0a8c4f882a7183e1ae4105523d847a48f2927c7cd249b4894156524b847a1e6491ec7cd245b257c405886b05b60ab2153c5ed180e1e6491081bf0d4607b45e5875d0f9a255c4af88111016248443588c7245a091c11e8bdd161e0a9c2758bed079619a432c85ef816e0a7a153c6a3054d17b691e8c190bde17b4923c57f0a6d490e186838c854f192432a86d7054e130291ed23d0ebe2f2a8cec6630cb2467291ec5d7244206fc3318659248648f460892470c7e11643a685d4a47b48f46129243183e19ec2d59221037e1a8c0f685ff0e721774481881111ee24844a485bf0cf61e5435186690cb21eb436983af04ce0b64924c299161d491e91081bf0cc61964922c74d0ba148f62d59221038e06fc35181ed247a17742fe9235182217fc9218c1ea46b198c32c9234a487175c4f886bf041548f6483880912ba48f2920c6670cca48fe2ba8562a47b1a8c33386650cc619643a4872f0ac61ee43e885752477309c3e2c7970f8946762e8919d0ba948864f89220a4671e5c9195239882a100a91bc7490f7148d63a385d0a467241c404895d0f8948c63e6895f101621ac916522f97ba091c916c2df055948ae471922992b22522913c92910d54896435892912bd488e405895f0f95488610286c50411487e02682050d8a47ba444c0671112487648f8818a4370ff421c42bd809a179415e8206869b00ec11281bf03cd0d0e1a187230699486602682270572081290bc10d0e5d485618883a4a427114c266851ca42300e40ad807ea41f06fc0f2520d8ea20d1a905c3bb234d482611382250531481e3d182510ce947f612691fc8003002c0008408a40b0134114807ea4070f7436483e0a403158433a51ff849a1a7c2368674a3fb1b1416851fb809e115403f51f98b661e7c3b3872ea3ef0e1c1bf8745069547d622d87870de218fa8f9c86f23e3251c42451ef844a01340df8208915f251445751ed8b3e166c0dc81bb23d7143c03f51e98e3215728f3c7970eba1f328f2c45b00fd478e499893f111d47864ac888aa3bf1e5c186875d072a46ac3e351dd900e256a8d0c5a90e7a1a148d051db86c20fca8ecc3110695475e34e91d58f3a1f028e9c79d07ae1f028e8c5b10b9d473e0e682d904e547363d091cb88da159a8e4c12f031d471e3cb86b308ca1f143888556a32f1e848cb51c592c60fd48e1c80f114147060b38394a37f0c448c051bd8d3a1f028ddc7b10c920e328dcc7a10b1646de2398562a36b1e842c59196a36707848d8c5b1083a17528d7c73b0d120f0c3d651ad8f2e46b28d3c797234e20444a4919f111a201c4ad91ad8f921f2c38286430f59467e1c7870b233d46ae4ad91a9929a22328d3c7971116255c1c787130f914696184838ca34716a48d0c1d10b85467e1c886490f59467622c863ea3371e5c47188e51022201c4a4895b0f56190c3e2519984a20ea28cbc4730ad1465632b919392b60e0e4a6891887030e0c03c8380a3231ccc34387aca31f0c5c104518d8e6e0dcc3bb518b8f32059c1c8518985b61ad41f887c7230f22648c2c95912ad460e34483c10f6146060978346a2ff1d243e0517d901a25828bdc1710acd45e60398079060518e6123824115f118de31b807d0c71) (ReplayFast.packedGroup 6 0x2044404894911061eb48e3c70b06b941a62bb87970bda1eac4a4881111c6255c8e345ed8aee119435987970e0a1c243e285a70aad09164a688e482e727b412281bf044a078c1e59069184a19ec0ff8245069a06fc4f6822503c60a9c353817317f611a42398bed180e15ec926880282e741a4612867b03fe09141a681bf13da08940f182a704a21a9c4f8817306322f2c3ae88bd17da17b460391dd88f245ea2f6c67b0d4e15dc92687c482e7117c3cb87a313e227b41d5809d0afa200c0b98c07247a05a42f68bec82e702740b9917b88ee00b2834c245069a06fc4f6822503c61a643d183cd0e8e1f0245ec46f0bdb11ac01645a7a3ba2392122c1ed048a169c1288257161e2e0435387970afa1f2c91285ec8b4f09143538797117a2c3c9198bed09d619f423085a7180e15dc83488111242252436b82d922f6309491e856b0f8a1c143d5517b879a1a7414c506992ae200a2d3c2450afa1e8c8bd81ed0b4e48cc5f6867d048a13ac45e8b0f0d4e1e5c32f880312ae204449089490da21b5c2fe82d905320ebc1e69069184948ce45e8b0f0d3e0f2c2f748bd848a1a9c2be880303da091445e857d0b4e499c353924f24a248ca927c9571022248433f85a9249d48ce4ab88111242091445e8bed24ba301c93387a303fe07b42be85a70cea11ac23784650cfe1a9c919924f98221d342e885fd24d148ce353895b100e246433f87970cae08f45c0895d1012241c4ab881112921e8c0f689f113da48cc60c8203005a0c640b483ab075e0f3c9278c24a4d719fc4ab8811124249a617286d2a46717fc2ee45a78d4e169c2d885b3182230643ad85ff24654886910895ca4cf2fb42be867f0d4e1e5c401869b184a255c40889490782497a932c79711c6255c2af92638e221f1292ec17124b949862da85b70059497e34d8697184a493c608525d917a2fb4236925b8f46159a45ec67f0d4e13ac17286d7124220444ab857d100749443e246d592a20abe49488bc848b0abc5fd86d5183216cc35387970f4607fc0f682451702095c5e5875d0f8e255c4ae881110122524441884910060b641728b0f07960e9414c83050d321a741aa8c11184a0fa4927c7390f59200e0ff87a317f61b5460c85b3048a2e0412b88490f2e1a9c5e5875d0f8e2574404888312ae20444a4892111320e0415781ed249e1b4c36b85fd24b6200c1d2872920f310dc2f948039702095c22685fd0f462fec60c85b310921b343cb89ef13d60ebc1e583f501ca019c40b881b0ffe200c46889130c3616e407283af09f20f3c23e8c250d4241a638687ac909319dc33e867508d22fb2122d25104891fee4a5894d1245091616f82a3055e1a9c36687c30f2e07b44f789eb0f8e255c4ae895f1022202440588991242220c43585ed055a0acc587823b0c92091436986d7089a036c834821d03a621243fd881500ce493c5e55069a0d241e411383010fee03cc34e83cd053d496e111821d20dd0abe1578bfaa49f0d9c1ad814107ed0abe92882aea497461449042af8daa30642d986a70f2e1e8c0ff81ed2462255c4af88111016252443582af182219e4925924f17da495c58785ed1702095c33a869b184a1ce492cc3c10f59495e34f9206a49f19e42d4924f180e49563d1917aa49f1e8c918895f101621ac4ad88071232255c40889210b661a9c3cb81ff03da15ec2318657047619d49268c250d3a2c3c2f68b8105920b9436b84e9086e1382926c4630f2e48f2925c2af182219e4918879708be197c234847317da301c2bd9249247a3092924c74924831e8c91cc3cf0f810abe3d1923112ae204449086d518321a9c3cb82af08be197c234847317da301c33e857b247217f4369874d247a30943e083cd05ca2c3a91ec95b100e23944ab8811129215ac3d587090aad48e62d99238855f16cc21b82ae8dab1a9c0f685ab0eb648c44ae8809120e177436a85ff0b623042918c6a7231f1e5c3e346d58daa1d6c2d586a703da17742f085fd0bfe10846089239055f07fc1538b0f0cfe1a9c3cb81ed24621f1c4ab895f1022202c490886b055e2e04164918ea473197c922518f8f4619d415384e10cee2c3c2748e1785ca1b5a36ac75b0bae1a9c3cb81ff03da27c44f68e170e5a463c0e383190daa089c12b82d3018e00b491c880912ba1f1a91cc4710b56241c2ee85e10bfe108491c8c109c2f1d6c2d586a70f2e1e8c0f69231074a0eb41d787c712ae257440888091292241c2ee85fd0bfe30442d8923d1c2e309291ec5b10cf61ec43d6870d0d2e48d60b88bed0ad6301a918c6a70f2e08ec1288257161e2e0416e919da49a1f1a860c5b11c2f1d1c34a85d08dab071c10642af83fe07b41538b0f047a0b7436b82af09d202ec27042a78b621a6490341ff8cb20a9c11281ff184a089c33486d50d121a1c5878bed016e0a6a436d22912ad1b5632c8663054e08ac11281ff184a1c3436a8c2724a21e5411386a30cd21f1c4ab881112921eb41d7829910d30f04587480f8d7a2fea386c7310e72174460846d5854e089c03e807513e21b1c35d86c90d822fec60f8b81041a008c01580cd08721b543eb82df01823c9a36ac6bb183e1b245c086c717f60b7c79190c1097643343ea90c88bbf203c43641ff8cb219a415381ff161e0f5c90444b18d962fea0ffc1ff0962494461344b183fe1c3415382250456)) (q (ReplayFast.packedGroup 6 0x4acc61287f322fe307c33b869d0d4e2c3c95082e512ae204449086d7256b13a42ce52b386a2191c93181b30f4a15ac3fb886997da144c2ce464783660a9c3f687e7255a3094323886904a24abc2b58bed016e17bc14e822d060214542ce52afa2660fac1c0911290d30a9c3f692ad0fce309432383810d3e2fb42b5913307d6444a323cc1f17020b7c9574351854e0d4432387ed0fce307c612856b17da405494592ad10d21a7c957528b8f460f2c94582a705fa43241cd8fee90d31fb460f90150fce309415392ad10d20944957cb0f05fa0f0485d4869854e4ab45c087ed0f4627c495792b30fae21a433a846908de2fec06880c11e263c140dc8169027614ea959c7a3209a402c1d2817725631c8c29452af8f461ca43e983a4a55b1e8c12b83db0d920e9439487e2a02b0b6416f82e517022c3c12b83cb20231a7c93946478f46309c3238c250fe6307c80882e5161e0f3434e917ea0231e6435392a112ae20444908173079e1ffc32c865b0cee1a543698c11101317f42ff8c190ed617d23ffc7a322fd191e61383510f320a9c4f889ed0f4a15ac3fb8bed0a261a443ff816d02d2498495686910f32152c15387a305b24a8c5c082570d7e19d42348bfb252620244b082d1101a02ec32347ff854e0d442b58bed0a261b344f789eb2022405422592af01ce140446883810ffe3ffc40b821f02a2019a957c2a706a215ac5f686910a261e64956d29512ae4aac408889907e94aae4ad880711ca255c40888f70ad62fb43cc82a7075e0f043d387a9161e094405b85ef095212b40e6845f080a10742af8c110e2a170a951c2d905b62c3c948c251079649ce05b829c8c8f210c0d74351854e4a8c6128647100e248c482889b10821e8c93187ed183e4a949548b8105be4aac3eb929107ee2f2c4348b0f035a06bc1288351017603049398bfaa5570a9c8a152a98f464a2e1ed86c925154a9e4ac88e2a54b1e8c35186a50d5630645c0876707b61f8a931c2a7254630948438799184e1564471881112924a8432187ab0e0a1f222acc7990ab6156432692628c8f1e64472894b0c8d4a8e3cc82a70f461f9c3f98c27183e1a9c950895b100e23942ad846317da1a6c91c52a1854e1f2a94fc45f08ca481c3638bfaa53b1e5c3e5529b879e4a663d192978e921ef294ad19d17954a4e35987caa5231e5434483c105b61ec4947c3f5251b252c4a6889aa4ef1af4903526f82763f528cec75d0f91421e3ca895712b62044403894911ca191e2ad85590c8e1c243d542ff8e9214a2153c2a70ce615d43d182ff180e05c42b442ff85fe309c2bb8bfb054e0944587825717020b6c35a87970cda19a411d8bcb0eba49bc8ce4fe9846a0bea17fc2a704ae2e041288b0f04ba096c339866d0cd215d43d189f1251a301c17f83a307322f2c2bc8bfb0ed249dc93787db041a3fa43f383c118490bfe5c08b0f0aea27c43f187e10ece2f2c60c820d03e61fb416d908705fb0bfc03a82fca51b0a9c33986690aea1e8c2b483a325171da43f142a7854e301c93ec575238f1e8c0b88564909317d460c42a7a4fa309c3b485750f461e642bc8bfb0d8e1f8c3ed83db0fda1f9c5c08bcb183e309416f86ab0cf621a493782a708be11a45f6856b109230448e386d30bfa4a2c4a4881110ca238c48182b30176069c93987110ab94a2e32f87a313e227b43d887ab07821cc43868b0f03b649fc18c872ea38f24844918811100e219443f894b05661eac0d48705238d212633d86ab05be1ce43d5894912962044403886512460acc3698849017617fc2729095886e3062434cc1f17962e044f885b10b6616dc6088c19041a18dc0f985ff1bf90a9e3cc87a30cea49bc84a82a70ad62fb434f886924bd0a9e3d887ab07821ce458782a7182142564a4894b12b2201c43289230566212405d84e29fd33fa42a79094a51305c4603528785b21b5a942c6b525071e5c3ae87c6a5031af433a527f88ea11c4016527da4fa15f45fd527d8af646e4603527b8f2e1eac93cc86d24e949de21b876b0bf6139c26e82c901de032293ac7970eb61ab43e35273a4de21242728421086e30642f0c5ab0bc121262748509183e212416f86d6a4df07b40f9926f183149c62d986c324df10dc3b585faa4db11a492b524f90da1ec23eec7e50fb948ce2d985b7040d46568ca87c4a45b1c5432b488d9022245c32b4809980e05cc60f87a303fe27c44049233111a2c3c12882a70d2648241a68675053216cc2db82f1040d22360b98c1f0f4607fc916888d184a1a3c33a8721248148b62bb86b32459239e40688e6a46715dc35983cb161e48cc916c23b04ae2e040f6922d100548ce4468907879e3092446c173183e1e8c0ff89f113da49749198bed0d2219d49308513015e12a2404cc070aee119435984af0f2e07b432f866b0ce6493c011802b037e071c928847b0f8a255c4ad895d1022201c404894911ca241c9248c2524ce0ebc1e58b0f111a1a245c087ad04061c1c3868c190bfa1772933c7a3075605842af87090bde2c3c1e086890f59493e32f87a3249e2fb492e8c2524731d2491c525d8d0e15ac834524f8ce627c44f688bd249e2c3c9198c25063219cc3d18169079e0eaa919c6892465493e18c87a3079605a41d55233863215dc35987970f4607b40b48125075604541d781310f962f2c4ab895d0eba) (q (ReplayFast.packedGroup 6 0x2dc587823d0d1248b422f8465101e19d2916d22d0abd499e2b58bed054e27c44f684a9095a117c45e8405083a157c18b8c110e121c549338681254549162b58bed054e27c44f6867b248a12a4256845f117a101420e855f062e3044384871524ce4a8e0e685c2a48b19ec3d180a1016e2c3c11e82dd0da60ac413a85fd018207345fd924508d2304433a85ff0d863062911c6b50f2e4b1c91188c68fff49244f889ed0cc219cc12d825d0ffe30942b58bed02d200b420884ab02fa149a3ffc6610ffd492692492c11849492692492b9180e1ad415187c30f2e0a9c3d1856b17da1f2c4ab895f1022202c44c88c7258e4a8c2d281b325860f0416d83f4a5470a9c35a92b9180e49242b58bed0f2e1f2c4af880b118e4b1c4ab88110f4a1f0c0ff89f113da1fdc2cb86910322063c95180b7015e04945879261078221a2963c4e90a062fec23280c109814b1622c807ea4934ae460386b505461f0c3cb82a70f461f2c4ab8811124225249608c2510922fb492492c3961e09441f283a8a4931e5c931868920d21eac5fd87310e7211a49248c10a5830a9c35a87970f96256c40389192572301c3d192bfa2fe4af633b869b0d3a1a545f68b0f1822118c11e85a90cad472e3d8868723962fb295cc9f113da47763d1880d0756159c18b831923b945ce1e79172a4931a5c20e85cf094617f427485050da2307a8b9c7a30d3645fa84fc7f318493a1e90e8066901b1e8c33985668aa71e5c95041ffa572199c32c9249184a471c6038351054e27c48b9856b17da07fc61386c90d8e2e045fd880d018202bc7a984a90a2a033a0ffc2a725721a8c40191c7180e0a9c1a8917303fe40642a88e87257219a49248c250f321e8c4ad88071262154c89b83ab0f4e0c14928871a8aa7256c403891912ae20444a491c7180e0a9c1a8917303fe40642a99249184a15ac5f68e8725721a8c33386630cb21e641d783cb161e1a243d686570e621ce411e8c111702107435f86c5094617542e7850f046218fa0ffc2a706a24ae40b6880d03fe309a406c9f10d921b1c5c08bfb01a203047a941ff854e0d440b092b903fe427c351880312c220344218bcb257a0d3c1c0911aa57b06b40d9859ea573471c603879906a20a9c95c8c27257a4afc5e58381233a446c4b0880d10864b040b0839b226e0fa41f590df035a0ae41a7909ea5830a9c8e38c070f324ae461392bd179646744ad880712621d741a891731d0e095c9248c250f4640642a892c1226e0eac3d383050e354b0615391c7180e1e6495c8c27179646744ab881112920d449248c2522e615ac5f68e8913e227b41d783cb161e1a243d6925f0e621ce4608841d0baa173c11891eca57b4af495f48c39232253446152bf86a20a9c8a352bda5720f9295dc3af031d4ae61a887a322f54abe3d183db0fc14aa62f5863ca54b204442c529f8d221be294cc6a70f8949261e79248a517246c32b526f8d761f6a924c351253145ee3b487da8e1b1e8c18b831922f615a21a8c351180e05c41a8870d180d46f6403894a8f8313ac36b470d8f4615921a8c70d184e0d440b08799054e1e8c3e0825107960eac391831706322f2c8ce91bd13e227b4612884917da02dc45e87f70d2648f628984a890931e64231868724791f063868c270f320a9c58787c117da118c3458849249230942b5923d24de0ebc3d889491022238c84ac5570e221f22424cb0f0f822fb4345879906a205843868c2724c61e8c32c8661212a1fcc1e78695183e0eac60886a702e60b9439492a112ae204449086d30bfa17fc42450958cbe196458787c117da1a2c231870d184e1e641538c2524ba48f45fd87f725421424356909509b949be15383c122651f063cc835102c21c346138b0f24c61f0434d86910fed498e15387a30b6216cc336872d182230641d586850eb61ab41d783cf0f8a30944ab87391c2720444a487ac8f832c3c3868c2706a205843cc8e111c261f04612924f8d120f0492792a08f830a9c3d187f3079e307c3e090150e46436c1d5825705f9384e3868c271c220d440b087990f46154c70987f3079e307c3e092a10cfe1c8c3a3895b07563044403823b0b52246432b4e13984a1a243868c271c221e644f889ed0fee0f0428992a112ae20444a488690f5a0b6495187391702304435f841d0dfa12b4317862d016a01fc0dc859c9c231e8c35186b30d6a2fec5c08469120f095c33a48698d1221644a487ad0e621ce4608841d095a175405081cd04f51c361a881610f320a9c4f889ed0fda1f9c60f8c25254a19ec3238b8105be21a42b5855317da241c58782fd078208f47098e110cae245c40888591242252413986d324be1eb40e685fd0e19241e3d1825107961a7c1d483ab0fae1cb418b8319117a19d2434c7ed183e0d440b0864717020b7c15387a313e221a412883cb07520eac18b831917960e0486d9219255e444c84e905b069e06e49374869983e05843238b8105be0a9c17e90da8c8f1e8c12b83db0d921f8c39483ac86a31e641538647075e0d4461387ed0fce307c612867b10d24aa43d889491022238c2ad8c1f17020b7c1538e8321b60bf4147929e90d3307c2b58bed202a4a2a1a8c3510f86498a1a8c3510366241c60f87f3184a15ac43452b7883a128a483c7c30c8e1b3448392b38f4a1fda323c35103661e643d18647184e) (ReplayFast.packedGroup 6 0x53c2a48501245b236c911c93711a146de8c383f0a33309041dd8390a3270bc48bfc6bf05a5384e3ce917e90b70e4442d855e93db1e848db491787fa1492471c3cb2331230e18c83171179216e44a88a311d1200e3cd919c8b171e8491b43518f3a48da0ffc35117ba05ce0b98c270b0e07fa1a8c58b184a1a6c5f68351180e200c2308bfb0b02230a401c351180e197c32e923f0b1630943478c1f0d2a304434d8bed10062fec27586a90cee16a434e8b0f04821e6c32b891712b2248436885ff183217f448d892912be196c32c885b084217cc3a987672475200e1a88c070b16309434e8b0f04821a5460885a90d1e307c3cd8677118615d42c78c270d4e195c8c98802918727b41a8c35124460d442ba858b184a1a6c5f684630d3a2c3c1208695182216a43478c1f0f3619dc32d86590d5213ac42d86570842245c4ac89210da217f42ff8c190ed617ca42dc6a909d6195c46184bc8f9723d446443518b16309434d8bed08c61a7458782410d2a30442d4868f183e1e6c1a886770cba19648bd8c270d4e195c48d892912be15ec40147c7914622522c5ce130aea1f1c587869f17da1e6c3e58c2710b6162c4a4895911c6160c603846302ce156a42dc56b0b06301a3e5c7c7161e1a4c60f86a71c2615d434f8bed0f3619dc3e5924d10b5384e3e38b0f0d3e2fb43cd922d184e384c2c5894912b2255c3498c1f0d4e48d291cc885121324a4484522d86a2197432c917a9c27197c32e856b0ac6301a3e3c79b0cee197c32e83bb1c2625644a487c7184e162c92f8bed0ad6301c2c185628f8f384c4ac894904820eec3cd86770f5a1c143858739071a304444a868d1146307c4b186a70f8d384e1dd888b048220245e544b1861a2f2a1a8c351184e05cc5ee8e13180e48b460f86910d261a3c5f68b0f184a0eec120856b0b1612c44a4522d86a2309c0b98bdd0f2e19dc91c895712b22524916923912ae25644a49245182216a44af892912360d4461386a71c26301c0b98bdd0f2e19dc231865704822c3c34e9242a48b384c6038351184e05cc5ee86970d2a2fb4921cc250ad6162a91cc351184e1a9c3cb9235a4a21f1a916cbed0d3e1a6c92f8b0f077630928f4c4050a49472e4ab888b212b1e5c3e387130719405627492869c27197c32e857f0ac50d461a88c070b060d444f6cc071023197c32e8562901f47844a4455385b20b3a1a8c35117ba154c3f38c250b1625244ac888b11c60ed440348098f36490a403c79b02ce462c1c7865523d1162e3cd86770f561ec439c83bb18221a64587455386a22f743cd86770fce30941da856b17da1a7c92f8b0f12920904258c9591116462a1a8c58706a10a9e0b98c270fce4a6a0b9c17311ca201c4ad8797054e4a520b9c173184a1e5c0ff82a710122fb425885530c9a1acc5fd880f0b164254603458b8962154c3598bfb0b1607fa407c56b0b02301a258c80917da203c258865f02e6309415387a31092159c603480f82e6309415381611022203a434c75b0d5a1f12408c173184a48d4404c4b10cee05cc61287970d3e1a445878c1f07821a9c92f886d25411ffe07680ca896305cc61288091c2621a425885b10b66304460c87390d0249ea258c79710120ebc709886913da301c15387a30ffe2e0412b84b10aae1c443848173184a1ebc4a4881112ae1f224f6c173184a1ffc5c082570f2e1e8c4f6855312ae20444a491ca9c2319ac2b349ed8d461acc33a847317f521a64348c070afe07fa434c3af02e630943ff8b8104ae1e5c3d189f113da15ac5f683cb161e1a249318e112542255c408892112921eb43988739182210742ea85cf0bfa08c40f18023037e405460f86bf0a2619d443484ad08d20b6405a80cb05a1405680a86d29c2720241d78173184a1ffc5c082570f2e0a9c3d189f113da05849168171180e15ac5f683cb02d205b458792610d1212c4708855f24ca1c24709522d82c21e5c0ff922d10b715fc603480fa51215668438558901320240b08173184a1ffc5c082570f2e0a9c3d189f113da05a40b8816d180e4984258855b0abe15ac384871117da384442d87cd12ae20444908949101d252e39183170a4a2466208802c90b71a2433d8b0f183e0bc4939480f82e630942b58bed0f2e1eb495584e90a26307c80a86d6901305cc61287ff1702095c3cb82a70f4627c44f683a907561c8c396831706322f2c8ce91dd180e21245f688bd0cea0b2c2928411005a02bc04f41738f4605cc91c44b188be1194258867482e7196432d868f0d3a1a5460f8b0f182205cc35382a71796479c404926a901708cc1c447ff8f2e0a9c35a880f0ffe0ebc35a879710b624644a583cf07963094587823d0d120b6c92782770f5a028438387390cae304422f848517da497c20e84aa8fff492494486b50f2e1e8c3ff8c251016201c48c92be90171ad43cb82a7101521ae28284e08fff1ffc92481610d6a0a9c435522d83fe0a9c2ad8465244716145fd486b8f2e421c3e547ff8d6a1e5c15387ff0cee21ac612856b17da1a7c34b8b0f18221ce43e589571022252492c486b8ffe1ad43cb82a7257a2464407c8071017256c3e547ff8f461ffc8bf8c248fff0a9c924856b17da488c4f689f102d205b493087ff02c21ad43cb87a30f96255c4ad895f1022201c405885911ee24844a488e5123221ac9228c1f24ce)))) (q (q (ReplayFast.packedGroup 6 0xc408e40c38082030a0fbc04503ed07e602281f883eb01140fa411f8062047a207c035081d07ee02281fa823700c408d4429808e10a2213c047084d10b6023842c8857011c21547c98f2e1f222eec5ab0bb923e64a688f89037256440d48f592b2240a43fc95910fd200648f88009157247c4554853923e214a425c91f1095209648f882491a7247c48848b5923e234a459c91f11691ff649b87fc915324dc4544851926e2142419c9371065228e49b88b2910f228c443487d914621f2431c8a310c521164518844820f23d408348bf91ea22fa421c8f51085244e494928a91f724a449348f3927e24f243cc93f10f123c649f88fa912f225c47848ad912e22b2475c8971229238644b88e091ab225c46a48b7912e22da453c8f3122521ce479887290ab23cc42a484d91e62132427c94711d520b64a388a68ff325143fc481d928a213a38dc9350e35206e497871a8caf247432b4107905a041a033c81d00cd205640d80669027205403348059026019a009c8050025200640080128ffb1ff40095321839a170a44ac8951146258c3e2531f8af6059c1c787190f2e0e4432a87130c9e1f14472c95b129a23942af52938f2e4a4a1c6c79b07190e563cd8394871f1e6c1c743938f360e4a3d5c7950f551ece3ca87b28f631e543d851918f2a46422adc7990ab5157e3cc855e8aaf1e642ab455d8f3215722dfc5a90b7d17062d485c08b8716a42e15307809e4c1a984c04f26114c0e02493028a1b1a4c28647ff80921ffa95fc5b3257d4ba628292e8a5c31a4497052918d3e4a42471c7a311c5464e1269192a4df1e7c93752af8d924aba8bdc79f22f50af611382bca43f089490f52978f3a4a5a90dc04f243548563d19214a41f089490751f5846e47d2102c04d0409081e026820684130134104420d809a083221cc04f08711f7e3cf87de8fc31e7c3f047db8f3e1f6a3f1c79f0fc5082e026820a83cb00ec0f245658f4215921d6c7a3075915a63d085688acf1e842b345638f42158a3dec79d0f79072e2db81ca880716d420140cd80920332068c04901a117ee2d985fa819f012406740c980920322065c049019502e601b80b88277012c09d45d18b6217422e9c5b10ba517e62d985f88bef16cc2fb45f58b6617d22f9c5b30be5078e01d81e283d700ec0f541e78076079a0f4c03b03d1107e01e841e874b1e8c1d243a78f460e9a1d4c7a307510eae3d183aaa35f1e548d745d58b6217523dfc79d0f7d1eee3ce87ba8f731e743dc44c98092132297fc79525fd4be63ca92f8a5cb00ec97245cf8d1a173a708c7a11c2148ce02692329d5b09ac1338eac92af46e462b491ba4ea257c494891b12ae256447b85ab0f2a1a0439c85bd24f6195c202848308be128c61f531d87ca45223fcc7f900254c6e21f9294a633032404b8099813219d208cc067023220c440a5317a62e0b7c1728afaa62f2ecc16d8b6ea62b2edc16f8d48a62719b439753118cda4c42932c14b006a4992988c66b013e4982987d08521420d3c7d6530da08643c41f790bea2fb06540c7808f0171232635685dc8f9b1e5c35984c10f9a45f446444c981de1324981530b849a03bc07a82d123de0a6a984c4c5260f100421c53058e421c9c3c453038132032a980c049009a0b4297fc7990f36328297ec7410c561e2297dc68503a209ca97cc7990f2e349a83cc7650d7a16cc3109078a5ef013c29c52f58d621d6c3e6450d85f21432979c76525e31d0c3c652ef84a20f2c0bc829ca5db1d9429d47938e8614aa3c8c7910e3a1e4a975c1570f194ba635e846909c54b9e3a1872ea5cb01b400e81e6a08b411478784b7208d4b8e7f18f9f03463c42970c6bd0a0a1bfa96fc7430f11143635e850d0dfd4b768c288f6a54b16ac358875f03e617728e5c7952395222e952888aa5b71ce434087ad8f2a1eb242fc92910bd4b6601c803b1b2237941918e22a30f461c1f95229848e20223d7c7950f5d469612391a484ff09fc33a51cb8f5a48a48e548c79252231a96bc95523860fc293cc79524f21eb2968c1d125a14b5633984aaa5a70c2419452d18d0a16a439e83bd060e0d842df92cf865223f647e892910f54b3601c803d0a4d4b2e12083b310114b2647d893f10b94aae16d92aaa58f0c1c1b08354a58719a437f48a191421c6c4518934a45f489c44851e3a3c61c6a159c6b10ebe07cc91782b290cb256443252c1842237f2931c06724c602aa95fc6b90be94af68f08898a5731af428486f8a55708f415652a38eca1e222e7c5b10e8218ac2e752a1925223f294dc6ad0bb5205e49b881700cd4a5627f9223a446019a944c7390d0216a41a48347039a0ebc2df87ad250f23ec49f894ea4e7055c03f483b928a20ea73ac15d1ce924c64a689310e35206640c8066a4cb499408d926791b220c64a38830a4cb111c2a452639042205292fc51b00fd4966184830d179949461ab895d110724fc441524f8f461e7c1f08e6e926724fc499871a90ef253443b48db926e236a414c945105149361f082cea4931d6c356853d0a7615d421087cd2442176a747c8cf1043251c4104e7581ee01fa700ce8f1c02176473a524581f201fa921c0b3053948fe1df83b517ad2a165438a8500fd48ee03381d523e2205238fc71f0a51206640c811b123e20d291bc549243b019c90e88dca447488c40b52358896) (q (ReplayFast.packedGroup 6 0x256a9b4c76500fa01ec03b92df23f6116429e90610f254d8e1af8344a6bb02540645061821204ea152d35d054a418499fce8b18e9465e8de893aa0c30a949ae917b2646199c83042a598d20a949ae93271fb231d4434932918e6255c625934718ae158c2cf859b08da4cfa152d19726ba0a9463487651fb24d8c63a886912ae31cc39f932926b61e224abc957109230fc281859aa32f4d74152876526c64c8c63a857b18ae465c29d9367821e4d960ab813aa6c71d949768157027614dc01484389fb34c8c3b48fd8a6c31cfc98c4fd9a662312c5c58fd9018201cc0678f52a6bb0a949ae8c6906be31c43ab85750b0a161c2bf8c4b18ea315c434895d11e64d649a38c60a6bb4d74152535f87960f1c59091af17914d762c285870afe1d946258c7518ae4d1c96f935b846e18ea9acc7350c021dd29abc3af077e0f041da8bc9164230cc0b8831126ab09441d55353846e18fa9a8c3c707554d3e48a8b210d3e1ebc3d583af076a0efc3408c331792318405b825103c20a7a9a6c23306fd4d2e10b8816a513095c1d25171a696156a44ac895263d2846184838e926b025406842a5a2e224d494482a522e201e4508534983c20d1249ad171054a01e449a8a11942231c431f9177890645da49ac935189545c62c282a518964d246348c710eae15d409e85870afe31d462b886912be2574950890911e64d1c63091710e6a18043ba8927084a108c9a68c730e920dcc294812d17914d362bf8c570b0e31d492e86810a8216f446c882d08114d2e91587b2a6932844152530784460854464529b883a1492945c3cf07b93a263a691d094231d9403c879125361e32152c2a514224cc463a92f31d123a2e2bd857d18ae27b46254e89a66231d46348e8b1d1221a4993928b18ae15942b1816b027627b49838538a5174ca4639934718961b2c4ad91a9109230fc23486970cea095c945931f18654d1e9959345a4ba30fc99cc41d0e9a1492996c503256f11a450a4a118afe284250ac697256d28462ba8c690b0e31d4434895f2542315c15282a325e631c4508933918e528466388585189615d4434896110862574479895f12121d6c5088a150e66497461f932d124e23243ba8773084608541bb854111be235c46e885510763a1c0fa80bd036e003409b81b0a68702543ff5341812a032a99fc0f90a394cf6281846909b94cee36487610fb54ce61a887492652149433b8c61266f101439a86010b794cd62368562a667108449353318d9245ea8b8cc7118d2318431b860122e14a2e126825725162c82997c6870f554cb62fe860118c2168e34b85a2a33f1a6c1a842a5854a15d48cf8c4b25134a2463a857b13da315a944c5752645467e2ba89358af215f462b8c7522f6199c2b142a5854a2e2c63492890a0630fc49a919ea65731cc994c69506a14c9e6388c6918c218dc3009176926b1ac42d585890b0231d462b8797126a257c4248c7308c60d4433b869d122608f45905289854a13a45c58c69189603049448c75264a161c7a9532581de033a8cfd19f26471b1c8bd531d8d361efa98dc69d16414c6634d87b8a617118c2ab52898eb603043e6845f08ca4b9c62b50198d8e16243ed42a5854a1da480c85750fb6199c3639061989615e42b18c56a0330a943b485871fb32e2c3ed86c7189603047a980cf01a203ac010809520c204ec80c81971fb1470611681eaa37f08d431d516188ca155a152cc75054a11fe2bd857d23810f9e087813a854b2e2c63a879718d224d44af92f318e20a9494483e718e611fc8b0860126390f9e6388b8b18ea24d44ad91bd0e664c748cf860118c21d341f386770d321eb459083af237d0f9e63a92f523a10a969798c71171631d4634893512b646f44af92a10f2e0a9432c865b0cbe19dc23f8c730e661eb493d83af07ce1a643a68b21237f46bc1dd8bc9237e30ca1f3cc7118d218dc63086010b7a16fc8b3914921c2121c13383e7187e495c59042a5854a0d44639491b88c6156a2d1c74d083a4742152cc6925e631c45c58c75126a257c48485a3054a31843a68c7523a24bd48cf42a58eb61ac4300891b0bba0a9487045a398d224d44b0884312be24243ad86b10bfa18dc31f85dd0bb608c421085a325ea1d342ea45a38a72437c2d18131055206cc0d852f58b0a15fc6258c5724ba107461f52e78afe158a94dc7410c754a2e1dd8c32a51308d431f52638ec21b1c3ed524981da033a91ac23d1225137e33384dea383255c625516198c21d1c3dc4483a2361dc48b7447f98e24a8463486b10b5619dc34a869b0d3a18dc6308c3f16421cd4300823d0b7a244c241847f22c146ee1e78c32a34b1fe4402519f87ca451a8cec7972491252e18c894aa333011c98d5189805e498a8c1c7952511216e3cd885a9ceb1e548dd495980924c624a6c2ef2615251e3ca919e928b1e5c8c442b38b560aca49fc0e5246924f62c28538926f1e6c8e048c98b56232249ac79725e924be3d092e692531e6c8d249278b564a6a48fc2331ce924763cd9198922b1e548c1491182ae0dfa2f7c69f0bdd1f763cf87dc92071e5c8ce43918f360e422dec5a90b79176e2d585da83ab00cc0ea41d78066075a0e9c03303a5102e01a840a881300d4204440d806a1032053c02f014d02a601780a8814700bc05140a5805e0292055c02f015504de0218136823b) (ReplayFast.packedGroup 6 0x2e2c61991ed0d024e0c630866b0ed21d3486d51ed876a059c3d6937912921c648afd1e1254e462c32a855ea1b747b43974b8b98e21ccc86d83af078e0f2c5e4838116420dcc9c48955238643ec1ed8b8b22870b6c1f850dba55a2e2c86d8b2105fa0f0416d90baa1b74a4412885ef045a0c0428a81bb0b39255e62b82a50bda31cc4ab8c3f1092436c3f58c7524ba21a43e48c69989631a43a9938ea1b74eec84ec751025e14a2741d22b0ab5255e15285ed18e63a0c62b847d269e1fac8b48c7522864e641f283e118960a8c23486cb0a06138c9c1895724ae457c15f82c924f62c8422584f721b6427446882e110a207ea9a7cc710e664d3c4a491e1254e4eec09793bd22660ed41e08c3316420c4405b929104a217bc0ca822d241a4efe0ae8386a77b0ebc1e3880718654eee6388bc907020dcc88953b9882214929dbc1e10bdd4ed61888346a76715f4949535587964d529d8c15502754ebe4188812a75b078434c85d4a7571b1c3b487e3269e11a428189511292138c26e938b244e478495380bb086e2c8463483c1100e30cc1ed8b8b05b608f435882b08bdb15fc2f653a982e247729d3c46d27154e9634e91d2a7470ecc1208390a7431b2c33a539f91e6223a9cec39b07c14df612883a4a4830c4439745ed8bda49049be537787564c9e12b83e4a48315d42c38c75273a1d0c63887550e9a318439886b30f8a4ddc4ad52238d3e02dc25644fba44613ea2f6cc570aea0a942c38c750bda490461f84630ad631cc3f88529263731c43aa87c912c6470c4ad91a9048a257443c8117025e04ac0928bc9070204ec39b837325ea4c7c19583f318661c641e7855f032e3eca97ac3af077a4c6c70952418b0a49028ddd31f237549061528c570b0e31d42ba8c4b0d66119497a8c710eaa1f144ae895b10f209149938c730d3649048ea855f075e1c2438c8895186614a41e4811717924d161b9832aa64f1acc3aa87c512b646f44af8733268a4e8297ac58718ea15d43f88c732526257c4ad8525237a4bd46308739264d17b61528c570b0e31d42cb8575273e31c43aa85ed187e4e7423186b324ba1f14639895f12b60abc122855b02c2059c2928c33080a0f3c70981910cee028424945ed8b0a0a9462b858718ea4e7c63887550aea312c35984650bda1f144af895b048a46f42ad92410a4a31cc20e93a1a64e31829cfc7f118e64e7c61f925d27394e7e2ba9399273b161462553998bda4a4c436934ea0c304ac830539792b646f43d553958d021ce43d552418d36059c9208c32a70719dc340868918c22c8420e80b709554d1e04b80d0a3db285c50986770d021a246308b21083a02dc29685d5095604340ed88bc9d17094490a49578e761ce45e48c61083a04bc29342a5854a255c9c68c751d164d1c1528957271a31d48f68c5726fa4cd461f91b90e861d446258c711792159435987550f8a256c0b891bd18660ee48c851eda68e4df41528957271a31d49a3874318e21d54398871d23da4e3c6255347854a255c9c68c752732255c9cb8c57268e4e546395347a72e315c1528957271a31d49a38c710eaa46e462593350d6630fc3e2895b237a4e0a9cbc957054a4e349cb8c730f7a0f3c9cdc3e1228d4e5e1528957271a31d49a38c710eaa1ccc9cb91ed854a255c9c68c75142e284c359925d0f8a30fc4ad91bd2712451c59083e107ca4a4417691eca68f0a944ab8763268e285c50987890f1a167c2cd862901f2057403f53998afa4e5e9c88c4aa72b20443dc5393886e13729c8c76b271f10dc29b458b8ac6197c2c5538d8ece1b043ed49578b0a255a9c5c69f016e12a29c4c68907821eb29c3c1770a51228e45188d0a70b17f421085f2a7074d5c8c84619914e18624abc57f12ad4e0643687aca6ff1b142f946a18d4219d29bec74918e54dee18483b926f124660978313123214b29bcc7ad101e0e3a9b9c1bb0b494d1e313878892af312c62b8575054a16cc2c3876b18ea1acc4ab8c710eaa1f144af895b237a4d1c630873526e61d246399377a37a1a043d68751077e2f229b9d34718c24a849938c730f3a0d4429285290e5e19dc34e87bd080a0cdc59085c303a22f22993c5a925421acc232879924ba1a0461f89130f5a08ec1d785250a52101409785c3179207340e885ef1641255e152876b0e861e243138c4b0b0e31d4152876b0aea1e243c685fd0c3e31844ab86b326e64a724abcc7312ae10d4993537392be4a84340873923d216f29b6c1971f99255e3ce82a50ed616cc4ab5055a0ae415425b8f14a66708ac102532b82b60dfa993d3191fb3107c29249578e5e14f40889364854b255c8dc895726660a9403d8c4b1fb215f463a917b0ed2199c9b94fd992ae4ccc152936d264e158c2cd865f08ae114c22d91d10e3a14da4abd33318ae4dec625937926f6312c99982a518d23f649bb8c75264e21a44ab932aa6f7315c2bc933326da4c9c7ec934718e94de62bd932318e94dde3b29375885e14da9b9c53b07ce15a299bc3cf07c14cce9998c730aea0a946348a130b0e31d4434895f25424ca4630874906a24da433b8525266e31c29b8c7350b794cce2ba82a518d2284c2c285870afe312c63a8c570eb621a492e895f187e2424287934718c24da420b8c710c6e1804999845ca6df23d449c536d854a284c9b444198d2e10648e8536b9262))) (q (ReplayFast.packedGroup 6 0x16f2a64c8f9127524b6431892ca98f0c540918346a98b04bc1a154c3816e064aa60c5ff0b7952fe47d86d2a76f09449db54bda30a1f12a5dc73b07721eb2990c405264152e60b891cca6371a6498d53c18f464f02a5bd24b0da1242e485888706b952d631a94b3a59a01faa58c1390a7552be088872ea95b11a43659486a937526c40254ab81fe0472253c6590cce129a256c63b269e1902252c4ad0cbe1292a54c31306fd529e18b825b0755529621e83fb0236521420454a38bb207daa50c1db293f1a642e8438582ae08a41c2549d8bb207dc2158857916e215aa4dc81d03ea0a8c06454998b8a126c20f549781ba00bc02180ff103152563308673095151be22c869128dd13961fd840889bf137c272523b8d821f8a439c81510e60baa423c045006606f491d81f7103a211c402860d03a951b6a368846a9271024456c8ad104d500603c9400801b00340fa5491860208cc11a8790a91f08cc180548d90460292a45c71d0a51522632c86670951521e34f93d0a90b22b441c548382965172a40d1e128ff22641f9523b806618142ff923aa8fb110c40b547b80fa0c02a3cd1db251a51de33d873b077e1eb2a3ac69d28e71d2c8ea449f892e127c33a547181fe04daa37c5c5083d51b640e81f6a86703a4a19546b82261cbaa34c0ff023521c64198870a8cf070c0f343418462009c90b834128cb172c0f354638b9a1902a30c84b03a9179e2f3863ca8bf501408d545d8202046aa2bc32328ad516e418811aa8b30024052545780c601940eb8837023d515640e8846906f213441b5453904220aaa28c3150059513e04180c2a89b023407480caa12b46148f09094a897226c44c91a9230a4252a24c79b288e244c448895f2129511e3878717288b463ca21d1ab0719510611681e6a81b49fca06543f8ea204bc1a3834b045e0792a1ec30706c20ca2962c03d258950ee22580e5252950de3d194150f461e74a1b943997be0ecc58854378f461e74a1ac3bd07622cd2a19c08d017150c6234938aa85f23cc3ba542da50e16f2a15c713071913f60ad8339071113de27b805f09f950a62258e7889f7084427d542782b60d2aa12c157070d508ea118b73076a2ccaa11c3c1076632f2a10c75b24ea4884493541f8e5214eaa0ec75b24ea4d64a0dc8f312b9074e0de81d2a8330a240f25417857e03b417d541587820ed41df8b00a64f0eac99383a6a8271a243d853c5a78a0d5aa08c0eb019d503e08e8831107950363618674a817068c787540990f20caaa03c7330f5d50164128834a8070c241d8838ea80301cc18053ff84ae0eb29fec2d105b20fda9fdc7550f914fe646e8544a7ef03842808e8f014d4fd634387b0a7e70d849f8c30706ad4fbe11e82b0a7db09441e583a4a7d725844a9929d0f92190c38287aaa7d3059c9f3c3b5128d4e3e3aa938ea7cb1d4439753e384760eaa9f0c6c30ed610dc2f953df83a21cf42df53dd860e24ca9edc3b912514f6635a929ca7af091c49b53d5849a0a729e9c24d05a54f461268674a79f074419453cd8d021a245af53cb8ec21e229e4c6c907b61f8a9e3c1e106954dde1e3831126ee46ca9e2c35f0f194f0e1e39214a3670f1c8d953c186224c4c90a53bd825e48328edc3bf23b54eee210853ca757119435b84c2a7330da43bb439d873a1cba9c9d27f0ce9195e2ef8656a6931d3c9a4538f8f564e0e43687c8a6d3140c23486c327254d7e3a791d0a6af1d7c3ac8d3c85670304159534f8ec617ea8cdc6b323cd284e1868a128ab3466c2ac533f82a604ea98dc1e10ba14bd691092a4a4731dac2fa52358ebe47b60f992a524720d528ddc5ab0ebe24ca8d9c311074d01c60389368a1b71adc91a4c698bfa17d262bc74d2365312e47987768563030435b82b0987f0b649484a13860e2f6a48fc673053917b6186838e88ff08a410542a58bfa17420d5c2a50bda06ac23f87e7267d11fe0d585ed054a11fc2b185650cbe11cc0b08e13189605c41eb8c3316424e8c3e3896325261f9c63a447f83561d242f682a51426315c48f8c750fe231c43aa87c912b646a423f8e130d361a7461f8b2108c64c6c86d8c6918660ecc98f50db98e22f241c0837325ea43b2634c31106960d1c1178387277e01cc8be491f83561f9c152447f875e46ea0d5c5ed054a31cc48f847f18ea1fac0d58c6918ae15948dc87690a76043c09d807b00e6055428e859c98d330fc3438c710e6611fc63a85790ad6312c3d586c70ed225244aa87e323c24a9c8e1909d17920e041b983bf21d60fcc403819b18660e6c7fe41ab88fe31d43f58c710e664cd462b857918961b1c23485030ed214ec9d584e327161674098854f01762c840d981ab271246f44204b8b8e9a114420f49578a52149c3a6841e923f0a942f68c73123e1e842b18565266a4d5c3358161187e1a1c0b88c33234e31d43f58c710e6646449bc8949060a0c248f08bc927461d44590872f07a21f4c892491f98e617b41528c5712ae15ac61f8b8b18ea31a44ad91a9123e30cc1da931e923f0a942f68c7318ae255c2b58c3f171631d4634895b237a4d7c15285ed18e6315c4ab856b187e2e2c63a87f718d2256c8de8743123e436a634c7c910d24a4c63450db8e864b6c94d8c60923f285c50983bf07822f24590812f06220d1c05b92910a4e065420b891e97171e7c3f58c710e66) (q (ReplayFast.packedGroup 6 0x572c83351f782ae574485e95c7021204441078e071c1217a4ae491f6aba3571c1078e071c12087411190672142055cae5c3330ec60e1aae3c20f004e572c85e82172b8d572e18e81091eba0194030820f01fa381c70495cb295e1d3c3a2863d08aa116c22c90b3216a42c408e883511561394ae7c487217157360658f20ab970424088820f0e3a0d1c0ab8781070d572601394af06665192ae3c209210957160ce81991f5a043c7f655c38106022c75895c182f23fb2adfc0e109120292adec48b014956ee070848b2b37021405245918ed21644acd55b9887e109aadbc23700fd56d624590b8ab67121ca5255b184520dfaad7c07d070d56b625784f88fc31b1c3f0547d808e51f2ad5c017003601fa19ec1c30635005600a801900fd0cce19e83330e5d56a624680a4ab4f0ffc20f545991a2233c419882128b20472ad2d179049a5002ad1c33303cd51760a3945c812302440498674ab43173420f559f81ca036c7855541844a550240cc03110315676018814b08962062458c43d07f6109c204882d1161566e36387e292530ec449455998e661eb284ac24121294c8e2c89322a8eb1d741b091b7231d0f4e1e9947489b31a3495c44d389a6136433a42c3856e0b0c33a55978202529224bc0f5092e024c05c427b86460472138c2710c9209eaa31c45928c5172e2e5834cab2b0404ac9c14b2b23046c933d2670a81563e26a9302ab1b08440de81d6ab1708dc11785d0ab13135c9a051e581f64792ac3c035088e3a1a482c8f912095616ac28e0707de388aac2c3eb07da380aab9c66d2ae536466c88de11c460c946c64d7b81ae35eaab9c29f2ae60a72ac1c6cf1ba1474e34e872123a5560624480e101554b062d885b3181a30443018c0e9bbb37749608decaaff0c940e94d97829e051c6cb557d906a046aabdc0e92af302340645577807600dc14f5575810a028aab9c5b10b6e5102ab0d56118313646ab98d91063e3622ab9c32106463792a13c381284e0e1a6eec21d042e3772ab8d41b24e955be4098831023d55b607682bf060155ae19d955c819b02340665569922622441c9556780ea01cc1c45565855235faab1c07b00fa0e22a5bc679296d55862ff8c1eaabf303c3008c16aabb16c42db931aaab7478443a44cb8e4e16cc2da853d0a76132c21c4e819d1a3a043b88e3caab316c42db823103cd555e268944caaab229c40a555388ae107a90cc039243136666f68d99064638e2aa8d1a92805553e4ad91a9071d383e6ea8e3507de383aaa6c34d059d552e40e8804a63708bc0f34e1b9bb638f41f78e1aa5530bc437d521d846e0dfa90cc10b011e49826c1c07b00f218ea556c3d70be31d1c8ea45bb82de05ac01645358d4e1d548c743858e9e4c6a169c4552551014e02180531df5015e90e854080ab196433082d280a7011c0228f491e3a14d42f585f10b761e247a68aad0b7248640228f1d070a3ce40238f490a6a17ac7aa85d700ae01543b8861b11a623740294aada432011478e83851e7236046c180471e9214d42f885bb295e17ac7aa834d1e323d343b889ef155a0c7c0e88f3f13320f2c3979543838e0c6a2ddc0471e92011478e85350bd63d5490c87430e9a0e141a68f391e3216ec7a64a198d32474229ac0451e3a011c7a48d831b02286410481c70a6a011c7a480451e3a28647a691ef1e3248643a1874d070a3ce42dd8f5508aa18f22ddc74d0e8616ec3b88f4713de148c1918ee894333d340228f1d04523ce41158f5524321dc43c889ef06c2286290cc0471e9236046c187510a6a4864aa18f1480a7014c02b85451e994aa611592a88b771dc42dd8aacaa9322ac46e554382aa04ec08885358a6a1cba90cc0451e3a55240238f49038e0824aa19219284a3ce290cc3ef1e4e48647a25549844e08a4aa3cf2707de3ce2aa2c2290411550e2f585f10f1155060df81e2aa7f0c5c12d83a4aa7b17ec99985f2aa77175411891d0aa731a5c20985d4aa6f1a7c14f54cb8e6a532aa9ac77f0f0a1cbaa99c0eb26b954c637786e50ce954be2368568aa5b19cc2b44c4b92060da4625895ca97b52f449c53638d0218049b153e58b661dac9f24703a7021f12380c7030cb21c02a95c6910a261be28b0c7ab24564582a94d3890ff649a2a93c7ab232e1dca423c21d108d54962c687e2aa4723d44a4552192a223ec368470d8ad211e4386551fa37a1eb2a8ec6990539546e3058772aa3321b49495517876a4de2a8ac95d11e61dcaa28c24f04a65142a89c7c712c6463a8d8c74d236154462bf8564a99f1a141b981d1299d543e2ff86a524d1543611682faaa1715fc99a486f8442037c05182eb104221baa84d18f0c9e0e32a83c7752a0b23cc492550385ca09ca969c37325a554063b585f2a4d319fc93454ff8c3a1ae437c54fd8d7645eaa7dd41b231d53e61b98309126224ec3ba54f78b061f6aa7ac23103d553ce183881aa9e3116420f54ef8d4e5122a76c61f0f1d53ae0b39402a9d30da496592bda57a0fc2a73c2e507e15396120838ca9c710742e754e18bfa168aa6fc7e706a1537617290cca9b706fc10254b78d4e1d5430594b7231d315e34f8c56a6c7257c4ae92a111e616fc3ba81cd26c552fea5f895ea9b30cfc293452b8b9a14aaa6bc1e10d320a62a6ac8f91245534ea17895ca9a3182ca67c5bf299b53243ba54cb8c16) (ReplayFast.packedGroup 6 0x79aacec2232b23054440b55558d261bf2272c15109c953a6076935ca98319a433984e6a9630c8c08f549d807a03d424e807f003e107a2e2c0f50b89479611a91e4a927027404d86748bc71d3403044cd8bc6133421c5469862600b2a32c02b03c9516e35e84690d2219d2937d55b06552e2ea4585290a4e2e2c29e448f8d0e118c2b5848ea48b05549224409888a121caa48408a4831fa493752158f4649028fbc3b329d1477e9aa9207236305b40b49260a17b0b0c0768958a16f1fec36b50b385be1b4a858c5b50b661c9c29b906788a610e216ac68f06a10b3616a8669059917c634a85f0a04348543a58fed8cc247527d6c95b235217b27aec1db03953d06930874307fa1cbc18b802c9e432544704d2a10b85179e2f381ae916719e4a60485381d64d023c0c58d0ac5179e42189608b9303047a0409f84a6027a150c24723bd07e635c85f2823b04fca3441159042566a00bd0b7002e07e408a8fad02123d7407e959080c31a342e84017802e42f422790b6802f00a408a8fad0b9242d402f81f902123d740878fed002e01d403080fd004208ac1188237210a419c8508323216e047441a88251096074cac6825f0542566c2238eb12162171624e80b883f304547d6810903f110ae06580c9095e0a8ca4e4341aaaa186a141c48b04f7020c13d4115822a0d041419020881f1a5c8d842838b3242fa13dc0d50149045685a8115028a42da08ac115024a3d7208cc2830ce9045608a811901c2036c758944d1e4104660188043002e018407e827b081e08a4112822b2142419c85e8323089a046213dc83d107e20c413d440f8062010c098801700c203f409b840f261e208c11b8817089a42f213dc03100c209ec743440f822a0d04810801700ea00840658f210346570c7f681791d6256f485c427b802e03f4226827a822b00c4021801700c203f4207842b022a3a1c41e844d106209ee85e8231046e419c13d90a088570d0481080e11d62570420788b310a612bc06d8f2100be005c03a80610042171406490af21660a8c164842b2b72421400881f4881f03f4abe411581fa04dc2578031081e3fb40898114881f010c00b807500c200840d185c51e4242cc064843f081e10aa08ac1170062010c0988061022a172440b88d1095e0d0481084f902f256d4758442b826210ac2f39085261e176411b90bc8bcf0b248574341808604c400b807500c203f40108141032e3fb40858f5d00620d0485a80e50b923a1c402883f115e04dc0cf95c5217642bc790935d0592032cac49085261e12bc85982370bce10aa2f4c1bd03e9179e2ec90bc802f049400b45c9889642da2e2c1a503461e02272c7710a91005e00b90bd216e07e47ae80fd09c9145e26b944c89cb046c41c88e1089e1502207c8b700cd101e0778406868300840cf95c521763c84169c4d101de032a0fcd45b1eb904e624494932b7d005e7ae945b216e145c09c8e091eba018407e8017023620bc41a881d115617a41a0847d0b9242c4223958709ca103c20490b30b72004422a91fb05a618f484285d703ee07e415185c52042035c0728f21216a133c06645c582aa057498743419eba382409c85e901fa046c41a884b0bce42d485c834108aa116485995b321610d0609c802101720d042e245e7868204e47ae8e090bd2008405c80fd023620d4425845b0b8b149c014841f0b7217142f345e980c203f406980f52b3a42d22f3d06700c2097c14c81d523ee06f484245c981fa046c41c88e1093a42d4295c44b0a81145e85b80fd1eba046c41c88e10eda150a09cc52902721e0c85f41399eba382475890b7029604e403080fd0876116c2f48818827303f47ae8529216e052c08d882f10761c8c38e85172b5604e4a588fad022a04dc29e80272b12572c790930f2b8a0574810451781fa052c08d88351c12018401480d32b3a561c85a90b10b92190428b841e880f133c06542a188fa10ec2dc8407083e42c214bc2970cc20a821a0cf5d0a563eb4a2d8e0928ca40840aa834100c203f400d80170bce206485880d300fe47ec22d90b3216a573ca52545b829642da704c02728b5179e2958fad28ca40840aa83411eba018407e801b1c0e38242f392c52166034c0238818a8cb14ac7d6810f0366063aa2dc047008a42ccae590848f033c84ae490ba8683381c70483412166179c8588447216d14ae7048e070a5642cc29385e788aa009c2e681e7062a1d44906872f0f02179a295cf5d004e0d0429590b10b9a079c3a885288bd3038485a452b827e010c01880610042009c1fd85e929560c740f385b9081a229441688af0a56204a2f4c04300c200844178835115e3a1c295c42701a612bc05e95cc8683110485b406180c2428411190bd0436419c10a9085041e009c7038e090a5617a41a0452b80c214ac18a920c8a57009c03090a1044642f410d9067041e14aa8fbc027049a08122f2c5e5040e1afc31f4061824a01847ae452b83ce51942954061a3ee0c7485b806500c203f41c0876d0a8a516c46c55d18b9a18f28fbd1f71f5a574485b45e98bd20822ae8c06500c2499ca555549aa921502ae5c5eb0411572626b80caab8f078c50c81e6a3ef083cae390a102ae47dc1bf55c7841e009c7038e09042a086c111908520ce42f410485e9295e172e3a885caa3ef055cae3820f1c0e38248fb90850422))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc33a52d387624b4ab5bc69b28e53afe75f84871d755ad603d80790c81445676190a7222a03ccb2256b390be09daa68c67f03a2182ca6885bf0e264b3ab58c4eb0da15abea6a86d0a57b0ecc95e94e4ad5b45e4b2f56ab87c258e2b16c6a50c0658b2634c1ed18d1077605b957703b95aa636087670be95a9e3639670ad4b059c42d4e09880a3822b51c0ad032155de1e881b9025259fa0eec69f0cd25224a9b957703ba47aab50c65f0ce60a7ab4fc1cd29a159c62349670ad3b1014252569b833e0fcab4cc2e523ed5a5ea268190a90352042f6569582ea042c0ca569383da17d2240c4810dad5a4647995e29e470684791568f8a065a3623484a8ad1700a40ba5689a8d605d29e3c74f278d442688484891d854f763ac93dcad0f1dac95f5685818215e479a568380f201cc17d568188c2124a7eec0f301713f160be829e9f3340a47ee81a51f293cf611982fa9e1b3c347cc81a920810ffe1ff847a9e233c447cf81a920b53bce79e8fc503423bca79ec19f033a3cf2af6d5ed20723e5c0d48f0aabdb57b47df81a11de159fe05b8194acfb3f7c81c81a51f2d3a2e1e28e8aacf7065c7da47c18d521f02b3cc3692cef07ccb185669acd2407ab3ac07500e60e1ab39c6030da554b6a968c2506c231daa96c3692a5959c628184e2acdf42a40cf8faaacdb0f6cb35c257075159a67f5819b215134ce6a48d330c0234fab33c60b1a85128624c84a10ce94ffe1ed93fea04f42e485383eb204d534633c94d0a8a7514ca275665a1c6428c1f6902eacc719e430594cb29aa1b4ab30c6590cce128ab2fc233070d597622c86409fdb3fb41d5565b8d561b4ab2cc93b2caf21dc19556558ec617d2b29c06711aa13e2b28c7630f1d58ee2fe81cd0ba12ed65da963b16e10d062268340ac9f58fc613836118f1593602784350059154e0f68552ac9717fc6a356498cf217fca8794d527bd591e16782cd0d964d02b22c23506052ed617282db1769590e3018d2eac83027404784a8ac7f0dcc1b48bceac7b03ec181563b85be2bf2b1cc2cf0ffe0b5ab1bc63f0ba158d6a9d863f23a158ce2ea807d08b2078c2e856318eae1a9430185dd26de1dd2b17c67f04ed58b693495052bc554b61b98bcc8e1b54b438683ac8bab1754a9d81e2ac5715ec3e456298af64a72b13d269111a2482913c6930dfd22161aa82ad244e2212158c6b705b608f415851e3a3c617b2998c587266158963ae918523c2463c3278808ac474b6c4a491e1230a1ce4340937907221c4c327918eac431a0439c85beac3f182caf150b38d5642cab0ed61b0b761592b0dc4770ac5586623680b70d3e12aaaf1c7592bc53a0e231856b1d064e52b0bd427068958561889354ac27144c05b9495094a4c842f751eb8a2a47aa32bd4bf0eaa0fa4b0642b188ca195c15856118d26583e1288298ac1b182ca69d4d30a6955a63cd9568a97f1a9c33c85350c1652fab03c3b103a25394aad92d291170ec433c960711165392b05c6a7077a0b94a3a5609876a091c96d880f1011581e0e882412a0558161da87ad129247843ae88090c9e4e02a9cc9490c9e54e2b01c24d0d2619d2326c57b02ce4a743e4864f0c9a1c4442d56018a0650c2affc7ad10da240a93bc69308e649da2f3c6b50afa03042f387c4a8831a7ca9b94410539471635a82df238a4a728b8c4630ad645c2a83d5070da557f6a0d8534abf7218c4aa5381a702463a92fc51924bd4f6ea5d880f27b5539618483b729c957e61b187590ee952d631994b4a81b16cca06519d8b5646729cbc67b272d579e33d95e698971d5462554cf8e7a533aa1dc14f28754c4e3d19312aa271d74a89412387a2048aacec44f2b3942ce33d90b2a12b0ecc84a54978282525aa23c64b288d22562bd8894abef0c34a7255f58d4e4a0a272c44f09c952c60a494b0a93b115ca4e5245809649122f2c22b0bc955fe108957eabe7051c08d54a3842e528a9dbc3c7276d4d663ab9358a7971fac9e5454381e6150aae7c2312b9d57c62689324ab6708c4ad9549988b65262266c455099951ce1ea9472a0430f2481055a3845e568aa31c23128c5568622c95a0ab9708acae541d38422074aa65c67929952ab634a8aacaae7196cab954ff8d1a53faa27c0d5289d50661169418a60f1d6c98353cd8cf64f328cdc57d233523263ad88c8924f1d6c49347dd8d761f72ae6c0e92b994d863f89360a9b71fcc16a4225844a536a029c04100a5033607480cca4771d9c91d53ad8e9e4eb2af7c69b1c254c262299308a43f06fc90f521b88a2486a907c03b241d544ea898808abbf0ec416f95deabdb06740cf8f34abd70efc16f92d728ed4e5e9cb9282a8d30c54a3455e9917a230c0b483aaabcf4e0494155e585be51d2af1c3690ee94b4e39b92d2abc3113cac955dfa57a24a2aeec2f127a9576e1eb87bea4831d849205539a3c20e32091c74f03c217bca9c8253049e00b418a8123069557662bb855aabaf190c3249444abab1b142fb55d3883e009405c4543845a0a24181453f845a078a031c53f00c6150a2e9c74d0ba5574634d91d4ab9f1164ae845238a461cbaae6c08d289a1b2c06455c98ed617e2ae2c043028a205a9afc1e326be0792456c1bd03a9102e3a085d080bb019402e80ab115a102aae1c0ef09a24d02ae0c6bd0dfa56fe32f84e2ab6b1b2c27055b38b9a) (q (ReplayFast.packedGroup 6 0x43fabc9c1bd2f3157de2278816872b0ebcbd197952f260e548dc95f72f6e193698f91ab0c995edebdc8c08abef5e4c1c5825f213a0f621cac3af061a1d64a2388832f465e4c1ca95f72f6e5cf44ad91a91012193c44a97b987a22d62b9ec759061a463c40192750d6615d41b4973d19fd57de1d7830d0eb2511c44197a32f260904afb95130f8e1ab4359896319fe200c2ba876b0a7604c4bd5c36906ad0e561d7830d0eb2511c44197a32f2a5e4c1ca97b72f560f445a657b7875e0c343ac944711065e8cbca979317fa5eae1b496250d660d5c44c918f2f560fcabdac24d0d7e0bc416743958f420904a8983950d5a1acc23c847719fe2ff453e8a7f28d24f92bd9c53b0ed6486abd8d0f521f2122c75c57af8d7e0b42bd6c67305a15e8e3ac87332e615e5639b9794af270f54bc9579b8a6a463c3598b48af27536cbcd8737075e0c343ac944711065e4c1b4962506ae22641f997a30c9e463cbd5c95b2352065c2f657a39012544c3e386a70d5a258cbd18802af27536cbcd8737075e0c343ac944711065e4c4ad89632352470c2f697a986d25e9e1f997a5832e0d5aa36c1bd28da075abd1c5752722305abd0c36907e55e7e2398394af370ebc1868759288e21e43a4979b06c65e76bcb832aaf370f5418694db06d20ebcb12889907e20fcc0718759288e220c1aa88f327320d5c0a280432bc6085c22794450a82015c46f800313ce2154b5f81f6af33215442681f726b20752bcbc1170a515e561d78759061a511c479888310f20d8cafc832b0eee0d5c07f95e099f70da41868759288e220c1aa81ed288a5a6412095130d5a1acc67d828b17455e4e29a918f0d662fe2bc8c6b30aee1f125d2c6b517495cc61869730af1f0934168428b8ed61b142fa427d84fa0a2c33a4ba58d662e92bb7c6b90bed188e0f6976e8be7188c3b586b9086217cab9ec76b2e790a8635a82a0a6d316149b453ef85ba4fbabc6c0af08de12a2209c697117a104c016551d84a25472bc5c76b0a755e263018926af0f03042be8f428827104c251578581824eaabc1c36327e15e0612882faaeff575c9c0577d847a0b7413a55018d8a5402bbdc6b90ed618742f94c6998d20d52af3c6a72bcd5a4e36087672d255de612795b2aeef19ec3d5577584664842a04d409129d0e5618685630ace15d40b083950f911f7638e87dcaec318043429760aee70904a89577183e6223cbb7c88306a94e1623086d1270a12f29cbc6a7272d5db612694d6aed71634a73576990ea0caa1cad1ab07295d9e0b09378aecb180c2ed57638eaa4a62964d2c925f55d860e893df11fa0cbaaadd55b065d511635a824728895d7e16e86d2aa4b5494333878091131194444575d8cd20a728e8c68d23a154268c291e12a1115a60b784790ad15d6e359857d0f895d66349829caeaf1ab42f057558cf2244ab1bc18f032a023c0ba563383c658ccb1b575381d6032a829c3ed20a55d463c086672e3d5d3e89891390ee243c2ba6d09510b11f9634787e50f715d2e1b9875512890cd619a872eae930dccb9257478ce6159aba2c17123695d0e359846128915d061b992bcae7f0b6c8fb55258ed25492b9ec3572a7b04c429d4437886e1dac361953cae770eb439487e292a7254c997573985b64fbab9bc61d27c15cd61f290e2ae6723ccb5f471b8f2e1c6ab98d5d72c095cbe33f8e16ae5b1ad48c74945877a2512a23c88f288d1c6e329871b12661f1ca23c95d2a11194e3299446ae571afc48357298d120f049c040a78106035405356038d7e580ab93c79f0d92241ab92c2e5257951ee03b947aae470dccaf5572182e22032b8fc58d22f55c7630e86fcae370f44b8a57198d221414b46571786220f1cb83571585e25c4e126901090b711940b3857910b550c6282943083b30f44188825123be17bc0ec95e8ac9b5934a9e571196be18045b3570f82c2045c0d9818cae1b067478f570bad4212aaa68c37329a15c2612685eeae0f0f6c94454f38eb253cab82c6c10be54f4634e91d327a1596e16f965aae030b7cb80570386e6577ab80c6ab0dad53461de94d0adff03ac4ac53998eb24e62b7ec1a91f115bee28993a6ad671a249c482db047a5acc4a851cf8d1a1bf48e785d0adf321f44aa56f78d7e0f92b7ac61d07095bce41988d0ade30944808938b05e2230c9f6c3e527d902ce1c286f301655bbe1b495e307e25bb62fe82d90df95bae40794e4adcb1a7c05b96e4a627140c2ce47458eca1d14188931326a15ba6a34872e8e2f194c38b838cadcf50f41f881cd2dcb0b6414d56e3ad8e02929a8c31126a15b862268816adbf17f420291d0adbb0d841ad56db8e461ca43c756d9901e4e22b6bc46112255b560d18f4e91131adc489437991120de2b69c36106555b46026804f0bf55b3e339829aace71a94b3956cd8ed2161c9e456cb96fe0b6c5864ba996aa0b6c5d456c982e25852b63ce8f09f15b161e593a88bbb1a9430187570bb95b0e1e393a8a9cf1da429b435ba7124a34a73430f86ae0d6c18780452a9607dab60c1712a21412e1f7904aad7f180c3ab8774972f2e449f08b96a9cf0f04a73539f8d521b4a13bc6852542217c9cf82772d7b101405084a4a73f1a142de5349a5964e7caf1474f8b561abc48940b387a21d3c9d6838503c24f1c9a4958b08b20a5c0599210ad771aa4b5856b98d96) (ReplayFast.packedGroup 6 0xe2c84e9658a3db05bc3b691f70e920d4494b83d726521a3c1ea836907024b3c8f68d352d322d92967d117080a123429681891d8d47de3f983d70e9205bc84e83690a52045c8fb969902de0da43ac830d16260ec4937c32b10ea21e443f91e1113a0d5c2f691ff832e0fca8fbc30d18462dc41d8926f259547b61b4875923da182ca6694caa3db05bc611960716e124c634293df03a24b3a477c7152ad10436086816f11de33b494b83d726520f54bcd48efa33e05bc47786c512622ddc8fb93492d320b642fe8d4d0d221bea498c8ef02de467c1c591ff1a4e24c48f68d4c926305bc1b487590eda427461483810762445c71d89311276587c99c8d3a91df05bc8cf8d4711de2ddc9a485fd0c02168c69d48efa33e05bc6a38369061a0e2c4778d4d2e3659661f0979891df02dcb5f893b128646a443b91c3213a30a41d8940306565c3c1f9410d91de05bc0868ced07ae2d140b78759061a0da49a492cb2d3217f4447862319cd0f5e1eb96578d3a384a086c6c502de1db41c5810d0fee1a4428991ed16ee47dcb769348a3db144c84e8691016e0bc4126829b2e3a0d34670c3e12f6904363f9810c8c47188cb43410dad6e1a6c3ce876b0d8a16cc3b6838b2bde1d2494d872f0a4a14a4086831b0392105c0c282030cea17d424a86410b3a01d411a958f05a124c6186879b235224c42a885ec91df05bc4778ced19c205bc186836929b61d2467397b9213a5afc5f885291276045cb2b48efafca05bc3b6838b2cb21b348f697711a8e0da484e85130ae60e0447788b52f922ddc1ec91f72692439c17186070a015f2634886bf016e0bc4126829b094a573caaa57718fe659663b687f72ee25adcbf396590e8e4a6ab2cd7c902de0da418687490a52045cb2c816f26925a64be5565996e22c4cb2c96beafcf1a6c1eb8e12afcb1db41c58369213a0e041f090f8ae2b051c40c51ed875e5dc4b8a91ecaf97180469a57c982de3504b4c8b6aaf735dc484e83b117e15dc61d795eea9ef0c34bb892289023160c40887b90ac61c7433394f69023160c408579f8b0e45ea8f6c3b316ed1c6e1c283d10bfa18746a391ed0e362eeabcdc16f17e23364b038b44abb71a74aed57058ece5c12bb6c5132a561c0435f9682ae7b144c37f56f58b0e1da490156ab89d212a2afcc5832669532632294baa4071f6c90187de99e701ec6794d158c061804607474b87aa1d2a672c7e72651335e672860b19ad33fe32f91d499f71dac2ce85370a7610c409d8cf380e6147253ec6a50da11f063f687c086b31d64022804313fa0d8c1ac48038b0a4c4a3e0c58729f915a6123838c872b19f43e0416f99e605bc2b48803072a536c2f88e130d3a15ec53e856924ea14d468a8d0d16aa1cd49a485fd27c133ce0b783950be21d642b4918f0d6614d4a6d8e1319e61a7439a979b07664d242fe8cfa94fb05bc2b488030aea0e542b1865f1c2505beafc8a7d02de15a4be583690ad2200c3ac830d16b24b2c1d9888f23c2220c44c969b06ad2e96227805694fb1d642b4918f0c9e5e7cafc816f0ad2200c2ba8759231e1acc35192750f860e2c5d28cff169a29fc53e91f72c3a0b6412a8203249905beafc8569100615d43ac918f0d6649d429a839502de532439a87372f96346468f8d112dea5f22a64d5f90eb215a48c786a32e5a49d429a83952d565804bb68cd11a322eac68f824d05e21a4c28482992e3a1bf40e68d110bfa578ca6497b8ad5757e43ac8569231e1acc186973d213a220c5fe83b1288d05be35986a30c9e1f0c1c5979f174a29fc53e8d050aca0934178961d0d2605bc14c81bf2d555f8e94387aaaf470bc4aaa576d8ad25f2a38dc2f12ed915a64ad91a925965e8c2b483950be21c6c39a87372fc34274584471bafc215a41ca87bd0fe617c44ae8883061a1d641b4835506ae256c8d492cb2f460d744b191c311e621e4af19399089e085c0a2871b213a2c34b0f8b08afc31d242b457df8d1e1fcc3df471b8762500c1f883f30e360cac08280e310315f761d88328af4715a434e83951c2515a62b495f9876a5e8a9ebc3fd083d28663a68a188ad315a44ad91a912ba220c3ac830d2bf20da41aa81ed213a4b2c3e1876d061a0e2c58883e12f321fdcbda93d7170557e64ad91a912ba23cc44188790eb20c341b1873729ca57e41ab83550eee113c10b81450a82237c46c8831023a0cb49eb97928ad315a41b4895b235225744798879061a427460487372bf20ec4a01939906560404af045698ad2256c8d4909d2a2205841509403170515a64ae88830f861d643b6830d07160f848dc97dd0fee15fc97386bf0ad219ccb1c81ed06d20d52beec759228a5e642b7812f11da3ddc4198369023a0d5a954c6930d7e4aa2bccc76d2f315f6e35e84e0afb31a9c36857d78cfa2d0a8ffc7a10b661b148ff571d8d725c7296ad2d520214e4e35e9392afab42744ee57d3a13a2c0a1aec04500860d72b6fc6d12dbe1242be8c74d0a5101fe3a885250a52105c03f57cf837e56cab6bc6872dad5f3620285c2af9715ec40157c998125f1e8dc8bfcaf8b199c255474b8e961ef2be1c7372bf15f063cd82410cfe244a279c4f309ea015abdfc1ed05155ef68f494caaa371cd4a8d57bb91e6511a096d4331fba11d4271407f825a01fabdcc7350d0616fabdbc5850b355e661c0979586d2))) (q (ReplayFast.packedGroup 6 0x19ec6528caf083a5ee628984a4af3315d495391852b6e157c38885850b0e3244bad8cb4ab6f11942c28c90a75b0ebc96d93ad1949382670496f519694e6e22d95b69c131f0c7048c9b237232442be939a9c1315ec3e1939a8b17536c1a886591c12162c64d979922f65ee465a5799995e1a9c8bd8cb49c13536c6578e092fd21a9c3548cb50b123242704c7130e0a0d4434e8b2f2652329494b83af0cee1d243a58bd903a25e642928e0910f55fa6bf4858719695fa6bf4858119365ee61a8869d165e4a5c1d794db195e0b94b14896323861d2c1f897b917b15fa62ba83510d3a2cbc8cf8c8329b632bc64887c524965f22bf3c3730e6e1dd2bf2c7f12651499e34787ef24cd5f261728394af730d8461857b597b22cbc1ac8ca4af4f1fd497e579b8eaa1f12bccc7490a52045c1eb909d165e2f640e8832eaee31d342e8573fae7e5d5e1df969eae7f4b6c652874d2e7a15ac94d8c82ae7b4b6c6528a2f146224543d78b2f0e760d645ec572b8e12578ab90d1bd0f615a7e84e8bd8acaf17f430585a31949537e3b487e70fb61964a6f563b82761d94a5752678e7e1ee288ac73710f223cca1e963b2f853d9e1e696569d8704343b68be12d3e2fc488a8c292e7e1fdc933969f17e21db488a972118521a1c399810d17c20e041b487ab12a20abc7b38ec309261014293572188c6118460591b917fd499eb9089552386253c47987330ad65cac60583af02e215942b385930cbe199cb774ec3ae7a1a1c4ff89fb1d8606240be93a921d6302c1e084631626124c9aa8405214f1c8c2924f67a22a30a4399810d17c25a7c5f89721129e23cc9cc95e30eda5cfc1c083691ece049409592672e7a5d5c85380dd206d429e09581252eae40dc22789fd13f204ec7de90f9033a0f9402b8f3304420afc85357578b2e05dc8898ffd027606947de5267828a5b04605856b02763ef27b3cf670296499ab90c73327125c845895267889e499c08f4f679ed215ac2458c0b1ece05c42c98564ae7f4454614969f17e204345f0876d07020da488b973d8ad65b04605572b93fe27ec2b593a918155c8639989ff13f64cbc2b596c518154456b4f8bf1021a2f843b6838106d20f3c1eb8e130be22c4c33b868f182a308c39a961f0c160b944a092a111f6532c36d848709124452b78c0f306055a7e0868be122e65a7c6148733021a2f8416c929116264e2416d82e5129e2e1461188f30d7e578c2fe971cad3f30a4399810d17c20da43ac96f118465a7cb908b12ad3f27fc4fd825107965bb42f7969f18295bc64ff89fb021a2f84b908b1307965bc2b90c73306d20f0496b9388ae3b1a4428986fcae37107425256f18a265bc2b87c4690a0a128a67fd72119fd5bb634f8251079617bc05b841d03b657a425556598ea20d2aab4c16126a153661e3949b825e4ed63a893b4a91f141435e929ea743095c9d0495391ce254aa28c4470896123a9d6c40f083a536238dc1170a591866348973c86b30f4409793ad259e4f1c20a9450821b0d6439987a5071604341ef816f061a1d643b68369076a5b64a8095691102226c49d835d06ae0d541f983f12bc605040718213089e1c6c3668bb529360e04a4789a315fa2054b0494f70c31526e8718f6502fe065c7fa548f876a0f440978f6e976b03fc40c471b976a1fdc87f912707a20e021acc10d02de0c343ac836929361cdc39a83590e365c3cb2c971a8e370f5c614871b1a750d661b4838b021a0f7c0b7876d291e0d62a4dc369071604341ef816f0eda526c1ac96ed29b65c3ab8dc16f170a5cfc589570f82de2eecb9f8b76addb1db40b7810d07160f7c1b4949b06b20c343ac83d7177648a4a7b888f1a8e220c47983552bc607b42fe968686b30d641eb82fd176a428c85783d50701526e0b783b30762523ca4d8b772cb22c4aa4dc3b102de0f5c84e8c28a91f0ec41d98369071604341ef816f0eda0d641eb8ce1a13a2c4a1accbbb0fee353487f82df2cea523c866410d821a1ccca4d86cd054605bc186838b0eb20da41da95692db24274a808881113624ec1ab835507e2578c0f68213089e0d641f9814101c621cc67089a2aa030ed4a8056d9adb24b2ab5cc24d05e20f44a6b410da93605bc84e810d0e6e536c614565987aa5f7aad1c5750b3d526ea4d909d0eda1e943fb838106d20e2c1f090feaad31ccc9cc893b2a0346a48de88090c921eb2a4dc16f021a1cdc39a949b2a0230a469d8d4d15c62b9cb4c8b77049a4b3aa80c7350e6e05bc3a593291829526e39b816f0eda1fdc84e8c2307ae5a64589546d842251b2a34c7a32e554f7e3d096b8a7a316149c853cb8d1a5c729b1c75b2ead4d262bf92eca4df1e749e8525b8d0a4f7a8fbc743279520463f38810a3db070cad14cff879e05c41d5872319fe496a7a0c0452935246639c93628c471c8c48c4435809e3d02215c217085504360b7810d23da10d469d874d06d205bc3ac830d213a30a429483b1022e49ba21ac38b213a59640b7810d23da11f41b491f70c462ddc178909d18520ec43498759061a10d43ba893b1272250c8d4887f23865e9ca0144358b721afc2fe86010dfa351c2c985190ed6540429d8435083e4184293462386d205bc3ac830d26924b2c2fe8601111e188c6a351f7821a47b48fb52cf8d320f4409793ad03c20a7c9e38415015a51a28fbc76d0fee) (q (ReplayFast.packedGroup 6 0x32dc6a587690b0e5b345d881b11a0631c429d93d102624d5c2f08307227906c69558cb71a965b345d880c108da34742bc84af0b0e1da429d94e7026210849d588cb108a31c484e81b1183e0e040d983612d0a4c942ce45e1a9ce10849c88d3d18e207cc358890b0bc14aae638846d1a3a059c6a598051a920ed42f687c712aa4aac96d856b1a624ce4671580587161f9cb7a522f8d6248ba8e5c6b52395530e6388c1f07020d8487d51c998e21d743e187a50fee5ca45b683cb2c2a307c1c083bf30093b3e2b5932e88e70f1c8e4446d8afe15940b0846d1a9605c465b91b91a0615f4443895b235246f42398d49128e0ee489e4473a746500c5b683d3183d11b62c1961b0f0215940b088111a9211b4671868708e6340c3338583159a2b2c76787690fc65ba460f83bf0e761eb44a491e12806530c65b8bb107360304638838106c23ca2c0ec46509854aae3d892ab0f5d530e63883db298632dac0dc5832c393b3e04a80cb0ffe513449a8ce31a9203bc07581611d9e15d42ce4ecf8d0e3b3c1ed8c71196e0ed418693790e7644f684e8c1e9d9f161c8268ecf227a4324b3a848b07de43e2c0cc1991e854aae39d8c1f0e7234c4344868716da315c6714887920631c22efc5df110e4b1c60f8e8b25562db2910d27524422322c0bc879288d5ba63a887a10cd611e4b7454f78ebe53dac0ac5790ab55d562d49754ac4f19fcb1358138b8623c44a792dab02316cc2d8863cac0b1ce4b02544384820eec8e5d1cb30221c2ca215811a31e1c148e5580f8cf61eb21c9c70b072523a6473896111d21f1ca15522fa45207cc91782aca67f08c40f2530f862e096c1d64017802e4cfc98757df879e5f7a79dcf3b207a06747e15427868a08a4a13580d8ea20d2c1a3822f277d602e7e3819d1e7d6026794819d1f65601e1348d56854b1edc15286d2abb31194aec580586c243c2c01c08f0059600612083b3071954e638c87110e120ed4aeb977f2a721eb22d3c5a7276500ee3a8803b00720d22bffd20f28a317eca2885f4affb1d5c3ac8c6caff73ce47e0819d20754a7e35d929eaf5317b43ac830d2f515c2e34f970a923b0eec48e880f25b55fe638c855ead631aa4b5850db8b52436aaeec6932bb95a46b48894e894719cc251551b8eaa546abf8d7f10b155fde3008926abfb32840b78c5aaa3757f4a8d5571aae2578abfac949230a14d2b58c60b2d61501647d9404afe7086cb1057f182de31b2bf7cc7302de32e29c1c7552705436e34290daafdb542c64257b58d661ad45c8574782e25d1c9a85383876a4e0c96d526b8d4e49aaaa5c3b50b1507eeaa581faaf331ae43628bb2aed70ed496d573fa4ea345ab4fc86d25395a7693a858aa8574a743e4864f28555a2628985a4acaf257c9ec540f81fe04fca07561982fa12a2adbc86d25b5549e353929caa4703ec28e4a7d8bfe29f2a8cc75d2e61530e1da85ec83bb1a7c0ee545188aa08c432041dd83ba0762a02c3e90da5176e48485daa7e319a43f153ad8d2251a23d5c7570cf6180ca9345dd8cf61774a9187aaa48703ac06451698842180ca104ba78d521aac5d34e098d9a1fda65ac95111f642ca659c6030bfe34da658c2df072932be3b2878e994b1044b0c4c9b8d26490a648d4932d11320e07b83029863501408e4bd9812a05d2597c12b0a4d23e699a8593274d162e2c58e09195e23e465987e70fe232d4658853512c6470c1eb8b2f05ca52fc65286950be251cc1d78bd906e60fc247cc8f9193646e46488e09195e162c6188cb10fd6427465a8bd90afa5464a3b4c319c1232bc47c8c9b2372324435487a50b161db43fb85832bf2158c641865f09d65a7c33d83bf28ee25444a788fb0da2182c6528c3114631d3488a4a2f8b06158c2b291b92ed6486c984852702ee167247cc58b145e15d42bd8cb50fd61da429d8cb10262427447c8bd911020dcc618875927e128be2c594c3196a1fac658873311f2256c5178951129e25241578879254e28c464195b70ad6118c2ab909d0e3214848b48bd928a20efc1b99593065528c62c594c3196a1fac65888f912763824657909d17b2595cbe18c30945f38249d68cae91f31ccc7048caf0cf6162c5178a3111f246f4a3b959927121eac5ec83af165e15ac09783591906329405b967f29961664b4e54c39c1232bc353962912b646f49d6d4772d3d38262c594db0fda1fd46598cb519621d549d68c9b0af658ac4248c830a2638229d6c58b0fda32d4a6d8cb3237232442be973f252538262c587ed196a1fd4658875529b632cc399854b0af658ac4ad8849237a320c9c48691165e5e34a6180b7275a05d43d684a5292a009c1d7841d213a51022c5c58b193615fc7045757896e3f42b9fd4c312b646f4bab87ad0e765a7aa61c6872f6a320a2c5ce090b1632cca6181612f322524b9f54c39c12530c4a491850b0a161c6488cb52fd71accb1455b7ab6e15d42b585570e22161cb158cb4afd31d3420e84a52a7647aabdac67b0d121a046578b2f194a5cf628980b72e35530e2c58cb329865fa4343856b265e1ec439d83af23922f62a61c58b196638245178a310b2a4eb4641856b2e7a4e5448a83bf2f694eb69d68bd9235e0efc59792db016e5c6c65253ad825e149c20e8ca50e724e249d694c3165d5fa6641909d17b21cec8d78b2f016e06441d787ad25b6) (ReplayFast.packedGroup 6 0xee491e8a4695c72dac4d2cae323a626944fd8b130766590c5f049a5877a0ec44d29643166d2b8e6fa8ae318520ec4b218cc09beb0efcc194d778d4a1b4a5b5d3f70e5a1c848c04ac7868a0d1c8f790611b450ab62d985b70546083415683df1bee07ccbe58ac71c860ed41d98d4723a62daa563c5b30b6e0a8c10682ad07be37dc0f993f71c560d8460e8ac707aa351a563c5b30b6e0a8c10682ad07be37dc2d881f31a5e5824be542ad8cda1cb46bb8ac7075649bc15681f31be316cc2d88d2f0e5a19b41d593f7078e4d5460e8b6b10cf0d840e88de0855b1cb43368ac707560ebc6bb82d90b6616dc151820d27ee16c46f88361079e0f1c9aa8b13183a3054614823d0d620ab4c148866958f16cc2db82a3041a37d415185b3305e07cc56391b09aef0a8c9fb983730760f946a48e0b2a660aa46bb583b854619b439683e5075960de2d985b7054608346fac3e51bed368e6d1834f1be938568e48e14af97162c0f98b9e9a83350474655af80f656ba9fbd8310b62196c2da8721213a381c20f852927ee5a3c0c18802a7ef381c39385b30b6a10e4830853c9c0f01ec03e837e9ac3397c72b8de51c0e3584727848b04d21b3c9fb532fb06e373a6a0d32f0b6216cc0d797cb1a8150a6a14844f089a39daa14d4291cfd60e622184411cfd60de6e185d91bb13c8634087391e424e52566c15b159960d62d985b72a8960ce4fd83c1076a477ac18c7210a4960be5148ac903e6271ac16c2332c7948f6336872d0cb60eac0be923ca2b334d48ac8c22ac8719b43969642adf316c42d996f916c947262d885b7239160ae8e9872d0b6216dc1ea943eb05346f496d582787623302c03c3bf076a2f82c02c5b10b662dd45b2980516d5477e331866b0e5a196c5f089ff23be2c4ac02d2db232e4d62955cd571b8a09a46e0523d853e26a44d291b09c1f4aac335866d0cb600e40c48e111c1e0a6cc028b7716b615ac91e8b44b00b383c70d866b0b62196cc0298071c2a377c6ad86f1095238342458cd903a204bc5f8580787de601c6e05825815a0a7ac11c22724656086396872107b2607e0c28348b02b061429458059c0637841348d5cafeb1194c0a57ed9be2176471657e3893a107ab59c3c12d655e6e33185b10b6a1c84b8e8fd8adf32dd43008b6aac971c84405815b0a514b5e96b92daac8746c41d555bf830605dc988558589ae486aac1d64b1a7555a669d81d116ed38462db85b51c215596bf185bc9a031a943548d00a987196c39087b8a85f0c241dc8328a80b196c390818723a94ff61159232a78316c42d993ab80ee01d431d53638d4a54a2997c5b3265d38462dd8e10a6af05fc092818926214cf61e7858aa27b1cb4390913ca65f4cbc30585ff1a894cbe2d885b32c8634e2955d5851b96371c1f48dc4a4fb1c9c2cb8536a4df16c42db8287239308b40f251a39bb2560c6e251658e4e1c843c7515983a22dc289ec12f06913d9e39085289bfb0024af94d4b8c023a326a4ce2b1c160fbc6e64d3daaca37f2698cc27182a180460e4d1d8cc219a437d4d038ea24f023efc5870fbd33eea17894e99c719ec8344cb78d125662638c2df2199307e32c95be97631a6430f840a96db0ed43d84acd86720dfa565c6870e66180ca90932e89773d2c25d91548f571ccc3d54a73a2ca456425b8f5290d71af4027804908d221aa51ac6b32f3524de36087672da1131e35e865f098e1be2485c8cb0e6619ec35387550a6a534ca02895e919719ecbfa9598910f5be419748438eba4b1a2efd6c10bbd178653a8a730059177e2ef8cbb237215f464945dfa4fa28e451a8575102232e48dc97ed0ed2542c34397510fd606bc3998a2f0ac614ec23b96e90aca043c5ed83bf06e61eb44aa91c307e606cc67d44c585862562233c4670abd11b622992130a3a131433a41b1877219320d7cc710bbe32dc0d881af1a06466c4af92a108da35243a485251ece10145b6909d183e0f3c70985f10cee34c439e91a288db42742ef8cb7036206bc681919b12b609142368d1d0d66307c39d85e12bb205848e445e188da34742b58ce3183e0c1c2ef8cb7036206bc681919b12b646f44ae887912be4a842f08843235e2db2421c73b159a2b2c12896ed079617bc69881cd0d02170c1978405022e149a2f0c3bf183d177e0d881af1a06466c4ad91a90d661d742368d1d061a177c44a41af83621d742368d1d0af606bc65b830d27a234f435691e7112a256c8d485df926e09045b6909d07ae307c1dc8d48835f06c42368d1d0af617840d793d11a7906be2ef86cb0b0a11b468e81b10af61ab48f3895f121206bc9b1842110864cf467141af836216143e181af0366210c67185030b4245cc3fb484383621614443846d1a3a15ec231855b0ad642746a48c1f07020f3c7b3836121da0ef45b641af83da11b468e81b10af6479c4b191c312c2210c2ef82570d96221c0d681af069e02ec9fe45df83621d742368d1d0af61f0c5d886b50f92258c1f293d10bbe07cc69e48878b0a11b468e816102ce32dc44381b108da34742bd87c307ca4ddca61488788da34740b38cb70b0a06c42bd87c304ae55a41c08c1f06c2221c1e787f72235221e2368d1d02ce32dc12b9569183e05841c086cb036215ec3e18acd15964c9ca5390ed06320ef41df927f16da49bc6a445e191ce258444341b1a556)))) (q (q (ReplayFast.packedGroup 6 0xeac8ea884f192e059c678484f8ad6323409783b917e515c633581610842198c05d84e909c210fc06d866d0e5a196c39084f9119e213c46683af075647542b883b518fa4e2c1e08b2a8ae315c40b38c96919b036c04584f9119a20a406182a3034e233c41080a511a220cc0b0866d0e5a35041d58e5b1c86161c1f14d418e423504c0a8d569a83061c6e994830312361a1e4c0bb0cc619ac2d9921b09c614c41e44bad8b6216d422b97e296d71ce43409564806f012c087803695fb0424930410b8092042a01bc5b70b6a00dcc0142bb844e0aec9194ae3810a037c0514ac78106028a514c2bf26b9289e24580aa8023528c2ec80110851289602282171025288e0bb810900964c424fdc26f03a5269639e873b16c5219e71c8ded063e397a3fdc66d0cb660923f7c0471bc238c46b98e2f0066087425b943a807300e4adf47bb8876196c1a881af0b621c8429284571d1a1e2c659923f1ac11e2e30085ff035d0f266fa8349832e06646b542ad8092013416b41058da61fecc07403b8cb61c841a487b927ee00ec1a483c9020a398c70d85b118ce1cb43908c7b1b4617f471e92db12a24a84b1081cd055a607cb2742ad86924fdc15643c9869200ec5128a290cb61c841d787bb13f631ea082c3491cc600ec0828c7b06920f248e982d51b210f261a4803b0b6631bc2d88c6727ee1c9c39083c8820b0d2401d85b318de16c463393f70e4e1c8408283c98f16352c63c41058692219c37a85fd0b6200ec63387390d0249bc57e82d91446289c9fb8e6d1c7a37bc6ff92db1cf6086c0de895112aa4a848e185bd07ea11140a680e5102a21540fa82a3020a0f7a1a4c5b3007631bc2d88c67079217f44d283af0fde31ec34092db12a223ec1a482d90de635dc63a43498cda196c2d8803b18ce1fbc63d83c90bfa26941d792db12a24a84b1081cd06920a6c39c86810b7a101439081890a590d262d8803b18ce1fbc63d83c90bfa26941d792db12a24a84b1081cd0e7216cc6378a2927ee1cb43908b27158e4d8c92d8c75179e0d240c28e0e8fdf26941e4803b0b62319c2db91d3164e4cfc56387ef16d6377a3f7c3c923a600ec59389a50bfa16cc63785b118ce0b9463a87ef18f21d5ca678ae2958f1bcc6c849a580762894514865b0e42475463d964318720ed41f08e42879316cc01d8c6f0b62319c1e485ff0c0231d43fa8c78879300ec2d88c671cd62b1c63d91d3164e26941e48ded16d70744571c3d5179d0f268e985b10b6e49bc0f483c91a920f7a4d2d3f71c7200ec514872d0e42397c4d283e91c2a0d12563c03b0b62319c3408739158e0ebc96d8951254258842de81cd15c616c463393f70e5a1c846cc9183179d2b8e202866b0cb606247428d69095612346224105878e0f2c0824ac7807628945148e5f13f70ed4b218c38820b2c9c0e88bce807700ec9fb872725e200ec0828afd158e49bc9fb872d0e4238f46ff964f069e0d248308dac90cf4fdc2d885b3055a18dc6a042ad8e4e1c843c6403b820a2b1c16c8b6b075e0ab42d8886713f600ec1f8889b237a2eb41e58ae2975b4fdc9378de10b621fd437982f11c725be41e38e0b235e55a201dcac716d60414433836100752b8e6c88ae280771cb49fb803b0716388c3fa8ae31b22097c1e291de95fb16cc2db8227041127ee16c83af175a2eec96b8361078e2e12433c105055a4fdc2d885b310ce2e7c0868bb90fea4594a3d91be90cf04145b58ac7055a16c42d9872113f60f6443382ed15c618ec22c852495c737c43fb49fb958e041493793f72279219e16c83af07b20bc45d68bbb170a0d8496b410595fa27ec57183e1158e27ec1c5872d27ee041401d88670e4e16c42d987211c560f1c8ef8c1d182a1ce49b18c230fea1e32715cac7020a388e1e38e0b9d86309a6f8d3f722c927ee5b593f70bfa45946f8403b807627ea6fbc11f008e110c9d74df18bfa37c26facd9d034635ba6a4c66d0cc616cc6a4486796d60414614866d0cc62bf456385b3078e219c6a4d1ef2499219e5638b6b020a30a41e383d127ee60841f08d48820b2dac56393f70b6216dc18e8df5020a34ec66083cb03d2219c5bb410596d64fdc08291651be3368c331865b0fee1bf428c979a9b474fdc39386630cb61c843c586fb1a81041657e85fd15c6368c6fb8ac707960c74aac85fd0e760ebc9fb85b106c23784082980503a24e24b488d38820b0c74aac85fd0eda1cec3ca8307158e0ebc9fb85b107360f2c1b08df11b6637847188e0b16ca1a0496d8951129e4a8443c91bb0b7a0cac08292649c170d8439d831d06b61fd48ac4df7a7ee0d8471e410b807216dc2da8095021600b2571c6630cda0b3c5718e6a9beb0e2c6d1c36127ee0f847154afd855a2b1c6d18df5078e2bf42d88bad27ee16dc0f48867170937d66d183cb158d368e1568b6b177616c45d68739158e4fdc1ef8b9f1c560d845c296d907a22bf25b5cac707aa4fdc5b58e2b266e2b1a6c8d3c12c892dae56385b316d60d8460e4b6b8cb61c843dc91d30b620d841e78b6a95c716cc2db822b04112b1e5718ac71c852dae5f08b13182a593c96587ef1122308c47d950e958f4fdc7118b6b07c22b1c96c9642958f4fdc5638e2316d627ecb214ac78e5a388c2d98721158d2dae025804d1b452b8e9fb85b10cb62dac57192e513fe36447098ae70786) (q (ReplayFast.packedGroup 6 0x11f46ea80ef1b82087401e866b021602a46d785671b8e02140ad80a5240a208c6e1932f10a206f40fb8b530546153caf88dd68077376403f8dc1043a00cc024803d0cc619b432d85b30b6e37442268f671ba600ec6e291a30dfa0cfc07387e92b8a36740849261011a4aac14d8b672a8a16c432d85b5265e1144bc6841e8fd3039c024803d11a23754092850124c2122c0468d5680773d9c6e98dd11bb2012401e87270b6616dc2da87210576370c01d80e11aae023401681091b3a1fa46e3878f0ee20d3c635859d2b0a4cba3f4cf670092374401d80e11aae023403f8dc10576370c0de80ed1bb21134119921108a210ac6e7403b80fe370415d8dc3037a03b47b38dd3021637646e8844d043a00cc024803d0cda1cb42db85b50076355c046802d021236740a28f41069e37346e382bf0466056c566965f06020eac3f483e08077370c0228dd31bb237442268dc1043a00cc5128e8711ba00ec2728dc6807737642268dc1043a370c0228033144a205442a80a1037a19b4119921108a2373c99794a300760a8c566953705f528966e181bd1ba637640a88dc7046648442288dcf265e105c01dcdaf010a028433585b31baa159c2458ccb014a04bc0c8854f2c961fac41183af0fea00ec4288cdb238a528a03fc07f1ecd0cfe6e38dd90e4e1c843b8878f144901fe19f8dc71bb201fc39385b10b6e1c840858dd30f1e1dc4512941924de0642512c6630cb6468c37e81ae867f55ac7b3407f809200f42d885b508ae03bc20f833f045e01fcaae433f8b6615146e78443175a355c01785b10b6e371c5da825f239207a49078dc5063a370c06f826b1b960cfc6c38149023e20c45124bb58152371a511c0df231102a62d885b508ae107c23e8bad1aae1c846e98529021636bc04280a91046236c2724039806e00e46ed48cd904a2372414c2372421207e2d885b704be4cfc9554545899e486a01cd8310a8a166c2c280388f7716ccab092c0869719ac2d8865b0b6a1c841a54545b06216c432d85b508ae2eb420f968f0b2a42c201cc66b0b62196c2da872100720d2e20f8529030612a201ccd810376513406580810cb6198c22c86f9260a10ec03e806f0376530c01e85b10b6616dc7b38185025e590cab981e72ac60c0c7408d610f7650546a14037b06200dc01c983101760d2c6b443c99cf212dc739434b8e4214a4c188bad017600f451198310b6612bc90d884e807316cc257921b1b9e12dc6e885b10b6a115c20f847d175a355c13d88230e4214a446d8bad1aae03540178457007a16c42db812f1ba6110401c8d9d2b8a0514107854503ce1db46e09811043a376201cc125025602ec02583e7262100dec1885b10b6616d401b80391b9e486c228841f0a0616c42da8451083e013c390834b0a5248641e48dae869719ac32d84a8807360c42d885b50072115c5d6841f08fa0d2c6b180bb0e42207c6d2804b119a14a240fc27b104620cc0d1811d1b7205dc6c9434b8b6216d422b841f0b66140c90d4039807260c2061ccf7168e0eec6474039817635a201bc0bb306200dc6b580c3007235a2106c1831a81081e2728e7680731c842948159040e0d2c2d885b508ae107c23e827b103e20a4a2782a3175a108405d803d041a00e40bb8125025e4c4403687270e420e242cc87888073196c2d98e031c72608cbf6968f024a29c401c420db0720d2c2d885b508ae107c23e827b103e20a4a2782a31042208c06a802f008200f42db820d248a48cc09781e71bba204c6cc81431b51083602080bb00da083c4098d99028636a40848038840f0d2c2d885b508ae107c23e827b103e20a4a2782a31046208406a802f008202ec2d985b70552083469e82070452083c71c8d991cfd083639084430442204cbcb8bad007a16cc2db8d4b176a012c9888109041a362a5dacbad007a2ed40929311009a37ec0a28d9e9a9704f41f38177176b16cc2db8d8b1b0a081c11481431b1920ae09f8bb486972eb41a58d55034e16546b3434b8e424e1a061c42108b2030c06a80d906962eb46bb8d5a869716c42da8459083e02ec1a540c3884202ec39080c30106022c6a58bad270e3552061c0bb084236442d885b508b2107c23e80c3105620840528d4b0e4e16c42d987210b32144c31b935b0f19352e2d885b508b2107c1a5c6630cd613846b2866b0cda1cb42d885b70e424e2c0bc9405030e060c99f83ab0696393c6ca8d4b1bd136462d885b508b2107c15193fd1b2237e41548e0d046a19ac32d84a901e24e2c17d4d778b6216cc6bb4d918b6216d422c841f0a2636426ccc4412b2136462d884590e4e16cc390863726b616643c64d6b8b6216cc2da8dd108ae2eb420f8d5708fa00bc04180d5014a208c40f882901860a8c6b593fd1b860aa46e28d778dea46fa6b5cdd91ba6110c02087212b3a14a46e3956b1b820874ae290611b3900de6b580371ba935aec1880bb09d235a22b8cb4d07722caa01bc421017613a421f98310ae200dc6b4cd4103063d9a6a5c3251a932f4c5fe83bb1609350633585b10cb616d4254841f00de3d9c466c125007100de6d7803711993236366863a919b036c6ab808309165b8a01bc037109f1c9c29e45718cd6108433180bb09d213842b885b50b6211f4390841f0a5201bc01e884f26ae049401c8dca909f19ac0b085670cda1cb432d8721075e) (ReplayFast.packedGroup 6 0x4fca524da58e3a14f26d1c3032601367e8608aad03c5367634a94729b371d9429e44ed829e05343bb40bd88c213b405e84c09b33144c3f686bb0c324a7c11a8d99094a365e6cb85a49b33116420e863c9b2f060c293439384820eec1c987ac81e7523c97082350d221af4234971901e600dc936946905f5365626d84d50ce9364e0ab813b0a6652ba3e5c7cb125536461358ae29b1b4b349cd410b805e042a6c5cec71dca1dc47704d8987f610f42064815805e038440a4d87891609bc0554d85959e1a744c94d818eca14da6bfc7a306224f926bed2cd23ca1bd48bc4d7ba92a5224252829b0b9a55526bcc7430a5135debb385649ae71aa447d88c709d64e126b8c8f311061d641b197c306aa17f4b494d6f88c21aa425e4d6d8a3a115c2934d6b8eca4b7a483d2cd0e56230c4834d69860e0d8c6954d67a0a20fbc87f40b18d3e094c058829a9acb055cb1d875106fd244648894250ea258ea6b1c15507cd358612b82ce83cf0a5c14e81c103cd201e95391e1100d35768198f0b096e40c2205c68d0c56102a6add2cd009649ca1a3d2cd025e1d441a394c70c45356632c8669053d355e4a887b0996b32d4a3b4d558e765dda6a9c5fd2d51352e3b087eb2031352685f8eb504de41aa6a0c373223934f6123922e9a571cf49e745b58d0a16d267bc3af19b71cfc3f887bc991f41941378eae98331d448ec4bb5861251125d6c15100ad2d4e12391ca95fb07cc4214a2985ca46dcafa4a258eba0ed4b984a23a36e4a7249fc4e92fb1233635386d290cf1a9c934482b808620aa42ac6a724d2492cafa46218ec618843c44851877e4b6a427c7430fea1e2240fc363060e0ca23fdc6872e411fbe16c86628fd319ec3d847bb8d0e45c2393c1a703463e82390cf13034a3bb2336c71d0a5919ae7f0940b1f35198e34f829a8cb71da429d45b784225e4a2dac5a9111a216497d45b3a4b60edc964457186120ee4bbf44fb809a0124339866705ad133e2bd857d14d1132e13d84b72d8d0d2e077834a88a71da43f143c988a24f5a1a5c453099e14721a4c7510f0a0e0219fd3e10b150aee46b8540841b0afc064407f904220c403f4207878215ca093c43f1d0d04862218e86822b03b4514410b822a204a03fcdfd014900f623e8038807708dc9624039889613e49168540806f00dcc18803d0b6216cc2da87210072116420f8529213a04ac23e955902162eb40be80b5040e00ecc08863b23f6012c024803f009a1db4366807f024e048473b8deb1ce235f46fd843f006612dc27d4121927e36ec0cb8da682171c842948125025604ecc18803908b216c42da841f0cb619ac26584a880731c84294812b024a04ec01c40c3919a150201cd8310072115c265407f829e05046d44039806e60c433585b10cb616d43908039041a01fc06183491ada042c20f96190a51042e228884e8187081c84e891080ff00dc0d985a53062081c090820d079200e401e86630cd616c432d85b70b6a042c09e814f1b2e050403f8e771bd636a4084804b005a384401d978d08a21384738909d26ae12dc729964301860d2c0e88570821700dcc18820702420834093803928520aec08598351bb9042ec1882070242042c0208037036616942ce88131042067419f8db71b361f64488937707c10cfe9b387211b4e36ac1418d5302fa14a2085c03302160cfc0be8db0879300f433585b10b6a4e2c20f8f6700de04949ab87fb24c10836c188049007600e484e8e0680ff1fc4c158388807360c41038121007201fa103c07d00da00ea090c5b10b6e42740f3407f806e049c0909429306201fc6bf8d7d1ae635c41118771006648dc023803f1af2114401d407f9ece00dc09381212852010415d820700fe36f46df8db1044600cc74388dd09c901fea1480370242049c7b382bb040e01fc020817f02fa219c19f82231d0e23741f584e51ca5081e0208e2f1c6a38e46d98de1043a05f401988131aba20841414121829e0534718407f80823d9c01b81270e4e1c843c79429306200f4331866b0cda16c432d85b5057608340bf817d23aa0a7c84e84a9083e01bc2288e112362138419f812106960f2403f821d0d9a3a1c3dd88dd0fde12dc10347bb9c960fac716434b8cb61c848ea8be31a922ff45f9856b1cad04866f48de70242379219fc033005e356215dc199006d08360ce90611b35049e0728d7a824312dc6a4410b806200cc6c440399ece60c401c9061109d00ee01e85b10cb616d4390841f0a525e3409292608073012401e87270b62196c2d985b50e42486c22884d7083e14ec294978d15f900dec1885b3007200dc01d927d08a215141a540a9811a02540c9407f8b664b043dd878b0c16305a01dc037007260c47b38599041900dec188039006e35bc7b385b10b6a00ec22c841f009200f4335865b0b6e374c03f8dd10952112c074808d005a042409081271b3a4b14aac8145041e08dc11582351b82371c6e18dc500660d3c0de80e71e8101fe2da85b10076374c22c841f08fa16cc5d686f10a8a47d46bb8d570c76373c6e38dc5103e083c023844102a2288a01dc0490076115c077810b1ece5dd46e985b30a8a042c15d932f00fe37046ec87270b621c846e3878f0ee202a469581d1025e3062085c7210a522eb46ab8dc501be19b432d807f05364aac6ec85b30a8a16c42da8457083e))) (q (ReplayFast.packedGroup 6 0xb760598ac105ba0f544f142dd81662b0416e87370e7a2af4bf28aa085bb0ebc0598ac1006600c416e832f06124cf216ec0b3158221d48f083d7079e263ca72858a84eb00bc01a80311daa06247bc412390be09c2059c0b3131e1a2413a8a6f005e00cc09189511292217c8c286b715120b7413c855d048208f4382873b0b1626f4bc889e32e2e2b122aec6b71512048c4a8885f0166263c344827514de00bc0198279048208f42c589bd0daa1574b8b906915891b560918033129e21e401889e3065e0c1c50646b78246253c43c895110be02cc4c78689005e00cc70a82790482162cba389e3141a1ceca1e41238166263c8d781228b1f1074293455d878e04bc059898f006a00c42b58a4f078223047b8841d154102ce05982dd877e048e84e89e2816702cc52788c11542048c2c589691c5d02ce4b4855d0246162c4608aa10166278c39d827514de1a1c3d68951055e0b742b587b0816709440178033078a0c441c281e129ae3aac83b82350166494a091c27514de15744de86b7076a091c4608aa10b1e278c09187070e160e344488c571b9a293a091c3b511822a842ae89bd0b1e278c123827514de1adc4b488870e2e1b544a88dcd02451b564608aa112d21b52443c3b511822a842c789e312d21f1c4aa86d58f5a1a1c091c123149d163e1da803300621cec49483092ab5157601980310b1e162c1da86d513c61cec18488870ab91b562c7858b076a2304550824d0da9230634092db250e170a36ac9691c55163e4b4858f13c60f141889707158a1b543d8ce1b15111b5613a8a6f078a25a492e81dd149d163e019873b077e15744a78879287a28322aec3bf0e761eb496d980f0d0e2a8455c973d149d0b7601780352d0109d6017803505ba09d4527868723721b545444393855e355a13ac55d04ea2ae4282846905ba0e4c4c78689142a2a842e188f1129e1ec21c9c27528622ae216ec2dd0b1e293c343802f118200d41c98a8908c6124c45d88f10b862a8445c92a704ea2ae44b4892d06b2162c1dc89e28b8700cc01a87390b8524b63498969006e11fc9aa81610ab615ec3e08ac491830e4c544856b149e163eb0082dc87270b7413a8ab9006e49dcaa542758726293c13a855da3722a221c9c67b0d9a11a42ae858b1ca62a241c9898f0b1e0ee472789e28b1f00dc366855d0b16394c54487a10cf611a41c9898f295a26f45a98ac50b1e4cd21c9c02f00660eec120827910b2217c8f08951072605842b3455d806e1e8c61f89510aba23044de94ad2712263a460cc3f12be11a401b88c1131e495c3638ac5250a2832460cc3f12a21574c0797770cf6230442e88f11cad1576234867b006e1ce439d8aa113c61a5c9db8ddd131e26f42ae892d118130fe234803711f630fc39c8aa10d2e15746ee89bc987f23ec42f92a108d219ec01a80370066170c55086971bba26f4460898f240e1b1c5628c3f0cf6538446648c1805e00ccbbe455d8d5619ec39d89e30b464edc2fe975f131d0b761e0898e84eb1b34729858b0cf600bc01980350ad6118c24988b911820abc953886312a21ec476783af0e121cec2ae89e302c20c44b0a83ab131e08ec12b827505ba26f272bc033006a1e9c2e1932d1541394e55c867b1cae394c3e389550f61395e4b48033006a0ee41dd89e3131e395c527856b1e420d645504e53957219ec01780331ca626f472d898f048209e442f89510f634b6c3d88aa10ad64cb45274e5b957219ec01780351cb6293c36ac56b08c61ec436a84929cb700dca56879f263e2b1272bc3bb2c02263a729d2291419393e54496c92a9538564b483c30776278c70a858a9c970efc1da8bd09c8755fc192884b106a375a71ed2cd2c8538e6966981a9c6b4b34b74470da59a1c32718d2cd2fd1077696681dc9c5f4b34b764359a59a0d62716d2cd272538ae96692ce9c474b34b264413a59a104a70dd2cd2d89385696696c283b34b340ec4e11a59a47aa707d2cd2c39383696693a89c174b3492f4e03a59a49126ffd2cd2bd1048e9668122886b4b3421a45bba59a16ea6fed2cd23c937ee966940c8c474b343114df9a59a45f2461d2cd1185252e966894a9beb4b348ee4df1a59a49fa45ed2cd117937be9669204805b4b340164ded828a015a6f5c41f0a4d09a6765826920ed37a635d96f6813b027423d4de7a59a590c6ea4dc5af86371449c447fa59a1cac18c831704a24e4a105c20b08fe08ac3c84de5ad3e603a093c047024d0e4e344839280ff037403f4de18cf25ac26efc7592f55361e0708d869adf13ac6b74ddd8f464e822d9c2410b65376e34096049bb31ceca1745dd8e6617726dec7351b79375e09f94aa996f0f0465b420d81da08322f4c2110bd11f7e2c6865a8a3f1da43ef44678a3e119a5d3c6a7174d37563a892149ba71d44a6343458ea20d1248cc751123110ae221842a9ba31cdcbb040b38d1a02ca158c7990561373e18497dc9b9b1e54b6b49318e7a24c2444c7991111372e39b94d09b8f19fca814dc58e6e53ca6e1c73727b9370682590c68caf1cd432b4dbf8eaa534a6dec7552c1936ee39a961e824f03940934db9a37a46a418494bb0c920e3238dc74d083a103c0e6871b065d36de7eb8f51033a417a6d9c1991ded36c63b596d09b5f5d8c96e94ca9b5b0f3c2f84dab809e012c6cd4da98cb2197c2704da781fe) (q (ReplayFast.packedGroup 6 0x240a3d8c3ab294e1cb418c8e2c8f170ee46dc471784825f0444883908e1b05c438646b785ca0b6c5d046af809a06fc707462b84465fca2e7c031028e038c40245c38eba1d949798d6b06be17f41ab8131233916ce38c838e8a8738f4a2d450d84821a9c172974d2c5d11ae32c87da880704bc6bc43c5a5d255ecb8c43398e16603a048c09101710cbe1e2961504a20c449e3869903c23f1213cc0b72d424e2a0fac49d015e104a091c46b080500d601780351dae3aec3b88ed2800709e40918003065d016e3b297a6800b15ac9fa40038166000c00283390066016c2fe81f50c6618d4286875b0a865e444af84272542588452645438fea0ce42138965149214241c985a5037252ca286c339084e1f0453144278fea0e4cb4481b91b5652ca0fac0b30006001455288c1077e42744f3405b8166000c002805b154a1a042e188f7230a47dc93a8ad480b71fd46b54059a10241f42ec9062800b0ce40028a5312ca1fd42e7840b0c564bf41c987910836522c1179210800b1d0420e85a30d2e538ca9d85270c6225ac09594b3016a38c2001c0b3067219ec3a1800311ee25242e194772faa427494d89d0800702cc3668035005e00c400280030fd647dc02c935b08b23dec76c85430312433c0c190532255000e0018ab511820efc2864003a30a57d400185ff141100168c28339000a47dc2d18a632bea2802002c8f5067217f400180050fd6016c9529339266226c202dd3391401000e8c295f5000501663a187eb0ec21e32002d33914c5000e47a9185000a000c02d80590eb65e44b9688c9124e109c42b81f48abb00bc01982e504e10ce619c86a50d0e157445c856b055e2544bbb8463254e1c242ab857b0aea51dc45f892b0a1a1fac6a591f7267617f4b2d86d109d626d2286d09d13f10ce6343855d117623c42e1833907820efc2d9850c8d0b18ac1c245b38fea5f543158d6a8a1b25ac55289e706b2264a248ccf30b390cbe091874304f20cbc2484493845e0dfa248c0b3213a35e44ec812b0e760efc24887eb0fea2a6c545867b24f112464ec83bf0e7600cc2488a8b28ee253c43c943d140d12464ec83bf12ce0e4ca5a879106fe08bc460840b15050e4e28d9372865f46e4292921b0d6d0b761da918f12b646a48de87af0e1639d213ac3c71bcd048e13c81230e760e4a091c27905ba265c1e0832f15221a24059802f006649e456e82750ad6295c6cc81af301e0b94091895084eb09d43d9895125420abc2e1855d1556107452b432f84f20b744cb83c10d1202cc8dc8a7709221d6c93c975b0e161cec4ad89eb23525d1cc008a3a85bb09e405982dd065e12445484275806a09d48944491945e2b72197c0b304f20b7456e832f14ae1a7c05b896d04f202cc01780311b32124455586370f16230474d83bf025e27aa248c74d083a38c403d9634865f25b401780350d0e15ac231849311760abc47889510b862aac1ac89eb0e760efc3d942dd8eb60b74548832f077e0e4e84e89ea865f0cbc53b960114ae0ce6343856b07261572197c8c1155625b4bc8925d12b6295c1ac8e2f13d636e451d42dd8d5a1d6c4b68e1b14760ed48c7895b235246f44a381612a2109e6059850d04f20f5c4cb94db035e0b943a482dd15ba1f9c67287bd0e962aac1e789eb0f1616cc51d42dd865e384ca3983af079e27ac16e8a3a865f1a3c34a81af0e2e2aaa13cc2790fe24d84a6d835126521a746c2898912fe0cbc47b88ff230a22fc24889831a96268cafa897684f333dc93386850d161fc439f802f00665f943578aa5252e0ce4480886304f209041e78a32867300cc01a91a10b82279c2fe87890f220ce4a4546af805e00cc172827110ba216443088f1117e0cbc248918514d6352c55a95f514111a163f89361005e00cc5298cf705ca09c4994885d149a23c41974543805e00cc01a907b0a863b62286cad901661a14286899d006e1d942c2853b0d5e2b3c3fa924f109e4bcc31a8d648d5f00bc01982e50d5e216413883bd213a27ca357d1850d5d1c5e19794d52a1d14363428d4b15c202cc2868acf0b0a36042108717156217fc1978905124d1c5e2c28d8108421d9429d8d4b15c21d943a1875b12de00dc019803106b227cc6bc812b0e2e28fc18483b12842511c2fe88790f1e0d7c19347178e861e8cb1d432f8cf20cba286c96f0fea143434992b9296a1d0c3b2858525d614ea357cd4b24ea2b82342c6850e2e1d94357884f159d1abe38b80b314f617fc558874125461fac570888712be0abc248933914b91246017803508c219f427584908d0b29ec05987b1016629ec38b86850d5d221eafa8a1c8d0b1fd43428ab10e824a8a38bc0b314f617f438b87b195621a1650e868512be466c57087eb0f824cc456782b313851a160198035254224242e092a50cf21a0c34289c3159e29744ce86bf05e21fd430c47178bfa18ac357cacf143a29ec05987410d5e00bc15989c30e2e2b84afa942112be108415788fb24d21adc4ce8a950d32119499c8a5d0cfa13acb6f47178fd64cc2159c2df05651b56bd695b489b318ac26c46b78eca491a2aec02f006a118c2b58492865f00cc01a85ff0b810b761208309005e00cc01894e51122223c42f887904f20cbc38295d6816702cc56080350e920b742f891d5252e2a8434e868f131e2ae43f38cdb158a2af435382e52cc5) (ReplayFast.packedGroup 6 0x12d653984b9096a3d22529ce97096e3b6a527c21b043e41aa134cd491d5a09a2526c3ed07de439a47fc24711fd29261b48a28947f10440164a3b82ce457a506c59f0b3628260ae80f91b1916c612685b10d3219d2483c72d120d0cd63a8833491534bd49424547828a151a000c487088a038427c88d1119e22a441080012b51281e2e694652b41004640e88af0021270e07d86f508b6147215ec1bf057a013422c85cd241e09f445e95a68e4f066439342098046270a0e3c1c70411280609892e3032e067478149e786120c345e74549889615224f1c0ed296527662e694f493a3444c245910a89c311a436184e09387008418d422b809a08aca5949b5838607a24d1c50b0a0e52ca273c65f0cb2012402784e6931b03043e648fd9a5623f48d042ad8cc21964156497f8eba0d52014c02900560c6a4b4c14902a23e022a1cf8f033a3c121c5cc2b060e2f42159c2c7099219d2105c9d116a2270c5b1820b13462cea105c9d116a2082c5b282b324ea2d749b497eb168d0ace4e18b6312b646f484e8b09136a256c84e8b09131e05844e88b51048a0acc1c58b2d07360e8c1058b65131a150c5a3857708ca157c58e89c316c61cec4e88b5107162cb41058b65077e25fc4b48b608a871e8c2a149d187162cb40b8898e93875f84159838b165a263c1cd83a10f46082c5b28cff19b62d445b087550e6e0dccb15895d11e61d24a6d8b5f2d7e2d743b5892c931f082c4c78b630e920e2c59682b307ca095c1e783ab2bde26f639489b18a52149483089a5879214f24c7c7a5134a082c5b2898f0aea0acc58e890312c6470c4ad91bd12ba220c43c875d07162cb41f282a304ae4d4458483bf23b64b1c1b09477287a06dc1f88211115a47cc175498f84162d94a888b5107162cb44d88b3b0af6263c4ad8963237a470c58e93771612476c0d989bc934b2694bf0498f8416263c5b249bda13a16745848513136b51dc5af49b1aa222d444d1c20b16ca15ec424898f92062c724c5c73b077254621c5c38b0566082c1f049898eaa5f9a4c1d07521c60c8c7b749778bfa5f9a4b6c47708f200b2386c7490a490c4e18981e485672c741598b5f213a2c244b68b63134a25dc1058b65144a2cb484e8b09077e25fc3868b5092ff0efc183836104162d943ae897f12ba21e4441832b287a210c9f981bd0422075441b811c92ff082c5b292752f222d7483c8b4692ef25b45b1820b16ca2c7484e8b09134a289459683bf060e0d843ae8b610702438c714870d16a225dc93a979113062d724bbc20b16ca1e5c4ae897712651c361058b65131a1c340b88575239a57fc3438b3a92db0acc5af8b1d04162d944b68b2d02de499c5b0496d85665f7c5af42b3963a0acc5b1820b16ca1d74918895b237a51dcbf042b3856601c45b042b392da1b3458e820b16ca05bc59682b306d21db43ae923112b646f45b187f728ee579c87f8b09075e5ab4188928918e22bd24b6c20b16ca2c743ae923112ba23cc0b78b2d0566578c30a861727320da44b191c3110626244c5902116124fcc0a28057036e0ba41fb42b38e661cdc5b190211611082e15987e70fd61fb45b18b6116be4f34399820b12fe2d743ab860312da1a945968b1d06d2263ca8396772c621f5416c8af503da35824b6c96d163925fe10587c32476160c4bf8b5092db0acc3f58b610fda1f9c5b1896d129e23cc441873316be0c343ac83692bc60d54b5f85fd03da5aa45ae420b84162d4415987d90fd62d843e18b1d12fe263c5ae420b85661f9c5b187eb16c21ccc3f693cd16be1f6410587ad129247844a888fb0fa626342b1856523724cd423b8161168e2cec71a84eb16125c04a018af507b62cb2159c5870565264e0cb8fc0856753f41598b2d163a264c1b4830d271a2d745af8603246a4cc457a42b3963a0acc9918b4685674abc57a8993271a2d7415994fd16bd0ace30182b293274e345ae8b6124824cec9318b5f15ea2d1c58e82b30bfa47da4c7c7e70fda2d8c5af8733279a082c1b487ad232e5afa4bfc97f13074f445a3497f96ca25fc5b186c10ece15e423285870f8245ec5af93cd0fd61aa45b085370e66082c21087ad12a2255446391c3097a13a42ce81b32f422c724bfc7e70b0e4e321c6c30907620e3213ac4771c69082e1058b2d076a0ec45b18b090fce1d2a105c3af255a2bd413a8b6310221f9c1058b5084eb0b7c3558b1d0d9a0ebc9e683bf16121d4418882750eda1d641b487332a0e59dc2fe8b5d0ece1b04bff94272d5125b61da93cd2b31082e2c3938d16ba4c8c5a38af50f822d7c58e82fd0af20acc0f982df0c0642241058b6084eb2c245b0898d0ec209d24b4c95b237a1ccc3aa896916a2148438c895d11e621e484e896c92ef256c8de873312d22d44290871912ba23cc43c83af078e25b658483732fce4634af0832a92d326340b894b91bea2cec1d7919092cf113c4b2c22100ad24b601b872e8e7f3eb4afa40718fe24d8439f876505fe4ca403890610a4a4f5c29e492b80e60dfa482c73511e223cc2df8775039a0d7c1a2490186c61d643bb48ff8d562232240c6a704820b941d990950a1a5124490848091eb1d741da830d2c4a575c45fc94916d922ee3458e169173463c8d59402910f093c7ae4863846608bc14b4861afa2107a42bc02f01be3a1a3edc67d11f6120448947b3a30e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47842b444a7894e1bfa3d9c3610f653c3678693b29e230c341848bc29e1f1a041054f0da5ba468277bc6792a0d0b0e98182c2856b0ad416086749ce73c4477b8fd5033a3d3a393c1a71e1d1c867a28fcd0346403a19acc7104150b1619a833c840b0b1410245438e4e1c842a1819f1ce51cb690783d1069911fe396847e9bcb1a9c6f244cb887e132a0eec3d103b93bce7798f0c944f03845134cf780da33da393c1610e4d31c63408c709f1f053c2a445478882151a7c6c5792f09120633e84809f0f0ed4b114f858b125a9a7c0c13f28e1281e1188a06915b084445644d98fea13627bdc67d2dbd0a963a382a492331d5c48c4d7b8d3235ea085c0dd0215132e07084ca8ae31cec2b84acb8d4a2b2a711c76b1c4510d63d1843483b31a7c0ec4dff8ce637fa791d70d1f553bde0cf81a11ded19be8648f232045197632e866f0955359e6b390cc9ef3369c867439d8f460e727b8c69f1d5612aa7b7d6af0b7d3d9e59b810d164d3d7675990fa9e8300dc16582c709413c86918924b11993afe75f848b091a440278fc6590cc20b3a0efc1df1d613c4e17782ed29653b7606d80d51db93c261e183b719110c6e19e831b03920a62782c3a107c125b6116831288eb25b42b3409f88ea027a781c6790cfe082a189c31303d53a967818ea50336067c7c64f039fc63e7c0d2905a9dfb03bc9ae446b8f7a1efc38e846a94e705fc12c44bb992e0ec45fe44b5896a12ec5394ef987d24472777c0db01ce3c9a159c2b312b13b8e06f80e121a9359677190989ac319ec85b980e9aaf35946b04b5d96ba355a147c28f1f313bb6c0590429dd70b2449a4ee581ae037474b4ee3869e3f3a6c6cd8d20ad08160e28204829304fc0a48fc09dc311a4ada4b5d81c62d7276cced9031d3b6e34f829c9db3063405b83d89daf1964be24ed587d6445a761cf4b2026068c7e84de7857e492212cc2591bcd1356828936d201d131626a84c49c2f51340c64d999b32385c783819d1f21385e0cc81971df536ce70b8ff094033b0c5008db325c53b4e31494b29d4b405c0cb8fd4868740340cb8fca811f023c05c4313a41a0c4c1a14ea19d4a3a841f48ea29d8728047c64e6bac3639ea6e0cdc121f10a3e735819f032e3fba13fc28f04fd278e11a89e295bb0fbc75b42279ca62b720e3c227038d29365268adc923f197c48f4ebb8cb25d723bdc36118991de63bc87050ef53ace86483ef209934063538d0096a756ac5a94eb18e9a527a757c6c905a13ab61728b0f06d22bfa149c2e505be2ba208cc29302313aae32f96ce9a2b1b3468a860b18193a9e1dc858a9d3742a47f581a71e3d3a4e82390c307de43d2146c18d051a063a748c67b0cfe5f5a696c67b2a423a42659ccb32cce34b2748c73b301d39d60118e749cff42741c04db99b7239fa746c3eb223d3a1686583ef21f91a8601b95a70d413a0602280431f2536e60718db89cff36e407380df1d4d39ee012968a9cf30e843974e77ad52550c8fc452d8e4614b273ac02702e9128e33084a29ce706847754e539ca6439c1f690a495bb409456e90329c9f010c7274e718cf6182c6384e6d81ca035c7974e6b9f0e066c7d74e63832e067c8054e5f9f7e066c7c44e5b912e15ca72bd4930059394e1f583ef2169082610481749c9f011c0228fa69c7b47c40eb4e35809a089ca594e2b9e4e3fc40d18fb09c2f40ac0cb8fb09c2b3d14828819d1f9937de07080d51e9537d6018956e9b0b03946c24ded9d5e0fac7584ac79dbe2b1c7a54a6fab02028c0418f4693c701244f14015802a02e2335c66b14dd379e81590bf07d642b26e6cdcd22ce110c8aa4dcd889a10fc8ad437b8ea20dec3c74db99b7203740728eb29b733a8407090249aaf355c78480d51d4115b62a7856c8023110c0084d999fce3c540d18fa29acb36640ce8d649b333bbc0d08fae9b1b3d2c0ce8fd09b0b035c7a54b63825e2d8c9de4d65833e3c9259dc457167535867848f95035240a26abc0dd01ae3a4a36dc1b9037652ca36cc6db0c861b62082c67b0e6604126a4cf27205606747d84af385ca0b7c5794b3b81ea2cea21cc45907fa0f2430f843899ef01ac1c34cf38cba19bc2544c71a5b61ce4a164af985ca0b7c57c4af185ca0b7c5784c5785be2bba61fcb4109d62d2a12cc2d904b130c636296d097433f0480181a31e71096698683ed07d240ea04cc25901320b424c7c2e5131d2db621f915696cb013c22894b296c708bcb2c4b6184d602aa5afc0310442038c0a38df696bb036406f8e9096a700540ba4b51808637b25a3c2e505be25ca59dc0150b892cb67e3819f226d2c769e3841e9613065c7dc4121808e048257ac0ff2b252b761f4903e844b0b241124ad98d225c3a56ac34f141d2b162439596827311141fd8138958340e481483e920812af61448fdc95732ae455e82210426424255ecab92106085c8554ab9842a088c10f908a956b424c10990ac95630c84192906e9557127c05c45618cea15846484aa1a90a3622548c2232dc12a263b5853c95070db41ab81450eed29ee20a802c94ef118cb524a6f9f163f840ce8f008cd719ac0cc81971de91c9e3908727032e066c77c472194de1c9c3904a6f9dfa3e140d48fe494d730c40514a6382922062244ca6309123b8c2438ed889131224245914e94c7453476f848d22c5295e79384b721a1) (ReplayFast.packedGroup 6 0x1a4c12887b0a3eb0f847ce51e58e761ce45f351dfab5e4d4a565c421117d1eaebf88d468bbb1cccbbb894f11e6254447d867b0f56177456596732d7e011410984f523bd459616f83f6a0af15ec4a948bfa2ca1d5c82b4807900e22fa8efc15123f50b0e924803701da0b0a840c8fb2d75415e3529764a0a30da40d74f9b806e0c44a9a93b49cc741447cd8e632101413664c84eb19153f863aa877499f71d5467d4727a09a415c3938fe0a0af066c0d08f00a09b415c82650c78e46431a22ac45525e51b3e22686cea34f0ec48f244df8762477a263c4c709bd26d639189b4a2bf1bd48af4f9b83363e6a06ac0a101a9422e1da91a69f530ec47d4450d8766143223fc69308fd12663aa91f48127024c24c4e318d8a422a4a9c56b10924a6438284630e22254c2ab4a838eb22a0a3d8c7a30f612d462208b5084131a5c718411382260822526c2d914994806747850089fb08dc27e5175a8320652750d415286a50e236ac6cb0da92b7656e8ea09ecf3d9c5ba50799f965f6a7ddc68d0d2251bcaa987009f2f1e849004ab5a0f22ad27c4cffb032e3eea3f2cf890fca3c2c0d18f968fcb06640cb8ef08fbb1f743f250198ee245d2451c8a309fd3f0ec04902c9f3b40f47e1819720092db680c8cec947f11342258b6c8e5f28fc3978f9d206948ce14b9779053947ae01b91ea88ab4bb46b58d8108aa356a917c75529f61dda3c9c79308723602916c217024148a634d968ea3eb1d648fa521fac7a01f4a915219889621ca90ac0db23f53e5602a8f94894f186428986b9094e484633092c2894f1c0434984a72b9e0a6a24cc49907fd483e8f78528a41b402c2d146e18d221e8c237825d0dc1230ea4a84a911860eb274cc031005e3a62903c541245a13fa3bdc7550eba1dea8fac75718dd0a5614282950ce92be657c81aea3df1c7429d4fab81ce47ea7cac24d1f560a6a3bdc75b18d500d68f78f950ef5000e01a80028d9f1b3c2804faba7a6487c1664a3f829e28fa7adc6272ca93b4e3ae92512505189e3138ed28637485c18d4ab195623d6c18f8f64936b26d40e18faaa3a7474c8fa52058462078a8fdc44b00ad0a4e14996caa3eb094434e8ebb123e19d28f9d55f035d47be7ca8bfa925701d449541e78d3e079a8f5c4a10a4d47963aa837306125424a3f51df86c2520285ac2d92169240639b8900a3bb1e5c35a823d23291d069ca820a8c63102c68944198e8218c420c46298c521e3a7b7c6791edd476646a8500a3972be4a65898ea1b7119486d51c98d6e2cfa8e2c60306d259e43859234a3770da41f85181a3022f0c1b48c06a36317f475851ab85b608f413951a38a261a44254518186e646028cec5b711bd461e3998c270e76353a8c1c60b041525de4798976a303301c1b08c58a2fb492c1ca517b86d230aa8b8c68f0fe61ee2474c57711d145969b796bea2c753bc36b80a108be5aaa474c46511d1457ea008dfc9a6732cc699508b840218a4b2a47738e661dca474c8e92ff2422a8adc4e9091d05be5e6816f1849455e6b8888ea2a31b1410185faa29f07845d8513d82c24ffa894c4010139440639b94f89ae30c1c6b845d58d2e1752865c3612bd5431e394878c9d9b48dc766494586c225122eac41d0e9a17526b9c67d1ae542ee96d87ad0d12082a082c603020942de27486d8a16b02ec16650b185b24f4a855c7630e8253b2852c2572f01424635f82f1244d0f361e691d6a117553c94e4ac1a0b62b020e5c25b062e072a844c65f0cce1be2263c4c72fb54146828904ca0b7416c87683ef217542067cd8fe0a0f7490499d9490a0f3085410f908c81ab3b9406a8f1494c7087c06c8a6284ff09fc37782b505f50cce095812f06fd0c4e189833303d541d611781e2a0df58f4c1682350f1d16c62d8824d2a99402e317862d29653f2632f86670df93d0e7a1900b03463f22832c52708ae255a3dfc68f0f7d3e463488f90a09343dc82483ef2189418e15a83e2a0b70fb41f590a8a0af60648055051a0a2398e7318f8aa0a7198433486fc9f3706947cd4ded957a0a24011853e8a0b141481e4add9bda0fb456e5051832e3f22825d3b90059411e4af92a12f7925b63408739302509f613e896ca0230a244b64a3f828a05447cb472f829a05047dd424f8d3e247c80884ab04a6093c51f431b86361cba820c6cb0b611e0e3c1877d0e5d40fe2fe9420a063110c8a840878112021c489502981ea023a7cec1431f393c3e3448f0ea04b1cd480b5019991233a40b78c4284ab1ccc9c741fd84aa07f280bc755297a1dd2809d4f12aa61bf2806c73b26f13fbe39d8de49fd71a24a214fe7849e00b2282d66507d2408a140c50528b65c643348281244d3f963a193b89fc750049a64fdb81ea0242472c46511ca5e427ebc8e70abd3f5634992809f3f3e7ca014fcb8cbe199c37f4fc598ba04346514faf835e32ec0868c749f5b0d34bbd91ee9f571a5c2ea46e189521b8433a4fa98eaa0c24bdd918c9f4f3f54b6a9016955703d45554fa39f9e3f6c2ec8fa89cf70f249e5921a9caf39d473d810f1cad188e348978d0c453e267c48eff033a3f7a7d0cd232bfa349a0fec1fd05a13e7e447887925a53e663c5889b23b53e561b4837317813e4e6a78cc1021a31ea253c691094d0bd6024804f09bd0bce17982f529650bde17b82f929653e46a4486fc9e9f)) (q (ReplayFast.packedGroup 6 0x14cc29890d1249e3fc453781091c3e083c9b690ad156a088c52781bf21c2172c09d892d0f1a01ec2f2936f074208142b082c50cbe171c18996b502325d629b7c1b31acd4db6084936494df011c7bf81b31c3e054c0be817f1d6a00bc06e8a6f041e244412c524f8a6243447be90d91f2f1104aca4109821e3fc40cc8f271f2e134486a90d9089604247b080fd2b253e5e0878ff103323c9c0848f6101fa008486c80cb01de43547c1c44b2b25034e06980e50196134486a4f7f8282051c7d88f7da0c23d82708cc13180215ac5f34ac781221a34ae94a6f8882015a442cf7f1dd23e0c7be848b09951f466fb8ac71bee29ba2f7d0610329070e4428251079617bc0e183cb04a217bc948822d016e1f440dc86db1c223c4e20b84a48fa30f2c12885ef252208b405b87a32cfe04ac70884a5082e148c789859d0b4a1f449f64e2f863205a49aa488584a20f2c05b8e2f288108f60f982db047a221237fc6bf1c160bcc37f49b98a363e5a0d6c57b035926ce28497b680b7016c21387f5249e1d0c42783c912ca3602427c7430a4918d64db89c5138e26e492e89b2884f213c3198635084d213e9b687f50a2642248d1884f0306522a9b6c7f52d1111d60b88474a6d33c741a78efaa6c74274587535b8c0617fc6544fa5a03a3c6c0ce8fa486ef13b41bb83f2a6af1d545838749263d4cfe1e18d2a84e71a2497495fb04e54bde02592f68f271d943a1933f25fa494c9a990610f254d4e9b296daa67f418438f48e387ca238a99ec4c1118e595a99bc4f109de48da085c481021521c61f882eb8432038c175887128b928ee2fe890a8b6747840b385b314754afe8f09185076a15dca1551ff87ae082a806c739301d16d61d8879b04820b942da4e918cfe0b94152c85f11f60a9259cc67d2d75018630e92bf2a820182577c5f123ae082a4c0c0d701ca130213ac2e505be2bbc4d28b450d922c5c8ff8b29061a4cdc59c971f04ea0fb43f3951116863a44be98161201909d617289a5168a4cdc59c858d04ea1e060b0856484eb0b944d28b45266e2ce48ff8b290ed22c5c4c084df160609d43c0533785ca26945a282df15de4cc417291ff1652059c58b830d134a2d143f387eb16863a445a087332a2d47fe17289a5168a0b7cb668aee967f0c241d886a7167d269617289a51652427458183b106121a9c58b8b3f86c2589439f8ed3113247fa4d2c2e50f461b3499b83cf162e2cfc4ae888311e64cf4be987650eba4fcc09892fd0be22694853533d968236b46dd820aa66f0b943668b43213a2c0ca3b8949230a2cfa756c3731d594cbe1f283a882171a9c33f83b30482143417293a31b8e0fc436b83f5043611340a6810aa63f0c241d8944710f21cdc1b9979ca623113c30448378eba1cec18383bf06c24c34988938925b61eb4321918f1da625744b1813510f2220c8e1943d0656210c8ed8219037a075441b95f2a6231d744a7894912aa220c8c291c327e6240c0cf91daa61b0d841df873b28ea0fc4321951f11350ce68d491bd067215a2982c191031e55ec8308a00a5fb1d9473ec7431259399e73387d91cf94bd65a482db17454bc63718674a5d71cec8d783c328114ba634487aca5c70734a1e8c38911b1aa444652e197ce120460a52dfac1630d296cc64d16ad4b3e82881aaa5931cdc1b9922e854b371c0e682a4a453196434a87b72ffe596260fc5032f6e4b242818585100606ec0dc92cf2d1e48a460f80c900424b643fb876925bb04ec29d52d982764bb2967c803030e060cabd95ef1af23e143fb52cd877e31c2964c58507894b1e1e0938905ca4a3a961d1cb07e93f9e0b3908a994b47340b58ca504a7094c7f352c18936125433a52b9a4220b42271c6bd09c508a61149646a55f1d44b0b52ad8d1a402c37c52ab877e2efa94fc3bf07822c1a94dc3bf17c94a1e3448687167111fe23f93eca50b0f1c9da5281876a0efc5ed40c786ca085c4bf409f815a031c04f51c98eb25e0a62bd2710b152ea61e58b4495e72bcc5d4433f8bfa180c19f46b78d6e315c8e4468b99520da461746838d061a2c1054bab97560b7c68f4f97a14a495a25fc1a1097d11566b592f3046e115201bc0371f2d49fe01b96fe863700dc18d4295806e0a52370c0370dc109fe01b827e862700dc1895063806e418a140c03705011e0e01b87829fb700dc7ed4fd5806e3f5213ec03704f9395e01b8e56856b00dc15a4aab806e2aaa1cec03707390b1601b82c4856700dc15944c5806e131208cc0370231158601b8560813300dc04c42bd806e0af2048c0370121244601b8910894300dc2504d95806e36526eec0371bb949f601b93aca17b00dc85e446d806e11b293bc0372c75324601b8c909c5b00dc7165273806e51a2937c037292549b601b9726a4cb00dc9ef5263806e580a291c0370a45498601b945a9bab00dc6ea525f806e51aa269c03709a5495e01b9530a4a700dca575251806e521a24fc037093d256601b8958925f00dc4975217806e485a33ac0370ce9492633d97d8967f2cfcafa8b16998b33148cd8c40a48f10847c64807876a201a922c0e523f5490633086690df139e601b879f0fa639e27e2cfc51a4948f635f97a29b27084c8fd48d391a64fe24b2c0370b0a1d949798d6b1b2610e621c853c91eb23d4b4e46098eea25943bb43758eae0dd43048774a46b) (q (ReplayFast.packedGroup 6 0x740f1828907da002a08cc04b1df605040278f49009a3c74035806d006608440908f47043a08147748e430232097c41a8b3b024e3d2a102c04b1df605f4102421d809a3c74108803300963bec0a0804f1e92014c772822500ae3d32090c04d1e3a08440258efb0282013c7a48053087a048474b8ee504de46240e9c48d1ea104860908ee9037b01fc79c806d066504860268f1d00963bec0278f4900d601a4036806f1c86097c00a847d1b4d00260278f49009a3c740258efb00d601a4036806f025e3ba40048ee501c6361400581bd1e32390c12f8b3b024200520dec04f1e92012c77d806b003201b41448abd1676048623e8da71e8d002618e804b1df604bc7748dd7106a22ac4128831006205040d983af009e3d240268f1d003a014c9168f5502423c640de88130426002c10e8f4703a6013478e82130016013c7a4801d00da0794a0c825f1d2e1f440048f4c843b17348ba41bd809e08947a44121863a012c77d812f1dd2375c41a884b006205040278f49009a3c74035806d00a608440de89fb03ae049c7438e970b723d2c21e949d1e8d01fe026804b1df64da4090821d00fe3ba2112c4411e9908760978121009a012c9b489cc82430074036831d043a3c640f1812105220a2479f83e900150486036831d003a087478c81e3009a012c9b48f1d042a3bec0a1804f1e92014c74b802f044a3ba47c08321107e3cfc143800b01be215c090843d1eaa56cc7a34225863a3a5c036801d043a3c640f1825f009a012c9b48efb02863d441128f1502ee3c1c0d281031ea604dc41e8821144e16547a54225844a0fac79f4225863a01b400e821d1e32078c1af82872a8d08760258efb06460c7c7748f3f030a05fc78a8205832e3c1a06ac301001501fea078f808013083c220800904263ce4005845b01f6356c57a8efa8013110410a805301aa3c540a3802f102620b44108e87106a52c440c8df500fe3c64004831d08fa08c4051825f140e07ac7a381d38b7236220acc6e504fd04661928dd6821301149a540f18882564a074c15b0925034e0a795f680730a5c75d891f0b61002e01c90d90296002c7b0403980724362005c00b20c23ec201cc00b1f6200e47be40ab88b608aa01cc0d30156002c7d8804b00722834870844f2b2a4d9c7f840398b2a435422580392b2a3fc201cc59521aa00e42c280f0815742b405594831fe203a406940f190a63bba074c11f064205ec85f403980163ec486e85950a62161486a885314ae00e424581188157034c85680ab1d6a20e447084e521c220d4425800b1f620554078810901d2116c701822b041e08c4846906b008a0c8cac6958703a616e4867825f093a574a084c83911c20422055c83911c2139444b88351096209407480ab0213017c2a040aba1c2116c86e80a100163ec4055902b02aa165407c8e03021208ac86f82311fe242342a7906b0ada55d42b783232b1a12341378c708213116c0aa80f91c0608ac118908d20d60c8c0e9817b04d103a641c88e10a564352005c0d301d208147b0800b1dc60872005c0e90212437486c859b040a3d8400590cf21aa112c0ac8ff1044a434413281831d6a00bc04284cb014a3c9c4118827009203ac46d95c511aa151c10785010c2e4b14870426589160872112c0e9021243742cd90d50262089471584d70a2e5d4c75a80812b79089607490d921aa112c0a280c2801743542258145026210242a0800b07f638ac46c90d10a2e208475a8ee32b5108760c18eb4840b04247f8810301d243547c190d8821304240bb8f608213437407490d5040a3c9c09f80ff0211081607490d502f2214c75a84af02ee3b8c7b0813f01fe0814868843f21ba081e24584f92de6046a102c0e910a6135c2cd41098232517c14140e98b2a437c86c8109219e111c074411982f23ad2084c59521be436470f810907fa04647b081a515ea3fc422790e12932133493781a9080e3c9a08cc1090b2a04c408c978b0a890466793817703463fc2084c59521be4364868844101d32bd47b081a502ee3fc2069d02b015703a475a8533036604246d98d4906263ec40cf90df2b864354102809501a6010c8668f7f1c3a386408c817f02b6437485f848b040e083c10e80ab11ba04bc1c4876d1f1e4362103c817231223b4103411982324372055c825116a02ac27c8501014a099435480892c4d087610e821720d60894846411982123ec47b080ff01d23ad4299835f036635240cf90df1b66570c86a8205012a034c70e8e19032a0ebc1f8889f091601fcaf988cf106a13e428088250d52289c052867f010d03a60848fb1033e437c0d98d49219a36cc70f80e92b9a55ec0be958f2b120b241638f6121a242342b0821120d60464047847d09423de22b0c1091f6206cc6d98d4902fa3d8407f819f21be570c86a8205012a034c02197148a6706cc0848db304b214cc0c08eb48a6704247d8819f21be06cc6a48db304b243340bf8f6101fe437485695c321aa081404a80d300863dfc2459715156a0dbc77594592b590c4e018802f1ec205f475a420588964362084c1b30212437c0d0819b1e4e3fc4866810f26ca29cc0879365036609641cd8bd91cd6158c4f68527266a4c0c03b88608213436429890d1249e3fc45378f610062081422080471efe042402b420581ca037406b90d51d6a555c7934109a1b2) (ReplayFast.packedGroup 6 0xb9436682a70fce30941e083fb180e15ac5f6849d07ea06cc158c53305622fea299c58926250ac63f38c2507820c845ee83fb180e07fc4f884650af20ac44918921048a46f4432980f27de1c245c0855f0d92241c89e42b187f6301c2bc86a905ca1f9c61283c10cfe12741fa81b703660fc40a6832117ba27ac4f781ff13e206f49cf86d7089a13a499b8df50b3a5e3473387d912960ac48908f75170205fc9ff449d913e226c47d91bd25b630442d1932d0bfa4e7c5fd42a78fee0c841538bdc876f22444af942a8643127461283fb180e0edc1908bec876f127461287e7184e1fcc1db81ae8a570f5c612449d876a1272258c3fb180e15ac1438bec89530584843449d87f6301c3268167184e1fb40d7867b100e15ac5f68287161e247421ed33918210a46232829087f727c41fd8c250afe383ca858bed0d0e10f461387ed035e46e42b1856517f6117c0b081710d522f741da849d0e621c1c39c85290e2e30440bf817d161e076cb50449d876a12c49bc443d8afe10f48e38bdc887b0fec61291b917f654440b084098afa422a1fdc7f319fe2f740d78811184e0d0c5f683b789020f5c58743438f860edc3fb834306422c3c47c8c06876f0edca858c06876f1fcc6128513050e2c3c1e083b725b63044b8d83c1076e4b6c60889f1016a483420e8b2e876f25248c2857b04fd0d0e3e181ff035e1fdc189832117ba33fc6034321850e2c3c0ff87f30fce06bc613831322e62f72189c6a70cfe0b941209095076614344909162850f0f5c61289f103862f74b008bfb016e0c4c61387f7257e144c4a484a5050e10746084313ac022fec23289f103862f743f681af0af20a461da81670b6625249f3980f11261c247eb428793e2070cbb58bdc84ff240c5e5426f8a7247bcbd9852484d33fcc0d28fb284cb0f8483087d30a7508968308538843b57bc2f8841e842301ec96e4205a0c214a20dec21f04461b4a0a0c1411b5a05043a483cf2bde26f47f641418e92149420282ff022e161c2c285750f3a05049b093192ba21a6c20e85930b2e0ebc0de821107ae427409281892f1a5254254948908be418410287530ed6340410e810d044a36bc98f8bc4844b04344f38c671ece2f3c6e88c6e843b087469c8f670b6a309a10ec7c512be194cbe08b0f167e2c8a108c5850b0e05049b087490a4a10740de93610e92149498c841d0b0e165c2c9869b2ba245c417f85850f3a427409281892f1a5254a44906107c208143b5858b0c6e4d6c1a1904e840b0f8449695432c72034433541bd8e9214942029171035e08141eb821c82831d242c391710b0a15d40de8141042206ba10ec74922e232ec6498ca7166242747868bda84231d248b88205197632146498a3714660f5c84e93b30eaa1acc5988bdb12be25744b183bd0e6e0dcc46388f32386405c9178a23017a0ddc4b34205821a06aa0dec7490a4a1e743f8896482830bfc08b85870b0a15d4a888141037a081410885752ec6258c8e1895b2352257c47d885f213a539424089d300b908460a087490a4a10146d78aef075e0f5c84e864d26ad08162ba95110b0a161c17f81170e92149420281bd2ec6257443c895f11f636bc102874915de0ebc2ba976312c6470c4ae88f312be23ec46387550d4e0f5c84e8b2b12f22ca44bd8b01017a35bc1ca873706e65f9c22183770c11081617f81170e921e7433f82e52ce6162c3b5892d060a074c84e81e197a60e545e841d38e6e0ef49a241bd8e9206f464c904d19160f5c84e86a9166e2f841de8dcb195a22ec34a8925222a30e20dec1bd07ae42745ad9749181506f60e981bd07ae42745a28bf106e609d495e41d387ae42745a7974917fd06f62ba83d7213a06f458983090e6e0ec41b985b32ed106f635485750482118c0b383b314ee1c5438b41418282342465f8d2519d6118435483d7213a059c33e8b75184e090418483b711de29da0a0c6a7028232546438c9f07ae2ccc172917d2c5105060de8141199d06f60a083d709022d5a0a0c749213a19341d791d5076207fa090c755263d042e9d8876924a501fe1c090fa80bb1a9c0859268802b1c74292400980da01fc79c80091e7e00540278f4900963bec07f80f11e9900565668ee8801306f41da81bd0242002478a805d03063ba40268f1d00963bec00f806f0782390c78c8141037a0f0409080091e2a01740c18ee902f2013c7a4804b1df601ac034806d00de00544be847d26a2369c85282571e8e002c5a38b3b242226520dec0091e2a01740c18ee900963bec090874b02f2013c7a4806b00d201b403781bd04be005423e8da71e8e2cec0e98a4126a242949088257262e002a0e9c3b3037b002478a805d03063ba40258efb02421d2c0268f1d003e01bc72189a11e3205060f080b71bd504860048f1500ba060c774807f1e72013478e804b1df601ac0908e4309263c62090c0091e2a01740c18ee9075e01fc79c806b00d20074036806f04be41d400a8f19263a0c941e089f680bb06f474b807f1e72013478e804b1df601ac774805d1e32427424941198d9a320a02ec26f1c85014e2dc8aa10235002600481191e32048474b8ee5005e4b942dc806d003a078c12f804b1df605040268f1d00a601747a385cd1eaa3d3410b8ba480bb013c7a48225005e014c1fd8d89105a204c0e9805c8243002408c8f1900da)))) (q (q (ReplayFast.packedGroup 6 0x1abc4c84635a5ee165c2ba804f009a24dc31a8793104a17f432087f30d7218742fd8729102e1d4c41e8ab7002a427420292cd13fd20f639986b3146a405c4ae895b06e60da48de8a0b139a4b6c34083af1209205e5738a2115661acc1b490248c834bdc2cb85750c6a1e4c41285fd126e01ac034804f009a01b403787f70c8236742f88aad1b5a0e241d78303107a17ec40b8753260208ec41f89ff139a172c3598369144520febf3893b127246a48c2838d146a291a41ed2f70b2e01a403685750c6a24dc3fb8793104a01bc3208aad060601ac6ce83891b5a1b1440bc3df1d26205c416c37306d2273240bc04f0092205a412c93700d601a4027804d009201b4aea85f90bee5dbc1c383010e3a19643fb91d5079e0f7c7499049208a3a143b88817a1e612dc7954793926e013c0268adf0d661e4c56d87f3035e1f442fc85f714361c7432c93a528e6266cb0581fe8fa306bc036806f0bfa19045568dad133628f43e5d0951242219a3c9c9370f4a1fdc3c6c6b91b6118d649b804f009a1fc43fa85e50ec617ec2fc86590cce1a8c2fe861f0c6a2b9c56b89c7213a32d44ff463580d201b418084af0f1a1e4c4df89ad137621546ed8973135e4e2c92a86348f274a4c4af895b254223ec8de90b3142e2aa43ae8ddb0e72588496d8a392e5207341d7960f13291e365698ab31442271433c875d05be3c823c1c9e50d5f0f44357478180d6013c024804b00da0c741b983891f723edc25b8ef08e2f013c0258a8915911abe00f806f025e59fc9588b1d0a4d194e0bb89568bcb1d8c618452d8d2a1d1c00e806d07ae58cc10ec3d7003a007c03783d51b3a04bc10e852d287d172e4ba82e513d1171e0d983f481ab1b34034806d05460b7c06a45b58d663faa2d8d0610b1b522c29485270a6e1d341e4456f8b36167c0bb90648ac715f42bc8d268ac31d54a8a85348a8f59f472f819f032e3ffa108c0c1042115161b4836103fd14ce1f8928d232114ae3f3938c8a1731ac5e58b232c92318a25fc1171af112c68e28c1a893b1cdc39a846da13a304a21ed2bd17990fee57c838f85fa002a177d4771ae2253a153d7510b0600e43f587ed2372159499a856302c2197c22f8667054e341c6748cbd035e13ac33e86a903fe0c2463b952d0bda137c448888f055e23ec43c8883072a5aec17385fd05de34cc6a1874d2ee21d7c3028f7b039a4fcca4b832685df19f447d96bb0bfa231c27586a90ece5c146b98421097d0a9e2c193350aca46e43f687a105de2f7c65c8c97191230dc3ac82a70bfa182c3018cab0b161d343b3925f1ced0bbe2c1961b0ac6199c2b28161266a46e43f687eb00724964a9683fb0ece0e3c448888f11f6220c21e82ef1f3e313c6218c73039a1aa46f0867d09d622ecb5d8c6523622c9221ecc2117fa2fbc5e6867d2d761d6463443fba4b20fec6108bfd17de2f3460d867d0bda180c840889087f75ff41fd8c4f188631cc6368603054d0fee39b85ed09be223c0d988790b3a0cac08b906485df0c248ab838e854f19f4bf395052d750996a338782807300e43b480390b065d442b186670fc628bc132853685430a8401cc3e100710a861da83bf139e163471c97512a4a28bc13282a6842332c43e581e18d52118427584c080ff1e4c97640558afa1acc060933c807301fc1df83b5007246e45e9403980fe0efc1da980700722de44e782ee80730ed41df8ea1075e09348dc803917a6464c35993b30422257c33d88fb0542078416c82cd00aa0a642bf86ae85434e9c80a971280ff01fc15083b108625f1c75083af095e15f401c91930422549c4af88fb2a164b9c5f7866721620e52150c07f07f610c45c1843d17fa46d40b082a1179910f61fd8b8313ee10c4177c57f05dd0fee1d8807e85df383c01182ee80ff01fc66042ef895e0fea03fcbdf237201fc64b40398f42513401c82ef26864c0c2b34433b00e609a218d80718510fee068978680ff15f43e183e1186e0d843ae919b12ba220c9f98131269215fc03f43218d260bc4bc781bf05310ac67258bee84cb10c4a85961b04ca255a153c76722a20f7213fd061032508469408c2083ff08440b98c2503fe0d420b9c27f180e0a9c61382b10afe05ca158c57d23722fea0b9c27f180e05cc5ee878121150a9e13f8c0704225d4213fc27f17da15ac3438173100e2f7213fc17317ba0ed41538c27056216cc4a4827e856308442bc932317f50a9e0b98bdd050f0ed4326427fa5b610f2108c9f1054e2c3c1908bdd03862fb4108827f0a5508461538b0f07ae309461382a7161e0c845ee83fb180e0a1c7178bed056215d42bc8bfb0ed2084429d94e720c210cc4ab42b1854e2c3c1908bdd079612c412887a303fe0ac49aa966d07524ac498287d70fb2418493f8fa685630a9c587832117ba0f2c1fd8c071c5e27c40b0816d1d0630443a68e7926fa54fc53d90a6854f0a9c0d782b1054e06bc84f846d17da09fe1fd8c070af6212413f446d854e06bc1a182b18fda309a153c2b1054e1b3412f846d0fce30941e082e5093a0bf485c449d86425b345ee446d85621b340ff8e130fed0ac61908bdd079e1b343fb82a7075e3094172849d03660ac415383af06422f741e78c250d9a1fdc172849d0366504c4a888fb0f4607fc5f697c917f616242c894e70b3a0e64285846c893b4a3ca0942a78cfe) (q (ReplayFast.packedGroup 6 0x98c02c4343896e176484d421d843a508218fc6012fee087625b9166820f004c02d8137020e2b6a006c05b002600340f7cadb03de04de0278049026e00220f7c3691441003600994ff00b6003455f873303de0da450741ef8d1a1acc024800900d601a40279017043a17f438086f910161afc1c28f3c801b016c00980490012013c0068107026f33dc10e4107a526256c8de805b00260d7c08389c12122266c2da91af147a53640ff400d8d1a4a4c4ae88f312be242402d801300920024034806d0e6607bc09b800d05460c7c17d85fd00160aa491041378d66405c2fe831e801b004c983875b0d1a53fc2dc80490012012c18f85fd28421dcc91084b702a23f44bf3834f068641fcae7914d001a22946c4400d90762074006813686875634a2a85e8863f01a4027804d00da1c047009089056a0bea0f7d29312ba23cc02d801300920024035804f00da07bc2fe8385071220b410ed10d096e441a0f7c01321221ccc3ad80490012012c3ba9421244212dc7e8834f135a041e00980490182002205fc7c314f229fc9fd895f12ba256c950890911e646f405f8a6d29fe29c40838cb7130a42444db92a51409041ea7f8a710d1a17f43809089009e01342fe8e0114fe2854525884914d2495483140bf8eaa013c02692db017e17f4300976f14e102fe1d787330eea58841af831f039a53144eb401ba13a276a009cdab00360f4c00981af0fe62b6a009d2f70b0a006c1e980bf0686004c1b48a210fe6285a05fca7f0fe629d2009c4ad25ee15d410e886912ba23cc18e801b07a615c46d5895f121225843ad85970a5a249c46487750ef2108c21287090e1617840a7854111b220c408f814f0a8223842eb806b007e01b40db8057042607bc00983870092012c036806f1e6e3c8c379863e802706740cc80bf020e004a2f0c06b009e012403683871ab914b625692f71b56165c035806d070e013c0268049009635747d2852d0bb23eda2b8c96f0fe625aa1a1c3d300364bdc256821d1b5615d4434895d11e61d6c2cb806b009e0124036834314fe27dc1c483732fce1e046ae852d809e0134024804b1f4a06742ec8f2c8687175c00e806d0fe627a41b9935906862aa21e9c01b25ee12b410e8dab0aea21a44ae88f312be23ec3ad83d30c064274296804f00965f9c4338da5274a25d2296c60310d2257447989f72f8628821e9cadb0a5a0f4c6ce899b2a1e2aba296c6cd0bae007403681ff0a5a2abc1a1c695068514b6027804b2c92266c6d293a486871d1c3a9401b843a36ac3d287c31c124bdc256821d1b5615d4434895b237a46a42cb801b0032007400f83430b0a178453c87330afe15c47678cb727d2292c4c28a2b2672427405b83cb04a251021a1c21d25ee12b4296925d0aea21a44ad8dab237a17e452d909d26720d0c4288aae8bf34bdc256821d0a5a119492e92f7095a08742ba886912be4a8431a909d0bf118d66d5806b00da0c741c4873325ee12b410e8dab0aea21a44ae88f310f2257c46386ad0eb6165c027803f00920dd41df83732fce1e048c68d5d0c0e05144c08057105600cc19845f9809e012c4ea8da50a4a107420289e10c021a049b8452d9b56165c296857f0ae317e42ba886912b646f4356875b0f8601ac034801b00320124025806d00de32dc4c3863502ea28b433593830ae20f8c54296b913b518d64ad91bd196e261c1e58635065e0c4448c8a868c6b01ac024804b00da0e244ed83bf06e63f0a2fcc57f152514b62bf8a8e89c3199c9c5421d9b564bdc25684e10bae17e42c38ad715ce0f5c10e852d135227fcb248ab68bf34bdc2c387a525ee1fdc270c5970fe61fb43fa8ae715be01ac0278049009601b46d2909d0a520e244ff83bf06e63f0c0bf87e4895b4bdc31a84ad0fda1c5c3fa87f30aea013c02686412ede1ae430e85fd0bf61c742708a7914fe281439989032836578a270c01f00de21ac7ec44ad8c6a4bdc2ba84ad0fd61fc427085f90c83161453845f9809e01342f287630bf617e436185fd14ea29fc4db90b32496549a270c04f009a2a0456486c3269d12b631a92f70c8224dc2568585150112b697b804f009a1abc2568a7915b606bc36186a70fa217da256c04f009a006c00c801d003e0124036806f0eaa13842f08ad30b0236a43618a8f28e617ec2fb84ad2c5627a450b871d0be21e4c4ae44e18eaa15d4027804d00925d8c4ae88f30f06138453f869b2d6e275cbf385fd0c1617e45368a050e3a17c43c9c3af22291e0e2ba976312be23ec00e806d0b0a29fc525867d0f0617f43058a6d1b3a367a3c1c04d00922334433965b05b226148fe89b68d5f24dc95946418aea013c0248a7115762afc2c48da915921d54bb1895d11e619049598ac28c831e4ca3997e713c918d697b86350b0e15d456486b30c822afc3f887f515862aec33d909d13ca0efc39d87030eba283a320cac90b2e15d451a895b237a1abc320879315861ccc9c489910f0615d451a895b237a0efc96d91911546168c52847938eda007403687f31576182c55186950e8e36743a9caad2c6519062ba8a3512ba23cc4af88fb0eaa165cbf389e50c822b0c3f996b728e62aec52886772d7519062ba8a3512ba23cc3aa97e713ca256c8de86408d5f15d451a895b237a257447987550eda165c036806f0bfa18fcbf387f313ca2b0c320c7332712) (ReplayFast.packedGroup 6 0x87600486da8413002450641fb8012268a0fac00903e907ce00487b08077002401d41e38012241a0eec009068d07660048d7c82b300244144143801252d209bc0090411041e00481dc81ab002471640c18012104a05fc0091c3502ce00481d8814f00241ac406f80123832036c0091c1501ae0048dfe80d300242dd404f801237f2026c0092589012e0048dfa809300244a5403f801237c2016c0091179007e004802c803b0024a59401baa425662006c67914f9002600680090092012c97b85930b2a366200cc69b0625004e0bf852880134bdc00c8171001a16542c980090f8601240258012803301ac034806d00de2d4c00d800d0b2616543d1806b00d2006400f8049009601b403785850a3a11ec70a805b13720e6c1c38258803701b4035806f00d22d4c027800d009636942c985950f4600243e1806b009201b484e8dab0a4a14a41c48495093605fc12c8e15056a0f92004c009001a164c97b400980d201340368009126e006c3e096f5007e0c0400e83c70166029c5698abb142e26fc4ca81f307820b6c84240b38f825bd400e83c700d201b401f8301001a01ac03792912c2a14742c48d4b09ce0e1c9778258814f01a40368301028500763e096f5007e006c49b806d00d60dfc0348301009a029c00e8abb142e27a44df875f077e0d8418386b103e608f484783cb13290076036806b06fe050c06a83cb135626b41df801c814f01345698a2113ee0d844e280c105be420a01fc3db026d0076026804b1f8e425c1a790f08037006caed806900da0c0c00e804f009a01242c487e1298211ac757928a803b006c006806900de467c28e401b9022339449b879f001a01a400c801f00da01bc28485130d76499c34787bf0fba11ec33a863d02b23472004c01b0092012c004801d1fa6067482c401d80920024006804b0b2a3f4c0d4916e8037003400e851314ce006c2ca92f68037006c2cf8049009615fc54f856b1b6d007600d800d09d22b5c84e89ff0e7625c4027804d007e012c06a83bf28ee271c4a788f3003a1db42f28ac90d4a358469682e9044217f43029237028a3e8a00ec9ff15be0dccb5f871680372b9c16a826315ad004e1f08e14801b004c00681fb03c601a4027804d009201b400e80a700360c0c156800b168e269436a80b28037004c00681fb003a029c0f1801b14ce02fc54f909d0ad627fc1df9477226a25241e591e129d6291a05fc04f00920874540857f0969006e00981fb001a078c00e80a7003642744ea947712924614afa8a028037004c00681fb003a029c0f180bf05ea08742ba89532a4e256c8de9477003502fe009800d03f600740f180a70167427405989d7106e2812059c01f0092012c03784eb017e194c76140a7814e078c06a80490012013c02682632bb62714530867d01660b648fe86d5158629fc93a84eb12be455447d83432d7502ce35380b314fe0e54490918525062882053c1e300d2006400f806d00de0c0c05c82ad00160b944d289a12652107c244401d802600340fd81e300d201b400e80a70606002c172919f1341029e009800d03f6078c00e826308fa0124004825f2bb658049d380b727162a6453f831f08be15dc08380a7104e4ecc0d1889712b609142b9855a84c70ab4aed8ae6803b004c00681fb03c603540248009009e007413189c71dc20aac5408107055a097c05b824d063e427420e8df7010629ac0ce9441110a061482a42ad80d201b418189a905ca002a131c263002600340fd81e32a160f4c1c1857d213a0ab21e9c01d2c0202dc26794952a4e42744ad9441237a0ebca3b900d13c10e0e034804f009201b4181800b168e0b947708984863f013c0248a531dbd0ab6034806d0606002c2e583bf1fdd0aae034806d094a128cb3080b71b45098e00e909d083a488c2ea421d8b020bd20f1c21d15a601a4027804d003a012403680090e96576c99489e9060626540f18aa90016074416d907d20fe26fc25b86d514e9087610e80b314e908760248ad7009e12d42ba8dab035e28d44ad91bd196e26544ad91bd2352013c02484b50aea00742bf8a8f10924fa452a8a39016e525484e9339079651020fdc04f0096161c29c41ef879e336a0a1cb47001504de27d82ad24d900360068013227e013c89d843f0092002406d804b1f9a04dc3669141028a481a083c0490012013c0258106826f0034009804f009201640044107aeae3f3a02cd13f096e44ea006c00d0aea4bda006c0130166003402c82d514fd0166006801300b601640f740c1958627140f98a20801b016c00680b30f822a0456f80130092002402680c1017e271c0d986bf21224ae44d482d9196e0f0494740bf8092013c82a8009009636340ce84b71f9d003600680b38b0a0bd2006c01305aa003202cc01305a9003602d801300920024026804b017e4a4c4af895b001a04dc0838059016612dc7e8909b069e2882059c04f009a012c6b28a2080b346f4950801300da01bc02c80b30f1a18f2059c6b30f2e013c026804b1b9a5dbc0598aa30b521a0431581431fa22b5484d414380920024027804d007e012c06d84b709663f3c84c8d650706050c15581fa80b31ccc484879700260124004804f009a01b403785d70c7a0c7c10e834322aa12cc13180592175098e00980490012424406089ba80b3013c026801d00da3c3c0f2820b0e9e))) (q (ReplayFast.packedGroup 6 0x38c0338213044208646f98e5d1bc606fc1649332808b00ec6d080430b5e16b40c181771abe36d404281030ff100ee728803b1c8e1d3c2239549081900ee01d8e4d1ca2112c02290611ca2363caca8db4808b41846c7803100ca381401d8e4d01ce1d3c6b193671b923884728821f089609f446f88dd109a229c0938e870ede186c72480451bc639746f981bf2b9500ee728845700ca381406c8dc9007603d40ab80aa81eb418400e83e701ea062a08fc3fd099a5264ae585eb038a4c2433a40ab87de388201dc20f00f201d406c8dc908ae019470285af0b5a0f9c09d90611b6a008407e8d8f015600c4710803b1bde39746f9844f008a047c2e78d7501161fe206cc45700ca38143a785af0b5a05547018d6301f2083c6da93b120c2008407e8d8f006202ac710803b1bde39746f9844f008a047c6ba80d90116469208fc5af080e10ac72440ab9b1e00842d585a9023e397411880ab1bc637cc191946d05460aa40648d74823f363c6da861b121e20c4a414065841a115c08f8e2100ca37240aa8e03009e083c1168e5d1bc6394430d890f23e21dbc3c04065841a047c71080651ca1047e119877880cb083422b815300ca09f4227811f1cb909f63a78540823f0d7c6c7820d1aa216bc2d484411c92047ca2b8de2823f0ff426685cd2b42125413e4065841a115c0a98d8f1aa2237c42688a70c36397402786f5023e0194220876f1c92378c1fe84cd2b425694960411f8366047a0a9c0fb0e9e054c16a804f1c4239747288771089e234c30d420d8f0638843c68e4d1ca2112c830811f9ca237243a785ad0b5608342a088df11ae229c45783e70c3610a403c8e5d1c92398429886f31c823964ab681a11ae9001e01885412b26236446e800710623a1c1b7811e841b37246da818b033239046ba808d04191e3672880f702aa1e0c7108e4d0e9e16bc2d5844b0f1a38d400e8df3041e08d411680451cba378c30d8033121a23ac4538067103a205406d81f71abe35d415195788f1b112c2d685ab08b2114472e8e490c36243445784288f0735440ab823312211e068308d8e8ef3115c07d8d5a8edf16bc2d4832303ad1d4e11a804c8c3716ac2d487710446113c30d440d8b5a16a4206474f8e9e363c0a58e508e9f41846d081451ca11c760c18d5e8e2f05dc6da46ffa1f606a479546e19e861b840d381a51de91b8678081a91f1515be2b78cb68db71a9c3548d0a8dab149490d853c8d874ecc91297388d771cdc1b98dbe88670efcbf39197232110c621984308d631e64232888c8d5f060c255469b82ce4de2347c3612dcd194e400957c8c830f2cb08463f804a1b8420f463d863224b231ac75d128918ae2348ddc8c4f09740b683a88c470f245444605879259749bf45f985de253cb99858a8bd35a5c50041738e761ccc84e81728bcb11f42f0c7690b0e175e2d8853a8b97160c2c690610fbd16ee05a801c8adf21b49fd43518ad6445a112c56f173a08945cf82ff8b0e537a112c2250ade536c5ce4225844a15bc5ce82ff12be16ea17fc3511732162c30188fb10ce172a112c76b044a0d445cc87550ade2e743ce85bb12be257495088fb10f223cc17f8749022e5ef44968b95060a4ce42f88b8f075e0cdc33e96bb16f246341b9876f065516ee11283510eaa5d6a112cb91044a16069e8858a844b2e445cc856f173a0bfc8dc8b930b0a1a9c1a887550af61f144af89092f121084112456f86a2175c5cc85811216180c3058b950bfa2e5c3d2876d0f861fdc99c8b8f24ba2e4c2bf85651cd615ba2c0c5d717320d443998b9f0b76161ca738421117e162c5c382ef0b01175e2eb8b9506a21f045cf87550bc22e448dc8b930af658ac4248c1f171d17863408351173e1d5439986b3213a2de42ecc3bf2701175e99c8b8f0f822e7c2ec8b9124ba2e4cbda868706a21d5439985e127021e9401c83c10bad17863e08b9f06a21ccc2fe861d0b1655c45c345d98bb246e45c945d98f822e7cb9b858b26722e3c34383510e6615ac93d45d7870a2bb22ddc35106d22e1a2dac6cd05ca0e3a1a8cb9b0b6a0f8c1a885b5173e16ec5ce805b172215f4949895b237a2e64a3b85808b970f5c5764351a9b61fc41a88b990d3a2bb417e94dc8b7716142da83e3173e16ec3d08e690af62e4a2ddc7650b6a2e7c3a192fd1b024bb49c8842124a64d4c81f858a8b6b16d46a58b908b6b1fac2578587109e539c9c6921a8b0342745bc45718b161cdcb5f455b9a2a07fa1f4cd572bda0fa47794557ad2a0642296c7110aad13ee90b925f0315139e16c9712899f0ae414c42b381de0aca25ac1b70c1112ce0e6834d1aa658821ddc6a70f95073e39a875507620c241b991a71f52581c5da9509095a053c44c8939039e0fc4bf380e30c2221ca139c3bb048209ca19cc3b5067112b618483b1302e373a083c1070011126e35c8625040248e2244c89700cd041635283b5020911fe225844f22a511d6334866101de2562235c415003d10963a8904683870b7c00540098012070a211c00908e9104e00486fe87a7002465242538012094a1c4c00925590e0e004847e86b3002491a4347801228221a1c0091eb50c7e00488c28607002431342f78012483217ac00922bd0bce004900a85ab0024bba42b58012412a127c009049d0ab60048e568557002417942638012188a11ec00905ed) (q (ReplayFast.packedGroup 6 0x42745e283470416041c0d88c2e868f1cec1e18de4867746e4a8881612d8230bc2048c48866f0eb40c083a486474e2c05b8eaa86431b74373867481df1e8c26480ef24e606fa0f2c1e5255d0c565ba82db17710256ae18095080e14e2094c37d02524ed217dc22d282d0b5607d950c859b182c77b42b3877e001a154c33b01d10a86a66937084cb0e0488b42298b6209ba0aecf2b21f6069c7fa40ff859a5734167408b80ea08a2023c25101160eac0238183256103e60ae8492811705e40234053806a15e48c04047808e014c0ae8863213a0dfa029c0530b39011e029859d04a2022c02382972a3a03e43be826481f35b6c6bc81770755022e2cd8053808e03fc04580530b321e42029c2972a3a094476d9759011603e443191ed02ba0eac00e817700a5022e07f80470f46022c134d6db25f9022e14b88630116065207fc0472a3a0a5c118845b04a25d6431d876301fe167c132c2310f46375413240ff88b608c410e404781fe522c02340ff84d20944bac80ff0fee0acc0238729075605dc12c4047856609a414b82512eb203fc75d951d05aa0aa417d834d28a218dc3fb82a1008d0bee159949a85530944bac8ebb2a3a0a5c15494511baa0d32154c2b304a25d64a8e82fb29360aa217dc26901fe0944bac951d057a34ca16ac2512eb2547414b8ebb05664ed41a694510c6e09a407f82d50fee0a8400342d5852e547475d82512eb20acc9da834d28a209a407f8d3305520af61df87f7000d0aee8768fb303523ca2159c25110c609a4bac80ff0fee4efc2cf42698ed209a2154c55b23e50a8677c800a8523218c1c3426984a20a5ca8e8269075609f429d42858a8a4aaca96427d9ac617ba134c3190622519c03c92dc84c709a4876424f864a2dfa11cc6ff1f6908ce75083df1e75016602c8f4484430f1c18894d916c64efc2ce421f80920eaa10dc5ff1e41085697e83371af1083611a83932d120bec10e80b708b25ee2103c3d91d42001a0e2c1e9047106fe06786bd12b1062e2dc84b282af1e6c47f41558af20a420a9c6bf0641052e0a5854082a31e8c7cd414f884e129a09cc0b7049d047e18a82628187136c06140a98e9a02a2041c07d010501963308064823b1cdc40f410b8f4a0a82081c79f021503fe3d191d281eb110423f40ed8ce211d2073c7a30c7902ce059800881b31e6c88040d78e3e47aa061c0ed098902a620d82f323a1021687f91410ee24522041c74d0836571c2e940819562260a02fd117203245b2029c5071ad901462c3865a809f1b341a54007a262001c7e380471ee603fc09f8e652b26046c2258447089e1104040882f225e44ac89c912d293220ec2668f81023e425c1a7912721e20acc1a38eec808f011c0288047009e44bc0038fc7034a165489b404fa262112c0038fc7028a014c8049135009e3b2c24580e10186566a029c177008d01460bb9008809f060c023c0472086001c7e385a500a2570c0274051800e3bb2027c1972011011e8218b2d000f011c003859e808f011c6b19008808f001c89a91372262011c8308f72808f045ca4188390b1a225c23e856c800f001c023804f1d960384081404f8a6244b4027912b000e035c87880f5030640247b99131226a05445628102809f001c06b90f101ea011c0c190091ee60404898804f217e520c41c88e102aa165489780db09ca3cfc89c845913c5013e7b9805100be298c0738f3f225e02a42689752808f44c4003804f1d96060c07a90091ee6040406b90f102a214c489680470882206410f821b010642fc83b912b00a64042027c04f0a6244b2027c0d7023a03d4804808501ae43c40038155043e088c04190bf22720364027912e823b44c42208047005e2eb487841038b2a44ba07acd63000d036609c912a8157097c2da4083a1e2086c0419076800f035c8308531225a410c05590f11ee644c42209043029e001a06bc0d726ce402206bd0611ee644c42988f97225902ae07280dd01ae44bc76595571e7d020e8788e65042a087c1119097217e020c89c408b86764caa041d7cf1ba60af2040c441088e44b41fe912a80cb19a41428090808b0884071882a8077011406c8d8f0156372401d8d5f02f2022c6da403b81b2363c02280ab1b9203e401d8da101fe03d4021874f0b5e16b42d5811d0ca620bc0408083115e35d420380650195036602280d90e2e011401d8da1032e37240d285951cb103d60228031005e363c6af818301b302ac6e44045808a3942045c03b1b42010c3a785af020600c42d68653011635d408d882f115e02042d581a51cb25d4c28b8065895e10b47244045807636840328dc9008a03fc08187171b1d01160328dc901ea3934225803b1b42010c2d785ad02a636d40228d7504fa235c3fc808301b1011672680651b92054c6da80451b1e1d3c0bc88531abe12bc72a80e10896081a0a9c0451b1e049e2259594808b03d4225874f008a0aea07ac031005e1c746c740d982f2357a032ce4d089601946c7803b15ea3682032ce4d007636840cb8db51caa05f46af803b1b4239040cb8db5033a35d408a8e05033e0394225874f0e1e192c3288707005e122c03283ef11aa22dc47084f90d9e03642a484c30eea23cc46240d98b5a16ac21440ab807636840cb819d033e36d46ba95c31cb1019601d8da100861d3c0cb819d1b6a35d472081151c0a) (ReplayFast.packedGroup 6 0x2cc439983c1196e253c2f2887911e63214af185fd0b46329c6b48bdb0ea20d1a0b2c0270fda1f9c3f58165197a30d40d7909d02e607fc2a2947721960efc4a78955044a21e48e185e5049a50f41f88c87039a5b920b2c0270fda1f9c3cf8165186e06ac14886c90bca30ac9288733213a02dc5de83bf06e651dc4a8894f12aa4a8447991c32d7e0fc42c582d91d56062c99c81b085230894b91909d177905960b28193abf2172a0b2c0270fda0b341b4816503260a3e2f28c8483271fac3f68027193a1e7c34f9601192615e40c9858721f61f5c156805083bb43b43ec90e2832702dc1c083d12aee0a420b2c7eb0fda009c16687e7197232741a4856b190a02dc0b28381025e0f440c94165804e1fb41668c9d0fce32e41a4856b190a5804649857906d202dc12f879f051e43ec3eb83dd24a211bc0b28bdb07a207720b2c56b190a1e543ac8369077e0594180428f8f3e165c3ec87d5051e41840f24165a1f63ffc7628e3707ba05942a882a310de37121a4c7eb0fda009c1b482cd0fce32e464e87330f2a1d641a4909d25020e04509940721f238cc4a787d91266155488943498fd639fc7fe42cda13a009c3f382cd0e661cdc5ef42cd804e1f9c166834b06921794644434b8bca2f421a4c3690bf251da166c0270fce58043ac8369059a014499c90611956149c33c860b05df101415042cd85de24ec8de9477301e0ebc5e9867b0d3e1d641b486a9059a02dc16c82df27aa0892177c3691b765afc99c8bd705de162a1a3c20500a10ceea3b894923c20e34124864f07621cec33d830926f260044aa91c3129e21e41b992d307e20fcc1958219036651742ce883509d2212c00d860b03a90c061b992d707e2329c44e89770b450b36a8382cd0bfa168c5eb428f831e024c0c641f597b23cea076ca270916396c41340938312024c293401b8cf6006a029c35f075e0fac28240418822007a013c05103ea010401387ed0fd603b41f3859100f201ccb6685872a4a1da418087e30cd24f0c0298eb281db161c830802701da4ac41d640ed8c8e07d4013859d01da1c9a0fac0270b2e0a3c0fa424f878e05dc19d40418082165c013824f051f4ec46b181110ed24fc41d6424f808207d6013859708a61f3c29d4041808207d42c3824f20c257b2127c24f004e161c0fa80410fda57b40878591068e5b341474347879659fc248813a851f009c2c391c70fce1fb40fa804105fa19bc57993170cde37047ae856b0af21adc7c28af125e9093e0fa8041004e08868178ff503323caa0fac5872d9a009c0fa859d01da4c94363973a83eb009cb668591126907967fa967b205d010602087eb0701010602083c7025e30620d0cf2b033a3ed2020c3110ea247e43f6802700821fac74593c30cc20e7c12d812f02d20c4494281952cea477c117808f26be07d40f240c980e60f9a020d1b3004f1f641ed8221004e010423987eb07020324830818d2af6040e0818eff1ffe06847ef410382063c2c0cd8f34820706640d3903881931fac1c085468083009c11083db0fb201041e58191031e55ec830854280830d7ca6c87eb0fce54b4013822107b61f5c3ec87ed0f3e16742b29181008241840c6818f0732127c2d8404185fa3a942a1828f0ad64c9428186b6804f0f6c0dd8027019200849d88050804f009c02887d90b61009e0dd81b90b3206cc11083db0fa61f5c3ec87ed0fce1fac083967100a24ec48308103004e044429b87310ea20d2402083af030e1294202921b049e4b3ca96980f12a2255495091c3026e4b0a127c4a50ea21cc417e8e9b262e2be412781ab267242ec4a78d710525093e2028731301e25449509339239501063a88731020e0bf4b38952f03260eac050823b094610145b2820f00823a6c98b8af326723c3c0f48347069615e4b4290ed1ed6093c838434b96925acc5d14347868e2bc2020c40505fa4b3c8c0952d006a014c33d8969083a0d1c7af8f2521a6435c018804124290d1e4c791cb0b521ac447b433b8622603215bcfff1e6a068c7df42959e66444c0d48fbc844308846b187d30fb214ea110c79f0fb20f6c1cd833b0fda1f5c0b683a3052a0adc17e81710fce39cc6ab8af304424c5c2b586b684431fb41ed82950f3e1f643eb816d07460e6c15b87eb06760d1c110812f093e06521a3c2fd07020fa219dcefd0b390ade13e8aab0b390a561cd817107b61f5c059909d0fb21f9c3f5859d1dfa16c477983811ce657b48c0952d0ad60a12049c093052907beabd82b7289a0bc493094328023004440241b1836231840f7833b18cd07be0d887c118c106c60d88c670b0e06c463381ef0fd64cec2cf8b8903760b7c83d800a83df06c46338c6303de3194399909d178a51dc1b9894f129223cc8f096bf18be1d9caf58b89279230bca01816102ce159462941ef98c606c463386cd0fce14ac3a58c5f0c6e2f141c086031a8106c60d883d7041642740f78c2f0902006461e41ef868e258c8e1895b237a2f14a3b8c6503de0f5c631820b06e60b941de83f0868f0d1c0d8c1b118c90d1e0f78cff18c6314c3aa962a86770cec629857b29b631941a38c3d24ba2124624886927a2317a19dc33b29b631921a3c3470af6542c6294347868e314cb7d95112d82082c0b0920b185d0d1e2138c63068e15bc1054347820e3f9c61741b18676314c2bd8953187a))))) (q (q (q (ReplayFast.packedGroup 6 0x5cb44ae88f312be231c2f897e70bfa5c444418b21108607b493895c900a22d242108f8d16a90a4e2f8820b0eaa2c841b4941d16ce0a4c58682a50bfa5f9c49c918510fe463c42186b303da49c45a442a586d250745b38755054a25748c786b327c22d22152c369283a2d9c44197bf10850a4e5988b210be2082c1b4941d1afe2d9a13ec7f30032051400d810d164105161eb81210be2006410587f1028a04842f880190416109429a412187aa0482100d5710b1504861eb80190f6a080400d810d02422bfa100c0190fe609f41e7820084fb0f3c3db87b5075e0064149827d2bea25741b98dbd222a47fa149c3d7162909f61eb8b0084030f5c5984145a97e3ab46de401984fa0f3c84e87f30be200643aa87f107020a4c1008637054a0dcc1de90ef03560c1c1538aa7154a34a435692750c0e51d40768ed312ba0b8c0a288f30c110a9e18383bd06e623f4202870c854b2f246078c1706d25072149c7350e6e303a100c7f300321fc41c0801b04020a4c1b983bd2e690a4e12f82fd17920a4c1b4833a84031d243f995d10fe2475432c85f10ed614941e48605040217ea13ec019054a097c3f987f118660da413e85b9283a162c153830f07022f6c50983bd2e96074447e822520da101436280152ffd0c3e3f98019054e1d448ea82a518660da413e941d0b16097c3f8812f2562522c91442a7854a1fcc00c8c3304fa1edca3983af06d22f6c6b4887510f2461443f889d12065a6c8e4427d854a1fcc00c8c330eaa329c34a87470be20ebc13e8bdb222a257448185df2c56327213ec2a50fe600646ce8ca680331fcc00d87f1054e0da4524960b1b7a0ebc2f8827d213a006213ec369068e0a8c5248cff06d20b94afa896323860fdc353895f11f65cbc072867f0eaa3c8430186150c2e256c122895d1106231c6de960b04be42740da85fd075e17c413e8c0d13ba277c2bd830f00ce065c0ce88b708ce10a49f0981d17e90d1e172825f05fa0c041c0833b87ca428a180c3e520410a9e17282a50a6a52fc4b181b123861a542f883af07e20dcc6d6947317790a9600d810d04820a9c35382e50a6a52fc4af81b1054a17c2153c01b021a1fcc0d541d783ae09c200ccbd700324b82152c67f075e0a9213fd1b70f9109f61d785f104fa0ef460081ff0c16301213ecb5523062d5a066d4332122489c35e80cc83ef158c678857b1a15077600d87f683ab140cbdb419b84fa09fa0c9d7d1024a1d340c5c01f082a14920b2d0e7096e4392049d7ef1a99014602881650afe542c2cc91b92c3616c404941658afe05942ce857f1ac61592028c1650afe01442b24165a37215fc13741059f6a40bc0cf90fa81db0da491740938afe5e2c29c90670b3901466b1859e807718dc3b39450804f1acc474401b8fd61f9c3f6802702ca006c0d781ab00760c34028909d026230841538ddf1a3e22040b3955080771d641b4830d0e66540444083570262014200dc7e7004e05940cd909d0076024c5e689c913961ccc1da867b2b32253c4aa88f3238603b45e386a50eae180c082837500360ddc3b982e923f503b684e80ed03262f0a076c15527a22f02049c3b10e6e0dcc18480930cf656644a8894f254221e419581170a4e1014a6581b10e9a0d1a049c30906e61cdc1d882a718b6059ca018891111e4a8443c832b022e149c20294cb2fa206c201dc19b02ca1f9c1b4818b03ee5c0c39b809300761b2436081d4807705940cd8027007607dc049845307ba093439b83b1061a01442f081310d3e02dc6ef8881110621dc44e868e812705940fb83b10fce4274013819b03160a9c1b487eb070200ec12f879f0aea164c3ec85890faa077487a90f9012603b475c41f7a13a161c3f3802702ca066c0c582a718121fac01d816706d20e043cf81f70d9201442f0869f2c020ab45fe85791ffd07de1ee8b83247612c20eacbaf1596539a0cdc7eb0fce009c0b2803b033619ec1da825f213a05cc0ff830903aa1a6c18041d586120ed4c07894923c215a44aa91c3129e220c43c895125421514a1e88090bda476c19583f10492045ca2e82e70a4e20bc41a8405103a212c0cb81d506a622cc0fb4301876a31642c18d76833731dc3cf909d2a5a07fc15395df1a462edc0b386c9049a137c0d9858700a217842ce90612582149a01dc165004e1f9c3f5803b2846066c63b8b7325960b948f0889907e24274a9642cd8d525cba0cdc1650fd61f9c013803b28460b34186867b060242740b9936307020f642a293791f32066c0ee430182e65b62166cb23213a05cc0ff96eb301d00ee01d818b076a1cccc07894923c20b342ba85830b662c6cc00909d1e210b36166824103160ed4399980f1292478419d918b072205842b2909d17850b360c5833b0523427457f418b876a1cccc078955238625248f0894f11065ea201dc79b03162c9418683690eb242742c383811d420f641538b1121d643b401d8b590e6e153c2a691e283175a64172909d2a5a10f20b2c7eb0fce1fb4013816503160a4465e8c35166642740ff85450e760d6a148c7eb0fce1fb4013816503160a4484e80270fce30dc3ac83690fd61fb40b2818b166a0b941c08ea107b20a9c5ef81dd21d60fc4712803b19421cdc183854d11410a463998051068e41843a8874d0a4e3a8414884051ce10a46345835b0415062e0d78cb91866) (q (ReplayFast.packedGroup 6 0x1e14187925f067a1dfc497430f8aca03a42cb818e86031134227903085ff3d1406d913e85bb165c02342238036161c3e0979f26464e3432c866729ce486c0dd859b0a4e1abc909421786121e544ae895b126646f4a6441d78ed2006c2c3920283ab088c10b8fa4835b11940d68841108a09144b1855f0e225e4202ec019164a075c0288b1b213a2bfc1df81d5163215ac58b933903620a4402e8b2685231accadb962883ab006459281d700a22c6c84e8aff0e7615ac58b93391e1e07549e8801b163e2c9c3ad86ad0bb1075e00c8b2500ba2c9c0eb8b210cf6014458d906916324f4458f875b052225248c2857b25310a4600c8b2503ae0a4459041d780ba2c9c0eb86ad0d662c7c9e88b1883af006402e8b27164a014402d8b1b16461ccc3aa81d7162e3b3c4a491850af61f120ebc01900ba2c9c02d8b230eaa2c940288b1b03ae1a4416e8b150c560bfc58c41d7803201745938b2503ae2c642c2805b27a22c8c58f873324f61a1c1e28b1683af075c57542ff803201745938b2520d249747879339162d075e00c8b2500ba2c9c9d9857d12b646f40eb82ff162a0ebc1df8aff00de4ddc2548b1a80bb006c998801b0f820172148cd5505210bfea099395280e4fd43f4820b16462c5ca718b20854f4274103405d9642017457541438d7e050c15586fa840f006410342a1af72144c6cb405588c201520fec6bf055607f2149c16d26a909de2a281b084e323ec85b827684874274605423fa4b606c211bc22d28cd014e282966500a60fbc857421ba5e20a72043c087041507669798d6b046e0cca0ebc3b5235246f42b4870b0f5d070e3ad821a810f075c172867f0d4e06c4b0595f50eba257c4ae895b1e42217c47d8883237a5cbc22684f503b20f04af380870fd21574514870b047e122c1b3836506ba070a0ebc1b103b2029633f82e50eba3c8435395f512be23ecb97844d12c6470c4ae888310be582c1e095e7010e157451483f50e16090c11f836706ca03941ae8813104247c405281d683b306c4b05801908d9021e172867f0d4e1e5c42a8a292bea1d741b3895f12ba4e0442f88fb11061c1c385855d2c5e5cbc1ae80e10fb6021c0e7ca912919070e4098e3d04e106f60d0902e829b073c30586ba8147445c886848b1d8d006617f801880e3446c801854f222d00660388019252e1d24c0a85a480e31d2429480190f7a06142cf87b90d3a45c498c80710b0a487a038c019014601c498c91710f7a0f3c0c2859f029a0f846b3414daac6559c2c2851c828b3b1c88b848d2209050675f91092205028e00c874a80bb0bf40e140198fe2006c3f9801901463ebc3a48529028a028c00d801907ae2cdc02e909d17c2372c65685f105ca1cdc1b987f1022e06140bf81410b3a13a40a681cd218213f40ec9668829b0ef4198887b10be23ec6e3864f2e5d05160a2801b00321fc405183d71ecd051602e801b021a427400c82e52e822f3a06ec40509d2532ca6a86d88147017400c87f3003642741e78e130cee57bc3a48dad07ae03745b88aef16261cd4305837301462c9a06ec0dd184634d41b983bd18ea0c1c090d1e911f9037606e87371b9606c4b168d2f0a4a081431140ddac7e30545e787350c16028e3ac91e90541017600c87f300361fc40d7874900ba0f345ba83cf213a36b4af781ff1a7233ac1de873d03a2028c0ff8c790702593c18388fd091a43aa051c3bd05ca09c442e8879287a31e202ec0190fe2006c3a487f3035e32fc02e85f123ae34e45ba909d111607fa02ec7f30fe206bc00c801b197e0f5c1ea8f6703fe593cb9240198fe61fc400c81af0146017409083cf07aa0512051c05d02420f5c3f88019079e2cca02ec121075e0f5c3f987f1003206bc35380dd00ba0a4c0de950b00321fc43f981af0242037402e83d7029a2be40de87b7047649945a5824b0caa0b9c17487b5075e1a9c5a08c3f0afa4ecc1db8963055e231c47d91c31ade2ce47bd89970146367441181ff28fa0a960da837107e506f63f9801907ae1fc40d7812101ba01741d792d8829b1fc43f98019035e048406e805d075e0f5c353814d037a0a4ea898b22837b1a9c32481bd12425384369414d8fe21fcc00c81af0242037402e85b90f6e0ebc1eb8293047618e40a681bdac4a2c8a0a6cb410cfa26644cb86a7113224841fa83f10da61b5c0a681bd01ca30fc1a092650eb622545ab42938fe61fc400c81af0242037402e83d7168219f41d794ef2e86118c5a591b916ad01763db83af0d4e090484a848106263a44a25885912422964448805c81bb04843db83af0fe61fc400c81af0d4e0a9414982410a1a0eec84a84812ee60c4ca25802f10b2296466a83f507e24bec306860f029a03741bc4293854a0a4c1eb87f30fe200640d78f0302421edc1d786a716ae2c8ca8996250e7e08ec31c892102c2499436b91cd187d0a961eb80190fe20a4c3f981af05ca01445ab429382420ebc3264121abde048213ec1d123425af41384145a5be07fa090c1210fe200643f981af07ae17c43a4909d0a4a08140ff83c91512582c2854121824217c43a48525040a0f2449e826e824300643f883d70fe606bc2cb85930b0a30fc0908e7f149904865a08b4b072a492c9d9401987ae05143f981210032006c13e8b3105260a941808b0c854b1d5400c81450fe6048413e829315ee) (ReplayFast.packedGroup 6 0xed469e41238632048c00f40f5947e0c0407a915c870b1c8c86387891256381c90e81590372063a1a9d2111fd249021a5c1dd07f5042e0858bd4867f1a442c2862b0789091e01684aa84030f8481e411d98560b04645834b04021a9c08e8c810d021ce42d48247095e1d743ca833f0b1617fc2c2805118fe0d4c2c6812f07160e142de88f7230a206c2a69298870b0b046458247095e04746408201067e162c2ff88b128410d4e9ca8b6b12a222c42ed433fa7a2091a100c11d1902091c1608c8b06a6321c8bd941d0b0104761608c8b06960474643820117a21cec72595e7190a102c0e6943d10ea21e48c2894f078508061a5811d190e08048a78b29048e16e41608c8b014a13646424201823a321c12382c119161d741a5858b04020e1434285fd190a19ec45492211e4208940f682d90d96093492642018582322c2dc834b165208040528c848403047464384d9048d04761a5820116521a2408e87510582322c39982470eba0f049c48a4924f25ca44a88c850b16193c351885f0c3a14248e74201823a0d2c39982c119160e142fe890b2ae2321430e858a823b0b04645834b0e661d7408e8c850cf61a9c7259380823b04745948bd106961ccc12382c119161af4284930d05b255549e585fd040104765e8834b235e150c4a7887911e60474be181cd0bfa0cfc2f18c84867f0cfc12343c38f5a190c941424798fa091c1a5909d17a21cec1e18c8506961cec1608c8b0d661d74028805b18fe321c2bb97910e06257433b8681146232021e1c2c11916579c1a54247848e0d2a1a9c05b19090b0600d82238b0e088c2cf4247a13a392a014c78f00521e22121ca1903be5f4420d812b003904060808242816702cc160929082030f0c39d83bf048e04046909477129e21e462e82eb897e16d2080c3c30b8a2d6c18e81010012334c34383bf0e761eb44a7895510f2470c62e8361287a0fc40e682d90c81091e2e28b5b063a040400483cb07860efc15e85b3000d04067e28c5d0b9a346c1e18ca30612172c324873b077e0bac9bc8d2128ee25548e1894f110621e4123864f0b8a2d6c54e8361287a16d4a3c83f1039a04040a382e905ce2ec468985cf108e065c1a945cf9a5a31c422297148b9b0f0c65183090b96192439d83bf05d64de46909477129e220c62e836128f21d7cbd242eb85d60d8462e42eb87860efc39d85cb0c921eb44a7887919461e2c44d830926f21b3412385c507e20fcc6ec82eb0655172e651830907860efc39d838d111e1f1c4aa87ad25b61a1c6898cd310f21c6a2e2c3c3077e172c4a7887904be317418383611a56344c2e283c31a422d6c39d96dd18b917165ad83c30d1a17146928cb7129e34941e183bf146231722e2c5c516b5172e8d783c28b8b31741e183bf0e760c1c1b0943d1a56073431845b5860e5b4a2d9c3c3213a302c1df8cd30d0e1cec3d689552386253c4798a9b153a1fd469283730b6606dc0da8c5d0eb24e64af193110a6516ce1e191db18b916be987966b07520e9c334825d0632388a2d6c827089a476201cc06f00710e3e283838e8b23095c9a345898d524a8447d85bf0da24e7c0e684e905b20c8a2c1c17d0b8a149a2bfc3cf061a101a049c3e124fa0f92014d09d0051006600c809283ef00640fb42b180320ac215ec01905790a1600c82848adb006436d449d80321272218c019086100e600c80388ad30064708456780322eaa2b2c019230d158e00c87aa8abb00645b6455b80323e4a2aac0191f4105be00c816e8a9f0064ac1454980323a822a1c0191e1112ee00c84ba8a6f006476c4535803232ca295c0192f31147600c8cd68a2f0064a96450b80324c52283c019262d141600c92fe89fb006497c44f5803227ca272c01913e9077600c81dc89bf006457244db80322a5a268c0191529133600c8ace898b006469d44b380322b82258c019143d12a600c8a1c894f006452f44a3803230da24fc01918b5125600c8b828927006464b449180322ff2246c0191a6d11fe00c8b7288f3006467444778032341a23ac019197911ce00c8bde88df0064691446d80323282230c0191a31115e00c8c2088a700645c644418032313a21ec01918f510b600c8d428857006463b442980322eda212c0191a9d108e00c8bba881b006466044098032351a203c01918e50fbe00c8d0487d700645d943e98032342a1efc01919d90f6e00c8d4c87b300645bb43d78032267a1eac01913390f3e00c8cb8879b006467843c38032349a1dbc0191a3d0eb600c8d3e873f0064568439180320f621c3c01917990df600c8c2886f30064604437180322c421b7c01918350d9e00c8cc686cb006466843578032310a1a7c01917dd0d2e00c8c888693006466f4347803229721a0c01916850cf600c8afa867700645ac431b80322d32189c01916690c3e00c8b68846700645b741c9803234420adc019182503a600c8caa80530064014878503920f64294817f0312056c0748567269a3aaa0e4c77f0f0a24bc07383170845022e406930f0ace0eb423b847900d30c6400f402980360064187806f0fea1e843bf87850f0e14a4292815b005247342b3865f0ce6199c703934d0ba20c6c35040298f0a1e843bf892f0f0e14a490b935302b601bc0bb817d005200648dc8069039252a44958f05269a218c9a0808b04650c3e03787a10efe))) (q (ReplayFast.packedGroup 6 0x26c4250863e80c7081c00387a3040a60541ce892d072e1352025c06303b21d943a180e7058214946bc8205080a4bb429e85850b2e10d436a804b265624ac0b68e31019e0f94335404b808232bc855804a80c70b0402d87650e8601041c88d7901aa05dc0c183e10eda448c89090051d92018c46c882115c6289c857906f223d03561608d79024a1d0c028839100b61db40208201015e3914891912125fa018c46c882101aa035c9a981f51f39035e6bc87430a4a1e1c22c81590412169428a896481ab1d94657805321c641bc11a96f11d1a289c76440af85820f82025c5fd066901061ee80410096427494f40418082012c1df83c105823382020c10b0f2a03540b0816d008215dc92e86b308ca035cbc8895d12b6421c44188f3048a1ea43d3855f0e320d2c1e083bf021602bc025811f04760ebc84e8b032672082c02483a50f8601741f285452bc625fca0e85fd03da0a2c585411fa13a07fa06bc4650aee1c442d3855e8083012c1e080410eba0172020c11f2c56042c06a816902da012c05787a3077e0f044ad91bd01ae07fc3998ecf1606140c95b820b0cae2c349308ad904b6010206bc10b01aa05b402580af075e093c09794d9032a59d42c180b90b4a035c0ee411f80960efc1e0909d1609035606a810b0f864dda06ac3c10096017408f810b075e529c05783bf03fe2c1406a81532fd62c0c4af806b0d22175493e85131e1e082c574978d0b5201249f18888823f1f0c057810b077e047c9bb81fe823f1f0c0859377023e14241e0804b00ba1d7408583af294e1f0c1df93270e460c642bd962b10922c0c348978d0569047e1e0804b00ba1f0c085937701ab0da4399804b07ba0efc1e08b0d272e242c6de84bf0bfa168c105404b815e042c1df83af0f2a041c121804b01aa42740ff83810e661d5408f856b050a080c9aa8359060a07745f58e3b200648c42a8936a8407090c0858107077e4274025811f0ad602bc14281ff0eaa1ccc1c080d50f860ebc2bd962b12ba23cc3ba85fd0b0a45dc87d858d03ba0f940be95dc823f090c05783bf213a07fc3aa873301aa012c085811f02c215ec2ac411f870238bc1d7935506b2077408f93b10b0a507a06ad09d0406012c12187c30216041c12880af077e0ebc0ff82f923ca1d545df828517ce2f8c32b941d0aee1accbf58beb17d2405c4ae86930bfa220c06a42038096090c3e1810b020e02bc1df83af065e080c0ff82f9050a0a6217cc0af077e07fc025815304850a66399832f020e2f8c2bb86b3202e09562fe80838d320cbc717808282a71a1c2b5857b04a9012e12187c3021638bc05783dd077e0ebc84e81ff17864604399804b17e61acc941895d11e6578c2fe81530d32080c041ce8903be020c20a821d003e05b4b51415397862fcc359928312ba220c3aa87c304a20ebc6008657283a3014601869301ab5a1c0f6834d06aa0a6418282f127d9012e12183dd077e427405781ff0f86042c1d78153178638bc12887a30d32080c01f80d5009641046028c03238a2dea101c69904a20c5ca9f81db110e133c9f6415384860f741df909d015e4604085810703fe1f0c71782510f460ebc6008657283a3014601869307063f5435e95dd05e20d64025847102fa404c0a982030cda134c2fd42438216041c12880af07ba0efc1d782c102020be40ee82dd213a07fc5f88565179e3b3c4a788f32bc617f41a8816126aa1ca48538243079207e469843518bfa15940838bf11d9e2524953856b123615d412185b12f1634c217cc10b0582041c84e83dd020202bc1df8bf12c9e0e041a841d983b235e2059c3111d1602cc9f642dd85f2326a057c2c1213a02bc1ee810b077e0f0416e8009084e2c1c5898b0d0af6338ca938b0512b64cb48de874085bb02bc16e810b1c5e1d0c05787a3075e4bf43b285290a4a081429e941f03b210d42cb858502da17a21c2c20525d90b761ee83bf07822c1c5818b1308c615ec9f588490f92239c29640af8782427408582dd00120efc1ee8b070e862c4c02d8b0d0d4e1e9c1d7962912be4a841c294a7264e175429280490416101420b825d015e22cc1d4819116160f94718821c870b042c3d1816d00924bf216ed09d07ba042c1df83c1097e35e41d7812b1c5e1e8c83082dd02da4bf439484d9214d0b7671793550e520e1485384d9015a06440dd82dd269a1d4cb6d44d9886a14f225fcb070ad62c0a255c6130c1e06ba1eec10b075e01ba1c5c16111c907060fd87650b0a16749ba821c823f3b5482f40d7825e144c08f96590d7a4cb4b8c943f0382035a085d09d076a0efc085838b023a0f7494085e520ae10c21c5c4ab300e006c99884ab0716601a255c3af0a9212acb8481cd2e260b641ee92810d4e02dc33d83b5077e042cb008bd30aee4a4c834895f0f4e4a8447d88cd0dae17f427485a3094a5f3491f44ab8a9202dc1ee92810cf60ed41df810b075e089416f960117a615dc949906912be1e9c95088fb119a5c042fe84e90b4609e42529321247d0f761df83dd00b607fa1eec7c108620ed41df810b0a920ebc39987550af658ac4af884925422f4499c923f0d02584a1c5c3dd0715102e284909087f7203c48a43c58f16256c1dc942b101e46b21a5c7150e224652159d09d03fe0d2c36681dd0a160f2c15943c3a35e07fa1a5c6cd06950e2e00d851e8603) (q (ReplayFast.packedGroup 6 0x1046b0412f80824b5a094c04124f1044e03e81fc81cf1ccc24e40cf808212ea054c3c702510196338806480f701ec05440c580824032031c0410fd1006e020959880331cac1624005822606ac0738a371466033c65d8005018a00641479339194e1ce496d894f12aa23cc8e1801b000e0f44598812f035e1d641b493992bc60ddc96b806309560b8c02b412f818a001c0678cbb0f3e085200dc0cf003632ea089c005025e03141e3800702a20772002c0cf000a0b04611400585820314067800512aa470c4a7888310f2039c65d80190e76044c0b981ab0b6a476c1838117032e35e417c417388fa006439d80c504461eec2ba858d022e16d40d5411380321cec0678ce7267200248ac943d0355039e06280cf0446059c84e82c1000a308c4a491e12805033e0d5875d044615ec00c909d1206257442488f3019e044c0d7817320a207743ba84830b0a20dc11180e70031044e0d58223003235e483092ed0b0a044c073c0e717f208ce0208290822720dc00c40cf844642743e1854b0702012684e87650e8635e4292812b20c24bb429e858508a2245c36a892b243a0cccad8923925460a2c32c86650b2e164c1f280cf2b164bf4335841f0226590402440058446006496d800519ce4ce469a4223835600640288233044606bc3b28dd5180a20dc150c2c10201088e0d58051003201045458a8d0e661d641b48223129e255447991c32bc60ddc3bb83f107e6113c25a42338582014464e80511a4206ac00c898b213a3012111c01925b61eb4686868726723332073cbeb2672303a062c0410033006411983cf044607743b282a10b0a165c18084570e8635e410280e70daa04ac292853d080e38c45b2843506c20dfc0b680c50fc90c063b28dd48543006411983cf03ba1d9420382a11baa115a150c01900360f6c180890312ba220c3ae81dd0eca54f49f942338032006c1ed8051076e19341d882328447006400d83db06020fac9ec895b2352088c1e789290467427422b42238032006c1ed840707d608cc00c801b07ca0f6c203875d06020fac9ec895d110607743b28051076e13341cf8d032a7e115c57e884327e60eb40f88133086e16bc1f7893502c211944c685e7248a172200cc051076e101c00c822307b61d74150909d08ae0c441f7979112be25744638883108607b40dc81bb062a0eb41a183030a56491cae4431591060c1c2e14311854200642c281bb08a90a8600c822307b6101c3ae8765060201441db82a10b4a0fbc27486b308ca5e444af895d118e220c25e8421049e4fcc22b8751278a101c3ae830100a20edc38c857f07161d12127c1310a7900661608407062216140d7801906020da488d838126ee093c2cf431187de06bc16083db080e1d648cd895d10f2220c4798369213a115c1c083070e6e5f9c8c691c910865e54541844f0a8204d41f2959311be0a8c0e985b706590c0602883b706020fbc2bb82c107b50c0602883b7048615ec1ed423387960f1c119863508ad0be66ef81ae85ef54fc29f416f86fa05bc23942b19e5e3ee40ce9032854316142cf40118886004214cc311068900b6016927c850b14242c285a084e70ec4112401f8396007a12dc2c92cd5090e00d9322846b13141ec81d106f9030e06182c2841743dc22590f481bf037c5b04123862e048a104c2671c85080e15883b1023908066dc95c316b9047e35f82a10c3254ac08f968883b30764212804102e642740ff81f586124de40b081672a2204020ecc4250cf607d40d7417182e2077436681f503b20a8c84e8c79084a010465f85650f5a5b64a80894f1292226c43c91e10401064e0568192840307fc2128041197e31e4b2791db0bda50f443885b483b307740fa842502e232fc5dc81d927b607fc0538d392c1231e20fac4250d0e1a04675804b1a7107660b88bb9084a077465f8017062a07640e68c792c120c0469c8d450c3a178a0ecc689008209cc8d5870b1e9e21620b8d09d02b3109402083812c9e05645ba8107017e0f2c67581010ad643aa0acc1ff18f20c1cb27842500821594974894f10f24cfc69c92eb022e5f420a9ccb7002d04de0208006823f08d422c821c811705c4045410b841a54aa06bc5850b624bb205acb2f0b7604da04cc30906e628441f9945d0655018e227844718e101861e3800680971074bdc8b2f016a0bda00bd09d0582010402580170e621d3485d820b129e25244aa88f3230a470c02e8051008223042a292d707e606dc0da8061134e2dd43ac95e30c221822030c75d106e58ac58340178582012c020805d070215140318017000e43fcc0a839b2076400c1028992802f0104160806100960e0402e854500c60144394872503ba14942949061002e60540c4817f0e5e151c0f287e50b0a164c29783e5073237a416482bf1c9e36e406a80991f1240d206ad03316123fe204cc6cd0896150446e88b50a0211f404c86fd15721a3402b88c104150266373832101320ffa00bd06121c643a47d9932707ca010c099817702fa3f0c8168eb705920afc04a81b71ca600bc8478d93002d018e1c883e121c50186160804b0082018c0ee80d5072201841f08e4480c314a483080d507220144292853b0a7a16142cb891708a21b5435c8061083e1a4464891f481ab14943d180e7040a24b429d853d062e161448b8451003e1b5412e86b900c2) (ReplayFast.packedGroup 6 0x124201bc231090611c429f804d08b6129200cd1cd02d60064497401d8eca00ea00ac00900761d0c12380b70d3e04e47f2801d0ec6522c00a812b024a105c9a6825307120a7ca208791045a008c47c821d0aad007601d87430272091c05b80370cca356476b9489045a08dc20b80fb0a4600740dc8194806f1a7c06291cd266a0f4c01b40c580761d0c004813905b203dc00980b703862f541bc8c0b076a03147c3895502c2470c2e381908387002401d8743002603dc09c82d92c02141412380b70d3e070c0f38be104662f4a0f3d601007603dc143815517fd070e33c837d0ada12442bb84652526070c4af836f11f65d54369823b0bfa0a7c1a685f4827304e40bac1250a5103de3a18247016e1d8407b852b052e079c117878e81ef05d47f287610e8614a405b80f70f3e091c34f812b024a094c14f822d046e0074291850f094905d67f287610f3e00243a18247016e1a7c0c884fb0272094c14f9441046e008c49781748027091c0ad82790026300447c8136802700ec3a1824704f2300400991cc84f3091cb008bf502b600240aa8bd68077091c0ff803b02b6147c06ec2c1182900ee00480dd007607fc0ee80070cae10c206ec67903fe182c12380e7016e0ebc13c93710b7e10140e684a51ee213a416c86d9124a248c47991bd01b909e61d786790c1623c4950894f128203763d695e3070d00ee33c81ff0c16091c07380b70d3e03740e6834d0b7e23c4492803b09d24e2c252968d123e0e5c16c96a92ce64e7c5fb403b83fe182c33c81cd0b7e23c4492834d1ede003436c86a30d560b6401d97132d522df206ec60b016e0a5cb85827905b20372123c0b70d3e163c207841d024a076c12345198b3e14643bf853a8a7f08c464645339f663fcc0d18f288157097c172800b05e24d3416080ab075e14cc03890ff07e20afc9ce889d1136226479c9003110646f48c281a703460a3ca93837d087a4724212453384be0b9400582f1269a4bca297d26b253914b60ee82a68a571a7c05b923325a908fe11f805c84e30b9402092db12a21ce4138864f2a51147e02088ca8a3b06cc1f944f389e65f62205c07b05f60bcc00e9771045a06aa0c5c529024a062a1d3c0ef081503fe1268f1f01fe4f52060c6272a7e0e9c18c80c0874f1a5cbc6953f074e05a4060427786ae0d841a741fd86f20d8424f4071858200d60fe851f0a3a09dc01a827b00a246042c2859d00e20f3c234818701264492038c51700e216342b58185226509deb27851f00a2460428e851724ba01c4025823304ed147eb27857d0af600d48dc91808a3b593c28b80cd0a3701046f24039875e00e228cc1dd04f501c62a28bbf06e63102002c07100091456bd78004842f1b3410b404b80960012085c10b0009047e08f8004805b00b4002435386a6001219fc33f0009144e2f180048127024c00242dd85ba00121c7c6cd071d044e08980048a2348f400241438286001210dc21b000900ee366803a81df03bc00242bd8d9a0af20dfc1bf0009142e920800480f701ec0024509af720012106c20d0009126e24d80048a0f2b1c00244f79366001202dc05b0009104e209800489c7138c00244d98d9a159a26bd091000913568d1800489a73eec002414f829e0012267d759000913363668fe283f307e400244c78c420012179c2f3000912fe7e4800489773e4400244b5a0a60012255cfcb000912868bf8004893b39ec00242ab8556001211ec23d0009121e7d6800489071b349d544718d9a360a1c9c393000907ce0f9800488b335ec00244579bd2001222ad27d000911462f98004888f4aa40024443abba001221bd71d000910d630c8004884f5a2400244158d9a1472205d3cb0009101ebb6800487df1f0400243ebad0e00121eed27300090f6eb778004879f5c6400243c38d9a5ab21e0d26300090efea95800480db01b400243b7ac2200121d6d26100090e7eae08004873b555400243978d9a518a1c5d25700090e2636691be870b187400243838c5e00121bfc62d0009077636681dc86b3189400243518fea00121a5c6f300090d16378800486871bbc00243358dda0012199c6eb00090cbe374800486571b9400243218dc6001218ac6df00090c4635f800486071af400243018d26001217ec69100090bee346800485f318cc00242f78d9a0bf2178c6cd22f10b161788004850b1bdc00242818a26001213dc5090009090e28d80048407144400241ef8a3200120d5c6fd0009058e37d800482371be400240f38e020012066c7330e7607fa038c0f3070206ac038840b04860f941c1820321fe45142b5851680e306ac1c081fd03de14248869117286e081c07984af0d9a13dc4678821019a01c476340cd875e09ec06f8d871e72002c83982fb05ed01c646888330a121af40668285037605e40c1809100e2400c7b68da90a62058c0a4811a81e703cca18820683570e048dc91811c7e07bc0d5828101e6081a0f7ce3f0a12443488b847d0146121c88280cd050a14240dc81bb0d7a0e240f783c920f107be35e83890ea60f2426340cd83de0332085c10b0c310a463a18384851f32dc1e14069862e01a2091c4d70245088e39d96dc842f001428382e5002d085694f8378808f0f2c02341fd8082145a059c0b30011070e33c81c2835f1cec10b41aba5360d920b9c0410a650066394801882a3)))) (q (q (ReplayFast.packedGroup 6 0x30e1c0800103ba0962041c54904ae007c1d282cb286e0b041c080710002001408a82c902d205b4151802d2866010c1698201011a020c0618c8f04d6099c75440c383d2481417d81aa810701047298add07da020c1a0408d8e5e407480f8e811d4640cc81a8213005e09ac90c4043807201c41c082c11582010c80f8ea304d607cc2bd929f0675010e1f6966e803f1524a1b82c1070201c400080050742007c0828549286e0b041c08071000200140b6804300a60cd4061404385a6169200fc1dd21fd0016993966b031e0644830944d28663d0404681230a8d00062a4838100e20b04000932704b659ac18c93b1057e0014021801f0b2a507a021c2bf286e060ca198f41136a41cc7e08f6d21260824005401f80e20e0488b8ec72006002c0518d91104e010472d40058b2e507a000c1771ac600042cb920e8003214c257838102ee01c40bc8e991ac615240b4816d037203ac0028fc11eda010c0a480df00fa083c04a8ec7222e028c886800101c24414b29844d087e447488389d904560ff400f40df9d8e12bc0dc821d03f6046421d80a3221a3b8c00584f91d1e037a114c04100ba0ef41c341bf84f6138a07ec3e7037903168cc9295089611148a5405985f60e9a00cc059003200d602d8008803301640a5909d01fa03140dd805b0b2a0fbc00c8353265e05e40bb819b0159006612b8381006a4444886844b00320eac5d09061256103163d180c5037e164442994112ea60ea41d582bf07ba009426990a6837f001c02d800481fb052c0c2805b213a0fbc056853127620e0401a80fd1eda444407891068297052c2cd4059a13a01642ca814b84f608a202cc207060206ec1f784d70b360f8c8a29141227e39bc22581bf1e8a0bfc11b853100b213fc46888cf11b620840a582831eee060c7684237815a05dc390422f819a1eb210dc225117212520f9c01707b1079e7538562839315ec028849e8387004c1b8416b8e764dea0adc7370e6a056a0abc3bd067504e624590e6824b141c293410f858a5e3a07dc3911bf1031632f80c3018903e673180fb25da1b8473180eb01f206e40ee853923de09bc292920f122e0c0c2178183079e102c20f40fb8b3203e68078fcd034a451a07bd6fd1dfd039e19980ee818b132425540ada916149c29e83fd1715020e2459026803b15d411c4019a222358c0bb8fc115ea3db2004d09d00320fbc00c80bf04a20f2c16e830100121e8c04181f311c60b141e08443076e02b400e4083803202fc00483cb04a2020c073817d0256031426781ef0479039e0b680090f464ac429383ff07824fb2062c16d06020f2c12887a302ee05f409585a5099e086c11e834b07fe44a422e408384f616142ce81770b1900ee1c0807121d50076981847b0a2a1004243401987960b0400c82bd0039009e2fe8036803b007405f8009007611bc23c842b004e15ec2fe875d0d4e1f144af803711f614d49e8876b08ee35cc1ca86c50565009e01d842b003a1d7400484790cfa02fc23786a70af61f144af88fb2fb22ce4274802708ed00ee00e80190e6e01c46df8071003a006401d860b0bfa02fc01b81c88077185430585fd0eaa1cdc12f857b2ec6257443c888311e61ddc01d830712fe2a0c8e48541026a237cac9884d115a0cb201dc037036100761608019001210941ef867d003a10243528603087a5f0c4a088fb16721b441f484e9004f0774bdb401d8582006421282c100120f7c21e801d2f86250447d8b3927a20fa200ec2c10bfa182c01b84c48033009c004834f03fe02fc00c801c804f0f2c0ee8136803b0b041be84e509ea0de41c3801d02b636f4a8d94bf296e0db41b58faa803b15ec35391e712ba23cc441895f11f61d54231867d004e1c6454180370bfa00742b0836b09e500de3a683cb2942020a00cc0190cfa0b0438487050e661cdc073837906fa118c1c380278d4e0f2c2bd91e712b609142af8161294e020c2fe8f2105b2064ca8e4019801200643998737069d006600c8009006e009c1b9890b069d00de1608009079600dc5f282bd06c900de00c801d004f182c2fe82c100120f2c0138415057a2f9a013ce2f0e9a009c50c94a1052611aa013c01900120f2c18b802706ca0d3c1ab836304aa0072013c31700320f2c51d8082803b1a9c2bd901680330b0400483cb17e20af41ef4015831e043cb1b4013816e00ec00e8013080a197401b40138582006416c8015075e004c33c80270bfa31c41be88cd1e42249438288f10b7901360958d78804f006400e803b004e0bb43a1878f265635e2013c04d0582006416c8015075e002400980b70d3e17f417a938b08be5a345d38026809b00ec00c801d0e8613343c74037a14e39f2013c6790b5231c43698473092a055c49040198032007400a83af002619e401d8247016e1a7c013824d1c621b1414d9467039a1cb42fa85fd006e10144b685c111e2249497e879f19e624fc1be4037816e197497e40278032007400a83af0076004c3a18247004e1cb429281cd0e8610144b68495006e01342fe96550cca4bf2026c6790b825354b2d4037a8ce47b431440278e8602dc013401980761d0c05b8019004f3dc4331841102ea094a00cc0b7048e00dc01d91f7001200ec00a801d003202dc1238037039a0ebc00987430f1e0aa407c96010a4e0634202816112da11cc1bc837d004e) (q (ReplayFast.packedGroup 6 0x2745f0873b28ee25444a788fb10f202c464c80c52f922ce400b85fd001a32b49718eb0801b326459c85fd09d637840068cbf0b161d0c3b1802900921e3a062c027020a32b401380b1193251dc4aa91c312a223ec42f92a10e76290c522867b018a005c05b85890bfa182c2ff860f0c1a32fc2c587430ec61e3c1af812f07e60ba40da918907c23b32062c2e5059a13a413e40b1a8ee254442f92a12372040405880272c024cb42818017195a0b9413e40b1948611f42b593d10b16177406b8cbe813b0274046867b00a20404403815502ce15ac5ff80272c024cb400b891d18290276046867b018610c439d81f4811b030c21884df09660df4206809d0f3611f405891cd020253ac0b388911126031447380b5098a16a433c888b07b258042b683e903ee1194bfa84670abe244c2b98521011902c6061809d081a0df42188161280622448f08899018a1d0c05a84c50cf2222c39e83d92c020fa42c485fd0a9e1d8c014878f1cea0d7c06f931b07e20b6405840c5a3c222644478879081a02740ee8425054e5c0c1b992d3016e108c1f881cd049a1fba061c2c1018602fe05f80368187041c02082c1002e02ac0ee874301861ceca3b822306b625441af92a111f6044c01380b5047e17f4b2880c482270b04be4811d18a1030e02881070082005c05581dd0e860b043b280490a4a32bc1028079080a17f430f8c710185041e02882c1087a0df4089810707b2010c09081dd0155048618383610e8602d409084c482270b040898037806e002208ec5850521044e16083d905ca010c013837d087a0d8405583f103ba227c3b288fb072a025c1f440ab8156001a082c247016a14b2075c4910882582c18d40e3ac16128a06fc175056903160d885ff18dd02d620c840f0b46107411880b48187021c60a40a58e7642745f9404f809e14e201bc7430eca041c1028037009242ac03cc0c30a7501d6021800706fa0f6425984df087a0c1c1b080a5098a08d496888fd1a5641b42fe844910ea21e41a681e9238207ac8f0889d21422ae403a807925960b8c1728113081a529c07393410a3a0fcc52684af036a4a52052c04306fa10f41b08e27000e0f643a680a503ba0b9485590a105e249dc97687650187161436a40a58e9a010c1be843d06c2001c1ec84b309be0bec0528351084a445444e83f107e60b6417182e1036606d410290e91f8647ec0778226814b0d442ad409d8582014403e876501ae01243a18d790a4a32bc8308438812f16142eb407d8582156a013c07d004e0b041ef407da13a0b040138bf100fa51dc4a78879013a02940ee407d804e0b04020807d023a025c02d8ceb02a625548e1894f10f225449508bf106e62d1439d8a6507e20fcc07182e10186336499f925b03a2184418597150661030e01382c117e2010403e811d012e016c6758153129e0bec3a691151889029639d82c10082009c1758c44813b01f408e82c10082009c00380ab1751025e00483cb06a2001a03ec2c1004e01f40288cd280fb059c03e82c1004e016c84e867b02d62fc203ec2c1004e33ac0868c44808f03340234027812e009c02d807d12b646f484e809c80fb009c02d80a510d201f49e893fb198901f6013805b014a025c03e8b3d0ade3372052c097004e01f42bd857d00a24a1c661805b27a2333c66587330251025e0138035012d027603e80cd00fa0104023d2e9002d00de3a187651361009e028802700fa010401b8cc90e72027201bc07d0082009c2bd8de5213a4792013d09d0b72025c01391c70aea02fc023402780fa009c2ba952712be23ec84e85b90cf6025c02383cb0d3200dc2fe88cd05b2583ca8e81db0325011e03e80470e762c0c0528bbe808f146c03e40278186549c4af896311f6470c03e80970082009c274859d03660fd416c804704e9009e353972f2492009c00b40c38af615f466193d1052216c429c8ccb22d2333a04ed5e71875025e84e811d00fa025c4c5809d00a22f9204ec11d050e01f204bd09d023a2efc03e83b900a2193461d408d91da092412587fc80fb0d5c03e86ad0d660d249e8836680fb427402883650af6479c4ad808d12ba23cc44188790eba0d3c18393f3026a01f423c800925925f0c1a0844f2b26074a03ec05106ca15ec03e91e6811b46a402883650f8604742ae94eb08060d3a03ec9632386256c122895d1106257c46383570eba129c1a3805b0eca100c1a7827727e604c403e836708ca04cc04184f109de023421084c303460674aec83f70ae60b9c244408d86ae1d744ae8883049e4fca041c465097a1084127407d8eca161429d40598082055c10a40538a9205b47ee83af000a0e04038819b2ff5007e0b6825d265d001600182c107ca000c00f935d2ace53a42a482c1000a014a021c04106fa0ef41ec401f800655ec2a482c103220016a999243012e4cba001c0010006066ca2688032865000e2a4943705820e040388001000a05b412b801f074a0454061802b00860b4c15185490002095c00f83a5059250dc160838100e2001408a80c30056010c1008003011900aea2683ad2865000e2a48257003e0e94164943705820e040388001000a04540618083039600ac165803900060bec02c86751b2a06acae7944d0a120272001c72f03d653d403e8075041e10dc20f93412b1250cc2578e4f0bee080400180c51ca5) (ReplayFast.packedGroup 6 0x8bc0538d0e80eb0b0403a401f8582007a021c2c1008504ce16081e6825f0b040f9412385824cba090c2c102dd0476160817082330b040ac411385820762049c2c10125043e16081f6821b0b04218410785821592082c2c10aa904061608f6681ff0b049ce40eb85821262071c2c11a61037e160810c81af0b0499340cf858213f2062c2c113f9030e16089f8817f0b0426240bd85822f3a05ac2c118f102ce16083e281630b0465f40ab85823492054c2c1170902961608c0a813f0b0421e409d8582109204cc2c10845025e160840c812b0b04204408d85820f62045c2c106f902261608bfe81070b0460e407f85822f8203cc2c11625018e1608cac809f0b0467c403785820f9201ac311021d00be9fa922b2615005683080148053080c7894013801a016a008c035001b003400880290f8602fa008c051213a00bc00880410052003401b80131bca15ecb008041002637942be8c4680271cec0094037805e00340088041119619ec0139057006e379409485750afa013c03f8cee809f415c9e88c54806f0034008802720ae00bc39d8bc2805f0044020867b0052003435387c3106e57d43ae95e707c2257c4ad87310e720abc46388fb235246f40318051213a08bc00980270ad2415c5ea8339128e544c5bd81610476195401b8bf30afa00ba01bc6cb013e062c0ed94a1176217f46018f210aa64882017c69909d60e540f08f7b05b202ec0508f9480230144006802f12ba220c4af88fb118e427401486a70f86013c0fb8037093e0de426d84d1079a1d7442193f3167e04cc23680b3004e084405e8395167235bc1738010806f00343e18029006e00343e1804f03ee00bc4b191c312b646a44ae888312be231c84e802904be1a9c1f0807929d6124c25184650eba210c1b093f303da04c40418027011206cc0ce84c1098613a421085a51b360772041c8fb118e08441ca81e1216a089203cc7c3010e11cc0b781670eca070c0418026809f003484e80290f86013c24f8379167e00dc236404f81160034017895b23522574441909d012a53ac04684a3009e210c03c81ed15fa315a027c00d005e256c8d494eb075e258c8e1895d11e6220c01487c307c2128c421836103da49c407f804f05b211d41fb87650366027204ac00d213a00a412f87c3011a05bc3b281c3012d0236014800d0f8600da045d09d005200343e1808b0af6193404a80a502c202a4046809881534274014800d0d4e1f0c47180872bca0892052c00d011602543ae857b213a00a435387c3014a0234a3a83e505be086c1e5858522490296006864d213a00a43e18099806e11ca04ac00d0c9a00a43e18037094502363658029049a0034017895d11061a9c3e1875d0f66210c9f99475036607b409882d9059e0f841e585850b3a146482d408b801a00bc4b191c312ba220c84e8029093e07f41bc875d07e20fcc59f884327e60b6426c81b308da07b4098819f032e161412686cb07960b4480380950b3902261f9916507ee0ebc2738078810715ec353962912be23ec46380cf072a13ac04183ed0359021e239864d06f101e6139849480df0c9c385833080cf1cdc969838d01320924a308834809f0ec41b98570809307fc1d88474805f57d40e4952680530034043804900ba0224014847f005e0da4afa895d11e6220c42187372f8607b4b5f85fd05160c3a014d09d01120034024808700520174afa895d11060dc43b2875d27e604cc098884303da0d8412b89632386256c122895f118e0f541eb86a7014a0b6417482e7009e0fcc1d7806f067615ec03c80eb08ca020c27784eb00ce225c04585732bb1022e09881a3011501e63b292710e8601e2027c76502621a9c0d9819f033a014419d808d06361b2c401858505a2013c2ce40a580ba57d44ae88830eba4fcc098836112c6470c4af88c70d4e51d41fb83af0366067c0ce806f0676023418d809d9006025a046c46501174eec2614089801a012402e95f512ba220c04383d507ae00a43e1838f042e0bdc19e83e503ba022c3b6833b0af643242cb85932046431486181b5036e112c84e8371108607c491b40618916009a024c061075e0b940438029001a1a9c044929d12be258c47d91c32e5e13a402481dd00160f0c2d281b302320fdc11682990a2d012600686a7011214bc2fe80490e8632ba024c00d00a21f0c024408980c20ef433f82e5010e00a400687c30afa02340448f210eba0722044c0292e8a00342bd80870bfa4f8404484610c0611ba046c1f72e8e1242044c765001a15ec014974500b202a41bd81c080c300a403081dd023a0034014808700c207743e1805105ca1e8c35381f70a5e288c2fe835f04d1018603080aa810f00a40208017010e023404480aa811b04740ee4087801a005c02082e500521a9c0288087253a37942978a2312b61cc42fe835f237a32bc0ee828f01130f1c09b408785ca1a9c2ba857b0afa0294963808902a100be84e837080530144006909d054e15240ee8743005e00a404e82e5011a009c05a8087025e09c41af85fd195d00be017864d002e0cea04ec029011a415c5ea8223185902360718472811306cc95a402f8d4e0b9433f8feb0776425428684810766090444c8921005e1934a7783f507e25cbc26d8089036a06dc0e7400da13a0032014c0170625003600680c303ad00360618431011a))) (q (ReplayFast.packedGroup 6 0x19c027809b0696047c106404f80a20a84020815300364b6c0088649009e216c031409b801a1d64389802f004e0a0402083730e6e25444a792a110f20ca40e68323047d00be020856b08661c44017409588b2018a033c0672372007c04a4067863a004c0338027070201c400684692c02024c19f80998a920e4487140678d0e1cec8dc85fd063a02649e88041045e25248c2809b00ce15acb9f80aa80cf027408e8066813b23d40948c6a813704643bd92750f9215ec68b409988664f440754095801a13da03cc07f017a5b6403c406f82560632014c0b7005208f2033c041000e02c405a830d00ce04041e8804480cf0fecc00405d8e663f8480b893b0c86547a02cc26104da244a022c07104c900ce0068755003e0d4484e828f1292461434480cd2c5604a49d98c0327a22fca018c031006601ba00fc00d008642741a88071003e0414090805900ba240c4ad91a9008a53ac23a404580e2048402e80df001a010c090805d1206257447997c30bfa220c42181ed008a0ebc2a48301012a03a450c85a32ee2077c033841b1bda08f410e812b0329025600685fd0c020fac0994067801a0c043a68a1903be528420d81930316087414e809b03210116481895d11e62404be1844f0eba1ecc022827e80bb010c21584b10952128c3aa93fb0e6e05341d88309095a54244ad827f043221d444c91a929ca019a02cc57b0085007e006909d06a201c40218011003e15ec0e4837900b20264941830712c63b4c8e1969a803f003400f8043013e004484e835100e201344ae896311e6470c02e846f06f2127c02c8755131246341f983f1089e011202ec00d06a2010c02689632386256c122895d110621e4013807108c6017404a8429085607fc12b875d27e60ef40698131032e02b42af81170e1216d204ac00d06a201c4021804d12ba01744b191c312b6091447988830eaa027427a84e5070e125412b80d3012a312c384870b0abe065c6ef4095801a095c069835100e202541f882e1018e377c38595e3017f113c05f40c7836e06d40cb80570abe113cb954095801a06dc0da825706a201c41c083af0006031c068809501da377a04ac719060a02542af40ed801a06cc098819d1e460684158834b057247ec0ea8f3681a700341a8807107e6031c1fb40d1801a0a142c990a8818f00341a883af000601c41c082d904ce0fb428a954120e2165c80d40bf87e2025c1bb82e100ad0276021875511e60ef439b8989231a0fcc1f882a5012e113c02284b109521822022c737110621e48e480450b690176479888310f2010c1b8847f00ba0c1c39b89011086377cbe18a83026a113cac98541233a0cb200fc00d0086004484e835100e20e0406782a30d6a027401b816d003e38a487c8ff5075e031c9ec8a2312ba0b6c05f40c78022010c84e857b03920de431a833a817f0cec23f8551026d027e006809f067e043a04fc00d013e0bf4140909d2f1a0274021801106a201c41c0804d12ba258c43c888311e6470c05f80370852114c19e90f52f8647244808307077a074c22580c7012e20aa05fc00d06a2010c0268963238625744798883013e0bf4140909d2f1a0044038831104ae18ac068875d10864fcc0f68131017e06ccba983f705b21452068c00d00e2010c21582290eaa262413f85fd05b210da05fc00d06a201344ae8879013e0a04008909d00e20c1c05f847f077a34ac025848c817f0034021875d060e01344ae888306ba0bf4315831112c6470c479873707b60ef41ea831b0d66034204fc00d05fa0a0484e978d013a010c008835103fe0de427a84e5070e12543aa857b2c560c4422a862b12ba256c4b1845f0922220c479824523861acc04f8597017e0344025815a81a3003418882fd03c611f4038838101da405c1ed85fd089e0ebc002843725120ac4acf82d9057214041fb81d501a6234205fc00d05020bf409890611bbe1c64385855f07b6058495d409f801a010c3aa962b12b609144ae88830af60a040388381221609bc09890611bbe3dac38c870b0abe049c076409d801a010c008909d06a201c41c082a3006e02741bc83710af61b0c87d858509210276006804306a2027423f863508550276006804306a242741c08071054600dc35a974b067601742bd830721f63b4c2cb8585026203440de409980861acc35683cd27a2118204bc1b705c60fd2026c0431206013204ac16101ad023600683ce81174fec150407d801a56e421f88a280eb1ccc67d9190809b010c9fd842a8087004c0068095011a013417d809f013a0da43a6909d0116010c1c0807d222a22748a18099062201d4006836907e606cc39b83070a52081408b817f03a6151c43e859312860f6a03ec00d00fa42741c0804d0e9a027404f836905f6025c2949815040a16940bf80ef0fc9025e04e909d07020254021804d001a1d3429483932e9e04ac1794095801a016c004807c809b02fc008800d00fa0d4403e909d021a025c04f808b06c200343a180bf0602027c263809529ee0264188844709ae0be44a6804d028502fe84e800d00b602fc021800d013e02743ac808b06c60c1c0468d69126221d42fe860110fe02541f581ed06a9046e006828105fa046c27084068227044c05841498b0a167209bc05d1b860dc201ac301049a482401a40a7a37a0034343801b0ff6016c2b5805125b6) (q (ReplayFast.packedGroup 6 0x233c4108a26803b0c741c08071001e43e487f80010aea009c028801f008215ac05382a112b60f149ec8224801f003400a801b001e144400880b2801f00dc006831d003a152400780390622006c01083bf0082027a010c00d063a00e400a801b0082007c079801900a5003e18e801d0a920ebc001800100e20e0406b800f063206e42cb813b1741007600683110002005418e80710702006c00e8021057e0b24079843703562ae42cb8051004e50cc17d801f028206346dc83c9008e41844a780d5004a21e424580311d823af45a88e9c8043003400d831d070201c400a8001003a0c44010800f0b2e061c1df80a3004d003e0008015063a01c41c0801b0fca418429880f50046003c7ef8f592b2a40d2011c04f1dfd003e18e8381002a01c4736800103323fe47fd90611eae14c47fb84b701e2003c03e40219e523fcc05780d70a66066418c93b120590076006831101fe02bc87590e70746007479480db004205f40bc8f631f8640b41f38531028e43a40398165007a023a010c00d21d6066c75b8fc30916165c1df8026803b00347138311057e00ac21b80611d6d00060068015063a01c41c0801b003a008c0008115097e03fc057803701260024013943300063adc09c90ea8003008c00e8015063a00842ce807107020614057803720c2098c004800080430034011801d002a006c01781bb015e00dc3d18009058e0afc01584bf0a4e01340658021007e09ba017c00d004600740c7818d005e1e8c0048399005500be006801500360c7405985110721008e00e8015063a01c41c0801b004602bc01b8257005e3cbc79a8f371dfe11340d28ef120c2013e77395951e6100be0068103005e4ec408883ab030e013c0d3910b222644647628edd089a274490095ba809f00347fe8e9f1ff24004070848b0b5a0a0a017c2b7034e03da011c00d003a005418e80710702006c07f80af006e0024151859d02f205dc6b18295057600bc011910b22323b1476e844d13a24804141402f801a3a6400d831d1e5e3cdc74a8ef11dce1134070848b027e0c942808f1711a255040848f1a8047358c0d48fb9097205e46b182951d3a514c141401d802a0c740388381004600740ae4023801a013c00d8015005e008c18e80710702513425d8027028212740319753004200fc29c40639cc641840c6404f80460054429859c805f008c00a831d005e4d0c18e8015004600bca2687ff004203e401fd06127620632017c071070200bc0388381003b43ec00e8d630b3900be37090611eca3fd487b820b2b29008e006801500360c0c0178015063a01c41c08023011a5ec40134023801a006c18e838100e20054011803f0302013cb0083ad0a92389a027c00d004605f40c08303002a0c741c0801b009e04b41448080809f0034181839f073a50ca01fc00d06061e8c00483ad004e00fc0a0812d28660e7a01fc7a302d2013401f953f02f61672026c00d075a0c0c26e867505f60f22017c6610ce219cc25a90bd037d008e00a831d00e20e0400d8ff521fa03e487a9061089a3d94aca90f6802b0034140831d00e20e0400d8023009a00bc8148011002a164c22380b321fd0056006802305020c741c08071009a00bc814801103020034028824304f64d0400a95ec809b00342cc8281003100be0068023048609ec18e8071070200bc2c993412ff643fc07f819a805f00340118281048609ec18e807107024d042d895ec804b3ef481b81971ff9008e0068023005e0a04013824304f60c740388381015e115c0248de7289a032c07780e7004a134c0a24049801a00243d181ef04860a043f29061024a0632011c00d005e0a040f7827b063a01c41c0801b037216642ca821d015e115c01b80110556058c17d80230b622e82011c01b063a5d4c1648023038900be18e8071070200bc2cc90fe805f003413d831d00e20e040178e6320c2385c081402f801a0a04121831d0702164c0249061031e0634032804d01f6125c3d1802e809b0c741c0828d1acd012618e807107020792017c38b1acd006e006831d00b6006c0178119022500be006801b00b600bc3ae842b001a00bc3ad801b00b6019c2fe80490012005c8d7895112924a848c2925b009a5fac67e838519e90136006805100b64ecc6774049801a00bc3ae801b00a2016c62c800d005e1d6c3ae801b00b6019c02483c50aee3132024c00d00b632542c58385046632a2017c01b00ce00bc006805b00a201240268c9f19de54e40d793b2809b0034020805b0af658ac3268849192a009c11993391951012639d8009002e46bcb9489490d664614b158cee805f003400d805100b6019c2fe801f08de11dcbc8895f25422424017800908fe496c24682fb06fe0e0c1c2821d085a23240f686c30852104c1ee825700e64c0c2d2842713861452017c00d00a2016c237831d08ea0124326401b801a014402d80670bfa006c021898912724614087804c803717f40178755131224ec49c91bd230a006c321918e805f00340178575009e03ac2288359043a167c1a2859c809f0034017857500a20a8402085fd08665f9c013893b050246f40a9801b280e4b6c00880b70c8a15342cd80d906960252017c0410bfa00bc02797e7127646a48de815300364b6c0088649071a018a017c5fd00a20a840179339004d013e0068051054217f401780270e22) (ReplayFast.packedGroup 6 0x340008051213a000c004801f00160014014811f06e20b6c24a4005801a0004001909d00260144004801f001607fc021875506f2033c00780270032118c00280150af61244274806d2c561acc02a87cd12be125405d849b06de001c2d583af00b200d41b840078002003484e8009004e014400f8013003200142488043002a13a402a849506220de423181ff0eaa15ec3e680bb0006001c04382570942145c1c080ff009100260008013003642740ff802b0012009c010801c80130004006909d002607fc008815312aa470c4a788f30036033402080090622008a004c00d0002012c84e801303fe054c4a880170036033405480092d660284046401d80020144009801b054215ac84e81ff0022054c4aa91c3129e23cc44180170d12033400280890af2458438c80bd15060072010c00d00a2004c00d82a1004e15ac020909d0032165c2c681850075006e000800d0006427402881ff019a1d5401080110036005c2ba972900661a8c21a814a80430034000909d019a07fc0208003004a005c01080270502012c05b8323094a0734202896d17ae54640d84021a13a033402880210002003484e81ff0082009400b8301019a000c016830304f606ac03885fd00e900b6000925d008242745e99519178100a600680b7029d0096000909d00a2097c01982068013000484e8051019e0a8406e80a921b60222001c00d00024274028801303fe000c004801f064203340128029002e00cc015c07f01be02f2014c00d001e00a2012c00100a2007c020801102a6005c4a78955006623cc8e180238002003414082fd213a0f6c05e40098002003400182fd05025e3484e800f0026202c0ff811f084e042c1068669291200240c38179043d000e0068001213a003c009880b03fe01440138003047a0aac011839300320054103859f04f6270c195834305aa1e8c2ba805f0122144c2b48d8b0d0616a4242802500860dc424a875523b90096000909d03fe01442b5801b0541008e0068001001e000c11e8027213a004c0ff82d900a2007c0209191002e255401991c3237602f2001c00d0002009c84e801303fe0b6402881ef002a007c1a58041232225548e18003036601c41fc40038002010484e801303fe46444a49185000615d49fd800d000215d4020909d002607fc8c88949254e253c47980cd00ee01ec21d80510542030c062856b08a24c2c07180830e2241748b5837509da06dc02b4015801a00642d2400fa13a003400081b900e6004c1c081ff001e0484597812b019a10140af801501f6054c14089490b3a46142ba93fb00f100560288001002a004c38f8121019a01040ff80710702008401280272322008c4a88575055e456c2ce4025801a0c0405b8537004a0a042ce40258b2652241564023a3222544157856b0f76123c88781271ed1008600080a517aa28945e14015800200340098121008207fc2cf8045084e081c2ba802700a2029c2b5895b0115003e00081b9002607fc038838100e60044007801500a20084021801f0eaa04ac2cf903b223a057c6fc8f6d0aea14c41d7910716be09fa010c001002a014401381b9002600440ff813d002e054c4a7895511e6470c00e801b0066568a00ec001019a01040ff80710186031405e87592bc64e6422780970c1205ca00ac00d0002003c0dc8013002207fc0388281023616742ba801d0082005c066815312aa46f400d91c31276030c06280bd002a4e643ac80be803715bc00b400f801a00040dc8013002207fc03885fd001e0a04213859d0aea005400d801da972007a00dc04100b900560068001002607fc0388043020e04bc05e804b165e1a243ac82ef01b9003e00085fd002206e400981ff00e2014400785a50b3a007c2ba8041019a01740a996910179003e00680110f4606e4009838104f60d1418a832f13863f6c12c8d67073601ba004c0b301090016006827b0291000e006859d050a167a000c00d00b60c74007801d0012000c0108627004a006c000847d00e20e0400294330172008c06481bc800b01c41c0819b037a43e4002848b1d6d000600d847d003a003c01086270012000400a831d00e20e040dd85970172028a00dc00d003a003c010953f0006000400a801b004e01ac26a802b0b2e05e42858122805700340138021003a003ca9f806b09aa002418e8015018207a4038838121c60204002817d044100960078015063a01c41c090f4804755ec110402180060074004800f002a0c740388381003643e487a8023001a43d487e844d004e00840c08189030e3fd47b2902f01ca14044688833290643da010c00d05fa023425d831f126a5a0c0bd80fc80070034007801d00121e8c0008015063a01c41c0801b0622095c001802121f243d4011802705fa0eb41df81e30b2e0cdc21b82c3037a3ae47958531099643ca011c47d0916008c75c4003801a007412b83110012003c00a831d00e20e0400d83af07524a24a9f8627000605a4394806909420b5c0168fdd038e009c0a083fd03f1008ea198181030e0882010c00d04ae0ea4a9f862721d6439c0b4802d004e122c75b94331fba128200ec00d001e005418e80710702006c00e851101310076007831d00e20e0404c800d063a01c41c0800f002a43d400d90fd089a43e4000825f21fe165c81780e5003a11f405b85011d72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41818 : (runProg 6 (evenMask 217) (s41818,get4 s41818 0) p41818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h64 h78 h91 h96 h106 h107 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u112 (R u107 (R u106 Z2269 106) 107) 112)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s41818 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,Z7351,(R u1 Z4 1)⟩,⟨Z950,(R Z4321 u91 91),Z950,Z950⟩,⟨(R u65 Z1698 65),Z5391,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R Z6448 u64 64),Z2668,Z2668⟩⟩,⟨⟨Z175,Z3574,(R Z7566 u64 64),Z175⟩,⟨Z1105,Z4552,Z1105,Z1105⟩,⟨Z1928,Z5526,Z1928,Z1928⟩,⟨(R u53 Z2758 53),(R (R Z6686 u64 64) u108 108),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3783,Z7706,(R u1 Z392 1)⟩,⟨(R Z1233 u96 96),Z5074,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2056 u48 48),Z5746,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2910,(R Z6923 u31 31),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z686 78),Z4144,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5205,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u112 Z2429 112),(R Z6098 u64 64),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3087,(R Z7164 u108 108),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z7424,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4364 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1765,Z5413,Z1765,Z1765⟩,⟨Z2697,Z6493,Z2697,Z2697⟩⟩,⟨⟨Z228,Z3619,Z7633,Z228⟩,⟨Z1128,Z4673,Z1128,Z1128⟩,⟨Z1969,Z5564,Z1969,Z1969⟩,⟨Z2805,Z6781,Z2805,Z2805⟩⟩,⟨⟨(R u106 Z470 106),Z3826,(R (R Z7736 u31 31) u108 108),(R u106 Z470 106)⟩,⟨Z1300,(R Z5098 u91 91),Z1300,Z1300⟩,⟨(R u57 Z2102 57),Z5834,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),Z6972,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4184,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1485,Z5254,Z1485,Z1485⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6193,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7199,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3462,Z7450,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1032 53),Z4416,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R Z5451 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2718,(R Z6533 u31 31),Z2718,Z2718⟩⟩,⟨⟨(R u15 Z301 15),Z3679,(R Z7653 u31 31),(R u15 Z301 15)⟩,⟨Z1164,Z4701,Z1164,Z1164⟩,⟨Z2001,Z5586,Z2001,Z2001⟩,⟨(R u117 Z2843 117),(R Z6834 u108 108),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3862,(R (R (R Z7790 u31 31) u64 64) u108 108),(R u4 Z551 4)⟩,⟨Z1334,Z5135,Z1334,Z1334⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),Z5865,(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,⟨(R u121 Z2974 121),(R (R Z7004 u31 31) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4244,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1515 32),(R Z5316 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2583,Z6294,Z2583,Z2583⟩,⟨(R Z3209 u110 110),(R Z7247 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3533,(R Z7487 u64 64),(R u4 Z155 4)⟩,⟨Z1078,Z4508,Z1078,Z1078⟩,⟨(R u53 Z1874 53),(R Z5495 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),(R Z6565 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3732,(R Z7687 u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1193 32),Z4729,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2026,Z5701,Z2026,Z2026⟩,⟨Z2893,(R (R Z6877 u64 64) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z599,Z3885,(R Z7838 u110 110),Z599⟩,⟨(R u32 Z1395 32),Z5180,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2336,Z5990,Z2336,Z2336⟩,⟨(R u121 Z3026 121),(R Z7117 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z908,Z4292,Z908,Z908⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5339,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2639,Z6358,Z2639,Z2639⟩,⟨Z3261,(R Z7298 u31 31),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3333,(R Z7361 u64 64),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),(R Z4345 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1734 u42 42),Z5395,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2675,Z6456,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z182 1),Z3585,Z7575,(R u1 Z182 1)⟩,⟨Z1114,Z4629,Z1114,Z1114⟩,⟨Z1937,Z5530,Z1937,Z1937⟩,⟨(R u53 Z2762 53),(R Z6706 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3789,(R Z7719 u110 110),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5082,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2064 112),Z5751,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2917 57),Z6934,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4165,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1446 u96 96),(R Z5216 u91 91),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2435 112),Z6114,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R Z3099 u108 108),Z7177,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3382,Z7431,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R Z4368 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1789 u43 43),Z5417,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2701,(R Z6497 u31 31),Z2701,Z2701⟩⟩,⟨⟨(R Z253 u14 14),Z3635,Z7640,(R Z253 u14 14)⟩,⟨Z1135,Z4680,Z1135,Z1135⟩,⟨(R Z1974 u110 110),Z5574,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2809 53),Z6795,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3830,(R Z7744 u110 110),(R u78 Z478 78)⟩,⟨Z1310,Z5103,Z1310,Z1310⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110),Z5853,(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110)⟩,⟨(R u121 Z2938 121),Z6982,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4188,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1497,Z5288,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6214 u108 108),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3178,(R Z7226 u64 64),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,(R (R Z7456 u31 31) u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),Z4469,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1834 4),(R Z5458 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z6541,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3686,(R Z7657 u31 31),(R Z328 u79 79)⟩,⟨Z1172,Z4708,Z1172,Z1172⟩,⟨Z2007,Z5681,Z2007,Z2007⟩,⟨(R u117 Z2847 117),(R Z6839 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3873,(R (R Z7796 u31 31) u64 64),(R u4 Z560 4)⟩,⟨Z1338,Z5144,Z1338,Z1338⟩,⟨(R (R Z2268 u42 42) u48 48),Z5869,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7021 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4253 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1533,(R Z5323 u91 91),Z1533,Z1533⟩,⟨Z2600,Z6309,Z2600,Z2600⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7262 u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3539,(R Z7503 u31 31),(R u68 Z160 68)⟩,⟨Z1088,Z4524,Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R Z5499 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2745 117),(R Z6592 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3741,(R Z7692 u108 108),(R u68 Z361 68)⟩,⟨(R u32 Z1202 32),Z5057,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,Z5705,Z2030,Z2030⟩,⟨Z2897,(R Z6900 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z631 78),Z3954,(R (R Z7843 u108 108) u110 110),(R u78 Z631 78)⟩,⟨(R u32 Z1401 32),Z5185,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2347 u105 105),Z6022,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7124 u110 110),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨Z915,Z4300,Z915,Z915⟩,⟨(R u32 Z1617 32),Z5358,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2648,Z6378,Z2648,Z2648⟩,⟨Z3295,Z7322,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,Z7385,(R u1 Z17 1)⟩,⟨(R u4 Z973 4),(R Z4353 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1743 106),Z5405,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2680,Z6481,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z207 65),Z3594,Z7586,(R u65 Z207 65)⟩,⟨Z1119,Z4637,Z1119,Z1119⟩,⟨Z1947,Z5537,Z1947,Z1947⟩,⟨(R u117 Z2782 117),Z6716,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3797,(R (R Z7726 u64 64) u108 108),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5086,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,Z5826,Z2068,Z2068⟩,⟨(R u57 Z2921 57),(R Z6942 u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4172,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1471 u31 31),Z5224,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u107 Z2444 107),Z6130,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R Z3103 u108 108),(R Z7187 u64 64),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3413,Z7437,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z4404,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u107 Z1799 107),(R Z5426 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2706,(R Z6514 u108 108),Z2706,Z2706⟩⟩,⟨⟨Z264,Z3644,Z7644,Z264⟩,⟨(R Z1153 u31 31),Z4685,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1978,Z5578,Z1978,Z1978⟩,⟨(R u53 Z2819 53),Z6819,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,Z3835,(R (R Z7762 u64 64) u108 108),Z493⟩,⟨Z1314,Z5111,Z1314,Z1314⟩,⟨(R u107 Z2233 107),Z5857,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R Z6987 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4205,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u32 Z1501 32),Z5307,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6238,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3182 u64 64),(R Z7237 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3501,(R (R Z7460 u31 31) u64 64),(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),Z4496,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1848 68),(R Z5463 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),(R Z6549 u108 108),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3691,(R Z7672 u64 64),(R Z333 u79 79)⟩,⟨Z1178,Z4715,Z1178,Z1178⟩,⟨Z2012,Z5685,Z2012,Z2012⟩,⟨(R Z2880 u64 64),(R (R Z6855 u31 31) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z3877,(R Z7818 u108 108),(R u4 Z566 4)⟩,⟨Z1351,Z5166,Z1351,Z1351⟩,⟨Z2302,Z5914,Z2302,Z2302⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7033 u64 64) u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z882,Z4265,Z882,Z882⟩,⟨(R u78 Z1543 78),Z5328,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2608,Z6326,Z2608,Z2608⟩,⟨Z3243,(R Z7282 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3547,Z7519,(R u68 Z167 68)⟩,⟨Z1097,Z4536,Z1097,Z1097⟩,⟨(R u117 Z1909 117),(R Z5503 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),(R Z6634 u108 108),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3749,(R Z7696 u64 64),(R u68 Z371 68)⟩,⟨Z1212,Z5062,Z1212,Z1212⟩,⟨Z2040,Z5730,Z2040,Z2040⟩,⟨Z2902,Z6906,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z635 78),Z3970,(R (R Z7848 u64 64) u108 108),(R u78 Z635 78)⟩,⟨(R u32 Z1406 32),Z5189,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6046,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3072,Z7129,Z3072,Z3072⟩⟩,⟨⟨Z922,Z4304,Z922,Z922⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5362,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2659,Z6406,Z2659,Z2659⟩,⟨(R u112 Z3302 112),(R Z7342 u64 64),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3355,(R Z7396 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z982 4),(R Z4359 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1750,Z5409,Z1750,Z1750⟩,⟨Z2689,(R Z6489 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z214 65),Z3614,(R Z7617 u64 64),(R u65 Z214 65)⟩,⟨Z1124,Z4644,Z1124,Z1124⟩,⟨Z1957,Z5541,Z1957,Z1957⟩,⟨(R u117 Z2786 117),Z6737,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3803,Z7730,(R Z461 u14 14)⟩,⟨(R u121 Z1280 121),(R Z5091 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2073 112),Z5830,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2928 57),(R Z6958 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4179,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1475,Z5231,Z1475,Z1475⟩,⟨(R u112 Z2500 112),Z6162,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7192,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3420,Z7441,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,Z4408,Z1018,Z1018⟩,⟨Z1814,(R Z5430 u91 91),Z1814,Z1814⟩,⟨Z2714,Z6526,Z2714,Z2714⟩⟩,⟨⟨Z277,Z3671,(R Z7648 u110 110),Z277⟩,⟨Z1160,Z4693,Z1160,Z1160⟩,⟨Z1986,Z5582,Z1986,Z1986⟩,⟨(R u117 Z2833 117),(R Z6830 u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u107 Z523 107),Z3858,(R Z7768 u64 64),(R u107 Z523 107)⟩,⟨Z1326,Z5130,Z1326,Z1326⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),Z5861,(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨(R u57 Z2951 57),(R Z6991 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4224,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1507,Z5311,Z1507,Z1507⟩,⟨Z2560,Z6266,Z2560,Z2560⟩,⟨(R Z3205 u110 110),Z7242,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3527,(R (R Z7482 u64 64) u108 108),(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),Z4503,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1860 68),(R Z5485 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2737 117),Z6557,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3726,(R (R Z7681 u64 64) u108 108),(R u4 Z340 4)⟩,⟨Z1182,Z4721,Z1182,Z1182⟩,⟨Z2022,Z5697,Z2022,Z2022⟩,⟨(R Z2884 u64 64),(R Z6862 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z3881,(R Z7831 u64 64),(R u68 Z583 68)⟩,⟨Z1365,Z5170,Z1365,Z1365⟩,⟨Z2318,Z5974,Z2318,Z2318⟩,⟨(R u57 Z3003 57),Z7071,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z895,Z4281,Z895,Z895⟩,⟨(R Z1548 u96 96),Z5335,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2623,Z6342,Z2623,Z2623⟩,⟨Z3247,(R Z7291 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3566,(R (R Z7538 u31 31) u64 64),(R u68 Z171 68)⟩,⟨Z1101,Z4544,Z1101,Z1101⟩,⟨(R u117 Z1917 117),(R Z5507 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2754 53),Z6666,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3776,(R (R Z7701 u31 31) u110 110),(R u68 Z378 68)⟩,⟨Z1224,Z5070,Z1224,Z1224⟩,⟨(R Z2052 u48 48),Z5742,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2906,Z6914,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z680 78),Z4133,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1418,Z5194,Z1418,Z1418⟩,⟨(R u15 Z2416 15),Z6074,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3077 u64 64),(R Z7148 u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z941,Z4309,Z941,Z941⟩,⟨(R (R u32 Z1632 32) u64 64),Z5369,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2663,Z6426,Z2663,Z2663⟩,⟨Z3317,Z7347,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,(R Z7352 u64 64),(R u1 Z6 1)⟩,⟨Z956,(R Z4324 u91 91),Z956,Z956⟩,⟨(R Z1706 u105 105),Z5392,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2671,Z6450,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z176 1),Z3575,Z7567,(R u1 Z176 1)⟩,⟨Z1108,Z4625,Z1108,Z1108⟩,⟨Z1929,Z5527,Z1929,Z1929⟩,⟨(R u53 Z2759 53),(R Z6690 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3784,(R Z7708 u110 110),(R u1 Z398 1)⟩,⟨(R Z1234 u96 96),Z5076,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2058 112),Z5747,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2911,(R Z6928 u110 110),Z2911,Z2911⟩⟩,⟨⟨(R u78 Z689 78),Z4145,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5206,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u112 Z2430 112),(R Z6100 u64 64),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3089,(R (R Z7169 u64 64) u110 110),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R Z7425 u31 31),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4365 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1771,Z5414,Z1771,Z1771⟩,⟨Z2698,Z6494,Z2698,Z2698⟩⟩,⟨⟨(R Z249 u14 14),Z3620,(R Z7634 u31 31),(R Z249 u14 14)⟩,⟨Z1129,Z4676,Z1129,Z1129⟩,⟨(R Z1971 u110 110),Z5565,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2806,Z6782,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z472 78),Z3827,(R (R Z7737 u31 31) u110 110),(R u78 Z472 78)⟩,⟨Z1302,(R Z5099 u91 91),Z1302,Z1302⟩,⟨(R u106 Z2182 106),Z5835,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2934 121),(R Z6973 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4185,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1487,Z5264,Z1487,Z1487⟩,⟨(R u112 (R Z2505 u108 108) 112),Z6194,(R u112 (R Z2505 u108 108) 112),(R u112 (R Z2505 u108 108) 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7201 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3465,(R Z7452 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1033 53),Z4417,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1828 4),(R Z5452 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2721 53),(R Z6534 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z304,Z3682,(R Z7654 u31 31),Z304⟩,⟨Z1165,Z4704,Z1165,Z1165⟩,⟨Z2003,Z5655,Z2003,Z2003⟩,⟨(R u117 Z2844 117),(R Z6835 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3864,(R (R Z7791 u31 31) u110 110),(R u4 Z554 4)⟩,⟨Z1335,Z5136,Z1335,Z1335⟩,⟨(R (R (R Z2265 u42 42) u43 43) u48 48),Z5866,(R (R (R Z2265 u42 42) u43 43) u48 48),(R (R (R Z2265 u42 42) u43 43) u48 48)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7006 u31 31),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4245,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1518,(R Z5319 u91 91),Z1518,Z1518⟩,⟨Z2585,Z6298,Z2585,Z2585⟩,⟨Z3211,(R Z7248 u31 31),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3534,(R Z7500 u64 64),(R u4 Z156 4)⟩,⟨Z1081,Z4509,Z1081,Z1081⟩,⟨(R u53 Z1879 53),(R Z5496 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),(R Z6566 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3733,(R Z7688 u31 31),(R u4 Z351 4)⟩,⟨(R u32 Z1196 32),Z4730,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2027,Z5702,Z2027,Z2027⟩,⟨Z2894,(R (R Z6880 u64 64) u110 110),Z2894,Z2894⟩⟩,⟨⟨(R u15 Z612 15),Z3886,(R (R Z7839 u64 64) u110 110),(R u15 Z612 15)⟩,⟨Z1398,Z5181,Z1398,Z1398⟩,⟨(R (R Z2342 u105 105) u110 110),Z6002,(R (R Z2342 u105 105) u110 110),(R (R Z2342 u105 105) u110 110)⟩,⟨(R u121 Z3027 121),Z7118,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z911,Z4293,Z911,Z911⟩,⟨(R (R Z1603 u79 79) u96 96),Z5352,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2645,Z6361,Z2645,Z2645⟩,⟨Z3263,(R Z7303 u110 110),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3335,(R Z7367 u31 31),(R u1 Z14 1)⟩,⟨(R Z968 u91 91),(R Z4348 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1735,Z5396,Z1735,Z1735⟩,⟨Z2677,(R Z6458 u31 31),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z186 1),Z3589,Z7576,(R u1 Z186 1)⟩,⟨Z1115,Z4633,Z1115,Z1115⟩,⟨Z1939,Z5531,Z1939,Z1939⟩,⟨(R u53 Z2763 53),(R Z6708 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3792,Z7720,(R u65 Z418 65)⟩,⟨(R u57 Z1245 57),Z5083,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2065 112),Z5752,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2918 57),Z6935,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4167,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1447,(R Z5218 u91 91),Z1447,Z1447⟩,⟨(R u107 Z2438 107),Z6118,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3100,(R Z7179 u31 31),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3384,(R Z7433 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z4380,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1790 u43 43),(R Z5419 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2703,(R Z6498 u31 31),Z2703,Z2703⟩⟩,⟨⟨(R Z254 u14 14),Z3637,Z7641,(R Z254 u14 14)⟩,⟨Z1141,Z4681,Z1141,Z1141⟩,⟨(R Z1975 u110 110),Z5575,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2810 53),Z6796,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z3831,(R Z7747 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1311,Z5104,Z1311,Z1311⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u108 108),Z5854,(R (R u106 (R Z2186 u105 105) 106) u108 108),(R (R u106 (R Z2186 u105 105) 106) u108 108)⟩,⟨(R u121 Z2941 121),(R Z6983 u31 31),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u15 Z726 15) u31 31),Z4192,(R (R u15 Z726 15) u31 31),(R (R u15 Z726 15) u31 31)⟩,⟨Z1498,Z5290,Z1498,Z1498⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6218 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3179 u64 64),Z7227,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3493,(R (R Z7457 u31 31) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),Z4472,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1836 4),(R Z5460 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z6542,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3688,(R Z7658 u31 31),(R Z329 u79 79)⟩,⟨Z1175,Z4710,Z1175,Z1175⟩,⟨Z2008,Z5682,Z2008,Z2008⟩,⟨(R u117 Z2848 117),(R Z6847 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3874,(R Z7798 u108 108),(R u4 Z561 4)⟩,⟨Z1339,Z5145,Z1339,Z1339⟩,⟨Z2295,Z5870,Z2295,Z2295⟩,⟨(R u121 Z2979 121),(R Z7026 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z859,(R Z4255 u91 91),Z859,Z859⟩,⟨(R u78 Z1534 78),(R Z5324 u91 91),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2601,Z6310,Z2601,Z2601⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7263 u31 31),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3540,(R Z7511 u64 64),(R u68 Z161 68)⟩,⟨Z1090,Z4529,Z1090,Z1090⟩,⟨(R u117 Z1903 117),(R Z5500 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2747 117),(R Z6594 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3743,(R Z7693 u110 110),(R u68 Z365 68)⟩,⟨Z1205,(R Z5058 u91 91),Z1205,Z1205⟩,⟨Z2033,Z5706,Z2033,Z2033⟩,⟨Z2899,Z6901,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z632 78),Z3958,(R (R Z7844 u108 108) u110 110),(R u78 Z632 78)⟩,⟨Z1403,Z5186,Z1403,Z1403⟩,⟨Z2356,Z6034,Z2356,Z2356⟩,⟨(R u121 (R u107 Z3039 107) 121),Z7125,(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨Z916,Z4301,Z916,Z916⟩,⟨(R u32 Z1618 32),Z5359,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2649,(R Z6382 u108 108),Z2649,Z2649⟩,⟨(R u112 Z3296 112),Z7332,(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z7387 u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4354 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1744,Z5406,Z1744,Z1744⟩,⟨Z2681,Z6482,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z208 65),Z3595,(R Z7587 u64 64),(R u65 Z208 65)⟩,⟨Z1121,Z4640,Z1121,Z1121⟩,⟨Z1949,Z5538,Z1949,Z1949⟩,⟨(R u117 Z2783 117),Z6719,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3799,(R Z7727 u110 110),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),Z5087,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2070 112),Z5827,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2922 57),Z6943,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4173,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1472,Z5227,Z1472,Z1472⟩,⟨(R u112 Z2488 112),Z6142,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨(R Z3104 u108 108),Z7189,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3415,Z7438,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z4405,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u107 Z1802 107),(R Z5427 u91 91),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2709,(R Z6517 u110 110),Z2709,Z2709⟩⟩,⟨⟨(R u78 Z268 78),Z3645,Z7645,(R u78 Z268 78)⟩,⟨(R Z1154 u31 31),Z4688,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1981,Z5579,Z1981,Z1981⟩,⟨(R u53 Z2820 53),Z6823,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z499 15),Z3837,(R Z7763 u110 110),(R u15 Z499 15)⟩,⟨Z1316,Z5112,Z1316,Z1316⟩,⟨(R u107 Z2234 107),Z5858,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u57 Z2947 57),(R Z6988 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,Z4208,Z758,Z758⟩,⟨(R u32 Z1502 32),Z5308,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6250,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3183,Z7238,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3503,(R Z7467 u64 64),(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),Z4497,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1851 68),(R Z5482 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R Z6550 u108 108),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3692,Z7675,Z334⟩,⟨Z1179,Z4716,Z1179,Z1179⟩,⟨Z2016,Z5686,Z2016,Z2016⟩,⟨(R Z2881 u64 64),(R Z6858 u108 108),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z3878,Z7821,(R u68 Z574 68)⟩,⟨(R Z1362 u31 31),Z5167,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2304,Z5962,Z2304,Z2304⟩,⟨Z2999,(R Z7035 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z885,Z4267,Z885,Z885⟩,⟨Z1544,Z5329,Z1544,Z1544⟩,⟨Z2610,(R Z6330 u108 108),Z2610,Z2610⟩,⟨Z3244,(R (R Z7286 u64 64) u108 108),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3550,(R Z7521 u64 64),(R u68 Z168 68)⟩,⟨Z1098,Z4538,Z1098,Z1098⟩,⟨(R u117 Z1911 117),(R Z5504 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),Z6646,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3756,(R Z7698 u31 31),(R u68 Z372 68)⟩,⟨Z1215,Z5065,Z1215,Z1215⟩,⟨Z2042,Z5739,Z2042,Z2042⟩,⟨Z2903,Z6907,Z2903,Z2903⟩⟩,⟨⟨Z644,Z4124,(R (R Z7850 u64 64) u110 110),Z644⟩,⟨(R u32 Z1407 32),Z5190,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6058,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3073 u64 64),(R Z7136 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z935,Z4305,Z935,Z935⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5365,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2660,Z6409,Z2660,Z2660⟩,⟨(R u112 Z3304 112),Z7343,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,Z7400,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),(R Z4360 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z1752 106),Z5410,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2690,(R Z6490 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z218 65),Z3615,(R Z7622 u64 64),(R u65 Z218 65)⟩,⟨Z1125,Z4645,Z1125,Z1125⟩,⟨Z1962,Z5561,Z1962,Z1962⟩,⟨(R u117 Z2787 117),Z6746,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3806,(R Z7731 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1282 u91 91),(R Z5094 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u112 Z2076 112),Z5831,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2929 57),Z6960,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4180,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1476,Z5232,Z1476,Z1476⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),Z6170,(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7193 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3422,(R Z7443 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4409,Z1023,Z1023⟩,⟨Z1818,(R Z5446 u91 91),Z1818,Z1818⟩,⟨Z2715,(R Z6529 u64 64),Z2715,Z2715⟩⟩,⟨⟨Z281,Z3674,Z7649,Z281⟩,⟨Z1161,Z4696,Z1161,Z1161⟩,⟨Z1995,Z5583,Z1995,Z1995⟩,⟨(R u117 Z2834 117),Z6831,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3859,(R (R Z7781 u31 31) u64 64),(R (R Z540 u79 79) u91 91)⟩,⟨Z1328,Z5132,Z1328,Z1328⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),Z5862,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨(R u57 Z2953 57),(R Z6992 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4232,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1509,Z5312,Z1509,Z1509⟩,⟨Z2576,Z6270,Z2576,Z2576⟩,⟨Z3206,(R Z7243 u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3528,(R Z7483 u110 110),(R u4 Z151 4)⟩,⟨(R u117 Z1067 117),Z4504,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R Z5486 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z6558,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3727,(R Z7682 u110 110),(R u4 Z341 4)⟩,⟨(R u32 Z1184 32),Z4724,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2023,Z5698,Z2023,Z2023⟩,⟨(R Z2885 u64 64),(R Z6868 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z3882,(R Z7832 u64 64),(R u68 Z586 68)⟩,⟨(R Z1366 u31 31),Z5171,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2319,Z5982,Z2319,Z2319⟩,⟨(R u57 Z3010 57),(R Z7086 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z897,Z4284,Z897,Z897⟩,⟨Z1594,Z5336,Z1594,Z1594⟩,⟨Z2634,(R Z6346 u64 64),Z2634,Z2634⟩,⟨Z3258,(R Z7292 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3568,(R Z7545 u64 64),(R u68 Z172 68)⟩,⟨Z1102,Z4545,Z1102,Z1102⟩,⟨Z1919,(R Z5508 u91 91),Z1919,Z1919⟩,⟨(R u53 Z2755 53),(R Z6670 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3778,(R Z7702 u31 31),(R u68 Z379 68)⟩,⟨(R Z1229 u96 96),Z5071,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2053,Z5743,Z2053,Z2053⟩,⟨Z2907,(R Z6916 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z681 78),Z4135,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1435,Z5200,Z1435,Z1435⟩,⟨(R u15 Z2417 15),Z6078,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3078 u64 64),(R Z7151 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z942,Z4310,Z942,Z942⟩,⟨(R u1 Z1663 1),Z5370,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z6430 u108 108),Z2665,Z2665⟩,⟨Z3320,(R Z7348 u108 108),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R Z7353 u31 31),(R u1 Z7 1)⟩,⟨(R Z964 u91 91),(R Z4328 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1712,Z5393,Z1712,Z1712⟩,⟨Z2672,Z6453,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z180 1),Z3577,Z7568,(R u1 Z180 1)⟩,⟨Z1110,Z4626,Z1110,Z1110⟩,⟨Z1933,Z5528,Z1933,Z1933⟩,⟨(R u53 Z2760 53),(R Z6694 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3786,(R Z7711 u64 64),(R u1 Z405 1)⟩,⟨Z1235,Z5077,Z1235,Z1235⟩,⟨Z2059,Z5748,Z2059,Z2059⟩,⟨(R u57 Z2914 57),Z6929,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4148,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1444 u91 91),Z5207,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 (R u107 Z2432 107) 112),Z6102,(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3091,Z7173,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3376,Z7428,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4366 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1777,Z5415,Z1777,Z1777⟩,⟨Z2699,Z6495,Z2699,Z2699⟩⟩,⟨⟨(R Z250 u14 14),Z3632,Z7637,(R Z250 u14 14)⟩,⟨Z1130,Z4677,Z1130,Z1130⟩,⟨(R Z1972 u110 110),Z5572,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2807 53),Z6783,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z3828,(R Z7738 u31 31),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1305,(R Z5100 u91 91),Z1305,Z1305⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110),Z5836,(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110)⟩,⟨(R u121 Z2935 121),Z6979,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z718 15),Z4186,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1495,Z5266,Z1495,Z1495⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),Z6206,(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,⟨Z3158,Z7216,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3467,(R Z7454 u31 31),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1036 53),Z4419,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1831 4),(R Z5453 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),(R Z6536 u31 31),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z310,Z3683,(R (R Z7655 u31 31) u108 108),Z310⟩,⟨Z1166,Z4705,Z1166,Z1166⟩,⟨Z2004,Z5660,Z2004,Z2004⟩,⟨(R u117 Z2845 117),Z6836,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3866,(R (R (R Z7793 u31 31) u64 64) u110 110),(R u4 Z555 4)⟩,⟨Z1336,Z5137,Z1336,Z1336⟩,⟨(R (R Z2266 u42 42) u43 43),Z5867,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u121 Z2976 121),(R (R Z7008 u31 31) u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4248,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1531,(R Z5321 u91 91),Z1531,Z1531⟩,⟨Z2598,Z6302,Z2598,Z2598⟩,⟨(R Z3232 u64 64),Z7254,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3536,Z7501,(R u4 Z157 4)⟩,⟨Z1084,Z4511,Z1084,Z1084⟩,⟨(R u53 Z1885 53),(R Z5497 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),(R Z6568 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3735,Z7690,(R u4 Z352 4)⟩,⟨(R u32 Z1197 32),Z4731,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2028,Z5703,Z2028,Z2028⟩,⟨Z2895,(R Z6883 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z614 15),Z3926,(R Z7841 u64 64),(R u15 Z614 15)⟩,⟨(R u32 Z1399 32),Z5182,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2344 u105 105) u110 110),Z6006,(R (R Z2344 u105 105) u110 110),(R (R Z2344 u105 105) u110 110)⟩,⟨(R u121 (R u107 Z3028 107) 121),(R Z7119 u31 31),(R u121 (R u107 Z3028 107) 121),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨Z913,Z4296,Z913,Z913⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5355,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2646,Z6362,Z2646,Z2646⟩,⟨Z3292,Z7304,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R Z7368 u31 31),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R Z4349 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1736 u42 42),Z5403,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,Z6470,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z202 65),Z3591,(R Z7577 u64 64),(R u65 Z202 65)⟩,⟨Z1116,Z4635,Z1116,Z1116⟩,⟨Z1942,Z5534,Z1942,Z1942⟩,⟨(R u117 Z2780 117),(R Z6710 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3793,(R Z7722 u64 64),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5084,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2066,Z5824,Z2066,Z2066⟩,⟨(R u57 Z2919 57),Z6936,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4168,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1469 u31 31),(R Z5220 u91 91),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u107 Z2439 107),Z6126,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R Z3101 u108 108),(R Z7184 u110 110),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3408,Z7434,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z4392,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1791 u43 43),(R Z5423 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2704,Z6506,Z2704,Z2704⟩⟩,⟨⟨(R u78 Z262 78),Z3641,(R Z7642 u64 64),(R u78 Z262 78)⟩,⟨(R Z1151 u31 31),Z4683,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z1976 u110 110),Z5576,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2817 53),(R Z6805 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3832,(R Z7753 u64 64),(R u106 Z482 106)⟩,⟨Z1312,Z5109,Z1312,Z1312⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z5855,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u121 Z2943 121),Z6985,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z4196 u91 91),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨Z1499,Z5302,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6230 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3180 u64 64),Z7228,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3495,(R Z7458 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),Z4489,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1837 4),(R Z5461 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6545,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z330,Z3689,(R (R Z7659 u31 31) u64 64),Z330⟩,⟨Z1176,Z4712,Z1176,Z1176⟩,⟨Z2009,Z5683,Z2009,Z2009⟩,⟨Z2859,(R (R Z6851 u31 31) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z563 4),Z3875,(R Z7807 u64 64),(R u4 Z563 4)⟩,⟨Z1340,Z5146,Z1340,Z1340⟩,⟨Z2296,Z5871,Z2296,Z2296⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7030 u64 64) u108 108),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z864,(R Z4256 u91 91),Z864,Z864⟩,⟨Z1535,(R Z5325 u91 91),Z1535,Z1535⟩,⟨Z2602,(R Z6314 u31 31),Z2602,Z2602⟩,⟨(R Z3237 u31 31),(R (R Z7264 u31 31) u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3543,Z7512,(R u68 Z162 68)⟩,⟨Z1091,Z4532,Z1091,Z1091⟩,⟨(R u117 Z1905 117),(R Z5501 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),(R (R Z6598 u31 31) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3745,Z7694,(R u68 Z366 68)⟩,⟨Z1209,Z5059,Z1209,Z1209⟩,⟨Z2034,Z5707,Z2034,Z2034⟩,⟨Z2900,Z6902,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z633 78),Z3962,(R (R (R Z7845 u64 64) u108 108) u110 110),(R u78 Z633 78)⟩,⟨Z1404,Z5187,Z1404,Z1404⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6038,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3052,(R Z7127 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z917,Z4302,Z917,Z917⟩,⟨(R u32 Z1620 32),Z5360,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2657,Z6394,Z2657,Z2657⟩,⟨(R u112 Z3298 112),Z7333,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R Z7389 u108 108),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4355 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1746 106),Z5407,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2683,Z6486,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z212 65),Z3596,(R Z7593 u110 110),(R u65 Z212 65)⟩,⟨Z1122,Z4641,Z1122,Z1122⟩,⟨Z1951,Z5539,Z1951,Z1951⟩,⟨(R u117 Z2784 117),Z6720,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z436 u105 105),Z3800,(R Z7728 u110 110),(R Z436 u105 105)⟩,⟨(R u121 Z1271 121),(R Z5088 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2071 112),Z5828,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2926 57),(R Z6945 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4176,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1473 u31 31),Z5229,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u112 Z2489 112),Z6146,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7190,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3417,(R Z7439 u108 108),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z4406,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u107 Z1805 107),(R Z5428 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2710,(R Z6518 u110 110),Z2710,Z2710⟩⟩,⟨⟨(R u78 Z269 78),Z3647,Z7646,(R u78 Z269 78)⟩,⟨Z1157,Z4689,Z1157,Z1157⟩,⟨Z1982,Z5580,Z1982,Z1982⟩,⟨(R u53 Z2821 53),(R Z6828 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z505 15),Z3841,(R (R Z7765 u64 64) u110 110),(R u15 Z505 15)⟩,⟨Z1319,Z5113,Z1319,Z1319⟩,⟨(R u107 Z2235 107),Z5859,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u57 Z2948 57),Z6989,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4209,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1504 32),Z5309,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6253,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3197,(R Z7239 u31 31),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3505,(R Z7473 u64 64),(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),Z4500,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),(R Z5483 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),(R Z6553 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3696,(R Z7677 u64 64),(R u4 Z335 4)⟩,⟨Z1180,Z4717,Z1180,Z1180⟩,⟨Z2018,Z5695,Z2018,Z2018⟩,⟨Z2882,(R Z6859 u110 110),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z577 68),Z3879,(R Z7822 u64 64),(R u68 Z577 68)⟩,⟨(R Z1363 u31 31),Z5168,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2308,Z5966,Z2308,Z2308⟩,⟨(R u57 Z3000 57),(R Z7036 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z887,Z4268,Z887,Z887⟩,⟨(R u78 Z1545 78),Z5332,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2611,(R Z6334 u110 110),Z2611,Z2611⟩,⟨Z3245,(R Z7287 u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3563,(R Z7522 u31 31),(R u68 Z169 68)⟩,⟨Z1099,Z4540,Z1099,Z1099⟩,⟨(R u117 Z1913 117),(R Z5505 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),(R Z6652 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3763,(R Z7699 u31 31),(R u68 Z373 68)⟩,⟨Z1218,Z5067,Z1218,Z1218⟩,⟨Z2046,Z5740,Z2046,Z2046⟩,⟨Z2904,(R Z6908 u31 31),Z2904,Z2904⟩⟩,⟨⟨(R Z651 u79 79),Z4128,(R (R Z7851 u64 64) u110 110),(R Z651 u79 79)⟩,⟨(R u32 Z1412 32),Z5191,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2401,Z6061,Z2401,Z2401⟩,⟨(R Z3074 u64 64),(R (R Z7140 u31 31) u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z938,Z4307,Z938,Z938⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5367,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2661,Z6410,Z2661,Z2661⟩,⟨(R u112 Z3307 112),(R Z7344 u31 31),(R u112 Z3307 112),(R u112 Z3307 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,Z7412,(R u65 Z26 65)⟩,⟨(R u4 Z986 4),(R Z4361 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z1755 106),Z5411,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2693,(R Z6491 u64 64),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z219 65),Z3616,(R Z7627 u110 110),(R u65 Z219 65)⟩,⟨Z1126,Z4647,Z1126,Z1126⟩,⟨Z1963,Z5562,Z1963,Z1963⟩,⟨(R u117 Z2788 117),Z6753,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3809,(R Z7732 u64 64),(R Z464 u42 42)⟩,⟨Z1288,(R Z5096 u91 91),Z1288,Z1288⟩,⟨Z2079,Z5832,Z2079,Z2079⟩,⟨(R u121 Z2930 121),(R Z6970 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4181,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1479,Z5233,Z1479,Z1479⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),Z6174,(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7197 u108 108),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3424,(R Z7444 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z4412,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1822 4),(R Z5448 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,(R Z6530 u64 64),Z2716,Z2716⟩⟩,⟨⟨(R u15 Z290 15),Z3675,Z7650,(R u15 Z290 15)⟩,⟨Z1162,Z4697,Z1162,Z1162⟩,⟨Z1998,Z5584,Z1998,Z1998⟩,⟨(R u117 Z2835 117),Z6832,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z546,Z3860,(R Z7784 u31 31),Z546⟩,⟨Z1329,Z5133,Z1329,Z1329⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z5863,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨(R u57 Z2955 57),Z6998,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1511 32),(R Z5313 u91 91),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2581,(R Z6274 u108 108),Z2581,Z2581⟩,⟨(R Z3207 u110 110),(R Z7244 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3530,(R Z7484 u110 110),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z4505,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1865 u108 108),(R Z5487 u91 91),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2739 117),Z6561,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3729,(R (R Z7684 u64 64) u110 110),(R u4 Z345 4)⟩,⟨Z1186,Z4725,Z1186,Z1186⟩,⟨Z2024,Z5699,Z2024,Z2024⟩,⟨Z2890,Z6871,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z589 68),Z3883,(R Z7835 u108 108),(R u68 Z589 68)⟩,⟨(R Z1367 u31 31),Z5178,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2320,Z5986,Z2320,Z2320⟩,⟨(R u57 Z3012 57),Z7108,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z901,Z4289,Z901,Z901⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5337,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2635,Z6350,Z2635,Z2635⟩,⟨Z3259,Z7295,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3570,(R Z7551 u64 64),(R u68 Z173 68)⟩,⟨Z1103,Z4546,Z1103,Z1103⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨(R u53 Z2756 53),(R Z6677 u108 108),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z387,Z3780,(R Z7703 u31 31),Z387⟩,⟨(R Z1230 u96 96),Z5072,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2054 u48 48),Z5744,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2908,Z6917,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z683 78),Z4136,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1436,Z5203,Z1436,Z1436⟩,⟨(R u15 Z2421 15),(R Z6082 u108 108),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3083,(R Z7157 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z944,Z4311,Z944,Z944⟩,⟨(R u65 Z1689 65),Z5371,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,⟨Z3321,(R Z7349 u110 110),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3331,Z7359,(R u1 Z9 1)⟩,⟨Z966,(R Z4337 u91 91),Z966,Z966⟩,⟨Z1724,Z5394,Z1724,Z1724⟩,⟨Z2674,Z6454,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z181 1),Z3579,(R Z7569 u31 31),(R u1 Z181 1)⟩,⟨Z1113,Z4628,Z1113,Z1113⟩,⟨Z1935,Z5529,Z1935,Z1935⟩,⟨(R u53 Z2761 53),(R Z6705 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z410,Z3787,(R Z7717 u64 64),Z410⟩,⟨(R u57 Z1239 57),Z5080,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2061 112),Z5750,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2916 57),(R Z6931 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4160,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5208 u91 91),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 (R u107 Z2433 107) 112),Z6110,(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3096,Z7176,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3380,(R Z7430 u110 110),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4367 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1787 u43 43),Z5416,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2700,Z6496,Z2700,Z2700⟩⟩,⟨⟨Z251,Z3633,(R Z7639 u110 110),Z251⟩,⟨Z1132,Z4679,Z1132,Z1132⟩,⟨Z1973,Z5573,Z1973,Z1973⟩,⟨(R u53 Z2808 53),Z6787,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3829,(R (R Z7740 u31 31) u64 64),(R u106 Z476 106)⟩,⟨Z1309,(R Z5101 u91 91),Z1309,Z1309⟩,⟨(R (R (R u106 (R Z2184 u105 105) 106) u108 108) u110 110),Z5837,(R (R (R u106 (R Z2184 u105 105) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u105 105) 106) u108 108) u110 110)⟩,⟨(R u121 Z2936 121),(R Z6981 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4187,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1496,Z5267,Z1496,Z1496⟩,⟨Z2507,Z6210,Z2507,Z2507⟩,⟨Z3177,Z7220,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3488,(R Z7455 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4420,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z5456 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z6537,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z323,Z3684,(R (R Z7656 u31 31) u110 110),Z323⟩,⟨Z1169,Z4706,Z1169,Z1169⟩,⟨Z2005,Z5661,Z2005,Z2005⟩,⟨(R u117 Z2846 117),(R Z6838 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3868,(R (R Z7795 u31 31) u64 64),(R u4 Z557 4)⟩,⟨Z1337,Z5142,Z1337,Z1337⟩,⟨(R (R Z2267 u43 43) u48 48),Z5868,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨(R u121 Z2977 121),(R Z7015 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4252,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1532 78),(R Z5322 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2599,Z6306,Z2599,Z2599⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7256 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3538,Z7502,(R u4 Z158 4)⟩,⟨Z1087,Z4512,Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R Z5498 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2744 117),(R (R Z6581 u31 31) u108 108),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3739,Z7691,(R u4 Z353 4)⟩,⟨(R u32 Z1200 32),Z4732,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2029,Z5704,Z2029,Z2029⟩,⟨Z2896,Z6890,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z615 15),Z3942,(R Z7842 u64 64),(R u15 Z615 15)⟩,⟨(R u32 Z1400 32),Z5183,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2346 u105 105) u110 110),Z6018,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,⟨(R u121 Z3036 121),Z7122,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z914,Z4297,Z914,Z914⟩,⟨(R (R Z1605 u79 79) u91 91),Z5357,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2647,Z6374,Z2647,Z2647⟩,⟨(R u112 Z3293 112),(R Z7306 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R (R Z7369 u31 31) u64 64),(R u1 Z16 1)⟩,⟨Z970,(R Z4352 u91 91),Z970,Z970⟩,⟨(R Z1738 u42 42),Z5404,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2679,(R Z6478 u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z206 65),Z3593,Z7578,(R u65 Z206 65)⟩,⟨Z1117,Z4636,Z1117,Z1117⟩,⟨Z1945,Z5536,Z1945,Z1945⟩,⟨(R u117 Z2781 117),(R Z6712 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3794,(R (R Z7723 u108 108) u110 110),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),Z5085,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 Z2067 112),Z5825,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2920 57),(R Z6937 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4169,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1470 u31 31),Z5223,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2441,Z6129,Z2441,Z2441⟩,⟨(R Z3102 u108 108),Z7185,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3412,(R Z7435 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z4402,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u107 Z1796 107),(R Z5425 u91 91),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2705,Z6510,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z263 78),Z3642,(R Z7643 u31 31),(R u78 Z263 78)⟩,⟨Z1152,Z4684,Z1152,Z1152⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨(R u53 Z2818 53),Z6818,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z3833,(R Z7758 u64 64),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1313,Z5110,Z1313,Z1313⟩,⟨(R u107 Z2232 107),Z5856,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 (R Z2945 u105 105) 121),Z6986,(R u121 (R Z2945 u105 105) 121),(R u121 (R Z2945 u105 105) 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4200,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨Z1500,Z5305,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6234,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3181 u64 64),Z7235,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3498,(R Z7459 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),Z4493,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1838 4),(R Z5462 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6546,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3690,(R Z7666 u64 64),(R Z332 u79 79)⟩,⟨Z1177,Z4713,Z1177,Z1177⟩,⟨Z2010,Z5684,Z2010,Z2010⟩,⟨Z2878,(R Z6853 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z564 4),Z3876,(R (R Z7814 u64 64) u110 110),(R u4 Z564 4)⟩,⟨Z1349,Z5147,Z1349,Z1349⟩,⟨Z2299,Z5872,Z2299,Z2299⟩,⟨(R u121 Z2981 121),(R Z7031 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z879,Z4260,Z879,Z879⟩,⟨(R u78 Z1536 78),(R Z5326 u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2607,Z6322,Z2607,Z2607⟩,⟨Z3242,(R Z7277 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3546,(R Z7513 u31 31),(R u68 Z163 68)⟩,⟨Z1093,Z4533,Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R Z5502 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),(R (R Z6600 u31 31) u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3746,Z7695,(R u68 Z367 68)⟩,⟨Z1211,Z5061,Z1211,Z1211⟩,⟨Z2036,Z5729,Z2036,Z2036⟩,⟨Z2901,Z6905,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z634 78),Z3966,(R (R Z7847 u64 64) u108 108),(R u78 Z634 78)⟩,⟨(R u32 Z1405 32),Z5188,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6042,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3066,(R Z7128 u31 31),Z3066,Z3066⟩⟩,⟨⟨Z921,Z4303,Z921,Z921⟩,⟨(R u32 Z1623 32),Z5361,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2658,(R Z6398 u64 64),Z2658,Z2658⟩,⟨Z3301,Z7340,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R Z7392 u110 110),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z4356 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z1749 106),Z5408,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2684,Z6487,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z213 65),Z3613,(R Z7596 u64 64),(R u65 Z213 65)⟩,⟨Z1123,Z4643,Z1123,Z1123⟩,⟨Z1954,Z5540,Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R Z6730 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z440,Z3801,(R (R Z7729 u64 64) u110 110),Z440⟩,⟨(R u121 Z1279 121),(R Z5090 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2072,Z5829,Z2072,Z2072⟩,⟨(R u57 Z2927 57),Z6948,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4177,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1474,Z5230,Z1474,Z1474⟩,⟨(R u112 Z2490 112),(R Z6150 u108 108),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7191,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3418,(R Z7440 u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z4407,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u107 Z1808 107),(R Z5429 u91 91),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2713,Z6521,Z2713,Z2713⟩⟩,⟨⟨(R u78 Z274 78),Z3651,(R Z7647 u108 108),(R u78 Z274 78)⟩,⟨Z1158,Z4692,Z1158,Z1158⟩,⟨Z1984,Z5581,Z1984,Z1984⟩,⟨(R u53 Z2822 53),Z6829,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z517 u43 43),Z3854,(R Z7767 u64 64),(R Z517 u43 43)⟩,⟨Z1320,Z5114,Z1320,Z1320⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z5860,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨(R u57 Z2950 57),Z6990,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4212,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1505,Z5310,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6258 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3199,Z7241,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3506,(R Z7478 u64 64),(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),Z4501,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),(R Z5484 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),(R Z6554 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3725,(R Z7679 u108 108),(R u4 Z339 4)⟩,⟨Z1181,Z4720,Z1181,Z1181⟩,⟨Z2021,Z5696,Z2021,Z2021⟩,⟨(R Z2883 u64 64),Z6861,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z3880,(R Z7825 u108 108),(R u68 Z580 68)⟩,⟨(R Z1364 u31 31),Z5169,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2316,Z5970,Z2316,Z2316⟩,⟨(R u57 Z3001 57),Z7057,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z888,Z4272,Z888,Z888⟩,⟨(R u78 Z1546 78),Z5334,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2613,Z6338,Z2613,Z2613⟩,⟨Z3246,(R (R Z7289 u64 64) u110 110),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3564,(R Z7530 u64 64),(R u68 Z170 68)⟩,⟨Z1100,Z4541,Z1100,Z1100⟩,⟨(R u117 Z1914 117),(R Z5506 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,(R Z6654 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z377 68),Z3775,(R (R Z7700 u31 31) u108 108),(R u68 Z377 68)⟩,⟨Z1221,Z5069,Z1221,Z1221⟩,⟨(R Z2051 u48 48),Z5741,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2905,(R Z6913 u110 110),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z679 78),(R Z4129 u91 91),(R Z7852 u64 64),(R u78 Z679 78)⟩,⟨(R u32 Z1413 32),Z5192,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2415,(R Z6066 u31 31),Z2415,Z2415⟩,⟨(R Z3075 u64 64),(R (R Z7144 u31 31) u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z940,Z4308,Z940,Z940⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5368,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2662,(R Z6414 u31 31),Z2662,Z2662⟩,⟨(R Z3312 u96 96),Z7346,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,Z7423,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4363 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1761,Z5412,Z1761,Z1761⟩,⟨Z2694,(R Z6492 u64 64),Z2694,Z2694⟩⟩,⟨⟨Z225,Z3617,(R Z7631 u64 64),Z225⟩,⟨Z1127,Z4648,Z1127,Z1127⟩,⟨Z1966,Z5563,Z1966,Z1966⟩,⟨(R u117 Z2789 117),Z6768,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3823,(R Z7735 u31 31),(R (R Z466 u14 14) u42 42)⟩,⟨Z1299,(R Z5097 u91 91),Z1299,Z1299⟩,⟨(R u57 Z2100 57),Z5833,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),Z6971,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4183,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1481,Z5234,Z1481,Z1481⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),Z6182,(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7198 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z7447,Z88⟩,⟨(R u53 Z1030 53),Z4413,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1825 4),(R Z5450 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2717,(R Z6532 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u15 Z296 15),Z3677,(R Z7651 u64 64),(R u15 Z296 15)⟩,⟨Z1163,Z4700,Z1163,Z1163⟩,⟨Z2000,Z5585,Z2000,Z2000⟩,⟨(R u117 Z2836 117),Z6833,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3861,(R (R Z7786 u31 31) u64 64),(R u4 Z548 4)⟩,⟨Z1331,Z5134,Z1331,Z1331⟩,⟨(R (R (R Z2263 u42 42) u43 43) u48 48),Z5864,(R (R (R Z2263 u42 42) u43 43) u48 48),(R (R (R Z2263 u42 42) u43 43) u48 48)⟩,⟨(R u121 Z2973 121),(R Z7000 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4240,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1513 32),(R Z5315 u91 91),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2582,Z6286,Z2582,Z2582⟩,⟨(R Z3208 u110 110),Z7245,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,(R (R Z7485 u64 64) u110 110),(R u4 Z154 4)⟩,⟨Z1076,Z4507,Z1076,Z1076⟩,⟨Z1871,(R Z5494 u91 91),Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6562,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3730,(R Z7686 u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1191 32),Z4728,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2025,Z5700,Z2025,Z2025⟩,⟨Z2891,(R Z6873 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R Z595 u108 108),Z3884,(R Z7837 u110 110),(R Z595 u108 108)⟩,⟨Z1394,Z5179,Z1394,Z1394⟩,⟨Z2321,Z5989,Z2321,Z2321⟩,⟨(R u57 Z3014 57),Z7115,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z903,Z4291,Z903,Z903⟩,⟨(R (R Z1601 u91 91) u96 96),Z5338,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2636,Z6354,Z2636,Z2636⟩,⟨Z3260,Z7296,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3572,(R Z7556 u64 64),(R u68 Z174 68)⟩,⟨Z1104,Z4548,Z1104,Z1104⟩,⟨Z1925,Z5524,Z1925,Z1925⟩,⟨(R u53 Z2757 53),(R Z6682 u108 108),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3782,(R (R Z7704 u31 31) u64 64),(R u1 Z389 1)⟩,⟨(R Z1232 u96 96),(R Z5073 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2055 u48 48),Z5745,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2909,Z6921,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z684 78),Z4141,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5204,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 (R u107 Z2428 107) 112),Z6094,(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3085,(R Z7162 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z947,Z4312,Z947,Z947⟩,⟨(R u65 Z1692 65),Z5372,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z6446 u64 64),Z2667,Z2667⟩,⟨Z3322,Z7350,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41818 ok41818)
