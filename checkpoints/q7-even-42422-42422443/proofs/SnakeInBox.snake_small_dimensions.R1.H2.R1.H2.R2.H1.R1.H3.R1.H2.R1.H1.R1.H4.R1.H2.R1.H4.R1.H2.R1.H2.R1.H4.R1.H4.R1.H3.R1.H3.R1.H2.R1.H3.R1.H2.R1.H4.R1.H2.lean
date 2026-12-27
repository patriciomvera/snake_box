import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s26680 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353251864630) (lf 8560289140584953397286) (lf 90117)) (node (lf 11745452195) (lf 837764092583657516) (lf 11745452195) (lf 11745452195)) (node (lf 53332287348809) (lf 6443188302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3416479) (lf 882782497342128140) (lf 3416479) (lf 3416479))) (node (node (lf 1138699) (lf 125353251864654) (lf 1138699) (lf 1138699)) (node (lf 1532083) (lf 95662746550318) (lf 1532083) (lf 1532083)) (node (lf 57731273252903) (lf 126452159529056) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 1153049057485979662) (lf 3506491) (lf 3506491))) (node (node (lf 3422724115) (lf 1080990363466727526) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 139646433067062) (lf 1613893) (lf 1613893)) (node (lf 8389533805) (lf 17181728788) (lf 8389533805) (lf 8389533805)) (node (lf 3391851) (lf 1153006177068728342) (lf 3391851) (lf 3391851))) (node (node (lf 122606218043535) (lf 102265185566778) (lf 122606218043535) (lf 122606218043535)) (node (lf 100948774286038799349235726) (lf 102261024571450) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023635) (lf 1044959919260631078) (lf 2023635) (lf 2023635)) (node (lf 783720902222528556) (lf 8560036935707285307424) (lf 783720902222528556) (lf 783720902222528556)))) (node (node (node (lf 1138823) (lf 102259816349703) (lf 8191327243009885143088) (lf 1138823)) (node (lf 130303739076749) (lf 837764096744439852) (lf 130303739076749) (lf 130303739076749)) (node (lf 104576584825607806998102042) (lf 1144040757645852750) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 8191093036038052151308) (lf 3211535) (lf 3211535))) (node (node (lf 13624369291) (lf 1026938371845161046) (lf 13624369291) (lf 13624369291)) (node (lf 94905178115550791936065562) (lf 95662746730542) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 62129454243941) (lf 1144040757646032998) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293511) (lf 936836688792256532) (lf 3293511) (lf 3293511))) (node (node (lf 10256632912558071889926) (lf 9060712568) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 98531217821735768226848774) (lf 131948912263222) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584210991) (lf 1022424877887946778) (lf 7584210991) (lf 7584210991)) (node (lf 3408249) (lf 7969786155846221561878) (lf 3408249) (lf 3408249))) (node (node (lf 1319057) (lf 125354929586254) (lf 1319057) (lf 1319057)) (node (lf 101553901350691461298454544) (lf 1035930176930496570) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 114355853721660) (lf 8121147447) (lf 8121147447)) (node (lf 1035922481221517356) (lf 140748226265120) (lf 1035922481221517356) (lf 1035922481221517356)))) (node (node (node (lf 1155205) (lf 102262903357445) (lf 1153030369009254462) (lf 1155205)) (node (lf 97318524510351) (lf 1080958476085739564) (lf 97318524510351) (lf 97318524510351)) (node (lf 139652943757470) (lf 8855464093750886432854) (lf 139652943757470) (lf 139652943757470)) (node (lf 3195163) (lf 8560262104693537964044) (lf 3195163) (lf 3195163))) (node (node (lf 96216999387275) (lf 131950455947354) (lf 96216999387275) (lf 96216999387275)) (node (lf 69823216705583) (lf 1080959575597465646) (lf 69823216705583) (lf 69823216705583)) (node (lf 131957033582820) (lf 124803965485068) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178841) (lf 936845484885409812) (lf 3178841) (lf 3178841))) (node (node (lf 1269787) (lf 94568604205100) (lf 1269787) (lf 1269787)) (node (lf 5973352521) (lf 131949449314358) (lf 5973352521) (lf 5973352521)) (node (lf 13577312605488510992464) (lf 855771896774901792) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3441023) (lf 8560262110191096102934) (lf 3441023) (lf 3441023))) (node (node (lf 11611185315) (lf 10604183642) (lf 11611185315) (lf 11611185315)) (node (lf 14430134419) (lf 1080981565829988428) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 1044959921273897028) (lf 1024123) (lf 1024123)) (node (lf 837765192095219719) (lf 8191291205416773091360) (lf 837765192095219719) (lf 837765192095219719)))) (node (node (node (lf 598023) (lf 131950321729612) (lf 1153049061244076102) (lf 598023)) (node (lf 62125695672361) (lf 94566053838892) (lf 62125695672361) (lf 62125695672361)) (node (lf 1859779) (lf 126451891093594) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 8560009904213916385294) (lf 3227943) (lf 3227943))) (node (node (lf 3288604689) (lf 8926494816) (lf 3288604689) (lf 3288604689)) (node (lf 1564833) (lf 95665834098734) (lf 1564833) (lf 1564833)) (node (lf 1958125) (lf 124804904730644) (lf 1958125) (lf 1958125)) (node (lf 3473761) (lf 140750642249748) (lf 3473761) (lf 3473761))) (node (node (lf 1319053) (lf 117658348077110) (lf 1319053) (lf 1319053)) (node (lf 6107537483) (lf 963872580610670650) (lf 6107537483) (lf 6107537483)) (node (lf 9445818464107209818288) (lf 1022408385884373028) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 10604290138) (lf 140747823611930) (lf 10604290138) (lf 10604290138))) (node (node (lf 2751782949) (lf 131951999516784) (lf 2751782949) (lf 2751782949)) (node (lf 135804653084887) (lf 125352379449420) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304358953183) (lf 140751447810128) (lf 141304358953183) (lf 141304358953183)) (node (lf 95666438111278) (lf 1153040262869221412) (lf 95666438111278) (lf 95666438111278))))) (node (node (node (node (lf 155655) (lf 131950455947318) (lf 936845484885508144) (lf 155655)) (node (lf 12550758539) (lf 94564040228908) (lf 12550758539) (lf 12550758539)) (node (lf 66526963769369) (lf 8053801038) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 140746883760140) (lf 3211529) (lf 3211529))) (node (node (lf 1812062219) (lf 131948912164871) (lf 1812062219) (lf 1812062219)) (node (lf 12550824083) (lf 95665833558062) (lf 12550824083) (lf 12550824083)) (node (lf 131407277777095) (lf 1144046255204073568) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309885) (lf 936831191234035732) (lf 3309885) (lf 3309885))) (node (node (lf 5570256915) (lf 126452159528965) (lf 5570256915) (lf 5570256915)) (node (lf 11953832472922519257092) (lf 126450682937398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693645) (lf 1022413882503069718) (lf 7315693645) (lf 7315693645)) (node (lf 3285391) (lf 7231844335302459260950) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104918) (lf 117658348077132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 53331750412365) (lf 102262903619642) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 1022424879364341808) (lf 2056371) (lf 2056371)) (node (lf 94566926090284) (lf 7231916398394055458848) (lf 94566926090284) (lf 94566926090284)))) (node (node (node (lf 1204363) (lf 102263507599418) (lf 999903577189630012) (lf 1204363)) (node (lf 1062946280693907596) (lf 963864884029259820) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 69825498701915) (lf 8322482254) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178773) (lf 8191147079233580695564) (lf 3178773) (lf 3178773))) (node (node (lf 9887797105876965343236) (lf 117655797940229) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1126004372998078634) (lf 95665833738286) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500754985) (lf 139646433460344) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490125) (lf 140748226035732) (lf 3490125) (lf 3490125))) (node (node (lf 118208171532435) (lf 139647037456508) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035937878814244998) (lf 125351037239350) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523735119) (lf 1130525562596212762) (lf 8523735119) (lf 8523735119)) (node (lf 3187075) (lf 999881586957058070) (lf 3187075) (lf 3187075))) (node (node (lf 11208532131) (lf 10604216398) (lf 11208532131) (lf 11208532131)) (node (lf 16107839632) (lf 1080966173472718906) (lf 16107839632) (lf 16107839632)) (node (lf 7986798679) (lf 127550328954940) (lf 7986798679) (lf 7986798679)) (node (lf 94566926450732) (lf 7969849211738563002400) (lf 94566926450732) (lf 94566926450732)))) (node (node (node (lf 122887) (lf 1144016568860000314) (lf 1153035866567475262) (lf 122887)) (node (lf 96218744414351) (lf 8855401020266358947884) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332690018337) (lf 1080981566635507798) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211553) (lf 792711602964168718) (lf 3211553) (lf 3211553))) (node (node (lf 711647915559436422) (lf 8926494810) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12819325103) (lf 1026916379263762478) (lf 12819325103) (lf 12819325103)) (node (lf 131957033566408) (lf 1022435872064864268) (lf 131957033566408) (lf 131957033566408)) (node (lf 3342681) (lf 140749299908628) (lf 3342681) (lf 3342681))) (node (node (lf 1270064574753816586) (lf 95668115439662) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 14027399367) (lf 139646433427510) (lf 14027399367) (lf 14027399367)) (node (lf 132507192074417) (lf 1130511269347491872) (lf 132507192074417) (lf 132507192074417)) (node (lf 10604306437) (lf 1153049058022850582) (lf 10604306437) (lf 10604306437))) (node (node (lf 1368103) (lf 126454441230432) (lf 1368103) (lf 1368103)) (node (lf 1777861) (lf 6443188300) (lf 1777861) (lf 1777861)) (node (lf 2089211) (lf 1022435875957178438) (lf 2089211) (lf 2089211)) (node (lf 95666571952174) (lf 8560262115688654241824) (lf 95666571952174) (lf 95666571952174)))) (node (node (node (lf 335889) (lf 9060679756) (lf 1153049061915164752) (lf 335889)) (node (lf 11216124826914795094032) (lf 8855464070661142249516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 107598678076773038304280644) (lf 131949717749850) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457327) (lf 1153012773601722382) (lf 3457327) (lf 3457327))) (node (node (lf 10805715087) (lf 1080989263820882020) (lf 10805715087) (lf 10805715087)) (node (lf 1450145) (lf 102261024309302) (lf 1450145) (lf 1450145)) (node (lf 1941675) (lf 124805710135316) (lf 1941675) (lf 1941675)) (node (lf 3424613) (lf 1044943972181000212) (lf 3424613) (lf 3424613))) (node (node (lf 88521357582479) (lf 131951999451190) (lf 88521357582479) (lf 88521357582479)) (node (lf 42336231399437) (lf 1035930175722340410) (lf 42336231399437) (lf 42336231399437)) (node (lf 958563) (lf 1022424878559035428) (lf 958563) (lf 958563)) (node (lf 126454441500774) (lf 1153043560733065242) (lf 126454441500774) (lf 126454441500774))) (node (node (lf 7046766629) (lf 139648580960376) (lf 7046766629) (lf 7046766629)) (node (lf 135804250415255) (lf 131949449314380) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106334) (lf 1022439175700070488) (lf 9445881521099734106334) (lf 9445881521099734106334)) (node (lf 1144009971924451374) (lf 140748628918310) (lf 1144009971924451374) (lf 1144009971924451374))))) (node (node (node (node (lf 286731) (lf 8926494774) (lf 7674701315354766327856) (lf 286731)) (node (lf 26941055082509) (lf 94566053494828) (lf 26941055082509) (lf 26941055082509)) (node (lf 12691900407449987383320) (lf 8053850190) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326217) (lf 8191048000041778364428) (lf 3326217) (lf 3326217))) (node (node (lf 9597722763) (lf 8926494798) (lf 9597722763) (lf 9597722763)) (node (lf 11437512784544503578662) (lf 7896044228741662457902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 131407143297191) (lf 1035953266674679908) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 792718200033984532) (lf 3178821) (lf 3178821))) (node (node (lf 12013756563) (lf 131950456012912) (lf 12013756563) (lf 12013756563)) (node (lf 15369543875) (lf 139646433083446) (lf 15369543875) (lf 15369543875)) (node (lf 7315497005) (lf 1130517865746268182) (lf 7315497005) (lf 7315497005)) (node (lf 3457393) (lf 8560009908611962896406) (lf 3457393) (lf 3457393))) (node (node (lf 158331889188880) (lf 126454441230412) (lf 158331889188880) (lf 158331889188880)) (node (lf 53331750412305) (lf 1080966172667281466) (lf 53331750412305) (lf 53331750412305)) (node (lf 1126035161941164210) (lf 1130525564072607792) (lf 1126035161941164210) (lf 1126035161941164210)) (node (lf 94567060324396) (lf 8191147090228696973344) (lf 94567060324396) (lf 94567060324396)))) (node (node (node (lf 1597587) (lf 1026922978548154426) (lf 972891874627551292) (lf 1597587)) (node (lf 34637904994347) (lf 1035922479140929580) (lf 34637904994347) (lf 34637904994347)) (node (lf 52232909938767) (lf 1080981565830021206) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293461) (lf 140746884087820) (lf 3293461) (lf 3293461))) (node (node (lf 11610988683) (lf 117656670666838) (lf 11610988683) (lf 11610988683)) (node (lf 9224227823600260169882) (lf 1035923578652573742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642313) (lf 124803965157388) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457359) (lf 792724797103849492) (lf 3457359) (lf 3457359))) (node (node (lf 117658348609670) (lf 94568603811884) (lf 117658348609670) (lf 117658348609670)) (node (lf 1646665) (lf 8322285622) (lf 1646665) (lf 1646665)) (node (lf 17114734831) (lf 1022407286104293408) (lf 17114734831) (lf 17114734831)) (node (lf 3416479) (lf 7674728322658879438870) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 1035945572643422294) (lf 12013854883) (lf 12013854883)) (node (lf 6107619411) (lf 1144016568390221882) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 17181925436) (lf 17114783959) (lf 17114783959)) (node (lf 94567060701228) (lf 7674728328156437577760) (lf 94567060701228) (lf 94567060701228)))) (node (node (node (lf 1171591) (lf 9060335692) (lf 1153030369411907652) (lf 1171591)) (node (lf 8781505959783715651750) (lf 94564443177004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1585320401457315872) (lf 126450683084890) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391779) (lf 8191029986742780477454) (lf 3391779) (lf 3391779))) (node (node (lf 1187857) (lf 125353251864672) (lf 1187857) (lf 1187857)) (node (lf 17114325167) (lf 1144009971320225838) (lf 17114325167) (lf 17114325167)) (node (lf 892971) (lf 140754333827084) (lf 892971) (lf 892971)) (node (lf 3473755) (lf 17180360724) (lf 3473755) (lf 3473755))) (node (node (lf 12550627475) (lf 95668115603502) (lf 12550627475) (lf 12550627475)) (node (lf 14564270277) (lf 102260621803578) (lf 14564270277) (lf 14564270277)) (node (lf 141303419347153) (lf 1130517866417356832) (lf 141303419347153) (lf 141303419347153)) (node (lf 139646903238663) (lf 8560009910810986151962) (lf 139646903238663) (lf 139646903238663))) (node (node (lf 88858040197222780681601030) (lf 139648580960352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232775720983) (lf 8322236492) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756220) (lf 140752723689542) (lf 1711436586065756220) (lf 1711436586065756220)) (node (lf 1026916381478387758) (lf 1153049058693939232) (lf 1026916381478387758) (lf 1026916381478387758)))) (node (node (node (lf 598057) (lf 139646903238732) (lf 598057) (lf 598057)) (node (lf 11879702673) (lf 8855473077860397006892) (lf 11879702673) (lf 11879702673)) (node (lf 130307766132901) (lf 139646433460314) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309873) (lf 1153025967741452302) (lf 3309873) (lf 3309873))) (node (node (lf 14026940557) (lf 125353386246244) (lf 14026940557) (lf 14026940557)) (node (lf 140750240481440) (lf 1144016568389681206) (lf 140750240481440) (lf 140750240481440)) (node (lf 1958059) (lf 124807320944660) (lf 1958059) (lf 1958059)) (node (lf 3408231) (lf 1044949469739221012) (lf 3408231) (lf 3408231))) (node (node (lf 122608365609119) (lf 102265185206330) (lf 122608365609119) (lf 122608365609119)) (node (lf 12249124497688531386380) (lf 1144016568389845050) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974931) (lf 140752723410980) (lf 974931) (lf 974931)) (node (lf 10604290168) (lf 8191093047033168429088) (lf 10604290168) (lf 10604290168))) (node (node (lf 3020251171) (lf 783720898263105580) (lf 3020251171) (lf 3020251171)) (node (lf 135804116066455) (lf 139646433427532) (lf 135804116066455) (lf 135804116066455)) (node (lf 9408965512754617893054) (lf 1044959923018727518) (lf 9408965512754617893054) (lf 9408965512754617893054)) (node (lf 8926101558) (lf 1153029267886997542) (lf 8926101558) (lf 8926101558))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456438) (lf 1153030368069730352) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 837764095133827116) (lf 97318390292645) (lf 97318390292645)) (node (lf 50033349713947) (lf 125352647884878) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 8191075021639542636556) (lf 3260685) (lf 3260685))) (node (node (lf 10403045515) (lf 117656804606038) (lf 10403045515) (lf 10403045515)) (node (lf 1531963) (lf 8486340039101441851438) (lf 1531963) (lf 1531963)) (node (lf 8781695141208057757862) (lf 1144039658134372452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342661) (lf 747685501624123412) (lf 3342661) (lf 3342661))) (node (node (lf 1243006692703223812) (lf 1144046255204073479) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 56630687948871) (lf 117655797940278) (lf 56630687948871) (lf 56630687948871)) (node (lf 1957999) (lf 1044959918186889238) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 7305658333195195957270) (lf 3424627) (lf 3424627))) (node (node (lf 1297089471455625232) (lf 139648580960332) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 53331750395921) (lf 1026922977675739194) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 107758783856700) (lf 2023543) (lf 2023543)) (node (lf 94566926254124) (lf 936836688792485920) (lf 94566926254124) (lf 94566926254124)))) (node (node (node (lf 106501) (lf 1080966172666970119) (lf 1044953867785797692) (lf 106501)) (node (lf 34637904994319) (lf 1144008871808434220) (lf 34637904994319) (lf 34637904994319)) (node (lf 12913288357932668993614) (lf 1080981565830070358) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3227927) (lf 8191291194421656813580) (lf 3227927) (lf 3227927))) (node (node (lf 43433863553039) (lf 9060483162) (lf 43433863553039) (lf 43433863553039)) (node (lf 173731159187500) (lf 1144009971320078382) (lf 173731159187500) (lf 173731159187500)) (node (lf 132506789404901) (lf 1022407284762116108) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342673) (lf 96761050169364) (lf 3342673) (lf 3342673))) (node (node (lf 5972893719) (lf 1026915283644481580) (lf 5972893719) (lf 5972893719)) (node (lf 7047028807) (lf 125352647884854) (lf 7047028807) (lf 7047028807)) (node (lf 17114718383) (lf 1022413883174158368) (lf 17114718383) (lf 17114718383)) (node (lf 3539325) (lf 1153030366324899862) (lf 3539325) (lf 3539325))) (node (node (lf 10773096719422698307588) (lf 1144031963700510806) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1761491) (lf 131948912164940) (lf 1761491) (lf 1761491)) (node (lf 1693419988264583272) (lf 1022425980218163268) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 95666437537838) (lf 8191246169420499304480) (lf 95666437537838) (lf 95666437537838)))) (node (node (node (lf 57349) (lf 125351037075461) (lf 8191291226307494019142) (lf 57349)) (node (lf 8781505959233624260750) (lf 94566322225196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 811075) (lf 139646433230938) (lf 811075) (lf 811075)) (node (lf 3260709) (lf 6125039686479826386958) (lf 3260709) (lf 3260709))) (node (node (lf 5435957263) (lf 131950455947360) (lf 5435957263) (lf 5435957263)) (node (lf 140200551866527) (lf 8855473078959908634670) (lf 140200551866527) (lf 140200551866527)) (node (lf 909355) (lf 78071969841166) (lf 909355) (lf 909355)) (node (lf 3318163) (lf 140750239547412) (lf 3318163) (lf 3318163))) (node (node (lf 837756402512576650) (lf 1144009973467955246) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15638143177) (lf 1080966172667117626) (lf 15638143177) (lf 15638143177)) (node (lf 132506789224625) (lf 1044959918857977888) (lf 132506789224625) (lf 132506789224625)) (node (lf 102265185689658) (lf 7674638252865355120666) (lf 102265185689658) (lf 102265185689658))) (node (node (lf 1035923583015338118) (lf 1144039660281905252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151126) (lf 8053850188) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529086) (lf 999913473130086480) (lf 14093884496544902529086) (lf 14093884496544902529086)) (node (lf 1080959577141149742) (lf 140748494700580) (lf 1080959577141149742) (lf 1080959577141149742)))) (node (node (node (lf 1187973) (lf 8926216270) (lf 1187973) (lf 1187973)) (node (lf 16174686353) (lf 1080958476891324460) (lf 16174686353) (lf 16174686353)) (node (lf 1062977070778040484) (lf 125352647884896) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3522871) (lf 1153035863346249742) (lf 3522871) (lf 3522871))) (node (node (lf 7674638256168252850316) (lf 1144039658604183652) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 13624713411) (lf 125351037075510) (lf 13624713411) (lf 13624713411)) (node (lf 1663147) (lf 138002668584980) (lf 1663147) (lf 1663147)) (node (lf 3178857) (lf 1044957166320730132) (lf 3178857) (lf 3178857))) (node (node (lf 105014032031887) (lf 102265185370170) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535523106831) (lf 8855401027962940342330) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 1022425978204897318) (lf 679987) (lf 679987)) (node (lf 139648581017726) (lf 7010510433512864399392) (lf 139648581017726) (lf 139648581017726))) (node (node (lf 11745468587) (lf 8855220876281263800364) (lf 11745468587) (lf 11745468587)) (node (lf 9076770979996205891734) (lf 1080981565829988430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 5903597691702104670220) (lf 3195139) (lf 3195139)) (node (lf 9060335670) (lf 8560226090190170095654) (lf 9060335670) (lf 9060335670)))))) (node (node (node (node (node (lf 155653) (lf 126452897726518) (lf 1153043561538371622) (lf 155653)) (node (lf 12550791339) (lf 94563100704812) (lf 12550791339) (lf 12550791339)) (node (lf 66526963769431) (lf 125351037190222) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 891789696731086860) (lf 3514795) (lf 3514795))) (node (node (lf 1006739467) (lf 126450682937349) (lf 1006739467) (lf 1006739467)) (node (lf 1466531) (lf 95663954509870) (lf 1466531) (lf 1466531)) (node (lf 108203214782563847118798918) (lf 1144040757645852768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 720658405899026452) (lf 3522875) (lf 3522875))) (node (node (lf 5570207763) (lf 126451891093509) (lf 5570207763) (lf 5570207763)) (node (lf 55530236715075) (lf 6040436790) (lf 55530236715075) (lf 55530236715075)) (node (lf 7584194637) (lf 17181925396) (lf 7584194637) (lf 7584194637)) (node (lf 3457387) (lf 6125039690877872898070) (lf 3457387) (lf 3457387))) (node (node (lf 122608365592727) (lf 102265185599546) (lf 122608365592727) (lf 122608365592727)) (node (lf 100949364644900102929465358) (lf 1035930175722438714) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023603) (lf 140752723427366) (lf 2023603) (lf 2023603)) (node (lf 94566925910060) (lf 1153012774809681952) (lf 94566925910060) (lf 94566925910060)))) (node (node (node (lf 1204359) (lf 102263641718842) (lf 1153040263674527792) (lf 1204359)) (node (lf 792728653582860428) (lf 837764097012875308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1826911) (lf 131949449314382) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 1153011673955860492) (lf 3244303) (lf 3244303))) (node (node (lf 7453250302387237781643) (lf 1035945571099918422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124557991190806554) (lf 963865983540887598) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66527500755045) (lf 131949717815408) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 972865486348091412) (lf 3342663) (lf 3342663))) (node (node (lf 10256777027746147745798) (lf 139646903238776) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 127008023060679) (lf 8053801014) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735143) (lf 1022425977399590938) (lf 8523735143) (lf 8523735143)) (node (lf 3424633) (lf 8191147084731138834454) (lf 3424633) (lf 3424633))) (node (node (lf 1335331) (lf 126454441230414) (lf 1335331) (lf 1335331)) (node (lf 16107839688) (lf 1035930177198932026) (lf 16107839688) (lf 16107839688)) (node (lf 8523800679) (lf 124808529051708) (lf 8523800679) (lf 8523800679)) (node (lf 1080958477495304236) (lf 7231979448788838760480) (lf 1080958477495304236) (lf 1080958477495304236)))) (node (node (node (lf 1351813) (lf 102263507877946) (lf 7969930293024530235454) (lf 1351813)) (node (lf 97318524477583) (lf 94566053691436) (lf 97318524477583) (lf 97318524477583)) (node (lf 17047478430) (lf 1026938370838528086) (lf 17047478430) (lf 17047478430)) (node (lf 3244315) (lf 1153043559793541132) (lf 3244315) (lf 3244315))) (node (node (lf 96217938927759) (lf 8926462042) (lf 96217938927759) (lf 96217938927759)) (node (lf 69823216672815) (lf 95665565417518) (lf 69823216672815) (lf 69823216672815)) (node (lf 1080992019110461640) (lf 1022424876948422668) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211609) (lf 972874282441244692) (lf 3211609) (lf 3211609))) (node (node (lf 50031738707987) (lf 1144008873956327468) (lf 50031738707987) (lf 50031738707987)) (node (lf 7047094345) (lf 131949717749814) (lf 7047094345) (lf 7047094345)) (node (lf 13577312605488510992432) (lf 1022421579755667488) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3473791) (lf 1153040261929697302) (lf 3473791) (lf 3473791))) (node (node (lf 15369281699) (lf 10604216410) (lf 15369281699) (lf 15369281699)) (node (lf 1777875) (lf 117655797940300) (lf 1777875) (lf 1777875)) (node (lf 1040507) (lf 140752723673156) (lf 1040507) (lf 1040507)) (node (lf 837765197262700590) (lf 8560226086891635212320) (lf 837765197262700590) (lf 837765197262700590)))) (node (node (node (lf 335877) (lf 131948912148487) (lf 8191327260602071187536) (lf 335877)) (node (lf 62125695672337) (lf 94566322274348) (lf 62125695672337) (lf 62125695672337)) (node (lf 1859747) (lf 126452159529050) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 1153009475066789902) (lf 3260711) (lf 3260711))) (node (node (lf 5436088337) (lf 9060712544) (lf 5436088337) (lf 5436088337)) (node (lf 2105535) (lf 1144009971320422446) (lf 2105535) (lf 2105535)) (node (lf 1941731) (lf 124805307432980) (lf 1941731) (lf 1941731)) (node (lf 3490145) (lf 936857579513495572) (lf 3490145) (lf 3490145))) (node (node (lf 10738679948) (lf 10603937846) (lf 10738679948) (lf 10738679948)) (node (lf 6107553867) (lf 102260621819962) (lf 6107553867) (lf 6107553867)) (node (lf 9445818464106941382832) (lf 1022413883442593828) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 10604290144) (lf 8191210137324945391642) (lf 10604290144) (lf 10604290144))) (node (node (lf 3288670247) (lf 131951999549552) (lf 3288670247) (lf 3288670247)) (node (lf 122610110881943) (lf 125352647884876) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358953151) (lf 140752723771472) (lf 141304358953151) (lf 141304358953151)) (node (lf 95666572329006) (lf 8191147093527231856678) (lf 95666572329006) (lf 95666572329006))))) (node (node (node (node (lf 286727) (lf 8926462006) (lf 999895880608219184) (lf 286727)) (node (lf 1417261) (lf 94564442882092) (lf 1417261) (lf 1417261)) (node (lf 12691792317210438467608) (lf 8322236494) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227913) (lf 5903633720499123699724) (lf 3227913) (lf 3227913))) (node (node (lf 2885804043) (lf 131950455947342) (lf 2885804043) (lf 2885804043)) (node (lf 1466533) (lf 1144009971319881774) (lf 1466533) (lf 1466533)) (node (lf 135805324288199) (lf 8322482272) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162431) (lf 972859988789870612) (lf 3162431) (lf 3162431))) (node (node (lf 10403111059) (lf 126452763689062) (lf 10403111059) (lf 10403111059)) (node (lf 11953940559313576148996) (lf 131948912164918) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693613) (lf 82470016352278) (lf 7315693613) (lf 7315693613)) (node (lf 3375473) (lf 7305631311597431685142) (lf 3375473) (lf 3375473))) (node (node (lf 8191210140627843104910) (lf 10603937868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 62127843434573) (lf 1144016568389943354) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 1022431476434206768) (lf 1859795) (lf 1859795)) (node (lf 94563100622855) (lf 7305703374689027883040) (lf 94563100622855) (lf 94563100622855)))) (node (node (node (lf 1335435) (lf 102263641817146) (lf 140750239547452) (lf 1335435)) (node (lf 1062944631225090188) (lf 94564040409132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332690001999) (lf 139646433427534) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 8560081960708442816524) (lf 3195157) (lf 3195157))) (node (node (lf 81000834017446539126980612) (lf 117656670634070) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1126004372998078618) (lf 1144009971320061998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642341) (lf 124805308178464) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359055) (lf 936838887815544852) (lf 3359055) (lf 3359055))) (node (node (lf 86871553228934) (lf 783720903766032428) (lf 86871553228934) (lf 86871553228934)) (node (lf 8486466154191170060422) (lf 126450683084854) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735087) (lf 1044959918455324698) (lf 8523735087) (lf 8523735087)) (node (lf 3219847) (lf 140747555176470) (lf 3219847) (lf 3219847))) (node (node (lf 11476967587) (lf 139648580960334) (lf 11476967587) (lf 11476967587)) (node (lf 131955422724240) (lf 9372026955618059157562) (lf 131955422724240) (lf 131955422724240)) (node (lf 7986798647) (lf 127558583386172) (lf 7986798647) (lf 7986798647)) (node (lf 94567060668460) (lf 8191210140623480274976) (lf 94567060668460) (lf 94567060668460)))) (node (node (node (lf 188423) (lf 1144016568389681159) (lf 8191327250706466537534) (lf 188423)) (node (lf 105015105872015) (lf 963864886311043116) (lf 105015105872015) (lf 105015105872015)) (node (lf 53332689952801) (lf 117656066654294) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 999877188910219278) (lf 3244321) (lf 3244321))) (node (node (lf 783705509597364358) (lf 9060712538) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819325087) (lf 1080959575597514798) (lf 12819325087) (lf 12819325087)) (node (lf 909421) (lf 1130525561656688652) (lf 909421) (lf 909421)) (node (lf 3359067) (lf 114354578489364) (lf 3359067) (lf 3359067))) (node (node (lf 10671579283) (lf 95668115456046) (lf 10671579283) (lf 10671579283)) (node (lf 14564270279) (lf 139646433460278) (lf 14564270279) (lf 14564270279)) (node (lf 132507191877809) (lf 1022425977802244128) (lf 132507191877809) (lf 132507191877809)) (node (lf 8926117895) (lf 6493974574551758274586) (lf 8926117895) (lf 8926117895))) (node (node (lf 30239724199971) (lf 131951999451232) (lf 30239724199971) (lf 30239724199971)) (node (lf 14497235140) (lf 125351037190220) (lf 14497235140) (lf 14497235140)) (node (lf 2056379) (lf 1022439174492110918) (lf 2056379) (lf 2056379)) (node (lf 963865986829303854) (lf 1153040262600785952) (lf 963865986829303854) (lf 963865986829303854)))) (node (node (node (lf 598033) (lf 8322121733) (lf 1153043564893814872) (lf 598033)) (node (lf 11216124826914660876304) (lf 1026915281094344748) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 107598678076773038304280612) (lf 1144046255204073562) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211569) (lf 7674638246268285353998) (lf 3211569) (lf 3211569))) (node (node (lf 11879456911) (lf 1080989262411497479) (lf 11879456911) (lf 11879456911)) (node (lf 2105521) (lf 1035930175722176566) (lf 2105521) (lf 2105521)) (node (lf 1958115) (lf 124806381305876) (lf 1958115) (lf 1958115)) (node (lf 3457381) (lf 140750776483860) (lf 3457381) (lf 3457381))) (node (node (lf 105014166282391) (lf 10604183606) (lf 105014166282391) (lf 105014166282391)) (node (lf 44535388872717) (lf 1080966172667134010) (lf 44535388872717) (lf 44535388872717)) (node (lf 958547) (lf 1022425978070679588) (lf 958547) (lf 958547)) (node (lf 131951999623280) (lf 1153049058291286042) (lf 131951999623280) (lf 131951999623280))) (node (node (lf 7046832169) (lf 139648580960380) (lf 7046832169) (lf 7046832169)) (node (lf 118211661586583) (lf 131949717749836) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445881521099734106302) (lf 1130525566756962392) (lf 9445881521099734106302) (lf 9445881521099734106302)) (node (lf 102263507337270) (lf 8191210143922015158310) (lf 102263507337270) (lf 102263507337270))))) (node (node (node (node (lf 548875) (lf 9060712502) (lf 8560145030894435418160) (lf 548875)) (node (lf 33538393350157) (lf 94566321930284) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564384969) (lf 8322285646) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 6493974566855176880140) (lf 3178765) (lf 3178765))) (node (node (lf 10403029131) (lf 9060712526) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544503578646) (lf 837765194242801710) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135805189808295) (lf 1080989262948466788) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 936833390257324052) (lf 3195205) (lf 3195205))) (node (node (lf 14161240211) (lf 131950321827952) (lf 14161240211) (lf 14161240211)) (node (lf 15369576645) (lf 117653784674358) (lf 15369576645) (lf 15369576645)) (node (lf 16175177957) (lf 1022435872735952918) (lf 16175177957) (lf 16175177957)) (node (lf 3482023) (lf 1153009475603660822) (lf 3482023) (lf 3482023))) (node (node (lf 1297089471455625232) (lf 131951999451212) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 62127843434513) (lf 102262635233338) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389599349) (lf 1044959919931719728) (lf 8389599349) (lf 8389599349)) (node (lf 94566926204972) (lf 8560081971703559094304) (lf 94566926204972) (lf 94566926204972)))) (node (node (node (lf 1597603) (lf 1035930175722176517) (lf 999913472794427452) (lf 1597603)) (node (lf 26941189349391) (lf 1080958476085723180) (lf 26941189349391) (lf 26941189349391)) (node (lf 69825364451415) (lf 117655797973078) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326229) (lf 8191210129628363997196) (lf 3326229) (lf 3326229))) (node (node (lf 11611021453) (lf 117656804884566) (lf 11611021453) (lf 11611021453)) (node (lf 68723570860077) (lf 1080959575597367342) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642281) (lf 1022399588180606988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490127) (lf 936839987327189012) (lf 3490127) (lf 3490127))) (node (node (lf 963857191810515078) (lf 94568603828268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4899528773) (lf 139646433230902) (lf 4899528773) (lf 4899528773)) (node (lf 16175194287) (lf 1130493677161185312) (lf 16175194287) (lf 16175194287)) (node (lf 3441021) (lf 8191237156723686408214) (lf 3441021) (lf 3441021))) (node (node (lf 8338730055520019054755) (lf 1080981568917209174) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107586627) (lf 6040436812) (lf 6107586627) (lf 6107586627)) (node (lf 16577781975) (lf 1022424880303865918) (lf 16577781975) (lf 16577781975)) (node (lf 1144008872278605868) (lf 8560172043696106668064) (lf 1144008872278605868) (lf 1144008872278605868)))) (node (node (node (lf 1237127) (lf 9060433996) (lf 1153035866970128452) (lf 1237127)) (node (lf 8781442908838841073806) (lf 1026915279752085548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1585320401457250336) (lf 131948912312410) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178789) (lf 1153003977508569102) (lf 3178789) (lf 3178789))) (node (node (lf 1140973581) (lf 126450683084805) (lf 1140973581) (lf 1140973581)) (node (lf 17114325151) (lf 1026916380605972526) (lf 17114325151) (lf 17114325151)) (node (lf 909411) (lf 1022405085873045518) (lf 909411) (lf 909411)) (node (lf 3490139) (lf 882809985133166612) (lf 3490139) (lf 3490139))) (node (node (lf 12550627467) (lf 1080959578684653614) (lf 12550627467) (lf 12550627467)) (node (lf 15638012101) (lf 102261024456762) (lf 15638012101) (lf 15638012101)) (node (lf 132507057660081) (lf 1022435873407041568) (lf 132507057660081) (lf 132507057660081)) (node (lf 95668115922990) (lf 8191093043734633545754) (lf 95668115922990) (lf 95668115922990))) (node (node (lf 88859811084653856798556166) (lf 1080989265498603620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48934106488855) (lf 139646433181772) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065690684) (lf 140754334302278) (lf 1711436586065690684) (lf 1711436586065690684)) (node (lf 1035923580733145134) (lf 8191147092427720228900) (lf 1035923580733145134) (lf 1035923580733145134)))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456460) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686383) (lf 1035922480349102124) (lf 16174686383) (lf 16174686383)) (node (lf 128108474179749) (lf 1035953265466703968) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408183) (lf 1153029266276384782) (lf 3408183) (lf 3408183))) (node (node (lf 11879587985) (lf 125352647884805) (lf 11879587985) (lf 11879587985)) (node (lf 1597507) (lf 5235114038) (lf 1597507) (lf 1597507)) (node (lf 1859787) (lf 124807723646996) (lf 1859787) (lf 1859787)) (node (lf 3424615) (lf 140751447654420) (lf 3424615) (lf 3424615))) (node (node (lf 87421577519247) (lf 102265185222714) (lf 87421577519247) (lf 87421577519247)) (node (lf 12249124496039062568972) (lf 963872580879171642) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974899) (lf 1022413883576811558) (lf 974899) (lf 974899)) (node (lf 10604306552) (lf 8560027928508030550048) (lf 10604306552) (lf 10604306552))) (node (node (lf 3959791659) (lf 783720899605282860) (lf 3959791659) (lf 3959791659)) (node (lf 9076798002144061571270) (lf 139646433460300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249067249) (lf 140752723886174) (lf 17249067249) (lf 17249067249)) (node (lf 9060319286) (lf 8191246172719034187814) (lf 9060319286) (lf 9060319286))))) (node (node (node (node (lf 1138821) (lf 102263507484730) (lf 7969930285327948841008) (lf 1138821)) (node (lf 97318390243469) (lf 8412553061706957799468) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765696389844703002698) (lf 1144039658134208590) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293453) (lf 8560009903114404757516) (lf 3293453) (lf 3293453))) (node (node (lf 11476787339) (lf 117656670437462) (lf 11476787339) (lf 11476787339)) (node (lf 34638710399003) (lf 837765196256067630) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076843046387410583718) (lf 1144039658134405220) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162439) (lf 792721498568917012) (lf 3162439) (lf 3162439))) (node (node (lf 151734014066692) (lf 1144046255808168048) (lf 151734014066692) (lf 151734014066692)) (node (lf 98530627489893313900199942) (lf 1144031961552699446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211047) (lf 1022405086678351898) (lf 7584211047) (lf 7584211047)) (node (lf 3506547) (lf 8191102048734865047574) (lf 3506547) (lf 3506547))) (node (node (lf 1297089471455625232) (lf 117658348077134) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 62127843418129) (lf 1026922977944174650) (lf 62127843418129) (lf 62127843418129)) (node (lf 8523817079) (lf 124807723647036) (lf 8523817079) (lf 8523817079)) (node (lf 94567060471852) (lf 972865486348320800) (lf 94567060471852) (lf 94567060471852)))) (node (node (node (lf 172037) (lf 1080966174210916410) (lf 140751984590908) (lf 172037)) (node (lf 34637770743823) (lf 94564040425516) (lf 34637770743823) (lf 34637770743823)) (node (lf 140202699579551) (lf 117655798022230) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277079) (lf 8560226075896518934540) (lf 3277079) (lf 3277079))) (node (node (lf 9961448974183116652550) (lf 125353251864666) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1564735) (lf 963865985822670894) (lf 1564735) (lf 1564735)) (node (lf 128108608659657) (lf 1022408384273760268) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342675) (lf 855780690384781332) (lf 3342675) (lf 3342675))) (node (node (lf 2214797333) (lf 1035922482899238956) (lf 2214797333) (lf 2214797333)) (node (lf 5436416069) (lf 1144039658134208566) (lf 5436416069) (lf 5436416069)) (node (lf 1974385) (lf 1130500274231050272) (lf 1974385) (lf 1974385)) (node (lf 3359103) (lf 8191291199919214952470) (lf 3359103) (lf 3359103))) (node (node (lf 88255274378863047984037892) (lf 10603987034) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 8053702732) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 1022431477776384068) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 95661135872007) (lf 8560181050895361425440) (lf 95661135872007) (lf 95661135872007)))) (node (node (node (lf 139271) (lf 125353251864652) (lf 1153035867104346182) (lf 139271)) (node (lf 1450033) (lf 1144008871808548908) (lf 1450033) (lf 1450033)) (node (lf 811043) (lf 125352379449434) (lf 811043) (lf 811043)) (node (lf 3309861) (lf 6493974567954688507918) (lf 3309861) (lf 3309861))) (node (node (lf 2214731789) (lf 8926462048) (lf 2214731789) (lf 2214731789)) (node (lf 140200551768223) (lf 1035923580129165358) (lf 140200551768223) (lf 140200551768223)) (node (lf 811083) (lf 1022424877082640398) (lf 811083) (lf 811083)) (node (lf 3375457) (lf 936856480001851412) (lf 3375457) (lf 3375457))) (node (node (lf 10805797005) (lf 102265185058870) (lf 10805797005) (lf 10805797005)) (node (lf 1663051) (lf 102262635069498) (lf 1663051) (lf 1663051)) (node (lf 9445818464107210014928) (lf 140748226584608) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 10604290124) (lf 8191147086930162090010) (lf 10604290124) (lf 10604290124))) (node (node (lf 126455045701766) (lf 1080990365010231398) (lf 126455045701766) (lf 126455045701766)) (node (lf 103367511405016791359471638) (lf 8322285644) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902398014) (lf 1022439175163199568) (lf 14093884496544902398014) (lf 14093884496544902398014)) (node (lf 95666438078510) (lf 8191210142822503530532) (lf 95666438078510) (lf 95666438078510)))) (node (node (node (lf 1646725) (lf 9060433998) (lf 1646725) (lf 1646725)) (node (lf 1080961229026328720) (lf 94566322470956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1044961022799544484) (lf 1144039658134208608) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3359035) (lf 8191327224318187470862) (lf 3359035) (lf 3359035))) (node (node (lf 1204243) (lf 1144039658738401380) (lf 1204243) (lf 1204243)) (node (lf 13624729795) (lf 131948912148534) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023323630321834) (lf 124809065988116) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260777) (lf 140752387293204) (lf 3260777) (lf 3260777))) (node (node (lf 122606218076303) (lf 1026922980225876026) (lf 122606218076303) (lf 122606218076303)) (node (lf 52232238784527) (lf 963872582892437562) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 1022431475763118118) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 139648581034110) (lf 7305658338692754096160) (lf 139648581034110) (lf 139648581034110))) (node (node (lf 11611234467) (lf 783720901215895596) (lf 11611234467) (lf 11611234467)) (node (lf 9076798002144061472918) (lf 117655797940302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227907) (lf 7674485122781442850828) (lf 3227907) (lf 3227907)) (node (lf 117656670355510) (lf 1153035864956862502) (lf 117656670355510) (lf 117656670355510)))))) (node (node (node (node (node (lf 548869) (lf 131950321729590) (lf 1153049059096592422) (lf 548869)) (node (lf 11745452171) (lf 94563234922540) (lf 11745452171) (lf 11745452171)) (node (lf 53332287348761) (lf 126450683035726) (lf 53332287348761) (lf 53332287348761)) (node (lf 3383707) (lf 936825693675880460) (lf 3383707) (lf 3383707))) (node (node (lf 1812045835) (lf 126452897726542) (lf 1812045835) (lf 1812045835)) (node (lf 1466515) (lf 1026916379263418414) (lf 1466515) (lf 1466515)) (node (lf 108203214782563847118798886) (lf 131949449314400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195197) (lf 792716001010696212) (lf 3195197) (lf 3195197))) (node (node (lf 1812127763) (lf 126452763656294) (lf 1812127763) (lf 1812127763)) (node (lf 55530505150531) (lf 6443089974) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584194605) (lf 1022405086409916438) (lf 7584194605) (lf 7584194605)) (node (lf 3506539) (lf 6493974572352735019030) (lf 3506539) (lf 3506539))) (node (node (lf 7010483411371519295630) (lf 1144016570537721914) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 100949364644899552838074382) (lf 1080966172667232314) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056419) (lf 96763667513392) (lf 2056419) (lf 2056419)) (node (lf 837764097616855084) (lf 792721499374354464) (lf 837764097616855084) (lf 837764097616855084)))) (node (node (node (lf 1335431) (lf 963872580610506757) (lf 1153043562209460272) (lf 1335431)) (node (lf 1062946280693907620) (lf 9371783753541599313964) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332690034775) (lf 131949717749838) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 8191102043237306908684) (lf 3260687) (lf 3260687))) (node (node (lf 1155085) (lf 1080981567239487574) (lf 1155085) (lf 1155085)) (node (lf 105015911276715) (lf 95663954690094) (lf 105015911276715) (lf 105015911276715)) (node (lf 66528037642343) (lf 1144046255204139120) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375437) (lf 999887084514967572) (lf 3375437) (lf 3375437))) (node (node (lf 84023517546404981246148614) (lf 139647037456504) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 127008023044291) (lf 8322236470) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927759) (lf 1022431474957811738) (lf 7449927759) (lf 7449927759)) (node (lf 3449251) (lf 1153018271696814102) (lf 3449251) (lf 3449251))) (node (node (lf 2617548835) (lf 131951999451214) (lf 2617548835) (lf 2617548835)) (node (lf 14027391120) (lf 9371981919621785370682) (lf 14027391120) (lf 14027391120)) (node (lf 8523800663) (lf 118753900298300) (lf 8523800663) (lf 8523800663)) (node (lf 1080958476085460999) (lf 7305766425083811184672) (lf 1080958476085460999) (lf 1080958476085460999)))) (node (node (node (lf 1613957) (lf 102262903357447) (lf 8191291221909447508030) (lf 1613957)) (node (lf 105015240155279) (lf 1144008871808450604) (lf 105015240155279) (lf 105015240155279)) (node (lf 139652943757470) (lf 1035945570093285462) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277083) (lf 1153049057351761932) (lf 3277083) (lf 3277083))) (node (node (lf 96217938911371) (lf 9060679770) (lf 96217938911371) (lf 96217938911371)) (node (lf 1432213954964701238) (lf 95665833852974) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 128108541542600) (lf 1022425976460066828) (lf 128108541542600) (lf 128108541542600)) (node (lf 3227993) (lf 999895880608120852) (lf 3227993) (lf 3227993))) (node (node (lf 50031738707979) (lf 95668115259438) (lf 50031738707979) (lf 50031738707979)) (node (lf 7047159881) (lf 1144046255204073526) (lf 7047159881) (lf 7047159881)) (node (lf 13577312605488510795824) (lf 1130507970812559392) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3506559) (lf 8560289131788860375062) (lf 3506559) (lf 3506559))) (node (node (lf 15369347237) (lf 139648580960346) (lf 15369347237) (lf 15369347237)) (node (lf 14564352197) (lf 117656066375756) (lf 14564352197) (lf 14564352197)) (node (lf 1007707) (lf 140754334285892) (lf 1007707) (lf 1007707)) (node (lf 95666437718062) (lf 1153035864554209312) (lf 95666437718062) (lf 95666437718062)))) (node (node (node (lf 598021) (lf 131950455947340) (lf 1153040265822011472) (lf 598021)) (node (lf 11215841098488869093392) (lf 1144008871808598060) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1876069) (lf 1144040757645852762) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 1153011674090078222) (lf 3408175) (lf 3408175))) (node (node (lf 5436219409) (lf 139647037456480) (lf 5436219409) (lf 5436219409)) (node (lf 12819243169) (lf 1144009971320455214) (lf 12819243169) (lf 12819243169)) (node (lf 2056429) (lf 137999446966292) (lf 2056429) (lf 2056429)) (node (lf 3514795) (lf 972886377069330452) (lf 3514795) (lf 3514795))) (node (node (lf 88521357615255) (lf 10603986998) (lf 88521357615255) (lf 88521357615255)) (node (lf 13624688778) (lf 102261024473146) (lf 13624688778) (lf 13624688778)) (node (lf 9445818463007429755056) (lf 90166597746724) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 10604306528) (lf 8191291202118238208026) (lf 10604306528) (lf 10604306528))) (node (node (lf 7046766631) (lf 1144046257351671920) (lf 7046766631) (lf 7046766631)) (node (lf 135804250415303) (lf 1144039658134208588) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358756543) (lf 140754334384208) (lf 141304358756543) (lf 141304358756543)) (node (lf 1144009971790233646) (lf 1153018272770555942) (lf 1144009971790233646) (lf 1144009971790233646))))) (node (node (node (node (lf 548871) (lf 8053506055) (lf 1044931877553012784) (lf 548871)) (node (lf 24741897609229) (lf 1026915279751790636) (lf 24741897609229) (lf 24741897609229)) (node (lf 12691900403601495359512) (lf 139646433181774) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260681) (lf 7674521151578461880332) (lf 3260681) (lf 3260681))) (node (node (lf 2885902347) (lf 8926462030) (lf 2885902347) (lf 2885902347)) (node (lf 1458340) (lf 837765193303277614) (lf 1458340) (lf 1458340)) (node (lf 135805324288167) (lf 139646433427552) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 1044917583901540372) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 126452897906790) (lf 12013723795) (lf 12013723795)) (node (lf 11953940561512800755716) (lf 8053702710) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8389501005) (lf 1022424877619511318) (lf 8389501005) (lf 8389501005)) (node (lf 3408241) (lf 7674566193072293806102) (lf 3408241) (lf 3408241))) (node (node (lf 8191210140627843072142) (lf 10603987020) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 62127843434569) (lf 1026922976333529146) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 1022435874480783408) (lf 1859763) (lf 1859763)) (node (lf 94567060308012) (lf 7674638256163890004000) (lf 94567060308012) (lf 94567060308012)))) (node (node (node (lf 1597579) (lf 102261024309253) (lf 140750642249788) (lf 1597579)) (node (lf 1062946280693858444) (lf 94564443062316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 69825498701911) (lf 139646433460302) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227925) (lf 1153018271025725452) (lf 3227925) (lf 3227925))) (node (node (lf 9887797121270329483268) (lf 117655797940231) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1126004372998013082) (lf 95663552053294) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 62129454227497) (lf 16845135932) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408207) (lf 999889283538255892) (lf 3408207) (lf 3408207))) (node (node (lf 963857191810515078) (lf 94568603631660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1035945575462789254) (lf 131948912312374) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449731119) (lf 140752723329050) (lf 7449731119) (lf 7449731119)) (node (lf 3375485) (lf 8191210135125922136086) (lf 3375485) (lf 3375485))) (node (node (lf 12013838499) (lf 117658348109910) (lf 12013838499) (lf 12013838499)) (node (lf 131955422724240) (lf 102262903865402) (lf 131955422724240) (lf 131955422724240)) (node (lf 7986667575) (lf 17180680252) (lf 7986667575) (lf 7986667575)) (node (lf 94566321848325) (lf 8560145022098342395936) (lf 94566321848325) (lf 94566321848325)))) (node (node (node (lf 319495) (lf 1144016568994218042) (lf 1153040264614051902) (lf 319495)) (node (lf 131403384938639) (lf 963864886579478572) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332287299617) (lf 1144031961552978006) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 140747017977870) (lf 3277089) (lf 3277089))) (node (node (lf 783713206245908614) (lf 139647037456474) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 17114325179) (lf 95665565466670) (lf 17114325179) (lf 17114325179)) (node (lf 893027) (lf 1044959917515800588) (lf 893027) (lf 893027)) (node (lf 3391835) (lf 122052099407892) (lf 3391835) (lf 3391835))) (node (node (lf 10671579275) (lf 963865988372807726) (lf 10671579275) (lf 10671579275)) (node (lf 15638012103) (lf 102259816497210) (lf 15638012103) (lf 15638012103)) (node (lf 132507057856721) (lf 1130512368859136032) (lf 132507057856721) (lf 132507057856721)) (node (lf 131950455947269) (lf 7674566195271317061658) (lf 131950455947269) (lf 131950455947269))) (node (node (lf 56628540137507) (lf 10604183648) (lf 56628540137507) (lf 56628540137507)) (node (lf 1761367) (lf 131948912263244) (lf 1761367) (lf 1761367)) (node (lf 1711436586065756268) (lf 1130525565549002822) (lf 1711436586065756268) (lf 1711436586065756268)) (node (lf 95666572050478) (lf 8560289137286418513952) (lf 95666572050478) (lf 95666572050478)))) (node (node (node (lf 335897) (lf 8926494796) (lf 1153049062854688862) (lf 335897)) (node (lf 11879702701) (lf 1026915281362780204) (lf 11879702701) (lf 11879702701)) (node (lf 107598678076771388835266596) (lf 8322482266) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244337) (lf 1153018271159943182) (lf 3244337) (lf 3244337))) (node (node (lf 14026940559) (lf 1080989263955099748) (lf 14026940559) (lf 14026940559)) (node (lf 2105505) (lf 102262634922038) (lf 2105505) (lf 2105505)) (node (lf 2056431) (lf 6644269076) (lf 2056431) (lf 2056431)) (node (lf 3506533) (lf 972891874627551252) (lf 3506533) (lf 3506533))) (node (node (lf 122606352326807) (lf 10604216374) (lf 122606352326807) (lf 122606352326807)) (node (lf 12249124497688531386436) (lf 102262635085882) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958515) (lf 1130525563267301412) (lf 958515) (lf 958515)) (node (lf 131951999451143) (lf 6125057710773940551712) (lf 131951999451143) (lf 131951999451143))) (node (node (lf 1400875) (lf 783720896786710572) (lf 1400875) (lf 1400875)) (node (lf 122609976533143) (lf 1144046255204073548) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099733975230) (lf 1044959922616074328) (lf 9445881521099733975230) (lf 9445881521099733975230)) (node (lf 102258474139655) (lf 1153025969352065062) (lf 102258474139655) (lf 102258474139655))))) (node (node (node (node (lf 286739) (lf 139646903238710) (lf 1153025970023153712) (lf 286739)) (node (lf 59927477755949) (lf 1144008871808253996) (lf 59927477755949) (lf 59927477755949)) (node (lf 14564376776) (lf 139646433230926) (lf 14564376776) (lf 14564376776)) (node (lf 3195149) (lf 7010483400919983849484) (lf 3195149) (lf 3195149))) (node (node (lf 11476770955) (lf 139647037456462) (lf 11476770955) (lf 11476770955)) (node (lf 11437512780695877238806) (lf 837765194645454894) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076870068535266394310) (lf 1080989263216902244) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 1044919782924828692) (lf 3227973) (lf 3227973))) (node (node (lf 945853788618670227) (lf 131950456045680) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1026930679425286276) (lf 117654187327542) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177901) (lf 1022439171270885398) (lf 16175177901) (lf 16175177901)) (node (lf 3359091) (lf 8191093041535610290198) (lf 3359091) (lf 3359091))) (node (node (lf 158336117121048) (lf 10604183628) (lf 158336117121048) (lf 158336117121048)) (node (lf 53331750395977) (lf 102262903668794) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121131109) (lf 140754334122032) (lf 8121131109) (lf 8121131109)) (node (lf 94567060422700) (lf 1153018272367902752) (lf 94567060422700) (lf 94567060422700)))) (node (node (node (lf 7158066364012550996100) (lf 1035930175722176519) (lf 140751447654460) (lf 7158066364012550996100)) (node (lf 34637904994343) (lf 94566053675052) (lf 34637904994343) (lf 34637904994343)) (node (lf 69825364451407) (lf 117656066408534) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 7674728317161321299980) (lf 3162391) (lf 3162391))) (node (node (lf 774698310208405636) (lf 1144031962157006934) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 173726931304492) (lf 95665565319214) (lf 173726931304492) (lf 173726931304492)) (node (lf 108807456308923179341512744) (lf 1022405085738827788) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3244369) (lf 1044926379994693652) (lf 3244369) (lf 3244369))) (node (node (lf 1677910037) (lf 94568603926572) (lf 1677910037) (lf 1677910037)) (node (lf 5436416071) (lf 1080989262411497526) (lf 5436416071) (lf 5436416071)) (node (lf 17114718439) (lf 1022408385615937568) (lf 17114718439) (lf 17114718439)) (node (lf 3473789) (lf 7674737329858134196246) (lf 3473789) (lf 3473789))) (node (node (lf 1351717) (lf 117658348355670) (lf 1351717) (lf 1351717)) (node (lf 6107586579) (lf 6443089996) (lf 6107586579) (lf 6107586579)) (node (lf 139654554501334) (lf 1022431477373730878) (lf 139654554501334) (lf 139654554501334)) (node (lf 1144008871808172039) (lf 1153029267484344352) (lf 1144008871808172039) (lf 1144008871808172039)))) (node (node (node (lf 1368199) (lf 8926265420) (lf 1153043563551637572) (lf 1368199)) (node (lf 8781505959783715651726) (lf 1080958476085837868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 827491) (lf 8053850202) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 6493947546356924235790) (lf 3195173) (lf 3195173))) (node (node (lf 2214731791) (lf 126452897726560) (lf 2214731791) (lf 2214731791)) (node (lf 105015911243935) (lf 1026916380874407982) (lf 105015911243935) (lf 105015911243935)) (node (lf 1007727) (lf 1130491476929937422) (lf 1007727) (lf 1007727)) (node (lf 3539291) (lf 936853181466918932) (lf 3539291) (lf 3539291))) (node (node (lf 102815008776339) (lf 95668115800110) (lf 102815008776339) (lf 102815008776339)) (node (lf 14564335817) (lf 1026922976333365306) (lf 14564335817) (lf 14564335817)) (node (lf 141303419314385) (lf 1130522264463933472) (lf 141303419314385) (lf 141303419314385)) (node (lf 10604290102) (lf 1153011674895384602) (lf 10604290102) (lf 10604290102))) (node (node (lf 127005338427555) (lf 125354929750116) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232641372183) (lf 125351037239372) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 1022435876628267088) (lf 2089087) (lf 2089087)) (node (lf 1035923580867362862) (lf 1153018272636338212) (lf 1035923580867362862) (lf 1035923580867362862)))) (node (node (node (lf 1187975) (lf 117656670355534) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 1035922480617537580) (lf 11879686289) (lf 11879686289)) (node (lf 130307497435301) (lf 1080989262411497568) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424567) (lf 1153030365788028942) (lf 3424567) (lf 3424567))) (node (node (lf 14027071633) (lf 125353252061284) (lf 14027071633) (lf 14027071633)) (node (lf 4765294659) (lf 117653516156982) (lf 4765294659) (lf 4765294659)) (node (lf 1859755) (lf 124807857881108) (lf 1859755) (lf 1859755)) (node (lf 3457383) (lf 1044953867785797652) (lf 3457383) (lf 3457383))) (node (node (lf 105014032031895) (lf 963872585442574394) (lf 105014032031895) (lf 105014032031895)) (node (lf 12249124497688531337228) (lf 963872581281824826) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 811091) (lf 91266109374502) (lf 811091) (lf 811091)) (node (lf 10604290172) (lf 1153011675298037792) (lf 10604290172) (lf 10604290172))) (node (node (lf 3154468899) (lf 8412499018511429255212) (lf 3154468899) (lf 3154468899)) (node (lf 8191327264458147414166) (lf 117653784674382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249059056) (lf 140754334498910) (lf 17249059056) (lf 17249059056)) (node (lf 8926117942) (lf 1153030367398641702) (lf 8926117942) (lf 8926117942))))) (node (node (node (node (lf 1204357) (lf 102263641702458) (lf 8191291214212866113584) (lf 1204357)) (node (lf 130304007577765) (lf 8486340038001930223660) (lf 130304007577765) (lf 130304007577765)) (node (lf 12765696389844703002650) (lf 126451891093582) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326221) (lf 1153009474932572172) (lf 3326221) (lf 3326221))) (node (node (lf 13624270987) (lf 117656804655190) (lf 13624270987) (lf 13624270987)) (node (lf 33539064422427) (lf 837765196524503086) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076870067985174806694) (lf 1080990362460094566) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211591) (lf 855771894291628052) (lf 3211591) (lf 3211591))) (node (node (lf 151734215417860) (lf 8322482181) (lf 151734215417860) (lf 151734215417860)) (node (lf 98531217785703672605851654) (lf 6443188278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523751535) (lf 1022413882771505178) (lf 8523751535) (lf 8523751535)) (node (lf 3252619) (lf 1153012774138593302) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 10603937870) (lf 1319071) (lf 1319071)) (node (lf 62128917192721) (lf 9371972912422530613306) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147495) (lf 108858295500860) (lf 8121147495) (lf 8121147495)) (node (lf 1026915281966759980) (lf 999887084515196960) (lf 1026915281966759980) (lf 1026915281966759980)))) (node (node (node (lf 303109) (lf 102263507845178) (lf 140752387293244) (lf 303109)) (node (lf 34637770711055) (lf 94564443078700) (lf 34637770711055) (lf 34637770711055)) (node (lf 17047478486) (lf 117656066457686) (lf 17047478486) (lf 17047478486)) (node (lf 3326231) (lf 1153035863212032012) (lf 3326231) (lf 3326231))) (node (node (lf 9961593089371192508422) (lf 126452897726554) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638576148527) (lf 963865986091106350) (lf 34638576148527) (lf 34638576148527)) (node (lf 132506789404873) (lf 1022413881831981068) (lf 132506789404873) (lf 132506789404873)) (node (lf 3424599) (lf 882802288551657492) (lf 3424599) (lf 3424599))) (node (node (lf 5972893717) (lf 1080958479173025836) (lf 5972893717) (lf 5972893717)) (node (lf 5973286981) (lf 126451891093558) (lf 5973286981) (lf 5973286981)) (node (lf 62129722499121) (lf 87967574491168) (lf 62129722499121) (lf 62129722499121)) (node (lf 3383707) (lf 8560226081394077073430) (lf 3383707) (lf 3383707))) (node (node (lf 10773348921001831055364) (lf 126454441230426) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728659) (lf 8322138188) (lf 1728659) (lf 1728659)) (node (lf 1693419988264484952) (lf 1022435875822960708) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 95666571755566) (lf 1153030366995988512) (lf 95666571755566) (lf 95666571755566)))) (node (node (node (lf 204807) (lf 125351037075463) (lf 8191327255104513048646) (lf 204807)) (node (lf 62125695688749) (lf 1026915279752134700) (lf 62125695688749) (lf 62125695688749)) (node (lf 1876195) (lf 125352647884890) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 7010483402019495477262) (lf 3162407) (lf 3162407))) (node (node (lf 3288473613) (lf 9060679776) (lf 3288473613) (lf 3288473613)) (node (lf 1144019321196232862) (lf 1080959576134516782) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 614443) (lf 140752723230734) (lf 614443) (lf 614443)) (node (lf 3408225) (lf 972885277557686292) (lf 3408225) (lf 3408225))) (node (node (lf 1319067) (lf 10603823158) (lf 1319067) (lf 1319067)) (node (lf 5302231115) (lf 102262903504954) (lf 5302231115) (lf 5302231115)) (node (lf 9445818464107210014896) (lf 140752723378208) (lf 9445818464107210014896) (lf 9445818464107210014896)) (node (lf 10604290126) (lf 8560081968405024210970) (lf 10604290126) (lf 10604290126))) (node (node (lf 126455515504774) (lf 126454441377894) (lf 126455515504774) (lf 126455515504774)) (node (lf 122610110882003) (lf 139646433230924) (lf 122610110882003) (lf 122610110882003)) (node (lf 14093884496544365527102) (lf 1130525566220091472) (lf 14093884496544365527102) (lf 14093884496544365527102)) (node (lf 95666572296238) (lf 1153030367264423972) (lf 95666572296238) (lf 95666572296238)))) (node (node (node (lf 1646737) (lf 8926265422) (lf 1646737) (lf 1646737)) (node (lf 1466419) (lf 1144008871808794668) (lf 1466419) (lf 1466419)) (node (lf 1062975421309026468) (lf 1080990361923141728) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391803) (lf 1153040261392826382) (lf 3391803) (lf 3391803))) (node (node (lf 1543675923) (lf 1080990363332509798) (lf 1543675923) (lf 1543675923)) (node (lf 14161600707) (lf 8053686326) (lf 14161600707) (lf 14161600707)) (node (lf 1941613) (lf 138003608223764) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 140753058463764) (lf 3309929) (lf 3309929))) (node (node (lf 122608365592731) (lf 1035930179480633402) (lf 122608365592731) (lf 122608365592731)) (node (lf 52232104501263) (lf 963872583160873018) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056439) (lf 1022435873809694758) (lf 2056439) (lf 2056439)) (node (lf 783720902088310828) (lf 7674593220167616217120) (lf 783720902088310828) (lf 783720902088310828))) (node (node (lf 12550774955) (lf 783720901484331052) (lf 12550774955) (lf 12550774955)) (node (lf 9076798001593970114710) (lf 117656066375758) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 1152999579327774732) (lf 3260675) (lf 3260675)) (node (lf 8926216246) (lf 8191327237512327004198) (lf 8926216246) (lf 8926216246)))))) (node (node (node (node (node (lf 90119) (lf 131948911968263) (lf 855780690384879664) (lf 90119)) (node (lf 12550758563) (lf 963864884029079596) (lf 12550758563) (lf 12550758563)) (node (lf 66526963769417) (lf 131948912263246) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 1044912086343385100) (lf 3178761) (lf 3178761))) (node (node (lf 2885787659) (lf 131950321729614) (lf 2885787659) (lf 2885787659)) (node (lf 12550824099) (lf 95665565122606) (lf 12550824099) (lf 12550824099)) (node (lf 108203214782563297027211302) (lf 131949717749856) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244349) (lf 855766396733407252) (lf 3244349) (lf 3244349))) (node (node (lf 3422740499) (lf 126452897874022) (lf 3422740499) (lf 3422740499)) (node (lf 55530505183301) (lf 125351037091894) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389501029) (lf 1130491477466808342) (lf 8389501029) (lf 8389501029)) (node (lf 3539307) (lf 7010483406417541988374) (lf 3539307) (lf 3539307))) (node (node (lf 8191075032088930599054) (lf 10603839564) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1712209) (lf 102262635184186) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 124806381404208) (lf 2056403) (lf 2056403)) (node (lf 94563100622853) (lf 7010555469509138186272) (lf 94563100622853) (lf 94563100622853)))) (node (node (node (lf 1597575) (lf 963872583899070522) (lf 1153049059767681072) (lf 1597575)) (node (lf 8707655931444491223180) (lf 94563235102764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332690034767) (lf 1144046255204073550) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 7674638245168773726220) (lf 3326223) (lf 3326223))) (node (node (lf 9887652990688889487364) (lf 1080981567373705302) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015911211163) (lf 1026916379263598638) (lf 105015911211163) (lf 105015911211163)) (node (lf 62129454243881) (lf 1144046255204171888) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457357) (lf 1044923081459761172) (lf 3457357) (lf 3457357))) (node (node (lf 10256777044238889312262) (lf 139646903238780) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 963880284776317062) (lf 139646433181750) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927727) (lf 1022435873004388378) (lf 7449927727) (lf 7449927727)) (node (lf 3473785) (lf 936831191234347030) (lf 3473785) (lf 3473785))) (node (node (lf 87650737709102135901454371) (lf 10604183630) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 131955422724240) (lf 1080966173204283450) (lf 131955422724240) (lf 131955422724240)) (node (lf 8523800631) (lf 122052435230780) (lf 8523800631) (lf 8523800631)) (node (lf 1080958477629521964) (lf 7674701306558673305632) (lf 1080958477629521964) (lf 1080958477629521964)))) (node (node (node (lf 1105927) (lf 102263642095674) (lf 8560226103384309628990) (lf 1105927)) (node (lf 131403519221903) (lf 8412679162496524402732) (lf 131403519221903) (lf 131403519221903)) (node (lf 53332690018385) (lf 1080981566367072342) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178785) (lf 720654007852498958) (lf 3178785) (lf 3178785))) (node (node (lf 6420178585566483398790) (lf 8322236421) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1432213954964701230) (lf 1144009971320176686) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 131957033582792) (lf 1022431474018287628) (lf 131957033582792) (lf 131957033582792)) (node (lf 3277145) (lf 1044931877552914452) (lf 3277145) (lf 3277145))) (node (node (lf 1270046982567772170) (lf 837765198806204462) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 13490512069) (lf 8322482230) (lf 13490512069) (lf 13490512069)) (node (lf 141303419363561) (lf 1022424878290599968) (lf 141303419363561) (lf 141303419363561)) (node (lf 3539327) (lf 1153043560464629782) (lf 3539327) (lf 3539327))) (node (node (lf 1026915284114751620) (lf 125354929586272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728709) (lf 1144031961552699468) (lf 1728709) (lf 1728709)) (node (lf 1007675) (lf 1022431477910601798) (lf 1007675) (lf 1007675)) (node (lf 95666437734446) (lf 8191327234213792120864) (lf 95666437734446) (lf 95666437734446)))) (node (node (node (lf 204817) (lf 8926462028) (lf 1153043564356943952) (lf 204817)) (node (lf 91882494582086001678942224) (lf 8486529189186280128556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 57731139018789) (lf 131949449314394) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440943) (lf 8191102044336818536462) (lf 3440943) (lf 3440943))) (node (node (lf 9731956877) (lf 1035953267547095140) (lf 9731956877) (lf 9731956877)) (node (lf 17248542881) (lf 102259816349750) (lf 17248542881) (lf 17248542881)) (node (lf 1941707) (lf 124805575901204) (lf 1941707) (lf 1941707)) (node (lf 3391845) (lf 999907975236206612) (lf 3391845) (lf 3391845))) (node (node (lf 88521357615247) (lf 125354929586230) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535388921869) (lf 1026922976333381690) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 124805576097828) (lf 974965) (lf 974965)) (node (lf 125354929856612) (lf 1153035864151556122) (lf 125354929856612) (lf 125354929856612))) (node (node (lf 3288670245) (lf 10604216440) (lf 3288670245) (lf 3288670245)) (node (lf 119311441649815) (lf 1144040757645852748) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203773386943) (lf 999917871176597592) (lf 140203773386943) (lf 140203773386943)) (node (lf 1144009971319816199) (lf 999890383050080294) (lf 1144009971319816199) (lf 1144009971319816199))))) (node (node (node (node (lf 155659) (lf 9060679734) (lf 140749300006960) (lf 155659)) (node (lf 33538393350181) (lf 1080958476085542956) (lf 33538393350181) (lf 33538393350181)) (node (lf 103972048137830297584074776) (lf 131948912312398) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3293449) (lf 8191029985643268849676) (lf 3293449) (lf 3293449))) (node (node (lf 5033385995) (lf 9060679758) (lf 5033385995) (lf 5033385995)) (node (lf 34638307581975) (lf 837765193437495342) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108608413863) (lf 139646433460320) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 140747554865172) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 131950321795184) (lf 14161207443) (lf 14161207443)) (node (lf 13490495683) (lf 8322138166) (lf 13490495683) (lf 13490495683)) (node (lf 8389500973) (lf 1022425977131155478) (lf 8389500973) (lf 8389500973)) (node (lf 3441009) (lf 7969714098252183502870) (lf 3441009) (lf 3441009))) (node (node (lf 1318945) (lf 125354929586252) (lf 1318945) (lf 1318945)) (node (lf 62128917192783) (lf 1035930175722487866) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 1022439173015715888) (lf 1728691) (lf 1728691)) (node (lf 94566926106668) (lf 7969786161343779700768) (lf 94566926106668) (lf 94566926106668)))) (node (node (node (lf 1335443) (lf 102263641866298) (lf 140750776483900) (lf 1335443)) (node (lf 1433647) (lf 1026915279751970860) (lf 1433647) (lf 1433647)) (node (lf 69825498701903) (lf 117654187360342) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 999876089398919180) (lf 3277077) (lf 3277077))) (node (node (lf 9731940491) (lf 117656804851798) (lf 9731940491) (lf 9731940491)) (node (lf 1126002723126591642) (lf 95663954706478) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66527500738601) (lf 1022395190134030348) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440975) (lf 1044925280483049492) (lf 3440975) (lf 3440975))) (node (node (lf 117657878806662) (lf 837764099294576684) (lf 117657878806662) (lf 117657878806662)) (node (lf 1035945575395639430) (lf 8053850166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 738678306463055904) (lf 16175194343) (lf 16175194343)) (node (lf 3391869) (lf 1153025968278323222) (lf 3391869) (lf 3391869))) (node (node (lf 11476983971) (lf 117658348159062) (lf 11476983971) (lf 11476983971)) (node (lf 1728595) (lf 1144016568390189114) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 17181728828) (lf 17114783975) (lf 17114783975)) (node (lf 94566926483500) (lf 1153025968949411872) (lf 94566926483500) (lf 94566926483500)))) (node (node (node (lf 581639) (lf 8926117964) (lf 1153049060707205182) (lf 581639)) (node (lf 7010555477762724118670) (lf 9371909854331165917228) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1585320401457315920) (lf 1144031961553010774) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293473) (lf 5903633721598635327502) (lf 3293473) (lf 3293473))) (node (node (lf 783713206178758790) (lf 125351037239301) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12819226783) (lf 95665833902126) (lf 12819226783) (lf 12819226783)) (node (lf 893003) (lf 140752723214348) (lf 893003) (lf 893003)) (node (lf 3440987) (lf 127550328635412) (lf 3440987) (lf 3440987))) (node (node (lf 12550660251) (lf 95668115554350) (lf 12550660251) (lf 12550660251)) (node (lf 14027399365) (lf 963872580610654266) (lf 14027399365) (lf 14027399365)) (node (lf 132507057856689) (lf 1022431475360464928) (lf 132507057856689) (lf 132507057856689)) (node (lf 131950321729543) (lf 8191075029336124031002) (lf 131950321729543) (lf 131950321729543))) (node (node (lf 56628540203047) (lf 10604216416) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232775721031) (lf 8053801036) (lf 52232775721031) (lf 52232775721031)) (node (lf 14020088513050675347516) (lf 1044959921408114758) (lf 14020088513050675347516) (lf 14020088513050675347516)) (node (lf 95666437881902) (lf 1153043561135718432) (lf 95666437881902) (lf 95666437881902)))) (node (node (node (lf 598041) (lf 9060712524) (lf 598041) (lf 598041)) (node (lf 132503030849709) (lf 9371972904725949218860) (lf 132503030849709) (lf 132503030849709)) (node (lf 130307766132933) (lf 139646433427546) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260721) (lf 140747018305550) (lf 3260721) (lf 3260721))) (node (node (lf 11879456909) (lf 125353252028516) (lf 11879456909) (lf 11879456909)) (node (lf 17248428193) (lf 102262903357494) (lf 17248428193) (lf 17248428193)) (node (lf 1958091) (lf 15234203668) (lf 1958091) (lf 1958091)) (node (lf 3359079) (lf 999913472794427412) (lf 3359079) (lf 3359079))) (node (node (lf 122606352326799) (lf 139648580960310) (lf 122606352326799) (lf 122606352326799)) (node (lf 12248998395249496195084) (lf 102262903521338) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 1044959919126413348) (lf 974947) (lf 974947)) (node (lf 131951999639664) (lf 7010501426313609642016) (lf 131951999639664) (lf 131951999639664))) (node (node (lf 3154485291) (lf 6862972516317008347180) (lf 3154485291) (lf 3154485291)) (node (lf 135804653068439) (lf 8322482252) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099197104318) (lf 140752723837016) (lf 9445881521099197104318) (lf 9445881521099197104318)) (node (lf 102263641554998) (lf 8191237165519779430438) (lf 102263641554998) (lf 102263641554998))))) (node (node (node (node (lf 548883) (lf 139646432886791) (lf 1153029268558086192) (lf 548883)) (node (lf 33538124849165) (lf 837764093791649836) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232909905947) (lf 1035953265466703950) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244301) (lf 7674566187574735667212) (lf 3244301) (lf 3244301))) (node (node (lf 13624254603) (lf 117656670388310) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730988573316399126) (lf 8412553062806469427246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076870068535266394278) (lf 125352648048740) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260741) (lf 140747823333396) (lf 3260741) (lf 3260741))) (node (node (lf 1243006692703223812) (lf 1144046255673950320) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1630279) (lf 1026938369496236086) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1130525562327777302) (lf 15906676909) (lf 15906676909)) (node (lf 3391859) (lf 1153011674626949142) (lf 3391859) (lf 3391859))) (node (node (lf 158336117121040) (lf 10604216396) (lf 158336117121040) (lf 158336117121040)) (node (lf 62128917192781) (lf 1144016568389992506) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389566565) (lf 104460248924220) (lf 8389566565) (lf 8389566565)) (node (lf 94564442800133) (lf 855771894291857440) (lf 94564442800133) (lf 94564442800133)))) (node (node (node (lf 1089541) (lf 1080966174076698682) (lf 999917870841004092) (lf 1089541)) (node (lf 26941189316623) (lf 94566322110508) (lf 26941189316623) (lf 26941189316623)) (node (lf 69825364418639) (lf 1144031961552732246) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 7969930265536739541004) (lf 3211543) (lf 3211543))) (node (node (lf 1171471) (lf 8926265434) (lf 1171471) (lf 1171471)) (node (lf 173731159187514) (lf 95665833754670) (lf 173731159187514) (lf 173731159187514)) (node (lf 108807751488355205353373736) (lf 1130491476795719692) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260753) (lf 140748628738068) (lf 3260753) (lf 3260753))) (node (node (lf 2214797335) (lf 94568603975724) (lf 2214797335) (lf 2214797335)) (node (lf 5973286983) (lf 125352379449398) (lf 5973286983) (lf 5973286983)) (node (lf 16040911023) (lf 1130494776672829472) (lf 16040911023) (lf 16040911023)) (node (lf 3506557) (lf 8191246163922941165590) (lf 3506557) (lf 3506557))) (node (node (lf 55528357404707) (lf 117658348388438) (lf 55528357404707) (lf 55528357404707)) (node (lf 12470404365078690807826) (lf 125351037091916) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872496543863466164312) (lf 1130525565012131902) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 1144008872412823596) (lf 7674737335355692335136) (lf 1144008872412823596) (lf 1144008872412823596)))) (node (node (node (lf 1630343) (lf 9060483148) (lf 1153049061109858372) (lf 1630343)) (node (lf 8781505959783715618958) (lf 94566053789740) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 843875) (lf 8322285658) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 1153006176531857422) (lf 3227941) (lf 3227941))) (node (node (lf 3288473615) (lf 131950321729632) (lf 3288473615) (lf 3288473615)) (node (lf 140200551866543) (lf 9371972905825460846638) (lf 140200551866543) (lf 140200551866543)) (node (lf 909387) (lf 1022413881966198798) (lf 909387) (lf 909387)) (node (lf 3162463) (lf 1044939574134423572) (lf 3162463) (lf 3162463))) (node (node (lf 102815008776331) (lf 95668115832878) (lf 102815008776331) (lf 102815008776331)) (node (lf 15638077641) (lf 1035930175722324026) (lf 15638077641) (lf 15638077641)) (node (lf 141303419314353) (lf 1130525562998865952) (lf 141303419314353) (lf 141303419314353)) (node (lf 10604306486) (lf 8191102050933888303130) (lf 10604306486) (lf 10604306486))) (node (node (lf 95668720124038) (lf 125354929782884) (lf 95668720124038) (lf 95668720124038)) (node (lf 103367511432038939215151174) (lf 131948912312396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902529118) (lf 1130522267685158992) (lf 14093884496544902529118) (lf 14093884496544902529118)) (node (lf 1080959577006932014) (lf 999889283538452516) (lf 1080959577006932014) (lf 1080959577006932014)))) (node (node (node (lf 1646727) (lf 117656804573262) (lf 1646727) (lf 1646727)) (node (lf 16174686381) (lf 1080958476622889004) (lf 16174686381) (lf 16174686381)) (node (lf 1062977070778040516) (lf 125352379449440) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473719) (lf 8191291195521168441358) (lf 3473719) (lf 3473719))) (node (node (lf 14027202705) (lf 125353386279012) (lf 14027202705) (lf 14027202705)) (node (lf 13356277955) (lf 6443073590) (lf 13356277955) (lf 13356277955)) (node (lf 2056363) (lf 124808529051668) (lf 2056363) (lf 2056363)) (node (lf 3506535) (lf 140751984590868) (lf 3506535) (lf 3506535))) (node (node (lf 122606218076311) (lf 102265185321018) (lf 122606218076311) (lf 122606218076311)) (node (lf 52232238784583) (lf 8486466146488078221370) (lf 52232238784583) (lf 52232238784583)) (node (lf 811059) (lf 1022424878693253158) (lf 811059) (lf 811059)) (node (lf 10604306556) (lf 6494001599448057430048) (lf 10604306556) (lf 10604306556))) (node (node (lf 3959808043) (lf 8486285994806401679404) (lf 3959808043) (lf 3959808043)) (node (lf 9076798002144061571222) (lf 117654187327566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 140753059471464) (lf 3162371) (lf 3162371)) (node (lf 5234933767) (lf 8191291208715307974694) (lf 5234933767) (lf 5234933767))))) (node (node (node (node (lf 1335429) (lf 102263507501114) (lf 1153035865627951152) (lf 1335429)) (node (lf 130304007577741) (lf 8855274919476792344620) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765696389844702937114) (lf 126452159529038) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162383) (lf 7010501415318493364236) (lf 3162383) (lf 3162383))) (node (node (lf 11476885643) (lf 1026938371710943318) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665770) (lf 9371783754641110941742) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1908841) (lf 1080990362728530022) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 891800691847462932) (lf 3260743) (lf 3260743))) (node (node (lf 1237015) (lf 8926494840) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 125351037190198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 84669039607834) (lf 7584211023) (lf 7584211023)) (node (lf 3375481) (lf 7674638250666331865110) (lf 3375481) (lf 3375481))) (node (node (lf 10805829777) (lf 10603987022) (lf 10805829777) (lf 10805829777)) (node (lf 101553901283135817486237712) (lf 8855473085556978401338) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 124807857881148) (lf 8121147479) (lf 8121147479)) (node (lf 1026915279751708679) (lf 1044923081459990560) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 565253) (lf 102263642062906) (lf 140753058463804) (lf 565253)) (node (lf 91277957943850287122169894) (lf 1026915279751987244) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14967029918) (lf 1144031961552781398) (lf 14967029918) (lf 14967029918)) (node (lf 3162395) (lf 8191327223218675843084) (lf 3162395) (lf 3162395))) (node (node (lf 9961593105863934074886) (lf 131950321729626) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 69823216705591) (lf 95663954804782) (lf 69823216705591) (lf 69823216705591)) (node (lf 132506789388489) (lf 76972458213388) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490135) (lf 891809487940616212) (lf 3490135) (lf 3490135))) (node (node (lf 5972959257) (lf 94568604172332) (lf 5972959257) (lf 5972959257)) (node (lf 7047028805) (lf 1144040757645852726) (lf 7047028805) (lf 7047028805)) (node (lf 62129454063665) (lf 124805307662368) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408255) (lf 1153035863883120662) (lf 3408255) (lf 3408255))) (node (node (lf 10773348923200854310916) (lf 131951999451226) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430134467) (lf 139646433083468) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988130267224) (lf 1130525565414785092) (lf 1693419988130267224) (lf 1693419988130267224)) (node (lf 837765197128482862) (lf 7969930276531855818784) (lf 837765197128482862) (lf 837765197128482862)))) (node (node (node (lf 335879) (lf 126450682920965) (lf 1153043563685855302) (lf 335879)) (node (lf 62125695688745) (lf 1080958476085887020) (lf 62125695688745) (lf 62125695688745)) (node (lf 1892579) (lf 1144039658134208602) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 7674566188674247294990) (lf 3211559) (lf 3211559))) (node (node (lf 5435957261) (lf 8322285573) (lf 5435957261) (lf 5435957261)) (node (lf 1564849) (lf 1080959576402952238) (lf 1564849) (lf 1564849)) (node (lf 109412288176133264657432618) (lf 140754333843470) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440993) (lf 1044942872669356052) (lf 3440993) (lf 3440993))) (node (node (lf 1269901) (lf 10603839542) (lf 1269901) (lf 1269901)) (node (lf 5167996995) (lf 1144016568389828666) (lf 5167996995) (lf 5167996995)) (node (lf 8892402629997261095088) (lf 140754333990944) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 10604306510) (lf 1153018271965249562) (lf 10604306510) (lf 10604306510))) (node (node (lf 1035923583015338118) (lf 126454441410662) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 122610110881991) (lf 1080989262411497548) (lf 122610110881991) (lf 122610110881991)) (node (lf 115457101795695841518534718) (lf 1044959922079203408) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (node (lf 95665833492485) (lf 1153035864822644772) (lf 95665833492485) (lf 95665833492485)))) (node (node (node (lf 109960827551876) (lf 9060483150) (lf 109960827551876) (lf 109960827551876)) (node (lf 3959873587) (lf 1144008871808827436) (lf 3959873587) (lf 3959873587)) (node (lf 1892455) (lf 126451891093600) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 1153043559927758862) (lf 3473723) (lf 3473723))) (node (node (lf 1812111379) (lf 1080990361923141639) (lf 1812111379) (lf 1812111379)) (node (lf 8338874188302428700867) (lf 8322121782) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194661) (lf 127558583386132) (lf 7584194661) (lf 7584194661)) (node (lf 3359083) (lf 7674539171474529533974) (lf 3359083) (lf 3359083))) (node (node (lf 105014031999119) (lf 1080966175754420282) (lf 105014031999119) (lf 105014031999119)) (node (lf 100949364644900102929465414) (lf 9371909862027747311674) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023651) (lf 1130525563401519142) (lf 2023651) (lf 2023651)) (node (lf 783720896249823239) (lf 8191102054232423186464) (lf 783720896249823239) (lf 783720896249823239))) (node (node (lf 11611234443) (lf 9371729710346070769708) (lf 11611234443) (lf 11611234443)) (node (lf 1777753) (lf 1144031961552699470) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 792710503452540940) (lf 3326211) (lf 3326211)) (node (lf 8926265398) (lf 1153040263003439142) (lf 8926265398) (lf 8926265398)))))))
set_option maxRecDepth 524288 in
private def p26680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13d410482070b2246a61df83c1006913ce7d09035089a40ea051c4f509e6028c87e51a581da46928d3c2fb0651469604e80c8a347273c21489c2a34317142e18c70a33f015c1fa519d86ba0e241c150579ce208dc7f64437886e10bc2168bfc886f304c21b8c3c9fe33fc482b5197a332465a8cdc3b90795466621784291815465e609843518ad46561a5835105fd464e7508e4706f23a7a725ceef1c960de477346058b8218128c8c7830efa0af43c2518f88ae149c2d5918ea317165c0fb913d8582462a397d13d0e5d463e0e78484a31b09dc116518b8a5615ce2e08572a313199c11f51878b2e141c2e7c5c10b9d17462e085d0a1b714bc2ae45738b9e436c2b946b18e261ac2828c4330bad19ee020801d003605640b146058c0a19ea7f8cff1090241428c2c5c703ee0af414f5183808642428c0c041008609bc0fc8226a2ff13c42b0517d83c236028b6d16d00e545ee039916d015945e629885eaa2ef14bc24b46f388764492365c6cb0e7a1b6c22746af8de61c9435746eb8e261baa305c71d0c1601ca8bac3a12297452c039514d80e645340dc46e98dd21c94399517387be0f9c0c651718d8218d63948634a2df1bd436847178e621c5c2bd460d8c1a01ca8add15b0c7142de361862b8e5618aa30ac615216e09aa8b6d1570c1145ae325819aa2d303f409151658b9245948b3d167084a109c2148bfea2cf459c60a8431187d459e219843517ed45962e4916518b230be6008437185d45962e48bf522c730dc2158c0c97eb10b42178bf4a1a3434430a515385862a72577caef22a62d2a8b0c7410ceb1c9433a47198e4a1c642bd46c58e3a1b128afc6470c3f1ca430f515d83261b148adc71d0c95456615e8b4aa2af1cac30a40f381e601fa8aac2bf22a70b04544515181ea01fa8a7c0b30451453632a86088c1b183408c87090c5d435e03990d70d8d452e305871d0d69195e38e865691f723e447d807ea29303b403f514784f201fa8a2c53304a9450e2e485af0a6a17aa371c5c7057e1b8a154c2a90bd51af639286bc8d671b9435946838d1e1a0a872c26d04a11cee33b86f58e261bd22ecc5c7057e43922b9c73b0cf6170c2ec8573053d450684e872ca27f0ec4212841aa27b1cc436e513b8e5a1aae39e86aaa1d3115c87451398b46148c2eb51378632120a87fc6cd21fd44d607580c8a2670d4c03f5131828e191c31fc7290c7d44be326912da1ae01ca895c3b107b10aa62c182a8a25314742eb51278a661582381c70309bd449629885e8a24714cc12851218b6217a2300c6010e5d447e1c58544a1e317141b0850d21e11816302872d0b9d44762e5820305920ab288dc20309f544662e286cd21fe1b2c2eb86050ace1cb42e651178e7a1b2a87fc5c5083e107426b90fe8bbb170c2ee51158a521772889c5310bdd1b8e2d385da8d9b170439d873f0c0a180439686cd2225180e30186e2a227107c20e84cf0ad61732888c10b02651c0628787010bad0fee1dd83bd00690fd61fd858107e9443e29585c30b4e0b0c2ec510d8b861734876910b8b86168c29185d8890f115c2434701a1da174a0ecc45f08c6076237fc6050dfe137a332c4df047e1c043988664a21309cc17846d38c061b4a883c50d220b10d42e191030b9a1cb430286cb0e764232881c43506c614a42e185670ad6175c1d4841aa2031cc436643a987521b32875d0eb0e8143fe2b885d6a1fb11842318034a1f7169421b85d6a1f31cd4353c7130d4d43de2a190f58e5e1cc438650f386c2170c878c73f0c021b3439d86050e5a17342b5841aa1df170c2ec50eda1b61cea333c66721d71c943795079a0f2137a874c319090d439e26f86d10e261c0a872c27f053d438e26884dd0a8a08cc1c150e183ee09fc15145d78b86175a86fc6cb0e7a1a9286ec6cb21b71cf439646698e2619a2096c0cf005204b286cc1d70a6e076a86bc7090c19435617b8328822f04ec07f8117032a434e31590d18e561922867c0db0321018e0348063010a029a866c0070012051a865c281055143262c1858f07e50f761ee83e10b21431e8638fc906863efa863c34506823f0a85ac48f069a42d2862c45f092213ea861c1a9038d43067d283391f5942fe85f8fb306763f0a85fc343067e3ec285ec35921713e06009800106113db67b68f8103c23dca7b6c1e503d23db285dc1e303d63e0285ac055216942e602a807ea16f1cac33550b583b600cc19543ab86920eaa859c555075942c602b834d00fd42be7e8853f1f8942b617182df1f2942ae22f85c90b5e1642854c2e305d63e1a853c3570aaa131a852c2e105d20bb480a46558e561952851c0550352076a0eec05503b91a6e394869aa14314e416885eaa13f0d5c03f509d8e7a19ea84dc5c304fe169c15190890bb14266845844e8753180439f43a3874601f41d4509787120d741b850958712114a849c5cb03fa0ab2848c281051911de22e8476a11f172c165814f05020aaa846c5c30a520d8c2eb85710835422e83986daa1131cfc33ec7310cf9421e1c4844ea10b172c154508386a6131a840c5c30d961b3430286010e5a1cfc2e684cb0bad41fe2e185db0e7e180436683610a2241f42ba841aa0fb170c29581ef0bb241ee26f873f20f31cc438050778b2614342e7507584fe0a82839c73d0e7541c617d832ea0df10ac1ae831906fd) (q (ReplayFast.packedGroup 6 0x12de30486bb096d1cf61a3873ca4e706940dc52718436071a937c50f0ba549b607480cca4d70464934c62b0c6d499e29585dea4cb164c2e852638c3218ba92fd12d24bd49862cd85daa4bf1b1c206525d8ae2135c20d525b8e8a1cdc2ee85db0996159c2e6525996d60e245ac52578b36491292ac3590991494e29585dca45f48bc150525183f208a2927c1f904a9493606d80aca46f143491b524b8a0e143c5345249838a0a328d5c2812356432a923c535093949162e690ed0bb5136e26d841aa487127c8c7521d8a724872915c50f0b990b26164922aa48309b4178523f86020dca91ec5a70b4232928e2c50d238948ee84090fea473071423c52378a1e28ca91ad0eb231d48ce2d581cf231e1cee39d8290a4630a0415546cd8d9a176a917c4dd083d41be296906ea45b0824156522b8406432a914c1f904da08a2913c6110e5944be8978190a44b164c8dc522389f208a2910d0dd083d487e8e985f0a43b0b442f8521b8c56181a90cc1c50a2e11f290bc2cd241548560fe9084a4270a042c8514ba2960e7a908c59b0b264802907c73f0c021732906c5070b2e1732905c1fd21954826103920784120fea902c1c1044917a62d785350bd1480e16491cca403420420d84cf09ae173487685d6a3ff1b7436d860120e647f62e684cb0bad47ee839841b09ae175a8fcc6eb08d147de24f8317092947d687685cea3e714dc24a517585ee0c9a35fd1b9071245d439b457b8d7e15ea8f8c5350b5e0d2c1ac8494a3df08140608254a3db057c07c51eb82560fe27decfc51f7a0de473151e9a202106a8f3c3090d3201ca8f2c59508d1478e38e85b723c31b9438f51df9f963ef41e98f12a3bb1b4c2bd51db8132031a8ecc6010e41475e2ca84a30b7147560fe82aea3a713c415651d184aa095c10081daa39f0f5c35e86cea39b080c84251cba38a107a8e4c099019d471e304867104d1471686e85cea26b026489a51c3813203228e0c27100fd46fe1b08704a37b0b448ddc5390bdd46e628685cca36f16c4850471187121c428dac593236714348b491afa1ba17328c6c0ed019945ee35886d0a2eb180c2275169876244fe1b0841aa26f0d8c20d50f384ea01fa871c10b025543861b0841ea15b1824338826aa1530fd41f983c10255426e20185b6a11b07dc151507581d60332837c1ef0db11cf617b832a8e6341e4378472b809e45d2394c03922f51c9629690e28e031704380472380a246ba38ec5a9226d0aa62e482a88e3714048794715886a4232389c2bf21351c46292906e8e13012c8b446f38b921bca383c51523191c162e2913e825b014c0964703857a438237ec2ed21511bee17090ac88d31154234448388ae120a0dfc03d037d06ee01e81ba837b00f40de41b9807a06e2184c03f06110c2e01f830a815700e405540a78072029a054c039015102b601c80ac824b012c09241238096048a093c04b024d048602581208177012405d40bd809202f205fc049017d074e02681d283a301340e8411d80760472186c03f0619046e01d811a823300ec08c46ef8b8e41d218ec04f06390c7e027831e8637013c18d4321809e0c822edc5c30bb5121622b8484834f1cc40d346e78e621b9a308c73d0c211b9639e86ee8bfb1c242fe46978e121a5a331c7090cc5196638486588c331c2430c46b78e121bea337c7090cdd189638486248d3f1c2435b46958e121a7a2fdc71d0bf51a3e38e86948cc31c7433046398e3a18e2316c71d0c5919e634786788d7f1b9435f46a98dca1aa236cc7130e051b5e38987108d1b1c9439143b78d1a0eda34cc68d0d311b2634686c88d731a3435c46a38d1a1a8a35dc6d90df91a2636c86888ce31b64338465b8db2196a2fcc72b0bf11a4e39586928d0b1cac34246418e5619022fbc7290bed1a2e39486d68cbb1ca434546518e5219722bdc71b0af5184638a857a89bf1c1c26f460f8e0a137a1dbc6bb076d069e32881a680e7184403946098c1e01ca303c60900e517fe3038072803317fc00c45fd8bfa00622fdc5fb003117e62fc8018a22b170c88a429f8b8e0a7a151c5c705450a862e382a08b9b17042e645d38b82174a83bc5c120ed177e2e185de883f171420f44218b8a108220dc5c5083510762e2841c88d71154235446d88aa11b28d3c057234d46562309194a2f317248bc513580a244d28bbc45f22ed444e2e49112a24b172489251218b92448286cc05521b1435602b90d4a223014c88850fb8a5243ea865c5cb219542862e490a083af01540eb41db80aa076a0efc05503bd0cae02b832a865f015c197432980ae0ca2193c057064d0cb602b832ca0e3015c83845ed8b9217b22f5c5c90bd517be2e485ee8bd317242f445f18b9217c20e3c043038d0ac62e582b08367118c0d942ff88c20bfa065c0510195033e02880ce893b117c24e412f80a604ba099c053026504c60298130819b014406640c780a2031a064c051019102d602080b48257014c095447988ba11e223dc45d08f5126e22f849a8933117c24c449788be125a24ac45f09290c5602283148557172c15542ad8b960ab2157c5cb055d11f622e847ca34b01448d251a18b8246828c0c5152301076602a81d89c47084c1078e22a3630c6483045f78bee00628bac33522e946be063809b235b027427d42fd8656118417e85908147164408a80a2a357) (ReplayFast.packedGroup 6 0x378c2268d5ca6170d3c18a5309869e4c1e07883ac985f17548b38c2ea60b372c6f483d31a294c0e137855ca60314742cd90eea5ff10cc2148b74a5fb2dcc2168b80a5df012c9778e52a1af435c20552fb89c213a412a52f58d2a1b1a979c3e7025d4bbe0278e7525ea0f9c97792f31cc54a7694e86c2a5eb4bec0268e69009e39d466f8cdd25e94bee0278e7506960d1c1e583b9077a04ba97cc0f507494bde34b86c6a5eb04bc01892ab09260caa979c04f1cea337c66e83f12556067409543eb87d60fc42c852ef9cfa4bbc004805b00ba3934978c199253a1922977c04f1cea11342248e791cfe0d2494f83ed006204ba818c3b120614bb6143820721094bae0eb849ca56b0e5c1c78aa0a017165495a4fd781ea03dc1784e2f9c5e3f5c108900aa5d317cc1669112a5cf09dc2ae52e58b4e43ba971d2af0e3d4b860be8442a5bf117c2d992dd8772164296dc5a5076248028e2d1c522d14b668fa85d68acb0ec486e45638aca13842b1471d88ae1c7286ec5cd21ba44da96bc59f08064b562e691d90b6d478e28f8457094a478a372c6e50e594b4e39a86d70a8141462d29050a2d7182c8b552d18a2e08a2967c35d06fd4b3625585b68e8f1a0c3a390eea3c3037413280a722ae19aa241c5b723c2120a965d0ef09b20a7a387c68d0e1d4b262d98494a58f12e4297855aa58b14c489052c388d20db435486eca58344dc36987370ba54afe0d481d6a40f163c94d9207055d4af60e2851704494aee9408740a5731b9c2dc52b78772105295ac4ab08d11b9e3738720a3f347e439352b3a0e643ba38dc51d08521c6c2eb52b1845a08a40e081ff00694abe83985d6a473145c91c51ab8b9646aa956c12f2557043c0868590a5531a8c31352a78a6e0942950d2950bfd4a6e1438207055d4a6619982f50232385418452958c6a0482949c03901be17fa941c46f062912262448328a2bb036c01c804b01fa183287bc0e922654306038806d00d23e968ae840a9f47144c262463d8d4618f27cbc2f506111f9e027804b1e6d1f0629a85f08f771f9c3e082bf0f753e1e226906a9edf0c2430ec6990c39074607b83ac802b048400a81d09cbb046470ac6990c65196e28090f68ca70ce4305461b827a03f41e98124878b0f142c840658ca63ea40328f870cb603dc30d465b80ca3e1c198865b1f460cfc19d8fad1c2a3e9a32dc0450cb63e9c19a83431f4a42c47d6465b80ca3e1c198865b1c2b15641d6465ba1820cc4022805700fd01963298fa900ca186e7d3833b07923e8a181c0e7250501960328e15060603c4198929486070cc47d683431f4e020607883a480df18b4311406580ca3dbc0408303066200c40378fa506663e8c309c473062901be74e833100de184a088c1110b21184e018832681030204181430781fa0462181d0c11f5a0cfc7d18e9d066245d4037c6531f5201bc1e683e7253102060328f6f0ca63ea41988d431a8a02047d283331f460f1423981ad04cf0a2c2c841ad898a16cc20a40818ca63ea4198808109160f94196408180ca3dbc02190b101023e8c19d8fa701da397413381ad045e08dc0eb8f78835b3a740378f9725260474316866c8103015c74e80430ca63ea4037806b1a8635141e2847305ee164408e81ad0c5e071c01a861904160204053426780ca3dbc3298fa91a8635140d683c30b2106ee23984c880cb019474e41a380de01ac03881b90cb618c430d80ab8232003c053406581560194108801103463e941998fa32266014c0288f071cba03f404192a0802301bc0358011002a4a6a0d1c0650156015c10891331f4601bc0d1862f0239068e03580710c3219640568307037502ae108806f00d601c41988fad21820cfc7d182f71d3a02ac30b80a7001e004408c83150c5e119432c81ba81573a7403792a680cb08440328fad21820d0c19f8fa71f4603b472e80830ca63ea419892a11d3a03f478383e722e901969548fa306763e9c0768e5d0106084403592a525523e8c19d8fa701da3974032801506663e941088071066206ec2328307098a11fc24780ab1ef1019604183331f4a084403580710662029c30b861b0c26195c33880650376068c0d28f79091e077c11782670a76131a032c3331f4a01ac032806100e20cc423283030bee068c0d28f79091e077c261822f0a76099a954c65307923ea2953c62d02394a9632b92a38c2e029a950c06f00d63a7494dc0a724c60462329c33d1f460cdc7d282f706823e9c1a28fad06620c543298e5d01da4a6a329c3451f5a0cf47d183371f4a0bdc198831508e63dbc23283411f4e01c4194929b08fe123c07880f71ef238547c381a5046e194a32fc0ff0231194e10881d30ca606ea055c06b00e208dc04181d30156455c32f529f87da0c9a94ec62b02314a6e19484b9074d4a66783926981fa49a2329c6510ca54a460419290a52f455c3105269823249a40915295875a15547d7529380d601c41098264a52302f4310915701514a3e04880e701914a36877928ba1120a7a87bd0f70b994a260e3828ca50f10a43665285826e49dc08286230c72048a899c04522654a0e04880b4a5031a342dc527f88664842818c59f080610941eb4f9ba06e40c42258f9aa4fb0fec1e5527b899643ba93cc0d701aa3e3293bc089017949d607180d91cb51aee1a08dde8c1337246be84811bd9))) (q (q (ReplayFast.packedGroup 6 0x17f431d541b88ae149436c54198a4a1bfaa0bc51f07161502333c5a90e3108fe11f8667090906ce14181b2a82b14d42d78496836707ec0d95413808601041115411822205628bbc5b322ed503e1ae8372a81b03bc05a540b8a221b6217cc2f906c9447e28f911ea813080c156540793be25b40e78956a80b015c1928034a807470c127540180a601440c653ff82560ff28f4c14f05550b5610182d50561414682883b1086647a439f53fd8dfe1c2a9fdc2770cef14542b0466983ee09fc0e78291047e19a433b520583f648129fcc6eb0dae11ac1078542a7ef127c2a153f58a6609bc28a855d044a127c0da93f0a7e7136487753f18a0e165c235522186c2488490653ef806a015c88541b3838206ca9f6c14f27cf0a048ea52bb89564aec9805189839e46249f3473b839e1cec9f5c4a3231d472e1b091caa3eb47d487753e98b56073c39d93e78942463a83dc5c320f54b9628092e4a53b04f494e536d86664db2002c04f00094bc609d92f0a583109c96051e38b52478a0d6c35103590bf602b82fc8e8f169c3a352f7866e4bda186c33b06194bf697f92fca2bb04dc8ae53e586b2131a9f1c34f0749045e01d8116a7bf09fc9ef510b8a6a442a9e6c33727994efe1a793bea2a3014c8a8536181b24d829b3c0d926cd4d3e09c934ea68b03ac9a253e182760462948c0d325213e5e19b8f96860f04e418351d78b3a475a0d3c45b034d4f562d793d4a5070d5c941461386a6184a939c1e124e5402e27f900a89130d34244471d8a4a1c72963c513258d4a7e1a4929ea4f3036493c527581ca49d291bc501246d492e280924a8e1304d438446f38b621bca381c5c70e054bbe02492ee9b03039c6c047c18b5e1f028d3c349234d43561a390d4a187010c8614747857e1d1c2ec53df83e60afc14f510b8b5e4baa83dc45720f6442a972d20f25c94ee614293b8a4a309bc92853dd850a0a329edc435083d4f6620f83a90bbd4f5e26584d1251944760a7911ca7ab10ec3e053d396862ea415e8adea7a314dc24c53cf86ae156426452f782720bd41e9830b25ee10329c9c3e9025d18761a99392861b037c1b5830d0c3a02b297ad2f508154f361e7837706354f2e03e821b24e200ac05a449b8b66126a9e4c1d7005e04ba9a4c477038d46b607580cb269246b29e3c205049a46b2347c13d02310c2628a855e834700fc347860b001a0c22008c01103454f16167824ea78708dc9a053c189c213c411253bf808a03c403f8027062919be337864ca77b03b406553bb81e202d2050c0a1013e13ea9dcc28300694ede01981c6a76b03b41d2436d8a1a0d841b653b38b6245e2909c5cb24254ec629c82db0bd51c8e0a9815121f9090612080eb0e454ebe1ae836ca75b0d2419453ab801e048212bc07d0829093e12b84f1049d4ea639a86eb08d9418e0fb87129cf739ec831837920b949ae07e926aa74f04d418353a58be645e2207d12d0d8e103a089c51308f104460898110a747020c06980a8a7430bd4999539f86ee4cca9cec34b00fd4d860449360a73704dc9b8539983024a3a9cbc6a300e549f619f912e845b00c493e4223844613a4116527d87ce0c9a00ec02900460074017927c8c7b18f418f5395889a066294ed29d08194e4e23984c4a7231a5c1855353863e4d4c185538f891e076a9c6c48f069a0ca29c5c34d065531f663e8190a71303a4064538781be0dac0545385810a02a29bac13b26e94cce19a831aa4d704d49359332a707034c1b5837b25214e0604180d301794dfe07e937d82324dee31593798c9206429bbc64903354dd607e92f08ef705cc88847798ef61de403f4653809e194a9b9c01d004601fa00dc01b004201fa9b4c17726d102ae8ab80aaa56f01f495b5371809644ba9b7c35525f14db602782f523cd42ce1ab90b2a6d704ec32f4097812a025c27d536987c644429b3c37b01794d9611e80baa6c7192c0c8536186f202f29afc03b0c194d7601d813d068218329adc17923b54d661dc83fca6af0d541d6535586660bd418d830926a71a4c34e42478b26173a120c241048e13ea9a8c17722214d3e1e98122a69b0d3424791a683770d4c0dd50b781fe04f408c90b708150cb6196832f00fa00b4065534b83c206940de5269826a49a2002c695225a001418d5349813609040655175868e45d29a3c0f7213d4d1612181df0056032a9a1c03f067a44b29a0c08901754cfe674848119e934661e98d189be337b42248df0a67b026487e528587a603549424d279a4e1134692533b80a6042c87e814d02554ce629f8d4ea66f0dac06f80aca66b057c0b08d1aa66703f4090533186aa0742992c11521f945f69928dc10676377a6b0cd6122fa35ba997c55709814cb609f813b19f54cae22f846303b54ca606d9327810a029a6b0c1e903ca3582992c343067e36ea8a6c1a522994c8e98e8606a643036c0718cc6a63f182c3038617015718ac055531d8c56047298dcddf089a37b26c0c091019535ce6b98d9303c636026b9c1eb03ca35ca987c34b261d37a66f48dd50892376a6f4c44d089637a298cccfb089a33da94ac63b024545c60919171081531f694a864698eb31d463984ab18f931d625184a518e94c5e2338d46a15b038485653158afe162c22f846106520fe2989c35909894c46212841d87621072987c45f08c20f7c195530d9bde) (ReplayFast.packedGroup 6 0xbc23c3d1990dc518ee1ae8c0a89a31b8ca4784291589133613f82bf0b42164c26683af14c62164a5581bf1476134427e84cb0a1a141c87787130f1a1e2c3c38789145628bc91b8741028204240a2842925b60ecc33a8931176606741ff840902c60f2c189914701022f5431d8a3097ab14bca22463b85260a4409181cd0c752ece2d085ba94770edc922842f147521662c982bf0b422164a5f8a638e421c7c300907324f52946070826b0cdf19bc0c8485994a2164c0df82bf0b42216428383b714c646e492287330e5a10bc33a9073291e0afc13f949d155a1a1c4ce4aa7814a48fa531c5a1057e06fc2c988590a0e0edc922842f176521662c981bf057e168442c8bcb0a1a300c922485984fe0afc2d08593099a29440df928727e605140a1842925b60ecc42e885917be263c37187410cea1a3434381cb154d1a1e1679497295d0ede2149244837f1a1c62b8687057e0edc98081bf14c614740f9871311be09fc2d087410cea0a5c3a181450286273c0ce8bdb06c23504a5d4a51857e2f520dfc68718ae1a1c13f85a1057e0edc980874314a231e4a458acf17b64a342818361139e50fc0ce81be8d0f0afc2c992e5076d0ae609c9170837f082c22d82b90d0e1a1432b8649037e019c0e28d2e9a83116c22c85fd0c9a019c6a082e31ab50a5e026804b052d2f562c992e494a30afc2d0859525750ede15f85a104fe0edc2c98a5118a64fcc5eb4a51876e164c15f85a104fe29449f9916117aa263416794af176a0724a4694a497ab16841db8a5104fe0afc2c993f322c22a94a47920f0e82141c34694bf17a945861db8a5104fe168415f859327e652ac5164a51876e164c15f85d50b422944a409161289649128b0c2bf04fe483c55f82cf295e30040e4852905224584877520fa41e523a528c3b7295629428cbc50d28590ede1db8c8699031154284943e876f168413f85c718ae531413b8515076e2b3c8cb81f90e861d0411482250dd606d4640948518f132065ed853308aa1654a5a8719093e128c1d8855f190230f4964832301010edea628c570b42523c3a186f5298e0edc63c54c78b42523c3a090630e8609fc2e384550b2a1c6420c943f0a122f6aa62cc570b42298c15f8bdb27b2304a8cbd1970dc5530615f827f0b8e5304a4754c3893e529a1dbd239093e12e48c78c8080330edc00c53f38a1a49148dc84cd082e1cb4839909d27e5530683e90630e82106438c54ab856652aa9fcc595057e4c0439f867d0e86147428293f8a97f48e424f85b8a87f171c29581f70db1300e2178c028397168414882930b76072c09c943ea93b0afca4e54bd8aea1064a5dc5c703e6141436c54b986c241f29fcd3f927bd4b362ca92cc976f0e3c1cb8bb6a8ff10bc88a53d98a5252941d4947f0e85137603f80b3038a088a1d4d4a5086a0ea226cc2a309b213749ec547f8aea51faa5bc27f05461c0c0f989fca96b1654284846aa96707e411254b18806113aa57c1f90a6609bc12854ada1aa0f2aa55c5a10b261762a54c429227d421e2179086a94b14a421a85dea3eb14aca524189859e06222ecc27f057e4f5c2e785d923e9529e2d98537092d52962948ab6a7e74fcc15154a38a5e1262a50d1750931527e25e85b30a5e0c8c24a549da1de14a460350638a56418aa4dc4f704a94b460fe92d0a3eb4f5c8fa45d98e5a136484e85d8a59314dc96454998a5e16cc25c8494a8e314542ae52b38c0a0a7a38bc52f28e1133638b84cd09a64acc2e6549783920a429fcc4ab27f15256a02849ca92714042e6522788aa489c906549180a601440c2548f8586514aa46d1610521522e1369484a3ef0e2c5b244db86ba15048fb837e832f030c8e841958e661cb438c911709b5019e0ca8067032d51c62899470a9130d5c1d252e58a3a4b92a43c1f728dd52160fc92bca9071b8ca2a874109a61c62a40c50d179151fe2e381f328170d74a0547178b821c5c38c873f0e6649eaa3ec5290bad51ee2cd9128a8f3142c30754558b8a175c3a094550e7d51de22f84c11bed449e1399126a51b0b0429581f7251951d62828503145951ce38c86cf083551c625c855ca8df14b41ae86fe890b127c242542b86c650aaa36c43f0bd951ae13b82f0a2b709cc1274127a2b6049aa34c4f10451519e2898476a4f749ec2e654658a2a08a2a0cc4572831121e2918486a27b0acc0f9850f2279518e21989ae98e712ac63954618142058aa2fd28f02c5517692585cca7eb07e49fa545b8b621642a2cc0430519515e2c185f08ccb115c29381cf0cc9515638c910109b5514e29590eea5674acc396545186a20fca1d4c3a9226d513e0c68189289b0264065544b93a226ec21a899e87ef0fdc1fa83bf0651512622b83632831446e2e485392235511e21d85eca88b12e42af42d785020b5aa21c1850bca061a8e6d40525d50b5e16b91cca88314d424a543f8c76048a16dc5b10a720b6aa1ec4230f810b6e21d82daa8630114021847c85b30b64a18543b831e058aa1cc5b107e550de29c82db85b617c2a1ac30302c550ce071942487d7015c8d483eb022950c60a7923086e30e1c1b8542f85020abaa16c35d0db150ae29686d88cc7198c326542980aa015c24e54278c82051a8afd15f0325509607f92f0a847434c0c95421894a16742dc466788ae199aa0fc0a502c5507606180f88c77)) (q (ReplayFast.packedGroup 6 0x6fc5bb85a5085a20d42278b6907122d5a41ad1ff0b262e82419cba3171e06fc5bb8ba108060b4c41984cf0a02143c5cf8a1d0a6217cc9fd85ef17060e1c21186cb0e0920ce5d085930b9a2e840df8b770b262e3c20187330d1a2ecc575470b871e1404227872f0b991bfe21891b28d57166c2eb41bf97462d5c3558ba5087616c40df85f322491aae5b49107170506fe21d82d316d20b6c54c8b9f20fe20d44198b8f071e2d5c1d1850306ba2e8c5c184270d561a9436d870b06da425c229844f037e150419f80dd027e07ac89746ab8d56171421390451bb20e0c11d86fea12b15ac2e6507fa0fe2e7c28e8521174a0b6c54c507f8a3241fc54c852b174a10ec2f99120a0ff0b6c5d2852916d118e60f0914c802b18e43308014a0f7020c05d500b86a2011402880eb00fd379e8eb84a323f1183609e80ff0c191cc6398918e8c8b17148df83b123b917f62fe8645028d356e39a91b89a830ec421891369a5f127c374d3f10dd2483263cd16d2651318e869811c98bb0acc23685ce980703f49af4be383f209bc95e4bdf86c21b625eac45d28ed2b6e2e2944895ab035c9e14ac588524b6a55ec51317a9121e2d18486956f0b2c8f44aa980a243da553c04d254128c60ce8a3094eb127c25184951941298e13694b2836f128c0db91d694b316cc297855d0ab6125413c8323074928c6167910892630d541d248c78b5e51023d6c5f322251e1e16991428e1f440438243db809e012c1ed46e7857a254a372c4ab075119d62f992c489ff0e249d744d989fe12ac966870f0751133636e844e88db45040e643a98a3e0e3c2a04399a41a1b949f5439585b626fa1afc4e708f90c2616993d4854717242d883fd255604aa14bc9df094a278a149c5b105a6511a0e6c27f2309072e0fb829e837f140c88f41b78dce52d20d3c6e90b99050e137830882130bdc18a408f8a2a14cc9814019837e13343c38019028616542d0845509b2142c0db84cd29820a4c554401984fe0afc39f867d09b207cc15185c70e82050c2ca85a108aa1c64084850b27f206dc33a82970d1a1d0c26681bf158a2f44634943f011e0d7c00c8c3508062eca00cc8c7079a069c00c4143836e09fc15f873f0cfa13640f982a3028216843a091010d7a11b426681bf0baa073421481430396265c5e2819d080644ac0b1811f060610f40c341cb885246fc83f8abc82870afc0e685a1099a0f34149814307522ef20a1c27f057e1cfc33e84d903e60a8c26681b7155221ac0a181450b421d0433a82970d1a072a149c2bf09b206fc21481b70b4213349ec907f156d073613f82bf0b421d0433a87450c061a3435e84cd037e231c62e8bd1039a30d421684031766113c228856b072a0e641ec939b052207942de41cd899a1eb45e841b78b8e09fc3a0829308aa16842ca8719075e136428582bf0e7e19f40f982a30e8613340db84190db214a45188bbc836f13640f985c7052611543a184cd17a21e3460541a78e861bac39f81b7034e52d40e481cd093e45dc631429384fe0afc39f867d09b207cc15181410e8219d423684cd0b4224c44cb819d059e058c1818185023e0a4a498c73f09b207cc8808743099a06fc2e38931079a10b420191bf0baa10f4605878d0712379c6ec8a3b86aa095c1d2493189b2144413f82bf0e7e19f40f982a302821d04880868d0e861a9c26681bf147630d42148361227e26dc1d7856b126128ee15f84d9099a16843d68c5d27b230623d6c3b904fe0afc39f867d09b207cc1519101099a06fc2e391990f5a28ec6058a31149b15ac89f4a3b8a221cfc88087430d6214a43c6838906ba41ec2ba837f227e0c5ca4c8c629463133426c851104fe0afc39f867d03e60a8c0a087410d1a1d0c3538c0b06c226a4498cbb3033a0ffc0b18aa707951eb68cc81f30e7e44043a185d50b8e17d41d189311816309489f851d2979136639f867d08da13340df82bf04fe296421484d9296e27f40a28143146e1eb42d087410cea0a5c39f91010d1a46fc89f81cb8ad60ecc0e544d988da133452c8741057e168413f85c709b229b422a85950e320ec452685950d1a19d42d091d7052216e453a81c92985136623684cd037e296421487b10f5e09fc2d082bf0e821cfc33e91010d1a175451b913f09b20ebc2b5814112822ecc0ce82cf07fe0f2c18991c102c60bc418185f500fe4bec29980f117aa065a515c38f0a8924c63c683891bc123ce28e854090df036c89747df842647823c6c52928151a1e1c78bea8c7710bc84a446d899a06fc236856b0b2a18ec46488cb18ba137691c921906a6137231dc4290dc61cfc880913f17c6145ca18923924320d4c43784dda1e61372268c389259d11b62d081bf099a18ec26887410d1a52fc236463ba91611b626681bf0b4211b462e8bd108aa142434384d1158a1d0c31d943e8d0f13340df8787099a11b415f85d504fe1d0433a8687138511b626681bf057e17542d0827f0b8e10a437194830e861d0439f83af07660ed41d886eb0d4e19d4346867d052e13640a2841908da1a1c3c687df17660ffc1e5830120160a442dc81cb23ae072424f8abd15be45dc56d47df8fbe3204435485986020f2a3c6c27f0b420afc14b84cd11e6072c56a446d93ae265c5d9850907fe0f2c180837308da402c05281b50e0e278a343c26d0b42067416786870bea) (ReplayFast.packedGroup 6 0x1eca960ccb51a72084469852af8452071a945c45f08c20f9c195527f8a1a174a920c58b079547ee1ff83ca8e471c8c1574469a62e34c20d3c1a708d146ae09f916a814701ec03b857f0b1616342c2815d014545be6ac93391a7131e66a38cc31a42036c09d8c78a293042c99e511d86ae2f8a877c4e909e21572874d4592355439e06d8ca582760642651c3552291327694087329927407c7ef82111c7932360a7818499171c44357871c833f067ca0e4c7f876249fa608c50d0b26129496991b8905f30444174c679cf20df482d4ba58b262e9262ac49f28cd311e833905f06f239fa608c8471056304440e4c3b80ee1054611c5b107722b72608c3ff104613362138389099a2fa68808601227e2f662b591b88d5714a43554ba78a6a16bca144b93808642c25a0c34b045b08b49794add80a6015c1fe4adb9116221c01a4acd8b064ffa53bc4471f4d298602b939c93c325ac1618954939b4abc35249118af2319a487c17521c523761b1870522de18122bcc3750af2109c611460f8b8a4b042ba942a8af3328c488890f14c215e45d3860f05020b34155815102a64bb401a90cb09d24a249049091062242ac9a493e50795183e65289cd0c1d15e65308a77194615e44f088dd194927864f08ca314c229dc2bc82bb056607cc2878acd0e5a445c61d87c1193a2b6c6114579856607cc566872d222e427414f8579226e308a530cca317b22984652860f8c1e43c45f44a61972605049f38ba713c22f646518a6105a6304456e81f718463154623843b05a61f0464e8add168231de0e781dd1fd531561d885c506c643746a0852d0ad2439a61dc43b188e35046114bd985762e4c0a093e7174e27846088bd915b930460ce8ca3291649045f48c930bea308c2cb82db0dfe311a5c9cb9319452f6615e8b4097272fa4488890f09ba48846494b2f856607cc160852b0ae52b362e98a618a1a2fa24e6c9cd15ba0b0c5a049cda23a278246ec2bf1681183e88a8c228adb15b42e746058b5243a21bacc5506ea322a243c72d0ba50a8630282a086eb2f6434092cf1726121c159837514c1121e4e6850d259e2e4c24385cf0e5a237461d82db06122b346088c7f08ae48fa243c50d259e2e4c24386d30ad2165c63b92cd14c207cc597860f18752cbe9678b930b8e0b6c5668b2f039a4c0c33f48dd890e1b4c307cd4118210dd64e688dd11b6183c28684870da64b3c5c984550b2e30446a08c3b05b62b3491f872d0b990dbe1ba84cf06dd2f8e22f845d09891a06340850d17b11a069678b930d020acc53092cd17c532168fd872c97c74b3c5c98c770b2e323459785a704fe2f8c5ec93f318a92f8e967943f17251a0664692cf172650fc64693c30d02321464692cf172615cc5f1872d20e650b48774be3a59e2e4c0f98a6103ee2f8c56645738ae64f7c2b6928aa7bf43bc2b385728d0332343408b2ea59b237446d84dc8d034b3c5c9851d0b4e0afc877873f0cfa4b3453086010d014b3615993de890f322c9678b93090e0acc53087370d03237446d920d0c1f137463b44878c1e2b342438a6119161cdc8c3948b18ed183e34092cf172607345974487a59e2e4c0f98487190a322c28087370b8e173c60885690a3e4b34307543f857e2cbaa16c5a7165d4f6e28085cea597169c9654be397c6461c63b4487a7b6121c51889cca82315b4150518f8a12165c2e746f788aa171c0f99478890f4f6c37b8681259e2e4c5668b2f04fe0af42438a610a2a09dca088c8d0a62157424f918f18fe16bc82889cca8232b3462a8745259e2e4c59782bd0b4e529460853f988aa14241ae860ea7b717cc6468745259e2e4c59785a7057e43bc9e1c529182143960fc90e4a59f4b3c14093c305554f66143820705614f0e16589cca60750ac60850e98a4a43a2973c3b10e314b961b193da855314c416685f30551439629c90e4a5b7024c01a52cf829e2732243c1f3053e0acc6454385890e1abc1c252cd86c631528b1c14f285d45068b39162892f127483f8496a087112c82141cba282072a95dc62d0bf6017408c465783ce099433686570c16002c0dc52a1a1ea0ea2946d20d036a1cd437593f0a24b1b64892527ba282461a241c59f06321494241509b8b3e426a92dc52f25d541be22a906ea4a31454928523f8b8e521a907c51525cd29d625184ab194e32842978a74a3ff12ac290825d0cb52c0e581801916c52c965c480191649120e251848295cf443c57351fba0e6443a587cb6f00322c3a8fcd11723f547a65a1801917512c2600c8b0897a3421c5e8506f8a1641ba8eec2df0ac546be4a582c912e546160f986ee8bb30acc2ec4a87950e0afc54d517183ee50aa8b6c2cd274945862d385dea29b13142b1512b8a2a4f042b051298a3a1772892c7352419448607f911f82764df2884c19d02c543de16893a4a0ff0d34264505185a64e92327c191056a1a243274dd98a2a28ba5d9c53304e6157a5d2c59d0a02129496a4ba381d2031a5d0c529086a175a41ac36310692e7ea3d839721312e3e13b94649707471c0f585b896ef14342b88567235e44fa5b4d0f124b6176c369857129511cbe397845296af0284a084aeba4c64e9a54cc09902b128762f9844292fb0de479f41bf837e25f241ac52920a120ce21685a5225106fe5c781bf16ee20cc2018ba090672e8c5c78833174a)))) (q (q (ReplayFast.packedGroup 6 0x36240638c1f19ba02dc0b780e9019a117c86a857f21420ca205bc4e309d6156c6fb8d0d18e9028e06381010ab2031c60f845f21aa336c68780b708ba11841e4815d02c20c54051816d08860b9417380d301b2331a172c57f09d60b9417785ea85cf118c22e84e309ea08a40e3845f21aa076c17383791a4a35ec6c58da3198e02240f18213046e4782173c049198a372467a8d791ad60b9c6cf8039068204f410b8638983f4ea40634c198a160acc8c54c17885e512a2acc45f21aa352c1bc85588203031c22f8101182e43546a54c17818e1174230930b182d19be0a5866e982f031c0b08c1696cf306451f82b316cd305e6178cf505ce036422e8461198a020c18a83511b9204f40ae8d230cbe4f0c317820b0c32029a173c45f21aa371a080c0c7020215646c493a9062e13ac05b84f508be0b9c6da932b273a35ec12c823d15610b9e1738de2980704d46014667a4e20a32081c45d08be040a2acc45d08c24c2c6a741038ab2130a080cd47018e0c5c6c4845d08be118c0808103182d040606383171a8e338c1e48d891ab2354c65580d90092117c2318101183e040e0ed933c820304f401d83350b2e483499c873303d24d74039801702060404351831d0cce4cca6c4c45d08c235de1a983149ad30acc2e74d4789ea138c0b093c305d208a2690c61f26c130be22f90d497eb2fd46174d0f9bb60de46e541a78b2e141c0d34d0d9bc637cc2238dee99e74c1467983cf07a2343a679cdc907aa344a17ec05302160bf266dc37b06fa371a063c0c719e5330e94b80a698eb31d41ba4c7d826e041463e4c798c6a4cfa63ac45d08be31d2194c57f0b16110c21e818107f10bf6231846100824b6a0ecc24303b1049604280dd014d031e22f80c7024a362417e8d470276511432583291b82429c6e146558a124b0a194c1251b1207ac17e8d4701c204ec63c803b0652182a2c2c083014d0bf60ae8584824b1614092862b05fa330c020809302b6351c09d811901f603f487e80531a190bf6092915705fa348466d8083014e082c96786551ad1348617e8125251635a41748d47027602ac32ac2171b350bf606d82fc8c3709149ad45858b0a351c09291571a42186c661865505d2362232ac0dd22fa4c9a30dcd210caa186a63cc04d265635da32ac0c7008203fc092862b023204f409a8dbd1a1a0d548a8461b9a8e161669081250c564daa063c1250caa00ec2c5858d08c611846dd8585265635dc0268db90c3636240f193151a8e04ec98b8db3264a08bc11b8cdb00a2520463c804101ce024401a941d018d31e6a409315265635dc30d8d8903c601342c2803b198645f463c54818c3636249958d770076013409286551b72078c98a8d47027636ec2c293171b664c9411b8cdb045e51e60bc91c8a64b36eca418585238d4c5e0f1804d046a520c8e353158c3636240928655265635dc6dc9157262a05846615315a2fa4c9c0ae8d20a2fb1174231820b0422071c6b4461b824a19549958d771b72455c30d8cdb262a330c04180a704164b3c8be8d68a62b118c22e92711ad24cac6bb81250caa18ac939820b281a024c69080ff023204ec17e461b824a19549958d771b72186c945c051024a455c22e84630086071c938820b198602ac99381351a424524686461b824a19549958d771ad2186c661917da892366a30dc61b060536e66dd845d08c6039406c80df1b12336c6619271060635a430dc20b24e51616198917c824b4cac01d8d77009a4a2c6868135262e0ca430381250c3636ea092cd772516343409a931700760134194860701fa36e40928cc301ba036c2c24db98c6e0d541a48dbd269e36e230dc0e501c616166c482fd85d2351a092c0411aee4a2c6868135262e00ec02686370652181c2bf858b0b1a161422f81251b7a4c5417e8db90c360a3c6d982df1b12038406b8d4719b60144048815b264904966bb928b1a1a04d498b803b009a18dc1948607024a0f3420a412581fa04d4092828f1b660b7ca3c8d888653117c230833122fa44746e08339065236e28bec45d08be45f2a3bc0d320f54a2ea3b8db325160b7c6c4528ba8ee36cc945947981c251e2945cd7703c651dc6d98d77009a00ec22e845f2902181c198928b098a3702a40c13b28f30b846a3517d898a45f2a3bcd7728ee35dc33594791b12078ca408dbb01ca09a4a41c45d08be14ec29f84c11b8152066e18d7728f236240f1804d0076117c8538dc12516520c30380e12901520e09d948185da351aa3cc2eb1b8551de6e1823505d6362298bc1e303ca362498b8dc0a65f01340f28606a62f117422f932f1b854a2e198931706724a2c6dc5449842e49ca337c14d21f90996070866f04c9335e06a80e119ad511e25184a1122151160708190a883014402a8258a7b7150c87a93daa437013c19c921aa87f02148f0542d83e64acaa0ec17f02294ffe06a93f381764f7e30f933f8c8e0642697cd2f0abd1b0e2d58527057a19a2304c60908221b0c3158119267e33fa9e1c58d08ba118c944539da73a371a99ed33d1a951aee35d83450686375235dc6bb1bd94ea622e846126154e766ef84811af54cf669a84811ab137466e88df6a673141c2cb93a924194c5e19f83451b7937466c184811ba111a62348d588e4713d42c68722a6070d645f152cf88ba118c0e352cd9a72083c69f47b3a302) (q (ReplayFast.packedGroup 6 0x3c6c126809d00b2144c8618f150442383c3f383490aa615340848f231e8a3ccc10884670f3d01660248e510fce016479d80ed0755016602c8f45022e087a02cc21d049a08847078059013a0124728846f08e23ccc78a836b0f16084479180eb04f5087e10e824d0442383c04e87a510c60dac79984751e2a085c794421d849a0884707804d1e361f9c861821f1e2a3d1408b88eb10c6119c10e81091e6509361108e0f013a013478d87e70a2a145c10f8f45049a0d2410e8f3b022e218a126c09d0a2e14540248e510fce0424799824d1e7603b41d3424d8fce013478d809d0a2a145c10f8f450442383c08b822786d6218a110c05900923604728421f869a123c261421d86920d1c79d836b1e6501660268f1b009239441218f23045e001c02f8f29043a01648f08e0e80b3013478d80491ca2090c791821d045e027402c805b00ba018418182210cae3c5210ec0491ca2082c10983031c1d077e79981b9868e042204ec0491ca2013478d87e71a2e345404e80eb01da3cec0dc8249049a030c27d934d1e8a157c08b876c83730124728809d01da3cec0738e0f01d63c8c0268f1b0fce075c0ee92bf035e12442478f15044e3d142af8211022e1e9204ec0491ca2013478d87e71a2e06e404e41d980b200340058009000e016c95d92a2822f045c29f8f22813b032c015809b013a43140ef41b9809239440268f1b0fce011c68b8d150492090c125824d278e3c8c79684fb01920d6c9a682fb1e8a06e40ec855f070e0d248d3832703aa1f0410e875100fd08763f3821d0fee1d2c15f9405043e208210ec049009e0e0429486b10e86175c35585a7101907663f382fb06b6011c3a7888903b2087483881d50f82201c01a8919057e20e410fc15505120b5210ec049009a013c19182db11fe2464292838483b31d3c023807e83731f9c29d853f07563cea08bc04d1e3601247288d151a2e1f9c08b853b009a3c6c0248e51048603ac13d821f1c1e0124728820b000e016c02f92a5009a3c6c3f3800b1a2e345408b820b043a06e478a411784864d1424891ac8207000c180924080d7118406d8609196601ac99080d5195e045c0ec8cbb0206333417e8cc50902183400182f500a20344658861b07a633241aa807e8c3718f4384460981b6118408b93210206333406a8caf03b232ec17e8cc50902183402891490c111836001845d08be010c473846719711826a1d8461816e045a17ec45f08c24eb2081c35702050b9e17a831a822f038407180d10b16163466b82e71b160144048804121fa045c08f815f0229045e6758d0905fa347408b8d092732363c22489311b1907a60f581e900d9031e070819a8007031c1e480028653498c9c240b788c6117493880a38b1a0a32039c335225901a619c912c802f508c08e4003818e362400180171bda07949958d7c802f000c0398003002e079406393a901464cac6bd844d00d101b627a845d09c6118c9578d6280d301b4034845d08c633a465d8d61038e082c1944017800601b403480c72752028c22e8463263633fc00b81c7041602dc666832981564dda05bc00300e7005c22e846324e24cac6b94017a6563582001c0030652372400b80a3018e4ea46ea80e31bda4cb467d803b0ca6186a00bc003018e4ea435d80a308be37a405b8cc9002e1cf41f68d1322ba4c6200bc0b70c1a000c66480c727521aec1728dc90146031c9d48de91baa038c99693190c0e01cc8ae82ef22ae1a8c9af8d131a4e003c00b935101520f341c49332816f028c06393a90006375407186bb08ba11849969319062a0d1c17282ef02be349a001c0c72752028c0c78003261a113405b80e105d6362a05bc0a3018e4ea435d832905ca04fc05b855980764c8a05bc0a30006031c9d493188007031c9d486bb0652156422e80b7014604fc22f86670006233c46984a326561822333c2e5235518e66c0826d0605186e325819b0145183601d803919610b9699582e48ab3031c9d480a30b1a117423180e301c24c843338d8a865330bc06340b7818e117c86a80a3018e4ea46ef80e3263604fc35d8dcf009e02dc666803922d502de6e7804f0146031c9d48ddf01c64c6c09f86bb19fe00ec86b8607016e18ac17e936b1a550bbe07f935e85cf038406d8cbc85cb013c0268d78857316546f340b79bda34646e740a381460bb405b4101820a0ae2051c0c70146334c22e84611aee4ea46ac8d4f0686338c1728cb501be0b9c080813d2016354a080c1011a62076469a804d1ab207a401e80450c0e18ac177865f1a350bbe0ec8d3501d6014423184610132452401a8d0501f62a9c147861b1a850b9e6a782e5196a037c6718d590686040469881e9007a014402284eb09ea138c8b7855f2582089c3d282e72292300c68242e78f4a32d46718d1b264e185c173860a85cb338c17282e7827a0f246a942e580a211842318045012200d407d8ce31a9e35640808d3103d20b940728d3903b234d40d281190c5e19640dc820b06050b966ac81011a6207a46a7834305ca01442308463008a024401a80fb26be338a172c45d08c2013c6a58347062904066ac93a91a9e0d0c22e846308c2071c671803b0792354c09e810124e20c5469c8347266a03940f58d4b009e1832080c03b04160d0c27a84e3196a08a406f80ab265e076469a40b78146357406383c9018e) (ReplayFast.packedGroup 6 0x19141d3900705c20b4c33d43a78c7a504c3d780370fc2210c4088645039a19fc37a8231124e097448983a711ea17642d7890b27d6247a2ecc231124e00dc3f0863d28261ebc12e891320a200dc3f08231124e097448985d92749191642180370fc2204415e863d0462249c0208043044651643d785830c8a0974109820f1226387c82885d88c8b21b402294590b1e210c021863d0082088c3d788c906c2238403d83cb082a14442c180370fc2204415e81f70b8e08c44938079003e1994485853525d60c241ef8891074a15041c4901c8c7b18f401b8231124e01e413d85f328b20b7c2c191788c7b011490c863d04ee244a31ec0370fc218f412d825d28261eba31ec8f50a7601ec26480370fc214841188927003e460c42181d7102207dc15e94152312242a30dce81209e08f4802460d85da058a305c5ab0cd1182611880370fca127c25194150fa51766170867a8ae7403c71682171fa91506213875c89231504248454d8b3e19122a2c1cf0c09150625584a311f90da60218045286211ec27e93f6846308c402190911022210c00c891e846300dc11883690e5a41cc3e2910f0fe10da6118854d2926164c43342318a9a140429d85d500f20104021804500f60eb42b983970bea3f7c71e82310e6a48940f885d311de085c90c87a8846301e403d854d0a760eb40208573072e17542fa8e3d008a414c1b480431fbe378428e85d90a02170c01b86d70db215042a2849f08ce11ec47787d104624c022ecc3970a0200dc02180450e861cfc36b86010a8215140f8849f04b611eca0987d104ba1e722b9c5d50d0200dc3e7854d0b26524c3969073221e1ffa2a6c54d1222164c2ec88d723721cb483984d9110d15363058037074e460c2a686090ef9153630585d9074e460c286852b0a9a1e7441881ef056615ca2a6c5d9230615342cb84550a1a44f43f585a7058652e4414460b8082010c38345d98bb2182c2a6c04100861c1c2a687828c1717642a688048bb317644304573858215ca2ecc3a7006e460c2ec86098fa21efc3dc859705f517661d385d88bf70acc2b945d990b6306440d454d8082010c28b801921221e1438388368a2f010402189110e0e1ea2230c49f11e50bee2d385d8841b012c60141f18b2e46e201bc2fb041a145c01b885510da021c26c884e806f145c0f8803705f62324912872d20e613643fa82c90032207a182c4d921da48920f8c037116d021e39f80638c02483201bc2fb006e21f488388e0806f0d8410685090a2e115417d85c3045e00dc214854d07fe100c203840908c214a41c486ab0e861cfc3a286a70d621b648808603212e4ebc1bf8383010e52a420f863b01b60c140279341076a188c31085fb0c16455c0f8806288c30114230454d85f6145c214854d112215e6843908b0d55153e8fd85b68a9b083417d84292442050428485170b3616541db82bb220e502440f80190fe9145e17d891f10ce230c883888c841b153c17d85d50b8601e40208043008a01ec2a6837511de219c23e83a70bea13f428b8911075a08343d4454d8a9e0bec2ea80790082010c022807b0a9a234442a847d074e17d4470851711ae0eb42c987990a3a196c12d8c93071621f22a6c2fb0b36153c2ea80790082010c022807b0a9a11f41d385f509fa145c1d6857910da1e2443085932456147432d87330e5a096c3469073192616dc223947a8af3170c0208043008a15e43048913041b14741cb8e3d1fbe414c6f0854106d208349fe46098b3601142c992250e661cb434691170b6e426c1ff83cb075e0ee4a5488968af31ebc3d192250a3a0e5c969454f893e0114021847b11a223bc2a6c85b11ea4894396907305f6220426cc42f0d55130e217852925b1124625288e688c3466c43a42fb85f621c417d8461122e248c4938593092246e4399868d0b72168440a449180f2010c022807b093e12ac23d88fa88eb0e5c834446185f6249c17d83a711f21ecc28589230b2a01e4020807b102a0b2442482b31ad207cc3bc872d213a1bbc0a09108874f010c02283858a2611f21adc2131fa50bee0218045070a0e9c1dc82fb11b622ac44688c31a821b4436986d70e6e4834477847b08fa127c27e8513075215e217dc385074e0ee417d887d10ea21e421291b5109d0bee1d3858106b6108ca1b82fb0ec50d6e1c283a707720d6c44d88b7236a21521adc385074e0ebc02285930b02010c1ad847b08fa127c27e85130b9a437495088be874f0e14022807b07960ffc20a82db0ee21d743b1859305f61afc3ad435b874e50dc21182db06b622ec440889f0806159438582d5230223a21add20d0e661a341ad88750757100c2cf85ba86b7483439a86d70a0e1b9487b835b117d0e9e3b8875d0ec61d9c283920d0e6a1b5c37290f70ed50e163ba88e11122247c16d88b10806167c2158385122623246a086cf0d7a40c418c890b0b5e43da1c2c043008a0e3c26c844f11ea1b8423d847d0dae127c27e83a886b7159445243278a1a472a17ec36b27450bee213876085ab141c287879c849b164c96b42218a1e50b210fc08301a6330c83d421d92461684493859303bf173408bc73302131a342dd409d80aa014427c84ef04b1016604e87e700b2144c0ef81091e76013478d824d013a016428990c31e2a0884707836b0f16217410884671e46153c7a24109809a))) (q (q (ReplayFast.packedGroup 6 0x10ce59b83d716790f6ea14890687b3077c5f783af03be0dd41ec86d3295231b21ecc3b90e8a312c87d8c2887af12e4a3341df83be0ebc1dc84cb0866166c1e183c709ae1d0439f87450d7a1a3488086030db6100c228844f07ae0f641ed87fb01c60cd409b87f5181644fc43587fd229612a42de47fd894a16f23fdcd4117a110ce216843318ad1fd62cd86db0806114422783d707b2038c3fa47f7826e064236dcc57227e2f6a26bd0fb182643ec605859b085a175c26b9139080643ec8fc841b0db61b3c228844f0d7a038c81883d90feb0cd409b81910c8e192434d862b063a4e9c17a8edc8997166c61a8bc5187a52a4369874517422ff20efc3b90b1e1fd40ef87f716e6006458941df878e077c2c987410e7e1a34300920d2372524c5e48bcb179a315484d41df83be43ec60041df8b26166c201842d0bae132c0ef47f7956e26b23fac59318fe0ee42cd83af015248442c789af156e2c5400c92fe8eab0b8c8654323820a04dc14d91310321003602181dd06464f22005c00d0016002400387552545005600a93628fe7034c99347f1807203748964579885e15e2269c4d709a651ca3f5d38706d63dba3f3c4290fa6176c2ee86d324b91f961bd80be8fc3034c8af94768fb70b0493347d786924ed23e9c4290e8a498439b91150bb617742b384cb0b9a30a23e8d4270c411f3e04b80b48f8f0a04924448d891a428a3e2c5c517bd1efe38e90eb21f51ee648488830072217c28688d3212e1a9c39a922512051ece01c803f281d1ebe08281468ddf08e4377466fa4e6196431793a6803f007c33747a9803e328a3d2c01f14c1137600f84dc8f47007c8e647a1803e52521f5c01f07d51e7e00f94048f3b007c9f74799803e45423c9c01f27711e3e00f93468f1b007c99d478b803e4ac23c4c01f24111e1600f92068f07007c8d4477d803e47023bac01f21e503ce00f80f28ee3007c8a343fb803e0fea3b6c01f21f91dae00f90b88ecf007c85e4763803e42c201ac01f006901fe00f807e8ec338c41088fd88ebb2a1c16182c115d91c8e00f872324251d6e2e4945a8d9b007c904858f240e42140a082bb0d99159621285648eab00ec95d4073809e01ca312c50f0c49005614780148ea3163c56644838b2a120a3a7c42916d11d2e2e291708d77165c35d473b8a1e35a2379c5d5182d067e138819e85cf0ccc17341d9842e0762377c0d526811b9616890e48dc3144c6ec40598096016235dc5c1244d06562e281948d4716ac39d46958b82465a340c5c30f19185e2e2942a834700fc9b640a98852480201bd3670896457a009c36b0346185c0548007002600da039c0e300e50da61b583688a8704d407e83d50a864a5233dcc85237119a62d994288ccf1fe483187c88ccb20743f9801910d1196e79b83791e75194e8df917b0e21191687688328c4b07cc15994110b9d005611a81e300290fbe095813107de4aaa092c2130249182e60b944b084e2712304c01f213d153e06a94248a87189434a80bd00260c6a2a0c2f506660c2a28bc0db01c638f226dc5cb05024b7a248c31920610e9e03e84c686d3036c9c242d58a3e1b5c358838b09b508c628a8229044613c40da8d2e843b0e5c8df8425222e1b6ca58412393a2259415f897880f704e40914079872e47da022c2e32429010e00f805300fd010606c8379017d00de01f836b0676479a00fc01f04fa516200fc3a700f2165c28384550b8208c401b82d506d2007c40a87b903ee010c2e792b30e660aec3aa80410f0647fc40285f3274a1bcc3fe859925ce1fea020c231003e010440a40438462007c40a82d5074e0acc0208782803f0e9c03c85070462011400f94590b1e0f2c1ff821c803f0b541d380430566007a021c3690b420e9c03c8597230600dc022807b28b2163c020877d23220f2c39d83ff082a1e4c3c487a10f320c242a086bf0f1d0106a2c85830082010ca0982eb05be17ac27084f104550da616a83a700f2165c2838231006e248c3ed880b03ee0af495982b30f52145ca0993e905d60b7c8a18904803f0b5403c83a7230e1cb484e83690e661a3401b801f03ae165c0e685a10c1216e21b4c0370fb6073440542d585aa0e9c906807885ab460c3f5883d0b4200dc3df82311092007c0eb83a700f2165c22a85c1008a1cd439986f50d1a1c649f583af037e505424f854e848f49ec14f4079a30601e441e9183006e01e43df8045106248643c2804308fa144c41b825d0a4211ec24f83a70b26196a03cc231006e01e4020801f0086011403d8653048e486447d941303ae2004383825b057a132447494150a42182c47342478ca60e9c021804505aa0da423e879d056620040e686830e7223bc12383a686d30e9c021804506d21e7423d87830f12127c3d485930b4216e4390860123710da616a83a70566194c01b801f03ae199438683690922073434187390b9e164c32288ee89232004289880486d308c403c807b0a76148412e854306d2127c47d88ef282a1242332c3a70cfa18040e685cf0b26202a329c037008601143e8847d08f6486427e85130efa00dc3eb849f0ca61cd436b87cf07521f1a329c3a70566174a16ac3a70086011427e847d05a91916021804508fa144c1d3863d8b262442307c1ef0c1d17667248eb1047a3aea1d3c043212218f401b87e10462249c4218811057a) (ReplayFast.packedGroup 6 0x34ec6a481e303ce4d541b58d371a6632dc05981de89ef034403f401391ae0fcc30588cf1aae0bac6ee8dcd066a013c2e485870afa13dc2728d910bea10541e48cfd15ba04ec03f801303c6079c6bf8d6d229e077a009c0e3079233f46df82ef002634a40af8cca91af0fcc276860b119e1724272835911ae157c2fa48d78c160bac46743f38c16161c2be83f322ca355c6ee844d1bd5182e176860b0b921bcc6fa48d3885210bc468cb031811182e30585870afa2b740d0807e8c17161c2be8861068e51420c4c1890c1626aa467cde51abe112c6fa48c99aae111c6aa48c386f24d8495482e6917f086ca0648bb809a012472c48b7809e01347bd47eb8676020c3f548b19c2a1502455c17707e5229612181d6913f197c14d86310d120ad244dd22d0069225e71f8e19089a38e2448c911072e0e3c5dd488d8b660fe22a1c37d0a85222609b81351d35221e1e7837717ed220e1bb83d506d64d52440caeb014d21f6623837b06ee39d243cce4d06f23baa2b9c5730ec3388c3b046df8712109c22786df0dba1a348808a4d0b7521d621384030d963502438c30109fd15ae28781ef0b820d8c29688710db21b4439a91370ad648aa438c5750ad24372436c38f0a3e0d8c1bf913b292521ae1d891cf1a8115b6077827a853f0acc0f9850f0ada0a7a304c0f50c1117ee0f985fa8e8f4274839827f057e4b2a28ec51d0e8d219e2878b2e8e8f07cc159874690c748d488748618772104c1e547a980a21ea20e8c34f03a10c761a0810084ab0de49b092a90639027e04c809f04a9217e3d281db21b24e4c24a485d80764c7a395c473276e184a207c3d30272013c01c80df2526103c395869b094a0c8242dc0f127c5215609f8fa48feb0a2c96e47bf8f7e1fd2427c1b103b5212672f8f7d046e3e32421cf1f1e6a3cc474480e1009e0ccc177481d872e207241ec2bd05822c023fac7f5144920e65bf8425171510461a08410906f1134779483381d601fa414cf171cca3dd47aa8fdd250a3f82216c42d10522742418c4e10939148684c912882f3148428f851b1561059e0bc816705e120a6a3189ba86b738bc1ad820f042e38a21adc35b1c4120867c39066903f2b2c1c58aae84a713a4270825305be096240ec38b1479206e10b881588ce1b6a408c07d04f501e603c9259172101e603c8b53071e2d32406cf5f1ece14fc7b5442d885a271421289b8885b10b421489ac90173ed470e93831cc5201e225844920c90f5e1eb89d0900b13a427094408feb27bc1618a008f7f1efc3fa480190022e5c59982bd15a120064008a9505862ba2400c2c1057e2a0a3ffc2bf12b11ff616082bd12dd0a8e27582a28ff707dca0d46f3a2ce1fea0c4c6f3085226720c3c1870312032a3fdcbf5228231623faca15057a27fa3dfc2c1057e27b23c3c2bb05e11e161b08c808e37133c2b5841a8e17081c94447018fa61b4ca5446db94da1b6c15d870a8db728343808a1b0db629bc15f8a6d0e1728bc52e86db14de1d3c529470194ba294c5368a0d0e02050491847018db629bc2d3928705860b244fa46db94ba1c0436d85f314da29ac2c9945d0e6a1b5c9258a690e16291c51f83a9094a299c18489388e171b6c2f98a6d14d6164c5348403174a299c3e084230e1628fa36dc71b0b621b6c85089f48e37291c5298a5d147e1b6c4fa90a10b5e299c3298a2e8db7283436d8939087629745238a53147e1c6c3c38a668e37073c46e40cf819e00ac0eb46db941a29ac36d91130e030b4c49c46dba37a27d42f48a67039e29a426084a503ba4012366d0d528711916180800289af0a240aa82aa89970a0402243d98b2a4a021ebc999072e279210ec87312360e5c47241dfa1860f5c85141179c120dac77940a9843a045c05484d7172e2ccc13f8bdd18b20f640ef91a1078e0ee41d783750b26459c8b491c50d9e0acc38c8a6508aa486463d4117843a135c1ec81df0152163c1d7811717a62c045af842504fe2fc42c986bb032a2f9439d92491471045e10e850d09ae0f640ef80a90b1e045c6378baf237e1b4c39b920d0ba63264159924914f9045e91285930806045a10ec3d903be02a41e3858117e631c464791bf0d9e1af43468ca9206208742018317194e132c2de44d78152163c26b8ab713d5135e26b83d90152163c55b89c5133246fc3698737244a27a226bc0a90b1e2adc4e844cb893e29d4a338c9a87b30ee40548c37178e313c1d783d90e5a445c8b3913e88670cf418543d98772489462641df81520ee41ec843303be30dc2cf8c6e886730fc2cf837487b3313c2cf8ca883bf0ee405481df178e167c5f841df81520ee45bb8425189a168458d40a983be0dd41ec81df078e0ee42c783af0866244428e84cb051a02a42cb84d72432070c3228c33118a295c21683fb0e020acc5c381530f0919161e3843312220ebc1dc84cb0152165c26b92190a3a1404214911923f21c6c0a0872d10d228d43c285d305662d6a26bc4d718b502a605494930c8a30ca265c5670b4a132c61944d78e362f82265c42924022b145bb8bc288670ee42198bcf17862b148818bba88670f1c1dc858f075e10cc6198b230b4a132c62d85970d7619ec13f8ac324062e1a265c3b91866519c24f84b918c21efc60444338b020ebc2148b77240243c42cb91390bae14641ed86cd08661b8c0df83d71731)) (q (ReplayFast.packedGroup 6 0x4060ae800a818f0bb400540ad9c1a084c793400b91d2031c857825b001620342088efd215e096c406810126d5002e47480c7215e02b40af88b70a7e3bcc09d8e3d03d6038481a83c90426414c005833f10b9031e06380ad11d20adc163865d0a7e07ac7508f4d1e1a04d47cc83c9217e178a32ec2c7056e031c05688e9124e3a9c7a88f11026a3e7c1e490bf05c608347d68261113d0b1e15b80c7015a23a429d80e1079217d417182c70a7e07ac3388e891db6012c09b890a858f175435082c68c63213c250d0a305190b1e0708e8d1d9e3a5476f8ed71de204dc01f833b053606449cd864704be197416342b7818e02b4474853b07922d042fa88c705c648c439490bf056e14fc7508f991e9a3edc7d38fb101fe0bd414d811b037e18bc2509390856f3e7c7538f511f5a3eec7d980ff0536046c31786310d2e1a242a082b5056e083c37447298a760b8c91885f51682231c47480e10ce21ca429f8e931daa3b8c765829b037e1284252848117323acc851847a8e533b3c7788e951dae0a6c03c40c7815a23a412d853b02be13dc39483c90bea42fc063472984b623a4056815f09ee0384394853f03d60f2446489af067e239c71a48c99c0a3a2476d8039009604dc93e472982be02b41ff88e904b614ec1e483c30bea0b8c2e484f71192242420a85b10e5223841cb838f11222ef457985a10b2616f48ec94928e5303847678e8d1c0e33fc76f8213009604dc133836b06763abc0f3872892132324070834b23e219c47468e071dbe04dc1b589232146245a464c9ad1de113de02988d721c6104c0b980f900fd11d61f292dc820318ac32480e1194902b64748101119202b485784750a7e07ac7799065068a26ba23ad0af1c8a3bf448c88e10c5e13cc30c821308ea4932056c10102c614ec2fa88c9020223a405690c7018f031c29f81eb1e1a385c75080dd0419031e4938ea7121213dc4898051013242ec14590a303520fec85540ad815a14fc0f580c7135e0d144738e36935f04ec08e862f00760384106912d1e4e3834109800a818f07ac0708e051dda23f47448039068a4dc2056c0e1018e24643178619135a23841cb844d2072390410980ac935b239c71d40c781c23bc47678e8d1dea381c47e8213009611341a08039018e45ac32490c122ae0f341e993371dd245d476f48c991d214ec080873d215e0384464853f03d63bcc71e903520ca04ec109834500162172464c8e90a76040439e88b7a15e39144738efc8e7b17d416281628d9b007432292aa858b235c487810b077204ac1e5817727aa1b32080c8e904b6057c08090af101a0384162841181c214fc8908ef2858b448477e410182be23a429d81010a7e07ac2fa82c508223c348638ea11f323d3409a85e3841a098c44f82e31f4d1046070867101c217240f58e931d963bb467b8e89068a4e6c01f803d00023b6c7558323078e099c2f18ed4858b17d42e48053058a17d42e4812f026200bc07d8285077a007485583010e7a076c001859105c617840c580e70606010c105833108223a847df8f991e9a3e9c3dcc13d113d10460f580e1223e066e7768ee31d6604fc02784810f7244ba080c15f11d214ec2fa85c90202014c0cd82c5877216c41e5830100061d6c955812b087650e41a382f70f2602bc3b5941521a9040629d85f5124e040448c86290c3e0b147cf90c71ea2240c27b81e7217609847b9889f257e23247d642c5923218ac3248927194904064938ef11d9e3a9c74a8e8d1dea23f41a0844d020206441e886490c963be434286c50bca10449188ed705362e045a991b5056d066e2fa8927033604bc07d8285077a00749ee811b2156428c315873d0c9232947e18fc9217622dc9ae419b8bea17544938ef11d9e3a9c74a8ef5027e11340cd86470cba0b8c09792311dae0a141de93dd053642ac85181bf058a0b1c0e78eb4933b04ec9bd40159d423acc47e8ed51d12038400a493982f62a62482c0551209249e07080e51f85248e7788ea71d1a3ad476b80e50029247e08e93a7027a3d0a48cc11d274e04f47a0491781c23a347578edf1dd204dc0f381a2902b084440a49139c3603747b98f111c36079c10880110419242e01f927c92133c447cf8e611c36035c1098083110124163c9803503520a32481c13d026a3c3a47fd3df017923f609b813f1d1523ee1a283391dc923e60ac88f5a5da0fec39148f39d2e3a3c77b8eeb250a3932477c1b301620fea475cefd07e63d22474c53b0745239e09d8c6321cd01a6027806891c304ec08e90d3018d005e09d801691b714fc12d8e3d206a049440648d7821604ba1d6c1a126ae0eb41a783ca919f455c00380a6919308bc1258e6101ae4d02350c0e10ce304ec350460ba60e4c241aa83ca82670fb4099457d851e49aa27bcea7041a3c42009c4f7002615f42258cf88afb33f4009c4f7002615f46ee844d1bd60d2c5a083f31a2d15f6224844b1bae0d2c5a083f31a2113de009860b1aa223241a58ce51682341c1f9c415079a49a2009c0130afa161c2e486f315ba235c30583f31aa219c427b8cf90d43318c0c84671827633e21f9c3f30afa161c2e480130de62b741e688d70c16233c2258d4d06ee13dc46d85c905d617d469d82e30a760f246a28d4900fe4e849aa836b0d4232dc33880e704d208e466a48db8b9201fc2fa87710792) (ReplayFast.packedGroup 6 0x417c7b490551cfe41b480182f509020952464c23d043d22de216826091231d9c3b244c981c61322440c05311ae104c03f484fa74e047409d8f04905b3b2471684b3901a03fc08d862f0c321a5c416901e86770cec18544ad896612b42538c908b0b38f42c28e7890933aa47ba8f830cde3c4a421d337014e020c73940159cc6387404180149067014441948319d923e5409d811d0c5e1a5c30c8e2d105b409c80b834306d63e049c340ad897620340568e6d071e49da40fcf5f1c5a0da480b481d803602d23f0c7e1071e0e5c94847b18ffe2a2a3d0c7a120d20ce482d47a186860cd4830479b81a6037c7354797a74e047409e8f208f2b18a4317861f0c324e041c593a287270e741cd839317691d4617682e9201e0a6c85246698cd2036c0718e268cd3384c06f8f8c8bcf179c3a886688ecf0e5c1c789868ea3037c06c8df88cd3385c0698e5e8bcf036c07180d51bf5161e7808f3f1ca64d8479c45739f1a3e4c78283430419153e0c986470c3e1f8405f8e0506f2380a290c4811561147602880e700fd132606a8e78896312c41ba44bba4f249d473544b188e212cc25884bb002e083478244bb9d723a1474d804b111244bc3cb88df056620b2238cf93002e3b1a237c4a518e50d6e44884ab176d0c3649287ab12421474407425d9f263b1c4738e2a82fb3e547648fd50276047431786590d2e405c9a585411fca123c80c41018a02164c9ed40cd9d6208f472440ad9cda3e54764854f1ebd005670e8ea911023c4a005c00b015a0ee400a809786b2105200ac0ad0772160400a80a9012e03060ce82e128d9025e05680a90a76002c06084c10b1e0a3423884c700ee070c1fd80970a720f1c90c835707760ee49c583a7002a096c17882d30bce033408086a110fa097440e41019f8a419c779880711c1030605680150181025e2c58587012e5182060c0a9228617a41dc82d3087d02b6005853b015a03042c1828b03421d8c080925527ca0f243b3883108f90406060828b04b602b429d800b033a06840b08223075a1d8c142812b0b0600541e583f906a62aa489980c7085a11042b98c470f2103060568015001614ec0b083ad051a06ec1e5835924aa4f9420a846525be37146688db11bca084c18640ad8016096c29d80ad01820d6492a93e50202160c14282830516075c1e4841508fa13841d192eb0f421e9405780f90132058a080c0c1002a002c1e48100818302b4005801504b614ec1e581bb051a0a042c1835309920c4484181bb05e20aec060822302c6050439482dd029a05f43c98add0de60d6c3d587b70f361ec43ca859b250d03062c180c100ea1042060c3532266006ca1493c1016902b6005801504b614ec05683ff06b249549f285370792105490c85b30cd201fc080828505060a2c23e82f12142139c15d82cf08de02bc060857304a603e49c783870ea2108c49b844f0a421b7453f8a3917d2296a237c283050a1e4c3cf82fe82030d6420a853b24aa11949f292df1b8a340c6af813b023a18bc34b88e10a82374c1ef83a3002502b6005853b079636241a99083099214dc23781010b1202b425d946082030f2c005853b0201207640e8a268fd742ac263479d85060a143c982ff0f3e10fa29ec7cf012e01d43c940ada10614dc05644bb8b06162426484c7062214dc12f80970f250b5e379826084c73d9c8908fc484c3415482f8e7f20ce390c17a87ea84bf14dca1440ad8b060d4ca1487930622132200ac00b0976096c29d82d7002a0d649f284150bea0bb418480c70746058c8e480f8802b14ec12d800b09760b5c2fa82ed02c61ca41e5858f0b020a3495f8015098241fc92340158a76096c00584bb05ae17d417681630e520f2c2c7828d257e0ee41dd858b003a1cf42e482e3093e492423881c30f3a429c263807706620fec0a6809901421464056826104be24fc00a853d103a28dc514824d1459005612d8015135e2122130c9fd13f627dc3508c1113e102b612e826104c61a8400a820d01591e762e4853501421e72394c5c91b120d4c0dd908309920a345d3853508de0c44050879285af1ca404fc3bd0776160405482d70a720b8c176921d02c624e404f8905049d1ca632e835927ca14dc20a866909b617d417182ed00fe42ac184816323de0a140ac465d87960d4c0dd90830bea13241468ba70a6a0b8c188879323de44ca322c13b120512ee005825b0a7617d42e482e309760d6492a93e507920f0c20a8be3018e16bc3e090ab07be039c133828322164bec23e44bb8a76002c2fa85e3051a06ec1e5858b0772197406384bb00ee191429e828d0b92002c24f80b500564a2423887cf0a721a8412e881d146e28a4516824d14691a8629d92b5103e2a9232ec07d00ea02bc26481c307f512ee29d800b0bea178c14681bb003a0f2c1dc812f05c6057c0b090b31726031c03b84bb0c8b02c40e083fa89770cc41e5858b051a1724005825b060602d4015928908e212ec3e790a30a72005432e864501c21a2606b8e5e8cbb061412f8261125519161068f0d1dfe04ec42145e38b1e0f2c1a990830992031c5d38311082302bc3c9410183760a32063c4c7174e01fa005c25b11d20404063880d0016104429f8ef301fe046c317861911b510467228efd01fe046c3178619024a40fa005c16100150b1e1e586450b210ade02b834700fd))))) (q (q (q (ReplayFast.packedGroup 6 0xc440e1803483a3438c04ac5e702f202543388e091c9a3adc76c88fd047a1f820cdc19b03ca3aca05ac671016904462f381790f42025415186711c123bdc7758e8f1d6e21e422681e5081d03be403882081a70f1c00d82eb05be0ba400a853b02be03bc2b682b70416086c058828d27ba160c14181d70222034c0c294910086068e187879281a704ac1fc8441085a3f3c62380d2822304440c28293025d04468f5946c80370bac17480150a7609b413881110796074415b801b00a20c0c419824322660c4c9e882a304b2094a088c581214202a200dc271045e0bac16f82e9002a068c10e858107960adc00d853b0b060a340dd82a30bce05e408885b30c62096413a831300850a8e7228efd11ce3f4200dc271002a08742c083cb056e0ba40d18163045e0bac16f801b058a09d62f38179012a19c477b8e4d11fa11342a7421d85d2068c0b18271045e0bac00a90a101520f2c15b821d0222098645583f8843b08bc08884432151068e138826d002a2074a06802b0346160c2c0928906260f2a0d1c26d04e2207403b815f05920bac16f82e9002a428405483cb056e44cc18991f303463f142648178834714ec03c82591ed6413c14d903e82cf0a6c314863f0f5d0446379843d20d6419c73f8e431df63f3c09e87e081a720a4479891f0c5218bc30f86350cb2161c93980fd1ffe4d3c7fa40b5a18e3db445d89030ab102b606f80d31cf101be09882850eb5005629d83a3002a002c056821d00160054056806f1d8219a405a406f802a002c0568ec1201201bc0b0815f06063e347ac820b0276227c80882e3203d02b60378051002a0f2400581a3015a06840ae82ed00fe0d6441640ad834601bc00a83c90786002c29d8163013209841ac925527ca2f8c04b84db0b6602b40b381591b2a0442130c06f0346058c04c8051002a0f241e1800b0a7620c417185f509ee172413082570b6201b43b688f904ce4f5423d825904b901b69ee8111036a01b2130c6690f4a231c318825f04c205ec3388ec51bfe3af474288831d7d0986a0191da84bf3a6c7bb8f9303ca15ca0d1c06f002a0f24005853b02c2057c18180e7243249543d281a30bea3b244068f95202e406407f80e30276005c1cb92988347231c318817d8dca3602037c015001601bc76081a302fa0876176901e82fb389c3cd817c8347058425d80b482fb3b0405ac6711f1901be00a83c90786002c29d806f06b249549f28be3012e11942d9821d285201fc0d080f9015e02b46ca826702f902b62d98be3043a50a417185f50f824f542e487eb0f3a099c1af406f802a0f24005806f015a38b44188ec902ba12ca056c06f002a0f24005853b05da0b8c2fa866902c603e444087a5118e18c40568dff1d363a147248ebb1112020c06693f2815b19a4427862f0c3219c47098f8905fa396a037c015001605840af84bb016a3e544068ec9015a01bc9b540b582be058400a83c90786002c29d82e30bea48c412f807d08260d2c8f8863104c204bc01480b500f2486412c81a284c30b8c1308e9b04c73a147488ebb1d620a3c63e4261909e19c43148f4b1cb634847c5425fa46214ec2fa84150b62097c059826116820f8c0c582a30be109860c287670961097e021807f030a22420d1cf5d201a0a6c80940158a764cc417482eb002a18e40d182539f8a3bcc28b86708347005407582e9106618e40b1888101320d643d282eb05be0f24129825f23b6052c0d189050066229212fc2430345094e06f80e31c39068e04a86711dfa3b847478eb71dd6045c09b81e5034502567548f131f0615f47d7401585d60ba404a85e7002a05e67e286711de50056174809502c6050417582df07920f0c29d801506b249549f28be3012e136c2d98179043a21242d991430a7612748b9830c843b1384276826708f905e612f877c802b00544248055012a0bac16f83c904e21df43d28413003610f416b401ba142450c2c184a0802b0ba404a85e702c60bac16f83c9078614ec00d801500fa01d413a8257043a098c3c68b4126d20fa4909849b04c221f40bc80791016112c12994751002304c2fd8c1484c7058c131818d003e45cc47583e10936096423d847709ca099a131c163028214ec13183e50e460c361eb853b0d4201e43b3906312c9098e13183e104c2512c225880a84c7110c1fe421d87920f0c8a185b10d42087423d861b04b314ec1ad846f06e900562f3853b110209ec105801504a719c47048e4d1db2232475b421d8b92099c100c4eb0bd5006e174809502c60b7c1e4826d059209c412987a5110211dc9e8801b25120094015802f040201fc0ac82590826063429c843c80370ba404a816304e22204164826d05d60b7c1e48583050a428400d818d08460874209843c843b0ffc29d807f11d620bc10e830d0cca2e7c237401b8f4a056400d8443082622da04ac53b079203bc1c9809502be0bac1748fc51cf23bcc06a826287270d6492a921910390256077815f012a1dac20983931093075c95f828305190e4e07782eb05be0ba4136940d005600a442f81db030a450c1c9843f0de63f3c3388efa812b03bc16f815f05d60ba41e4853b012a09ec105821b27ba21240218413025d212642480e30ce23a5c7268ed91da23a3c191c0890645025607787a504da503440e8029012a0cc42098259025e14e40c2842d0882) (q (ReplayFast.packedGroup 6 0x145e2c9925689ef2b5c5428a9700322b4a272c59b25c616e2270c5950b7112c625889e6853f19f4300829e899703c43e744c1a2062b121ebc3d7172912ee5b7838916b912ce27384ef0ac112c64c1801912d912b663a8bd489572b948ac8bb0894331ec5c6801916510f5e1eb8c8e893716cc92d447d99122e4400c8b2c88f72fb41c48c2688ef2aac41e8b5e88e3393411b8eb688df14bc1f2914c888313ac2718be30ab510462988676881f3ce47a484811e390ff682f906d0902400a1fbc50f07ed0fe61ac83550abd0fde0f982a087d731b45928c7087cb0d641aa856287c3000c19f83331b9d0f5e00c8b30878726fc21389a487772e1456081cd16410eb62e9871b0ba10ea629980c3249d0e9e88185d10e5a445c8398714873b141c36d439b93260e244d243978b6217b2187c30f0586251a1c9d057046a08e47344255866a09521afc01915050d6e3cf9358806f022401b432d85ea0ccc18f43298896064a14bc29713cd0c8e4af842f12dd08ae06a8192806f038c01b415582aa08aa187c2bd0ffd0c3606c87e485fb14041d442ef827623f216bc02f07d500f601e8656858f146c60842c58b661e8a0c4c18928950ade0c283e303150a8e3238ca48527038c978428781be0ca213dc75d04f62ebc15e8b4884f71d74571427580322c7a138c4e109d20942136cfcd1f2214fc7e0426384c6038c070901c84c73e440728fc084c321f46338c4684bf03640728e6c84bb04ec09b8e8e84b31e4c146425381aa036c6fe422b82ae0a1c01a40958ea61da40e7875680df0254037421d80ee105210dc5970d7d06c624e910b036242aa0e8d2ed09ae226a04cc58d0b160262069c76701a60e2c4cf41a389c613d4115419b89c613d4114417989ce488a0b3c4e128d105662de85670b7d049e01a83fb05fd0446869936a81f3038c33840e982760bba04fc02b013d00e601d803f00723802069c767131903362558a728183000c1118cbd1b0e364c40d8d62816b0f7c24e409f805e056204cc1150ed9005e0258016812b038425d406f80de12ea03ec137024e0642037c0e50d11006e4ce93a6802f013c0268f18801714ec0058015003601bc00b807d0746026405483cb012a05840748169026204ac55480fb050a4dcc15b8ec9204e38b48118d95203e046c96f8313203200ec25680df027a486a04cc01700de00542e4809902d204c409585b10d99026600a807d0a760e8c00d800b012b408c764901f1f2a038c05a407d85da005c037801b002a002c29d873d02be0c0c03e820b05c60e8c7ac901b1d8240243dc901080fb01bc00d80150016057c181820b09960b8c04f807d1d863a6c75c8e911d7604fc14d864e80fb057c060406d879a45d200bc0170036002c764800b003600543cb86290c7e14ec00b83a300da05740b08f251c5a3d7c3a880850f5d01b600b801b002a002c036866901f101b600b801b002a002c0af90231f2a3b2480f8f5f089a50ca00bc53b0bea0e8c176806f00360054005853b019a057c33482e300da160c2c085e10b5e0a341e586310376097c04a8375002e11c42528e851d763ac41478b2a80db19a404c85c900a201b447a8939243a1f04065863100fa0e9c1fb825f04ba0cb433888fb03363afc7618ec5023a221a066c5c900a2058c0738091060601fc0668d810dca18c40ea83fb0796068c16340cd8b06160414683cb022a070408840c1803601bc0b183030996002c29d809f0ce201e47c28f4b05361bf204fc0e3073a0e6c7c28f4b0dfa0a6c5a9406f8a760e8c03780c1019a05740b0801b002a002c0ce81a1025600bc07d8285003a4dcc1898ec91c5a4a2408d879b041618bc30c809e81830334037853b01a60eb42c083b9018202a2069c0cd00de058400d80150016407c7648e6d1c5a1e543cb40cd85da01ba04fd327014e020c72a406f8a760e8c00d8015001605e400a806f003a0f2c1dc858f025e0a34005801b09760b8c0b3815f013e4afc06981d10ce237fc72488fd1d7603343f040d39c263a6c48180d282cf0b8c0b386711d723a447248e8506463aea0b3cf4b1d363e1472d8f050dfa1e5c044816680df002c00d801500de05e625d80f9a0463e5480f8ec9016b113400b406f8a7617d40378163003603e429d80b50e5205e205ac5c900de058c00d830100060f1c00584bb002a14ec171873d0e52097c0e8821b0bc2484c1338223096202d42268ec28437093c350811d002e17620e8c4bb0ce23b020bcc2b7118e18c204ac11d012a406a08ec44b089a4082069ce9b1cb63e343ca811c812b112480e406f878e002c00d80150a76057c2fa830100060b8c04a806f02f2034c31881d7050642aa0bcc3530bc61faa037c5c900de062c21d85e10d9a04ba037c06f0255034e25d825f0ce2098a04ac24f0cba18c485588c700ae0adc17b84108037005429d82e90036212406983a30129034e02880eb106609ec0d980d302c602648ed83fb02960f2c088c30f0069034e028809111de086c1e581a30519025617482eb0036212416f80150a7602541e5801d0b020eec1dc80a9025e51b48a18185065e057c08884c709824864408409585d20bac00d884905be00541e380d302c607440a6814b012a015c17b81b90f2600d40e1828c812b07442f381790a760254029812f02ee098486485b30d420a34841861b04b2) (ReplayFast.packedGroup 6 0x164c1eb45538016244216ccbc50aa62f1c4c482d9169e2bd42ad800b057a2f0455185f31461156e16c8b4f033a0b4c0058bc10be640aca3582b31451154e4c4908f0dfa2d3a243d3d70e8e121a29ec50f0b9d13ee2c992d489eb164c24f92d489d715b43fe898489c70b0428b44cb8a26132a26ac141283d134e3b38a16899707b413744ad85be421223ac33710a911a622b81f70e61000e001882088cf000c23a446380061a82120c0030481117e00184ca88bb000c9564441800614f21fcc0030fe90fbe00183ee87c3000c3ad43dd80062d5a16bc00305ad028600180a0878b000c88d43a98006484a133c00304cd0dae00192dc864f000c95542f580060f1215ac00307b909be00184fa84d7000c2c842298a1e143451c41a38346244210ec2f5063d086e27484f10ab508663e087a2828714cc0a141e98622071a0ecc59305660c9a0abd2ed02ad06ce57d801916b1068e6358b2100322e120cdcbab220a2daa092cb031819046e2c994930e661a34a1041039c163c341b58f08819b24140d940c18b3616e205bc59b193902ae13783a88147166c32240998432154a035d45509aa134a00fc43110d5004606e81248007351c001807500ee0e9427184eb000620c400884230206007c03582eb0abd01ae1ff845d0016236447689151116086c432401f80ea01dc1d2800b00ee1104418805700aa117c44140119062015c02a80530afe162c22e845f15ba087467988af113a228445184a31be24cf2001c01105d2000a008c4f509c6004411493c280230584001c011003e0bac4448003007e35746808df7199e01ac09d833f03464b3c10580ab265e4cac6c1401f816e0046001803f09ea11742718889003e08a4436885f056a030440a88810db6004419f81e9019a119c29d8cb919ce09ac09d866b119e42b2008c8811ade33fc66681e703b204ec008885c803f222408d801f0afe13ac271815f0146217c05880b30132040c02183f90bea0b8c2f8411b803e13ac2c584e3023644742ae80a310be182c0cd411b89d6138c2b084ad1be6378c2258d5c803f046c174857f02360bac27582df0bd602dc00f816285cb03dc1aa807e819b117422f86db288e033453842b589ea138c112800306021174234411b89ea163422e84e308c6046c0b082292511046e081811b09c613ac444855f07f221f4040888702c5046e43e8103261e22241f085f50bca0b941d1884f0146217c105819b0162057c3b6932b01f635cc40d800b023609ac69c8d1d01d233aa08dc66d0cd618b4342811b056a33c414d8ce090fb222427184eb0aba040c98783e105ca028c42f819b0166057c9ab932b109e35cc43e4889a606040a00fc01f0885221e00f8a1c903734fc88f8cee84430acc11041a38346206a441cdd11201206e001845d1b5e37dc667881b1ae122061078213197121f66ae8d0101d234b2234cd3108d24b3436d4815800611746608d67102a36aa43cc07700ea0e92436c06b1a72037465a486387da04c242fc0030602138c2319348909f01ac6a780e51a7120f60c181308ea32bbc3a891529073250c49d8863125920a64d3882912bd20ce03f949f03b520c603b8be2905f14cc8e8480b8a62202a183c3071c2a3e5a416d1d909c10e6e824844d2099034e1cd80d28e1f164c387482992e600644d548218b064ab2408c27909e213a43b884bf0ab60d3ca3346e792d21b9c4bf480d901a16842d389e8901b25ac2cd896e9017158c7d185608a9f153c5f9480786f22a82069c0d313951ffe21f93b3088508064978943125a006449f41d18b6208043ad415783a2055c01a406983ca01a2322c5a10c891fae1a788608fcb0e2c54747e189d245fa3edc6170e691e7622390228e532b943948a9c8b47166c2d385a28c8b167459f44cf9f361e7426742ef8ace0e9209cc2ef027105560aa90e88b47168c59e45ed888e3e3a09cc6450bda04e4741435b8b660d6a3e7c2e305da0ada18ec44d06391ee6213886c8f63109c2b547a3877252b4a1c479d8892111c7cc479b83e6171ca0c429184fe0a42387c4a5292643d417e44cfa06611347ce424da136093439084cf0e1d1e5e24f8317118e06fa3cac44f0b6e0e1c24f8bb28d0f0e24343478d893e426a3c4c3b1084a06522a6c5950a991df622b85270f891d9e51a801914051d468aa84aa831b063446b818a8e7b16041e5427584ea316a394ca8900322b82391cb0f18511c6e2cd945287172ae455a801915010b1e1c582c68e2b2c2460e46fd9786006457a46cd85a61eb2350d0cb0f12484a344d03b1e560f4481e42d58a060b5233ed489011d040625281008cd30b2c91846658b5a09fc38c465d8a6609bc33b45bf8fb642242df44ef8862303a273c4e709de156a32bc801205518562fd91448bdb0bbc3228ea287371d9c1cd40ef8c2a03bc2f6461581de3f2a25fc4bf00fd154e0d581c68a9702140448dfc854b4a6c1528209022a00d2120d1a50aa6152c120412584261854092464f89ce13bc2af45fb89d213c42af45ed9f9e111c7e244cb8a96132a2f1c1fd171d178600c8b1c8bb32d4c5ee801915ed132e2a982770995174e97e88388b7f0b0484645bda19e4344994458f894a06fa2c3c2b3130915ce06a88fe8adb1ec44a34567869e0d2417f439d8a1e0e722acc5d7227214a42958ab08a9f2d745f7801915fd))) (q (q (ReplayFast.packedGroup 6 0x4241ad88e5116a15b41ff84cd10e50d6e028805700a6042418384350cb649a4725431d80ae014c0848929063a22cc9ac85831242204c00c8847156e1dda18ec83512510c1e46583070ada0ffc08488c5119a22e42c9842f0d7e214a183c8b90212014402b8053119a1bcc44c88530cb643ec1c4874520b2180c1e99086821321fc02b8893112a008c010802500a621ec183842910ee0d6c2b69359111e22141ff85990b2644e40848740860f31fc44742f580aa01442408e6706f23fda135c531174e014413982d123a1097e28f8a2a84a7109c89b41b18b5e06c211dc44b0bd9087e23685d0820b0acc08242038f2609aa0f0c5ad0f11074621291b48397143429485c1085e46e439a872d0d4e1ac48399097233a44542eb821f047615bca3741bd86c61c14367868d035b164c1d541a592c600644e0415b87363eba088c57f07d204c2082c1cb0b9d02d600c8374815b02b44e8810512f20dd400c8964815b273c0888965015a271c3b283750b2604144bc84dd126e09fc0ad8951057a0882056c98d139e165c2838965022214c408289790b8e1d944dd8361034a0acc49b85f30a2a09dc9fd920f240a0e1c1ab80ad093e0b4432a895103ae0c0405a89c90357149c23440b58b5e17a421f80b5233506960828979231e1cb484e81cd12a2056e2f982d10ffe46f2088c00b1395043e399853c820b273c1408965021e1f1c4e38597242e480c4e8810512a1043e4b2800b1396273c49b850f05020a3408789bb02a605443b2920306ea25442d08111138e071c22a81ab25da0aa415d89d120fa0d8c4cf41118a26070c1fd803506220f2c9a483ff09e9043e918942f040625444b289cf059a0dd44e88593020b273c33d898c815b3f5c03f40739cde01cc73180ad02b6395c08280731cc602b40ad810f05c248c2087c19d0eb1041614d82e11ce102b66fe8e4d015a009c03b83151c9a014c72993a70c5e015473481051cca04d40398e6300ae39d497784731d02079419c87f1021d02b60298e5300aa39a46fe810500e6398c0568213021f0ba403340ad80ae39d4739833300a6394c09a8dfd274e18a431786330d36186434b86c9015a4dbc73e83d3060e103410e81b70a81041610b866e812322c408c407380aa39a40298e5300ea01dc726807304a6038403380911cca19bc105881c8123008445f407380a6394c72693a70c5e1a5c30c862b007604dc02b8e7500aa39a401392ef00d23a040398e650516041430386131ce6024402a8e6903c6019c01281c724e2082c6fe93cf0159041602b8e7519be0ccc19b8e731cfa11cc0d682f480e7014c7298e4d274e18bc32c803b026e015c73a80551cd24bbc0f081a5289206f4039912d1bfa119473c8333277e39ca048c4650a81019e0338f9502c238b40ae8f5f010a403c0878f251d9204d4852858d0c8618b432f40679d9219c406d8e2d00ce035473680910b09019e12f8e6d063a407c3eb81d12046019c792825f1cda04147af817b204a0f440ce8f950892044471680db08ea4062082c25f1cda0c7480f819d1f2a044471680db03a2408c0338f25026e04143eb901918f24d3a18ec1110cd6455c0e8902300ce3c940ce8f950cfa3d7c40f8731063919f60e89023068206747ca844d022238b406d80671e4a097c736817b204a0f4442a411183a2408c0ce8f950cfa407c22681108cfb097c73680e78606039c6c0867d074519ae0338f250c6e1bf40338f250c920744811819d1f2a04dc12f8e6d07a640643eb901f01c64e520e8c19d1f2a19ac80f80671e4a04dc0e8864901c606420e8c62b04be39b4342819d1f2a19ac80f844b204a05ec0e88f5e8cd7097c335468584be39b408887a9203d04460338f251d9203f40ce82931f29019e764825f1cda0604812819d1f2a044437d8685204611240334685833a1a147ca46fb822206746528f94822306747ca825f1cda05cc0888f5e84bf06747ca825f1ebe1c240ba86fa8e13067417846fd8e123b2237dcf2501aa1bf2320c64126f1182619e875a84bf06747ca80d51d922674764819d26d63e520e8d36b1d9104f609f8345089245aa087c15d021e407c76481d1027a408c1aa825e83a33b247af80ff033a043c80f80530c12409c12f835503a1097e0878799203d074681183451d920d3c1a4901720320464314862f0d361a5c2a08131079a4a74251821c821f043c0c786fa821f3b240ae8f5f201e03fc80a829b021e05a40b68e6d04be4094044837b0fa249da087d01502ba36540958131021a043c155826b03a20fbc1f481230f3a409201bc13b006d1d6e1e688548e7705d41784731879a0f4c8ba90188dfb006c76446a18c564e9a342c0e301aa407c335c7a91cd9161606880c8815b02b42c280ad1085196e32d8e508c8b166c91d460b906e3bda2ecc28902a247522d5c96b039e255211fc5ab047d164629c85ea8b1b0a6c3d7458b84724ffa29bc53721a90d661ac807e847f149c0e7823e8aff0c9c09540b58bd214d405a456d80a6467a2adc55b06e9157e1b1850f0f361cb439d455b8ab610ec211855f182a3164647819d06c60ee414c856d0282058c05285d90a1a46e486e87350e5a15d4353923f06e62b4418082cf0796218428e82b68adb107c369873723722f722afc019160a006421d842305321aac5988b1d21e217622adc43b0532) (ReplayFast.packedGroup 6 0xe441ad8055003e0d941478756803f01d403b80150a3e01543bc80c7003e108c15d91150e861b5c3a4835b072201440398057008e0b8416f8fbd00ce01bc09b81e3046e09948978505071a11843d04055818e0d6c1c88015003e108c028807300ae06140ce8fbd099204dc0c886470c3e18d402a8365059e01f416f8067046e2b5405d87e90f86022c389407d826e0644323863518fa01f409088190fde1ef42d281070b7d015614793ab26c9014e00a88950ebe061441187f90032223a00fc07500ae0084028805304c222543af8185033a208ca008187059e0504333401580d2031c02a8ba7003e025400a91bd110a1f243fc81cf1fda0b4c3af40159116007c04e801510fe015c029875f10ee0b4c0ce839b23bd027621d875e812b031c034801f174e015c028807307220d9416882d30129007e00f809d030a1dba04ec09d0576007c5d3805500a201dc26381850ed204043b9409d8576007c163809d100a0f1200fcba700ae014403b801f037a131c08287d90faa1294039906120d20de43e44105974e01dc0de84c700a2093c0828073047a0e42127c83b057a20220dec01f0fba20fc15e880e820b2e9c08284a51109041615d805500a2186a080c4a50c35007e15d8ba700ae01dc2c885b1098e007c48a890d112622cc0808920803f2e9c03b82bb0b22131c04e85390b92201413781f90b62015c0288055049e096c082801f107606fc41f8827020312948d8401f8576014402a824f013a14e42e4880504de07e48dd84230b2216c412d8ba70202241c45788c5003e0dd2080c1bd04d61494080426b8566002c3d341bd90060e44147835a8203164c08087a70abe2302082c88b110a223c41187910a360acc0804069820a0c7403482f5037a09ac3fc87c9057a208a17ac89505ea0c1c3e442f585821d7c0c2882280d3031c082831d07a201a417a853b00ae014402980731e5e412482080d9066a0e7c76c86b501fa04d4316811885eb444c21193b3063221da034c31d112a04140638ed9020a031c824805720820cd4028807301b201547f680531e5e0f4418e853b008e00ec2a18135274e18bc34f8069225a0e7c82781e30a1a019c28b854905e90f46449831d818e0e44028807300ae04141b2823d063a0c1c3f1435b80a201cc02b805306b50c7608280c706390d6e4be8f38863b0e44028807300ae0d9411e826108460c7418387cb0ea606740c287cd28d652443e1836307621e040a084210daa1b4c34187370c490c769d9839100a201cc02b8365047a0c1c18e819d030a51ac1ad87e90f02143c8824365a0920de4820431d80ae01443ff8260821307bc3be4105818e041402b80510846098443f831d10ee4b1444a842910f50416084810506ca24a21c8c05100e6015c02a8ff506f23fea082c1090576031c03a8057004a01dc1b289250b261de41678185020a0e4428a82770936158c3f08225038a13121c8c051018e225402b843d04c10d960638077174e0b7c40543198042009c1b28ba700ae0e4443d88bd0632416c1c488b8872314c45d385c9236a46cc8b4888f120e15a42cb86d10a4a1a5426588f085eb231443490f12272176c2cc83da8213031c08483910576445439f86010e821a343a186eb0a52015c02a82f5124223c48c383d1120e528c297849f27f60b7c9f887ab041e019a1e8c07708fe13148ee42f58b360f442c982f487a3015c02a88f709c2475c24f94a312190e46063805100ae0154289839105c2449c16f8fbd0fc6019c037867108e10e4606392c70722241c3b48185037e006440143918a260aec88a87430dea031c1c891270fba0b7c2b19243101d0e4606385930a520bd6272849f23b90b1e0c2875282130aec44792610e7e1804449888f0b2646e4428401f863216a42928363008e23746a0801f0da21b4c20284010d621bd439b837f0e3a48341c7839103ca1d3425b40c78212031c2a941bd8ebe06160288053033a0b2c64640c78212031c2f98925111e231488388688213031c08480230042009401381850bea0b1c21d800b11b22b6c46081bd114d0b1e2fa8ba705ea236446a887f058e215a17ac76f0ed21c3c3af4185818e042417183070be601440298a1d033a06140a782f4860f0154028915a85eb164c211805100a606740c28141060e0bd4426864510550c1e2c988730c8a214a17ac05300a206740c281410b26108c28691b90e5a445c84e82f509c61c0c40c42f58fd243fc3e64105909a1fa440c87b704fe143c08240c78212248406383d105ea0b2c3bb42f58eee067417a40c791c601d402a805300ee24542fa8ba70bca031c4868307094a3fe479e9047051e204a1e8c8470be624a400c881286b7233441582c10f990c1e1c7889285eb053ca48410985ea1d7c084830705a60574a00430780a2014c183431d884a21ea17ac2f5063a002c460431d8be6042217ac10900ae014c17a842708620c7444e42f58212015c02882f5187639ea17ac10907a20d6c02b8053174e0ffc1fa88b3114622bc2c9859d05b22fa41c4872120b20bd42dc43d186b62e9c02b8051187639ec20189070ca621a21adc8e31846227442b91b506e90c762d89358860f0674a21410982120c1c18e835b106a014402b80530862196c1d888e504a61b4436986a70e6e4834439850d236a0e2427f84cd25ee41621adc307063a)) (q (ReplayFast.packedGroup 6 0x3446d384491b4a4bcc6ce833326a50346676803700023664127845502ee0fb468f8d9d01fe0242038c03701a2347c0b98cd9000236640388da5067a34f412782d50d26192411540d1800236640388da5067a34f467682d51c2a4daa038c07119da04bc07d80011b3204f41278455012101c669e80011b32115c1e683e307ce369c6ce8333043a1a6c323824f03260a9406889311b4100de69e80ad19da00046cc8457006e369419e844905aa369c34886990d3618cc9b593e11a3e03ec8888133079a08746ce403799da00046cc824f08aa04ac09883e701f602446ce4001806e04c4095800102d636a2000c03702620f340388ced00760a3c6c280011b42039422c845708aa07ac1a1853f04d612d46d286f9088e1a6c6d3831f10c63672038c037000236841478d8508ae1154098812b00e21adc0b58da903d60d0c29f84b482d732b40b54071806e04ac0988cad00e236a40b5c3c127ba099c2d9861c80e31b1c01b8131079a33b401d828f1b0a00046d080e5049e07ac1a1826b08163692036c1a9271d00de1478d8500023684072824f006e01b40b2817302ea05dc69e8cd91b2e369c267823922be0c32036c0371b4a0a3c6c280011b4203941278d1f00da369c0b68181030634f466c8d97089a457c377406d8002368401b8da506820a3c6c280e5049e32b422380711b3a0d1c17b806d02d605a46cb8cd904720dec18686230c4e1b1435c83a10a7e102c6d483cd0656122c22e406d80e236740008da1006e3694223828f1a7a36841a08d8501ca093c0cc864b0d8a01b420540718002368401b8da5088e0d041278459279a0f3c97a403780e2347c01b8cec80e300046d0828f1b0a11649b4810b121e235c0b98da725e6365c1e68cd91b3a08e49cf92a9008100de1a880370112021466c851d197d00de07f80711a7a00ec0008da1049e116c22c803719b206046d382a50c8e17dc027813d9682367201bc0011b420a3c6c2824f006e162c6d381831b2d01c60008da1051e361422d845908ae05940b5816d02d2347c6cb8da719b2095411c80490112367418692f30c4203ec0e985f8800300041e48da480030d3c17a81d3000201c205dc449015901c602a90e301e2058a000c0011b520d141478d8503d60bd469e80e1069e06bc6ce82f7253e369c02a80ed19b2012409e400185ea34f41478d85195a01c40008d75017636740e981af03ce359424683f908b9074e01d8cec835f013c070824f225a19346528cec81770bdc2449283035d00060f1800080e30a3c6c282f51a7a03841278cad00e20cdc6ce82f7253e12249418da7089206bc6ba80bb03a506be9c7848f035e469c13741d388b6115c0e98235046e365c0bf8cd880030384127845b08ae000466c818102fe369c6cb8449046a074c05dc66303310006026845b08ae08dc0e986510cc217fc311800101750bd61a7879881ef45d46ce4043869e03dc02142e588b2115421942d588b2115418542a581c60ca2135c3e71b3a013c127826b06724e5a147c2eb1b5909ae22c8457079a0f9c6ce8339063d08b622c845506161504198822d1b39093e1278d3d027633b20b2c16521c5093e1768dac848309041d141d1859a03ca090c0e306ee0012046c4d7024101e621480ac804b0a9403c808d16ea16c401285390be648741ba8b651722108c2c9828f1ab5023601285f300f202345bc82db12fd023603c808d16e62dec5b0922521ea093a046c2db0b6225dc90e8423130225cc5f4870d049d01e603c8375004a01e42f98b6d08560b1c8d98b8680f300942f982d10b2601e40468b650dfe2e02046c59f0a1a100c912825909f61cdc5b584a50c0606fca1e844e804b00940e8808d17122d8c5c082598b26100c12c41d1811a009413582d503a22d9216ac5930dfe0092135c26b172902365b68b87004a0f341ba8653037e16bc2f493b1087d00968db8b7d004a46dc5bd4025845e0b448db91bd22862dd421181bf16e648943969117004a0d8439b86030e6a1ac428685c116c213341c48525283610242298383011a4ffa163c5930aa50a965c48b95175a09ac5be82db13050a3e28186d705aa163ca0b426b897621d45b742658d5e1c4212cc42b0d7d02c654d80b115222a542018259153a164c54686bf151d098654f8a9b153a164c54a80b115222b145494259952a02c4548842b151d02c60588a9c849f164c3dc870f0f2e0bf2058ca95152602c4546824f07fe143439a86a707722a3c42c84fe849f133454740b1953648945464077805a00a40588076849b113442a423ba41e0d5c9fd41f5811a07dc0fa85fc840717cc90741bd893e436a0c3c44d088e09b20c2c5930499055e22a85072249055609f925e802b00541014127802a0d62090c01502ad047600a82e4820f00544084105802a20ca080c01502a903ce00a8462818f0054152409d802a12fa04ac01504b1022e00a812680ff005426e407d802a1e3a03bc0150f1501d600a913280e700543c1406f802a1dd2034c01501e5015e00a8770806b005401a4055802a01fa029c11d2035014608e901c808f011c825844d2089011e2249042804f3d0c789844d1e7d0096988841f06c20b62011cf9104763e32010c53104dd007e16f93b2802b21e400a8069003e246c0118021004a009c3b78adb0a52015200fc053018e014403980570a3e) (ReplayFast.packedGroup 6 0xfd206cc0fb04464b440b3817903fa519414582af00f616d42c085cb0bb2054c39e84670382036203dc28b24064afc24b80fd0b661cf492a807b093103f60dd81b9093103ee0b382cd28ae485207bc18b015900862e4802080af104c02b40e985be1eb2023c0471f5229dc7d540e781ce301c2128bf881cf10ac2138c3081cb17d400240e18b6a0ea206fc2bf04fe169c24340db8d664fe206cc2ff006903463a884aa818f171c33240bf8a6a06c205ec5310405000e2c4800281770a9c06340918b121102042c02905ad01f6275895b05822512036c313013a519a034c30f09d5012e189886080870674056403b976617d2007c24320e9001601d800f0036001403e8689009639bc0b780428097006c81d80051e5601f41e9902f0076036406b9035201e0d240344043a51e00ec6d88e3101be0374070403b800a3cac76880fd026a04640028f2b00963b4401d8135003640ec0369035068218bc896807d07a640bc1e6804309e60ba403381eb03c640fc85a8fe880db00147958ed101fa04d4036937d1f4101b6036902f06924be2036c01b2076001479583d300f9010e03e801b207600147958ed101fa04d402583cd07a640bc08c862f00da4d0c021406d800a3cac00d903b07a640bc0428fa105d2019c0f181eb03ce3fa481f806d1fb102160028f2b26ea3b4200dc0051e56006c81e8ed124d20f341ea902f00f70d2c20a401b80f6057400d407b812240d47688f6100f63e84071912080f7024481a83ff1ec200147958ed101fa04d408c926b0c52187c31f807b02de05c4737902b011202ec15e87ae80f73d8421180ad000a3cac76880fd026a0464314863f24d2063c0b084511c621b7403d808522020d9c3828148817703649a0401b812240d40028f2b1da23e84071801a81230d54768800507e63caa03eced1000a49a47954043a2ea40b2007c0bb1f4100160748fa10176010c06d81931da2192431586470c3e010c002807d01d23e84978936b001e3d8405e877b1cdd010e00280e91f42024481e844b089240d451d903a800b010c8168005206a024481e80e91f42034481d844901c61822002c0d1207603a47d0813f079a024481e8449008640b419e840b0d8a192c002902f0fae08ac737404381d23e84068903b027e024481e8449079a010c81a834108161b1432580e91f4204fc04882a52079010e002902f05ee03a47d080d1207604fc048903d08921f5c73780430c8e08aa021c091207a03a47d080d1207611240568e6f01aa001481783f1079a01f430f868b24ee02fc21c8f61045e17540ba81010cad00160748fa101a240ec048903d08920dd40729035079a034481d833700fa03a47d0813f012240f4224840b0d821a6c18d82f305ce40b419086c70086039c00240438952010c81f80670c26079c7ec40e5879a01f4068903b066e03a47d0813f012240f4224840b0d821a6c190847f05ce40b4363869f01c604841d084a70a76420c81f40d181a2036e07480f71f4103461f3902f079a01f41e48ed1205a0b9c98e869c8177036c0688e3080fb3b440748fa101ca01f47b080ff01760a4c81a40bb9da2039c978407d91ae03a47d08091207a01f407d80bb207503ee048903d07ce40bc1bb837d01f640d203ec07d01cb03a47d08091207a112c22490352076039407dc7a91cdd01f61e680e91f42042c81d807d01f640d203eced101d23e84073885525e20d1407f903f1ec201f439d410b9da203a47d08091207a0f9c072902f1cde0ddc0b990351ec25094073c0db01aa38c40738e6e81f7038c09f83411f4903a607d810b012203a4099815d1ec104ce81d8ed1079a40d41a0903d088e42da085c0f501d21fac1d240fb81f60d543cc40fb82ca3d8407483e7205e0f3481a80fb02d239bc46183c9205903ee04880e907ce0594095810d05c240f4817903506ee40ac1cb82ab02460c8c4d582bf12e503a60ce813081cb024481e837d168240ba070d0350482403a048c09102da0392048cfa10122038481d9351107a3d8481580e9027e39bc04493ff045e08f49e48fe881c34da47b08fa101c2448476840f782763b42074c18128bd02466d883ef01220f8c81d83ed205e0cdc7d0813f079a03846d88177030606047b0902b1cde215404484f30746162c22f900e81233b441f1903b07da40bc19b804f1f4204fc1e680e101ca05dc0c181811ec240ac737854b10aa03fc2c584f3201e010c03e902d207e024407484af253903966d883ee81c3036c06a8e31273239ba068c0e101aa403c31c8e6e80f70a1c32f4071821605cc095403f87d20daa01bc03303d100060008d0b19da03f401b8da5007e01ec31b80011a161a846764037806e0f246cc403f806e36640008d0b079a0f4c07b4037807e369422a8459006e10ca01fcced007e36841aa800107e6342a01fc03708b2115419d40378d3218cc0008d0b274e33b2000cced006e059468f80011b3200fc22d845901fe03440b48cd9009202242fb869100e1034601b81651a3e03fc0008d99049e115c09883cd01a21a741968d9d07ce369472e82e481a300046cc869300e30b941168da4806f00046cc803f08b6116469e803719da01c46d3818102ee336468f804901aa022407f85f7054501c606880711a7a112c2248da114763692068c071006e34f40008d9908b2115c22a83cd0252)))) (q (q (q (ReplayFast.packedGroup 6 0x26942f980bc82eb0b4429c80f282d717540b58299105105ae4af89a912e646bc88789a70e7e164c30089a92456483449987c71341051636a8739075904e687c909681c74254129401f887e007c221408381c606443249157010605142b94027804e04e47e28ea91c3a398c9d386290c5e187c30c9381028b0e249d14139804e04e42f3937f0c1504ce1ba80a907ae038457488671665028605081628243085c2de411ba432071495e831103fe025206bc0d7189a04840998b7b16321d1c396811a824304cc5bd8c4b0566048206bcc3306ea05142f989110242312c0998b7b115a22a4159926f0e6a1cb439b86b10dae445c30180d717f505166258c3302662dec4da82d317f6450c1b18c450242143c159879b0e5a49ba099d08f136904862a9814514962c640b582d9189604846218597007e2dec8dc87350dd64fd455d867b189a04cc05e416b989605ac52541459496312c0a2816b8be60dd4626807f1886165c16c81cb17f5051652582770a2a44ac2b084110ac60714297846f0c3a01ca090c277247207142aa81488237312c08d8c4300fe292c159926e823748346254107897205aa079c1750be6034e08385af01e6041c2a9800b12d225fc2d0827f0aa6278c2c9897f134a1f04211847f015a10fc4df83cd06c6034c4c99225099a2fa428687350e5a065420384090d5a1b7435391170aea0ecc2299097083e48fc86781450c8e4ffc34d831f0701041e08d85b101e616c42a985c900160dac4b489e3134a26fc4ed897f0506164c09082b3127a041c1cc81db0dca254a090c9db13c625a410f855f12a624f40ed86e4823702b408d8151087e17c208dc55302ee164c2e0811b12d226944df89db136625fc13f81208237046c4d8870f1335046e0bc811b134505e620185010b2615948f189bc82ef0a5c4db89df1352322c4cb41758bde17ac2d8843e82a3160c16682ab0b0216c40ba92ed210a13e41048151006a05dc1e58311251105de8ca841482eb0b3490a4171859a432c2f9803f00f61f820b7c2650c0905b60598b8e82cb05945af8b4d16ba05bc5aa807f142e143c0b64115850a04520b7cb5d0a0e2d340b28b5f02db44145a8416b8a5e144ca338479257e45dca50416592e2014e5a88b5d00a60b645a68b5316b60ec412986cf0d7a061481884910f2d014e21d86cd16ba2d6c2c98b590a022d3402982d9076210c486e405396ba164c16d80b100a62d4a0b0d1ef0f3d05760d0812700e6068403a415598e200140aa815d14b60acc5c58669138905760ae800b18d50576638851504ee2f4c637850d0b262c9c0a485cd0b4201fc0da873318be06dc1ec81bd18c90556002815518e2057c0058c6b02ba296c5c7870704ee43bc0da849f0dd2071462f415d98e20acc00e8b8a82ab06744e24153a7b2502415682ab09e2082414482c481cf039c62984ef187105269e08223225651c41ab8080827b0c94446413ba41a524c62040cd805600bc06640bb941604f40a4813b017624b20a4ca09142a28145099107140504f60058a0e8277282450384251406284c8da8a1080a7524c39a86d70d621404213838f21ba1c942ba861680a32a2c3be8b3e8047008c028844900a5009628881bf0212009209ac4550a9903d60128b52817b14c49fd80bd047601540598707038a03d42d784c481eb145429885c9291202041ee80f502c504ce169819d228651ac1788a731422096c36141218762167c22b857b09210466a5392c903aa1e7a085d1e9194d009601280b0820f24f403f89d281ff428c25e805481133d94822903305363bbc0b180ff020e18fc0a38089251e39da083cf651f823bbc09d86290cbd01460288f908203006404c406b8aea15dc03540fba37e109436540e194ca0dd4505801914310356276949a815302c41af8ad081332ce404c896701522c5c0058b35017710ec366409981322cea054cb3716722ca457c8259160d02665838b1f220e2be2049c51120f902360368054803b01ec0468099050200fc3f082af0ac612cc3e385150cee44ac0b392050a5e187404984c5003a0d340454099807e023404c828100f6158c146872b00e5026601f807b0fc20b34865408d80f60f94140803f0fc20abc8658055059251e48f6407b85020a342568107013101ce05483ca807f00fc2a885550502011417190cb24624bb41048281051a054401bc037006900fe8478281007e482c86592ed1fae13a4a448055069e4d24146403f85924634039807b088a00fc170842d1cfe3f3c7b480d522423bea01fc2c900e601ec01f828102be0a3442485e301520f2c07091750e56528a03dc073059a45b415492e90be63f5c2c084f900aa159c046843e80e701cc2d8916c80e701cc8b1807321960a0415783cd21c64b84080407380e60b840fe8073054e08249dd816280e7423c91890e3040e0824039803f02a200d422183f505ee0f2a01bc037269100fe1aa8281051a0154078811d211e172c95b8415079a0ad401f846701f601ec08084f90412081c08580bb006a0544918410b806e0bfa080d0cb05c6062477d92691e8d03f695c91e481af14041b1851f084e0bf41c7825f1a820e0c1bf844f08a607ac06b833902a903ee1dc83e081b31ccc3a091fc80f703ec03d80a9075101ee11192d102ce07f4a3280fb05164214157807b121e16d406c81b90792) (ReplayFast.packedGroup 6 0x31a416982cf194e2b7c5a1852b22c21d0c0148c950f0a2faa014c02500420b4c6538b43004e0aec1678adf0a5645843a18ba9190e31a43e986d303ee2faca5485750f8a144403f8a78804300a456f89e31222009401380211686042c9e98309087631dc64f40178876005a014c9e31222009401082db0215009e6348c87084e3092012d08f13c500866248c25190e2444634868710e9005e00b815f0b6217c43e081670f46104c0374017802e062c0b187c10c6205f4a1a40178f5a03cc00585390f8202b400b801b82a2487a00bc95313b625a437381cf03ba0f0c7f5400f8b36169406b400d8be64eca001c2eb04f20b7c02a8003023a0d3c0154003801a09dc13c805500da009c02b80030f4a049c0074003800604bc0179288801f09cc42494a309ce086c056837505d201ec13c82df00aa09dc139825b289e108c21e91790042160c27e828d2796058c0a0802501ea27cc5678abf03b22a92006c2e900f6009c02b82df04f2049c3d282731092528c02a835100da0cc413b801b22f203a42c1828d25124f2c0b18039001e027c0bd80170bce00a4006802d00623934020803d1d650106704825d010500f67448ef11c0a04dc0f2886e80633a647538e9f23261482016c5e70ce200b49d386290c3e00c47be8e5900823dea018c57d007900b678681031e16201c727400d801a19c40168031007b413c78381e500c900c615e823d24d6393a016cf791e060af4935400d805a393475b823d209e3a1c0f2800c8053014c0588029037d00b674e8e99047a391a014c5e70c363fc42078117041a19c40f28f82803709e409387a504e62124a51807b003606fc2e9843d07f9006e00d827704e60b7c17480291f5e3b6407c90488053034415987be804f0ba4139884905be09dc13c805500da01ec015830100ea0d1c01494a302b613cc0778423004e09ec06887bf01460e742c982b30b9a09840df872d0a4e0ae483985d71739009e17482df04ee09e402a802b005203bc036807b22f24ecc2c1828d25124f2c0178163025e027c0bd802680571cf49d2807280530b7c1ba8273109209e402a806d00f609dc1808075068e0f1c10d84e7294600a413e8583274a03844008133094202a41eb86a30b2e06fc17d8c8280530b7c1ba82e900f609e402a806d04ee09cc12d828d251206d49e5802b02c6050404f80cb00520f84250933907ad00a60c68423087a008427e8029004b00b401886d10daa1a0c01e870300a6009450c403d81762cac0848af68063438420e82d8805b2e0458e86c318a100a65679339159100464a18587003d003e9b48162801b012409b87f7225e192419f862b274e3b4a004c06900f9001e00383ff005a0024007928f00b2017c038812b0262033c018802f00520434124824b03b603249c482b10f8216cc07690a901124e340068123004611340c38e191e9e0044267400d9b6e0212003c02d0012003c9478059009e033c11780071b9a044482e400780b2001c02f8b41204238fc3ef9036801300b402c800d018a013c0048cfd1dce00f485181a909260c9c3cf804c807b026c006822f00b601740308ead007a083c766404d80b204bc018832f09261172004c04d0012016c02e937c813700b402c800d048601340b9805b1eb64484762404d80b205a40278fb916823f1c016800d04863e44061822f0012016c02f876b0ec60d2413682690cda18b43478ea4801b01640b9817f1b02003401681dd0f824afc003805b00ba06443249157009a38447b18f53014e05c410893d9114a3d6a026c05b00ba0644323863f0012001c0a3829902e238cc7ed81212051003602c8169005a013c7dc804d01d60032026c059005a05a40bf8fab1b0238640b98f9103ba4afc3e08f7102e20844849877f0f6a0b0c05d402d80b200b4026816924d901360268f7f005a013c7f9805902ee46340968ff7079a0f9c04d8ffc82ef01340168d811c4a013c7f9805900b601740b9817f1eae3fac0bb8191053219248ab81710f821f5c86a8ff706d23fba04dc05b00c20932016c04d005a01640bf8feb02d23dfc0b98182805b013c0268ff3251e38940bc8181271200b404d82e91fc6094489192a70a6e12249d68fef20023fdc29f8226830301347bf81791fd606040c1cf5702ee0a6c7f34181809a4a3c712822f000e017c89a8fe323c2084c7f34179809a09147f1928f1c4a01640bc90e31ead05e6117805f287e084c0268fe682ef016c02e8641219905c63dd81710fda0b0440b41718f760b0c15e884a803f007c4f5406580ca083474e40bf807e007417487e105c2432a04bc2b307ed007e00f800b13c5007e00f843f012d007e05689c302e2260c04b816b12da16c49d282bb21ee255c0fb852d0772279c2d085f3003e0d8c21185c50a6202f44a081770cfe07340bc89d708aa142c37b90790d661bc49f589df017e0c5c268899682f307dc28987170aba277c24f8469042a08fa0bbc9570a5a1bd483789d70a261c5c2ae89df280e121204bc0ad13ce025c2018176812f279c0b88983138602b44b6827f012e275c33a89b7026a265a04bc675136e144c4e180ad0a620f3421285f301d241ac04b855c82ef19d44db416b801626940bb817102d505de0bb816b82d626aa0bbc1751296257c4d4817702f2164c4d3417992e6087c4d4417792e626a415989330016)) (q (ReplayFast.packedGroup 6 0x27a42c9880d12de09fc2e0926500021cd4399872d0e6e1844353868d0c060ebc01581410832105c07383ff07962664180850d06da0dcc1c380a501d205740b1402b803e008400689c513d24994396896f04fe427488b8189245d00a614c800d0016000c010801f000a0044029920500ee00a4a45808f14c6276424f928c8053000c033895905ba075c1c98ba305e10036005801f0056010400685af011200c401480bd000a0acc49540318056002c0068041000601bc00f897b017a24bc0028067041e1ba499c849f06025054463803101460d240408760805307dc015800b001a0104001806f003e02f4002839d05661b6c22a816b126a1f6c906400d80160104015801f007a01b48db816b084600344aa89c10ad602f449f400d801600f400682bb008200a4015801f0b2600e40df827f044202f449d4039801600a4020803d236e05ac006801f0b2602b4001806700da108c2d0804f129200ac1cc81650576000c020805904fe08840428039093e48ca027c52508ae164c2e0850d244a0d7435f87350e661b6420384090d4e1ac434687b3212e13448ce80dd009e08cc5c1403d8052002c01580ad003e17040b58175007a03bc286922506ba096439a897513621fec4a640ef82d605d401e82d9003e164c02c80410006100c4c88949090615144c786f5009a1c9c3c68038807b035c4ee85ab02de2652014c0ad007a2584014816a807b002c0158041003e01b48db816b084625144b1856b017a02ea014c01f12d609644ae4021805206940108029034a007c2ea82990566080403f880d00f200f44b580990b26141c91d829b0a2d00f600f80190dc6021c4ea4029805225dc4b189c1003e0b244a7910f0e7e1804912898a805302b400f8079005200f44c08c7f12e900f600f85d5101a0b2401e814124764a1c2c989e0807b002c01f8281000648c415782e301dd00a62ea880d003e00a401e93e72416050415d9286807b002c2ea880d09b600f4881816a807b00fc16482810006007c2ea923b028248c415782bb01c60edc24f850f107224aa014c01f001600a4497850f220a05aa014c003003e046c4bd8507220a25ca010c03d003f00a44cb801f12da0b244ab82c3022a250400f89c32346008208ac01f12da0b244ab82c30b4e514c39f910103fa05ac00f80ad085e0a04157814121c2270a05fc50d0b9d005e05f8016801b003400b40038006005a083c107002d044e0a480168223044c00b410d8c2a005a085c16d002d02f605e8016803b007400b41098286005a07fc0ff002d00fe01f8016811b023400b4105905e005a081d123002d03e6a33801681eb197400b40f3820a005a077c7e1002d03aea32801681d32ecc00b40e78f2a005a04ec09d002d0396327801681c717ec00b40d3a28a005a067c385002d0326a388016815702ac00b40b18936005a054c3e5002d029e51880168147077c00b409f8462005a04dd49f002d023e04780168127494400b4089a1ee005a042c6e1002d020e55e801680fb296400b407ba2ee005a038d4af002d01be38b801680db4b1400b406b8e0e005a034c4b9002d019625e801680c3155c00b405f8aaa005a02ec547002d016e299801680b314c400b40578a5e005a029c515002d01362898016808317cc00b40398aba005a018c563002d00be2b7806a805b171c0d540298962007a013c3bf027900961de811480430d8429585dd0e7e440420d85750ae2024a00dc75505021c2a00bc025005e00a421d801700360084488859305a60c2401682db004e29045858b6b18ba2aca013c0211222164c16d8027006227e456c855f016100c60168027004200c401c85cf0e6a1cb484e81cd1722183c50f40398876008410c83ff0072297c1598b908073009c0108427099a15ac5194031804e008459687b10175005e0178029002e0092014c02f0052423c1ff80211222164c23e80310b7600842c980270e421a34300922517da10a406c40319222166c91e8b44805300bc847802f00620e8c0ce80288063244423e80210b26009c21180390b3606cc91d850d0e9e039414d80308073309c010802700e60c045f6847b0a1a0db435286a7222e1cd40714031804e066c010402f815a0f0c0108027015a00c4017803913ca00f61d3816a807300e4015897e8073008401385d10e5a445c39a81450d0600e40b582530aea00f44a9853901a500f601380210e9614344c9403985a225a40e689528063008401380ad004a00bc01c87350e5a445c01889e513261434870913f028215d401e897f053a1f1428c80d305a2254c91f816a807b0b348e982cd01a500e601091b9132500c60108027222e41cc87f87e72272050414d82bb13b6054c4bf4025804a26cc0568021004e109448891b5132500b691b8020804b039c0168911033a00842c98027006200940a08039236a35045dc403980422fe40b180a505b2143409c91b8806300842c986cf0da61a3439b922b035a292403f813a805f18f4010402d804e2f5c61c83b101ce44fc369873700420b1c8dc402b82a20742013c02118a6009c6188911180e09645e64027937e423c0108b850346009c1598a55137e005e169819d002d009e0d180270e5a42741ca83ba805324442fa80ef08f9009e010927f1799006e169814f0035009620f841d06c62fe2010c9e300420aec0128ba9004e) (ReplayFast.packedGroup 6 0x4e018800b0006004c029811700b2142405f8595000200b411280eb036a029402280a1094611ac37686a9212e0242022c00b0216026c02a4031801601640638013003e02b413f85c7017e0004016811703da07e40fd80bd02921a8c05080b101220c5c296838906ba053c06d837e805b00c400040138016045c05f8085018e000c000804f015a09fc02c8079026a0d8405a8009033a004c17880a7057602f442486a30142015c2d9849d0122011418b852d0125004e005804f015a02140638117017e000402c8079001209fc09a80b506c2000c28582e300260a349ee8583050603f40a880a10c62128c15c802d060202f4039805b04e203a40cb893082a3002c0018057013601ec24a805502c2075a07ec595018e168424f80fd060201cc1ff86df0121004e0058117017e0004063804f015a09fc03c8059026a02d40da90c30516071c0db80330142015c04d85b300f64b7c24e831500be004c1ef8072829f109c03c409381261bda0a4c01101a100be2b4802e828f0b0457341458e2a06fa0a1ca57220e290a080c101173502765218c2905662db2036c09d01f100c6018806c808b00c40224029806200a209ec0310ba504ee018815480a300c40284073806201ca01dc031007504e60188228824b00c4092413780620faa099c0310e5104c601887e4825f00c41c540d180620342096c03109ed04ae018827a824700c43df41218062468208ec0311449045e0188c9a822b00c45ff411180622c42087c031184104160188ab881f700c45b840f780622b8a07ac031193103c60188c2a81df00c45d740e7806231ba070c0310879037e0188b8a81bb00c456340cd80622c9a064c0311819031e0188b4a817f00c465440bd80622b9205ac031189d02b60188bb0814300c46504091806230b2042c03114fd01e60188c7080df00c453e405d80622912025c03114b5010e0188a4e808300c45ce403f8062306a01bc03118bd00d612c80588037295c14f8b86802f016c00181f9019203d40859488800300c40048001015a141c2cb801700360dd48478b970052173439690730179005e00d8b81003e006c5c0800b0002119400b401b8532006c01f8374803701640048031006e01040058035003630fc0008c8f0b2e019456881f71ab600c40008c8f0a0e1154066401b8062000401a8c8f0b2e006c13f91a108aa16b41d887190e6646e402c40378062000401a8c8f0b2e29941598037187e1bcc8e28058806f00c401a82990036299401b81230ab6010c15d8c8f056607cc00085070b2e09fc1508141286a03da01bc031006a323c15981f30002006c13f8246806b02d400dcb31006a016400d8b1c806b00c4599401ba20e2c12000c03106ea0004250801f0016005e00d8016800300c405683750b26002c03f8003009e0384000850f006a001403782b3037e00dc018800b014e021488640378246443201ac03106ea002c02780010b3601fc070850f0b260b8c17680350386012c0a08037029600fc03c923a807f00c401f8b80806f166c026859324561ccc34685b9093e00dc0a68008809700c4005808d009e000c03f943502c603dc07884230106145c0828800806b002c026807f0222033c14693dd00ba0c442c48283006a02440504001806201fc5328b3306ea164c5cb82b3000200fc0258c3f0762031c087404b80620dd45cb8009033a01fc53282b3166609fc2c9804b0ab6016405f82210e5a0aec400909d230a01540a080c301ed033630b8c14817b2e845b240ad8062013c1eb837481271acc268408f8e5e4892044c5c102ad021e0c68008810b0044400406d989e01b42018ca880db01646168389189e016407d8c7080b301b402c803117e501b603680318012002c0ce82d3006101b6005800900da423c0b2406d80b201b413f8b0080db0164004819d17e2164c5ee829900062c045e9806d00fe28e4159853d012e08840f08141057611dc16c8163009650d40408083020901b602c8bd30b42164c5f286bb241a0ec439982d90d1a01b455591d70b7216ec5f3849f07fe4b240dc807280db483439a850708aa01643a58bbe80cb000c16780ab03f203cc08140598012423c02c806515ee059457e859b0b2601b426982b30a1e130c579406d80ca2bf457b80850e3e41cc036408580b2019457e85930b361754042849f0b6e0ffc03f807301320c040d3408580ca2bf402c8af724720264043806d89b22bca032c16500320afc2d3805900160dd400180df056628d408d8be10b2e141c922842f177501662ea854f009f423c004404587d6234c2138c2c808300cc066403f8bc23162007c00f28f9004615d8011246100f606180d48073019402a403180060104178402b85de4c2a014c59b0b422bc2010c19d0011007e9f680088023053c004400d8176288c00c8a7a80130084006800b001226144068021002e007c4f48593007e0a040018755008a038c4a1849f193a48aa004c021001a25bc00f829904fe27a42c9801112b200244e28221128601fc4ec84550a0e483439a874b02d500460068021001600a400f89e90b2625bc13f80030022014c4a180970442050415d92fb06061832008c01f004200344e28299001600a4001802b002201fc0fc8225012627644cc81b5014a141c0f883610dd21cd424f86a706e200ea015c0ad003e008400689c50016))) (q (q (ReplayFast.packedGroup 6 0xe248ce84d1210e18ec05c8337027e064432491570d261fcc185836e801b003400940198002004c214908f00b2006400d8722803300040098429033a1d0c39f86a7220243840a08163014a007453d80191445007600980010a22425c39140198026000439f9101295215d43a18019017607cc34087228037004c29486ab0bae169c5a340158022423c09b401180220054064800b002a00440ce80030036014c00f811b240a01dc02c80650a1a0084396909d022203ec0978703003a050402b82c502520092010d20d244a03d200ec1f706c21cd439686a700a24274381814102c60294059837300aa0c04430401b802a0044847805902720d8408880f100ba03ec13f8593244a025c39a81410d4e067402c800502c650d4052837306021f3c0394015802a00042138059099a0e241ff807306020db435286a7222e1cd45ec9136802b002c00a801100060374296801b0096007c06f81f7023600dc02c835d0111006e00880dd0022039c2c980cd211e037c159821e802b00440ce80010592005c00a80df01ce012c066827f0b26143c159853d01261cd43538059283e425a00bc00b059e014c03880ab14c606a407940158016000421382cf000600741dc8005002e026c2d9805500b2030c2668be916ee4f1406a83ff0ce6072496f801504ce01cc13e82850622009c08c811f005a0a5404c40178002016426683ff0016016c1678003032e00741dc80730c6201d417c808d04e200ac07440118016005c02c801b00220aec0018021009a11e407c8301011a0a2c0188079007a4b7a018c00111a614342d1803911a200c44e684fe807343c488391390289008600b800b00020164010801b00220aec0ce800311a600e42c9859b060a049484090f121c2051c0a08131286a058c00e93bb021900e6008805f0b2e01b48838044802f002c02c80210036004415d83b9000a000c24f8017007e16cc01c80490eba030c06a8267005a017e04c82bf17310126000830500c2018c5b34039801600e201fc017098a4c4c1a98072802f002c002805f0042006c15d819d011a00fc0cf816300b2006c0a080110002234c0958305002e049201fc00b011a01a40ce80af0606057c15b80730c3a0c4404a40218016006c001805300220004902806500b2075c09585930b364894399872d0d1a41cc060849f00f6234c2ac401b8016001401082cf0036014c91480710156298c07f803b0fd6020200dc0210592000401f88d100b251fc182801b0e7d00fe01f800080430004010803f8e9e0162010c0210e7e180484780590016000c91281f10106046c62d402180021f9c000947f18121c6c556401d8016081406280d2802f166c2c9923a800b002c001802105e201240488017000a0aec930873f0c02489402c40058016007400b80910042000c024800105e2001415d82b3007e1cfc300805903e2050c3a7807f04e900fea3f86e3161900760058017003a00fc5b680210006012400082f1057651fc39f860100ce28842879105170d019e0058003022648340e28b98807f0214004401d80920084048801700b2002c001850d0f0e145a00bc00b0122008402480010142164c00e801701f601648dc86bf0e6e0ffc354850d09fe0c040394017800a0284048804900020acc00b805d00b2164c28691b904b21afc39a804307fe1a9c438919a802f002c02480a10b26000c0008053022601640da81c523721ccc34683ab002e045401f91d70dd2043c24f807c802f002c02480a10b26000402c91b90e6a1a9c2868003002e014c90281d700ce024435f8389212e102404788e714a2078c75b40a1801203c402480e706c6002c04280ef0006001405382b301ee01bc29681f7022602240e280f48123024400240938282012c04b80de81230004048842f0852002404288d081230244000842702750246024809100ba0acc02780fa8123002c02480f10b26000c00f801701f604140898059022207148dc827f0b4200fc39681250d76427420b87028093002400580130002067404291990122029c39181490fa61b4c354804900e60c0400080590712438426a836e8093002c0ce808500020244009872306c6029c0a487d30d661b4c09991f5000646642e183ff01520154972841b00b205042b88575076a0ecc8ce857902c6177c024891d01661d0c0fa940b14f5024609b80858016067400182cb05e1020e5c38a5710ce2b0a030c593016e41da016c49f005a0184027808301be039c02580cd0566168441691868107000490687330d1a127c0d3830100e60ffc02c8159099a03c2030c02d0b2e127c146828100b2018403680638b2e0304031872080db2e1c52b82fb164501862cb849f2372441c399868d000210a45bb85b9008b050c5b682fb161900c62948523180900b6005806100be127c04f81a7060202cc09380728027048402280c7017e1684016808500260164288803100da02f40a480790142115c0e7852709be013c0568679052101e6005810680db002c016808500b21444001801300da0c0405880a101060244049885b0002058c0a7814109fe01e486f90e080db002c009802d019e028c001806d0012030c9e240b180b200c401680850a220484022809128321a94016808500b2144427f80008127002c0d0808c808b00b404281ef03e602f416480ac80630d74048402d80fe) (ReplayFast.packedGroup 4 0x7140968099057a0b0c020400d8016014c038810901fe298a000c00b033a000c02780070022021c029800100ee003c0068046801f00440028257024e1ea401d80ca800f002c008800500060bb4043800704ae049c20a87a90f4a038c0728351286a513408191c3029a052c04580331209001e0038011000a0bb4043800d81da01541a78072800f002c00282ed0022000402384cf0006008c006800f000e048c6c082b3042604f444b400f800a0bb40088086800f002c117800505da00042678003004600340238007066201540618008801b00440008013001a10dc391800f042a084c3a186a7212e0162003c0110002001c04e80d7002a03bc2608b86802b0acc05d82bf00dd001e0058003000a0bb400080230022001c15980bb057e017401a8042800f002c2c9800505da00440018001005204f41318007002a1c84346860101b248ac08e40158016004400085bb0b720eac20481eb104a471a008c0090022005400c801f002e0344099801b0042004c000842924a61d0c3e986d3003e00bc00e92e50e45007600980590e020ecc00987010f0a0ed4422801c8043004c0808c96803b004c29585090f0a1f1442081f48037004c0008429003e005c06887d30d661aa430186d300b21c0487083b300b2119400f820b002604cc391852b0002)) (q (ReplayFast.packedGroup 1 0x400880e080030024005804f000e067400880530006021c03b800f0002004c91480ab001a216c03940138016014c001807702924ef46c0809f00d6) (ReplayFast.packedGroup 0 0x417180048003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26680 : (runProg 6 (evenMask 217) (s26680,get4 s26680 0) p26680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h90 h92 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u106 (R u90 (R u78 Z485 78) 90) 106)
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u90 Z1421 90) 92) 96)
  have u84 := (R u96 (R u92 (R u90 Z1431 90) 92) 96)
  have u76 := (R u96 (R u92 (R u90 Z1432 90) 92) 96)
  have u124 := (R u96 (R u92 (R u90 Z1433 90) 92) 96)
  have u94 := (R u96 (R u90 (R u78 Z1538 78) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have good : Claims4 f s26680 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4346 u91 91),Z7630,(R u1 Z4 1)⟩,⟨(R u117 Z1062 117),(R Z5088 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2247,(R (R (R Z5725 u103 103) u109 109) u112 112),Z2247,Z2247⟩,⟨Z3331,(R Z6740 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z175,(R Z4530 u103 103),Z175,Z175⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5211 u91 91) u103 103),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2623,(R (R Z5845 u112 112) u126 126),Z2623,Z2623⟩,⟨Z3595,(R Z7036 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z395 1),Z4696,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1712,(R (R Z5453 u91 91) u102 102),Z1712,Z1712⟩,⟨(R u53 Z2755 53),(R (R Z6166 u64 64) u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3803,(R Z7187 u64 64),Z3803,Z3803⟩⟩,⟨⟨Z749,(R (R Z4976 u15 15) u124 124),Z749,Z749⟩,⟨Z1999,(R (R Z5559 u109 109) u112 112),Z1999,Z1999⟩,⟨(R u121 Z2937 121),Z6442,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z4124,Z7421,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4379 u103 103),Z7679,(R u65 Z24 65)⟩,⟨Z1121,(R Z5112 u124 124),Z1121,Z1121⟩,⟨Z2321,(R Z5746 u103 103),Z2321,Z2321⟩,⟨Z3384,Z6803,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z219 65),Z4600,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1472,(R (R Z5247 u102 102) u103 103),Z1472,Z1472⟩,⟨Z2667,(R Z5868 u126 126),Z2667,Z2667⟩,⟨Z3649,(R Z7076 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4724 u124 124) u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1790,(R (R Z5484 u91 91) u109 109),Z1790,Z1790⟩,⟨(R u53 Z2810 53),Z6262,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3859,Z7233,Z3859,Z3859⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5006 u15 15) u103 103),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2055,(R Z5578 u124 124),Z2055,Z2055⟩,⟨(R u57 Z3003 57),(R Z6545 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨Z4170,(R (R Z7452 u64 64) u94 94),Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4413 u126 126),(R Z7781 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,(R Z5144 u103 103),Z1158,Z1158⟩,⟨(R (R Z2450 u109 109) u112 112),Z5803,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3443,Z6876,Z3443,Z3443⟩⟩,⟨⟨Z310,(R Z4636 u109 109),Z310,Z310⟩,⟨Z1568,(R Z5288 u109 109),Z1568,Z1568⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z5990 u94 94),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,⟨Z3725,(R Z7112 u74 74),Z3725,Z3725⟩⟩,⟨⟨Z599,(R (R Z4919 u15 15) u126 126),Z599,Z599⟩,⟨(R u4 Z1836 4),(R (R Z5503 u91 91) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2880 u64 64),Z6313,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3883,Z7285,Z3883,Z3883⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5033 u15 15) u109 109) u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u121 Z2125 121),(R Z5676 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6622,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,⟨Z4199,Z7476,Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4498 u102 102),(R Z7832 u64 64),(R u4 Z147 4)⟩,⟨Z1195,(R (R Z5175 u112 112) u124 124),Z1195,Z1195⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5829 u109 109) u124 124),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z6944,Z3501,Z3501⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4666 u112 112) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 (R u92 Z1638 92) 96),(R (R Z5310 u124 124) u126 126),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R u117 Z2737 117),(R Z6106 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3761,(R (R Z7151 u64 64) u74 74),Z3761,Z3761⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4957 u15 15) u91 91),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u53 Z1879 53),(R Z5533 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2909,Z6350,Z2909,Z2909⟩,⟨(R (R Z4090 u15 15) u109 109),(R (R Z7361 u64 64) u94 94),(R (R Z4090 u15 15) u109 109),(R (R Z4090 u15 15) u109 109)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5051 u15 15) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2221,(R (R Z5695 u102 102) u124 124),Z2221,Z2221⟩,⟨Z3243,(R Z6669 u64 64),Z3243,Z3243⟩,⟨(R Z4246 u126 126),(R Z7560 u64 64),(R Z4246 u126 126),(R Z4246 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4356 u91 91),(R Z7646 u94 94),(R u1 Z9 1)⟩,⟨(R u117 Z1069 117),(R (R Z5094 u91 91) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2261,(R (R (R Z5729 u103 103) u109 109) u124 124),Z2261,Z2261⟩,⟨Z3352,(R (R Z6747 u64 64) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z186 1),(R Z4539 u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),(R (R Z5220 u91 91) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2645,(R Z5849 u112 112),Z2645,Z2645⟩,⟨Z3603,(R Z7047 u74 74),Z3603,Z3603⟩⟩,⟨⟨(R u1 Z405 1),(R Z4701 u126 126),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1734 u42 42),(R (R Z5459 u91 91) u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2759 53),Z6186,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3823,Z7194,Z3823,Z3823⟩⟩,⟨⟨Z754,(R (R Z4993 u15 15) u102 102),Z754,Z754⟩,⟨Z2032,(R (R Z5564 u109 109) u126 126),Z2032,Z2032⟩,⟨(R u121 Z2941 121),Z6462,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4142 u102 102),Z7426,(R Z4142 u102 102),(R Z4142 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4390 u109 109),(R Z7738 u94 94),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R Z5129 u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2404,(R (R (R Z5750 u103 103) u124 124) u126 126),Z2404,Z2404⟩,⟨Z3412,Z6826,Z3412,Z3412⟩⟩,⟨⟨(R Z250 u14 14),(R Z4609 u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1495 u94 94),(R (R Z5256 u102 102) u126 126),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2675,(R (R Z5872 u124 124) u126 126),Z2675,Z2675⟩,⟨Z3677,(R (R Z7081 u64 64) u74 74),Z3677,Z3677⟩⟩,⟨⟨Z532,(R Z4732 u126 126),Z532,Z532⟩,⟨(R Z1814 u103 103),(R (R Z5488 u91 91) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2820 53),Z6284,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3866,(R Z7254 u94 94),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5010 u15 15) u103 103) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z5582 u126 126),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z3013 57),(R Z6561 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩,⟨(R Z4178 u124 124),Z7456,(R Z4178 u124 124),(R Z4178 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4418,(R Z7786 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1167,Z5161,Z1167,Z1167⟩,⟨Z2461,(R Z5812 u126 126),Z2461,Z2461⟩,⟨Z3470,(R Z6889 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4642 u109 109) u126 126),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u96 Z1581 96),(R Z5292 u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2718 u84 84) u124 124),Z6010,(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,⟨Z3732,(R (R Z7117 u64 64) u74 74),Z3732,Z3732⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4925 u15 15) u102 102),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u68 Z1851 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2892,Z6320,Z2892,Z2892⟩,⟨(R Z3898 u15 15),(R Z7292 u64 64),(R Z3898 u15 15),(R Z3898 u15 15)⟩⟩,⟨⟨Z917,(R (R Z5037 u15 15) u112 112),Z917,Z917⟩,⟨(R u110 (R u106 Z2173 106) 110),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6634,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,⟨(R Z4212 u103 103),Z7481,(R Z4212 u103 103),(R Z4212 u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4504 u102 102) u124 124),(R Z7842 u64 64),(R u4 Z153 4)⟩,⟨(R Z1207 u32 32),Z5179,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2581,(R (R Z5833 u109 109) u126 126),Z2581,Z2581⟩,⟨Z3540,(R Z6970 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z365 68),Z4678,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u92 Z1649 92) 96),(R (R Z5424 u91 91) u112 112),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R u117 Z2741 117),(R Z6118 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3778,(R Z7156 u74 74),Z3778,Z3778⟩⟩,⟨⟨Z736,(R (R Z4962 u15 15) u91 91),Z736,Z736⟩,⟨Z1931,(R Z5537 u103 103),Z1931,Z1931⟩,⟨(R u57 Z2916 57),Z6370,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z4104 u15 15),(R Z7396 u64 64),(R Z4104 u15 15),(R Z4104 u15 15)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5055 u15 15) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2225,(R (R Z5702 u102 102) u124 124),Z2225,Z2225⟩,⟨Z3258,Z6678,Z3258,Z3258⟩,⟨Z4252,(R (R Z7596 u64 64) u94 94),Z4252,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4362 u91 91) u126 126),Z7654,(R u1 Z13 1)⟩,⟨Z1088,(R (R Z5099 u91 91) u124 124),Z1088,Z1088⟩,⟨(R Z2268 u42 42),(R (R (R Z5735 u103 103) u112 112) u124 124),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3359,Z6776,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4546 u103 103) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1363 u28 28),Z5226,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2658,(R Z5854 u124 124),Z2658,Z2658⟩,⟨Z3632,(R Z7056 u74 74),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z430 65),(R Z4712 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u106 Z1746 106),(R (R Z5463 u91 91) u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2763 53),Z6212,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3829,Z7200,Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4997 u15 15) u102 102),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z2039,(R Z5568 u112 112),Z2039,Z2039⟩,⟨(R (R u121 Z2945 121) u122 122),Z6484,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z4148 u103 103),Z7431,(R Z4148 u103 103),(R Z4148 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4398,(R Z7754 u94 94),(R u65 Z32 65)⟩,⟨Z1131,(R Z5133 u102 102),Z1131,Z1131⟩,⟨Z2412,(R Z5792 u109 109),Z2412,Z2412⟩,⟨Z3418,(R (R Z6847 u64 64) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z262 78),(R Z4614 u126 126),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1499,(R Z5263 u103 103),Z1499,Z1499⟩,⟨Z2683,(R Z5958 u74 74),Z2683,Z2683⟩,⟨Z3684,(R Z7095 u74 74),Z3684,Z3684⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4909 u15 15) u102 102),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1818,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1818,Z1818⟩,⟨(R u117 Z2834 117),Z6294,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3875,Z7266,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z851 65),(R Z5024 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2095 57),(R Z5586 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3037 121),(R (R Z6568 u64 64) u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩,⟨(R Z4184 u126 126),Z7462,(R Z4184 u126 126),(R Z4184 u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4472 u102 102) u103 103),(R Z7802 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1177,(R (R Z5165 u109 109) u112 112),Z1177,Z1177⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5818 u109 109) u112 112),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3479,Z6914,Z3479,Z3479⟩⟩,⟨⟨Z334,(R Z4650 u112 112),Z334,Z334⟩,⟨(R u96 Z1588 96),(R Z5297 u112 112),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u53 Z2725 53),(R Z6028 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3738,(R (R (R Z7136 u64 64) u74 74) u94 94),Z3738,Z3738⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4930 u15 15) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u68 Z1859 68),(R (R Z5524 u102 102) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2899,Z6328,Z2899,Z2899⟩,⟨Z3971,Z7305,Z3971,Z3971⟩⟩,⟨⟨Z938,(R (R Z5041 u15 15) u112 112),Z938,Z938⟩,⟨Z2196,(R (R (R Z5685 u102 102) u109 109) u126 126),Z2196,Z2196⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6650 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩,⟨Z4230,(R Z7488 u64 64),Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4510 u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u96 Z1216 96),Z5183,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2599,(R (R Z5837 u109 109) u126 126),Z2599,Z2599⟩,⟨Z3550,(R Z7008 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z373 68),(R Z4684 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5430 u91 91),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u117 Z2745 117),(R Z6134 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3786,(R Z7161 u74 74),Z3786,Z3786⟩⟩,⟨⟨Z741,(R (R Z4967 u15 15) u102 102),Z741,Z741⟩,⟨(R Z1948 u46 46),(R Z5541 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2921 57),(R Z6398 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R Z4110 u15 15) u124 124),Z7408,(R (R Z4110 u15 15) u124 124),(R (R Z4110 u15 15) u124 124)⟩⟩,⟨⟨(R u53 Z1030 53),(R Z5061 u102 102),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2235,(R (R Z5706 u102 102) u124 124),Z2235,Z2235⟩,⟨Z3263,Z6702,Z3263,Z3263⟩,⟨(R (R Z4322 u91 91) u102 102),(R Z7611 u64 64),(R (R Z4322 u91 91) u102 102),(R (R Z4322 u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4368 u91 91),(R Z7672 u64 64),(R u1 Z18 1)⟩,⟨Z1103,(R Z5108 u112 112),Z1103,Z1103⟩,⟨Z2313,(R (R Z5741 u103 103) u126 126),Z2313,Z2313⟩,⟨Z3376,Z6790,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z212 65),(R Z4592 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1447,Z5230,Z1447,Z1447⟩,⟨Z2662,(R Z5861 u124 124),Z2662,Z2662⟩,⟨Z3641,(R Z7069 u74 74),Z3641,Z3641⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4719,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1782,(R (R Z5478 u91 91) u124 124),Z1782,Z1782⟩,⟨Z2806,Z6226,Z2806,Z2806⟩,⟨Z3837,Z7220,Z3837,Z3837⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5001 u15 15) u102 102),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2045,(R Z5574 u124 124),Z2045,Z2045⟩,⟨Z2999,(R Z6537 u94 94),Z2999,Z2999⟩,⟨(R Z4162 u112 112),(R Z7447 u94 94),(R Z4162 u112 112),(R Z4162 u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4407,(R Z7761 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1137,(R Z5137 u102 102),Z1137,Z1137⟩,⟨(R Z2426 u15 15),(R Z5798 u112 112),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3425,Z6871,Z3425,Z3425⟩⟩,⟨⟨Z291,(R (R Z4624 u109 109) u112 112),Z291,Z291⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),(R Z5267 u103 103),(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2693,Z5974,Z2693,Z2693⟩,⟨Z3696,(R (R Z7108 u74 74) u94 94),Z3696,Z3696⟩⟩,⟨⟨(R u4 Z555 4),(R Z4915 u15 15),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1828 4),(R (R Z5497 u91 91) u126 126),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2847 117),Z6302,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3879,(R Z7277 u64 64),Z3879,Z3879⟩⟩,⟨⟨(R Z885 u26 26),(R Z5028 u15 15),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5659 u102 102) u103 103),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6602,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩,⟨(R Z4194 u91 91),Z7471,(R Z4194 u91 91),(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4489 u102 102),Z7820,(R u4 Z143 4)⟩,⟨Z1181,(R (R Z5170 u109 109) u126 126),Z1181,Z1181⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5822 u109 109) u112 112),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3493,Z6933,Z3493,Z3493⟩⟩,⟨⟨(R u4 Z341 4),(R Z4660 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1595,Z5303,Z1595,Z1595⟩,⟨(R u53 Z2729 53),(R Z6061 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3756,(R (R Z7144 u64 64) u74 74),Z3756,Z3756⟩⟩,⟨⟨(R Z651 u109 109),(R Z4936 u15 15),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u68 Z1864 68),(R Z5528 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2904,Z6342,Z2904,Z2904⟩,⟨(R Z4068 u15 15),Z7337,(R Z4068 u15 15),(R Z4068 u15 15)⟩⟩,⟨⟨(R Z966 u84 84),(R Z5046 u15 15),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2212,(R (R (R Z5690 u102 102) u112 112) u124 124),Z2212,Z2212⟩,⟨(R Z3233 u64 64),Z6661,(R Z3233 u64 64),(R Z3233 u64 64)⟩,⟨Z4240,(R (R Z7530 u64 64) u94 94),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4522 u103 103) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1228 96),(R Z5188 u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2608 u122 122),(R (R Z5841 u112 112) u126 126),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3579,(R Z7026 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z384,Z4690,Z384,Z384⟩,⟨(R u65 Z1692 65),(R (R Z5448 u91 91) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2751 117),(R Z6148 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3793,(R Z7170 u74 74),Z3793,Z3793⟩⟩,⟨⟨Z745,(R (R Z4972 u15 15) u112 112),Z745,Z745⟩,⟨Z1984,Z5555,Z1984,Z1984⟩,⟨(R u57 Z2928 57),Z6422,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4118 u15 15),Z7414,(R Z4118 u15 15),(R Z4118 u15 15)⟩⟩,⟨⟨(R u117 Z1053 117),Z5069,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2239,(R Z5721 u103 103),Z2239,Z2239⟩,⟨Z3319,Z6716,Z3319,Z3319⟩,⟨(R (R Z4328 u91 91) u103 103),Z7621,(R (R Z4328 u91 91) u103 103),(R (R Z4328 u91 91) u103 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4352 u91 91),(R Z7631 u64 64),(R u1 Z5 1)⟩,⟨(R u117 Z1064 117),(R (R Z5090 u91 91) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2248,(R (R Z5726 u103 103) u109 109),Z2248,Z2248⟩,⟨Z3337,(R Z6741 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z176 1),(R Z4533 u103 103),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5215 u91 91) u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2634,(R Z5846 u112 112),Z2634,Z2634⟩,⟨Z3596,(R Z7038 u74 74),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z396 1),(R Z4697 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1715,(R (R (R Z5456 u91 91) u103 103) u109 109),Z1715,Z1715⟩,⟨(R u53 Z2756 53),(R (R Z6168 u64 64) u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3806,Z7189,Z3806,Z3806⟩⟩,⟨⟨Z750,(R (R Z4977 u15 15) u126 126),Z750,Z750⟩,⟨Z2001,(R Z5561 u109 109),Z2001,Z2001⟩,⟨(R u121 Z2938 121),(R Z6446 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4130 u91 91),(R Z7422 u64 64),(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4380 u103 103),(R Z7681 u64 64),(R u65 Z25 65)⟩,⟨(R Z1123 u94 94),(R Z5113 u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2401,(R (R Z5747 u103 103) u124 124),Z2401,Z2401⟩,⟨Z3385,(R Z6805 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z225,Z4604,Z225,Z225⟩,⟨Z1473,(R Z5249 u102 102),Z1473,Z1473⟩,⟨Z2668,(R (R Z5869 u124 124) u126 126),Z2668,Z2668⟩,⟨Z3651,(R Z7077 u74 74),Z3651,Z3651⟩⟩,⟨⟨(R Z515 u15 15),(R Z4726 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1799,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1799,Z1799⟩,⟨(R u53 Z2817 53),Z6266,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3860,Z7235,Z3860,Z3860⟩⟩,⟨⟨Z811,(R (R Z5007 u15 15) u103 103),Z811,Z811⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R Z5579 u126 126),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z3010 57),(R Z6546 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨Z4174,Z7453,Z4174,Z4174⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4414 u126 126),Z7782,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1161,(R (R Z5145 u103 103) u124 124),Z1161,Z1161⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),(R Z5804 u124 124),(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,⟨Z3445,(R Z6882 u64 64),Z3445,Z3445⟩⟩,⟨⟨Z315,(R (R Z4638 u109 109) u124 124),Z315,Z315⟩,⟨Z1571,(R (R Z5289 u109 109) u124 124),Z1571,Z1571⟩,⟨(R Z2715 u84 84),Z5998,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3726,(R Z7113 u74 74),Z3726,Z3726⟩⟩,⟨⟨Z618,(R Z4920 u15 15),Z618,Z618⟩,⟨(R u4 Z1837 4),(R (R Z5504 u91 91) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2881 u64 64),Z6314,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3884,(R Z7286 u64 64),Z3884,Z3884⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5034 u15 15) u109 109) u126 126),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u110 (R u106 Z2163 106) 110),(R (R Z5677 u102 102) u124 124),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6626 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,⟨Z4200,Z7477,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4499 u102 102),Z7834,(R u4 Z150 4)⟩,⟨Z1198,(R (R Z5176 u112 112) u126 126),Z1198,Z1198⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5830 u109 109) u126 126),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,(R Z6945 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4668 u112 112) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u92 Z1639 92) 96),(R Z5311 u124 124),(R u96 (R u92 Z1639 92) 96),(R u96 (R u92 Z1639 92) 96)⟩,⟨(R u117 Z2738 117),(R Z6110 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3762,(R Z7152 u74 74),Z3762,Z3762⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R (R Z4958 u15 15) u91 91) u109 109),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u53 Z1885 53),(R (R Z5534 u103 103) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2910,Z6354,Z2910,Z2910⟩,⟨(R (R Z4094 u15 15) u112 112),Z7367,(R (R Z4094 u15 15) u112 112),(R (R Z4094 u15 15) u112 112)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5052 u15 15) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2222,(R (R Z5696 u102 102) u126 126),Z2222,Z2222⟩,⟨Z3244,(R Z6670 u64 64),Z3244,Z3244⟩,⟨(R Z4248 u126 126),Z7575,(R Z4248 u126 126),(R Z4248 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4358 u91 91) u124 124),(R Z7649 u94 94),(R u1 Z10 1)⟩,⟨Z1076,(R (R Z5095 u91 91) u112 112),Z1076,Z1076⟩,⟨(R Z2264 u42 42),(R (R (R Z5730 u103 103) u109 109) u126 126),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3353,Z6749,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z187 1),(R Z4540 u103 103),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5221 u91 91),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2647,(R (R (R Z5850 u112 112) u124 124) u126 126),Z2647,Z2647⟩,⟨Z3606,(R Z7048 u74 74),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z424 65),(R Z4702 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1736 u42 42),(R (R Z5460 u91 91) u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2760 53),(R Z6193 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3826,Z7195,Z3826,Z3826⟩⟩,⟨⟨Z755,(R (R (R Z4994 u15 15) u102 102) u109 109),Z755,Z755⟩,⟨Z2033,(R Z5565 u109 109),Z2033,Z2033⟩,⟨(R u121 Z2942 121),Z6470,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4143 u102 102),Z7427,(R Z4143 u102 102),(R Z4143 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4392 u109 109),(R (R Z7740 u64 64) u94 94),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),(R (R Z5130 u102 102) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2406,(R (R Z5751 u103 103) u124 124),Z2406,Z2406⟩,⟨Z3413,Z6827,Z3413,Z3413⟩⟩,⟨⟨Z251,(R Z4610 u124 124),Z251,Z251⟩,⟨(R Z1496 u94 94),(R Z5257 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2677,Z5895,Z2677,Z2677⟩,⟨Z3680,(R Z7089 u74 74),Z3680,Z3680⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4904 u15 15),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1815,(R (R Z5489 u91 91) u112 112),Z1815,Z1815⟩,⟨(R u53 Z2821 53),Z6286,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3868,(R (R Z7256 u64 64) u94 94),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5011 u15 15) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2081 u103 103) u112 112),Z5583,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z3014 57),(R Z6562 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩,⟨(R Z4180 u124 124),Z7458,(R Z4180 u124 124),(R Z4180 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4419,Z7788,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1172,(R Z5162 u124 124),Z1172,Z1172⟩,⟨Z2463,(R (R Z5814 u124 124) u126 126),Z2463,Z2463⟩,⟨Z3471,(R Z6898 u74 74),Z3471,Z3471⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4644 u109 109) u126 126),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 Z1582 96),(R Z5294 u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u53 Z2721 53),Z6020,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3733,(R (R Z7131 u74 74) u94 94),Z3733,Z3733⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4926 u15 15) u103 103),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u68 Z1853 68),(R (R Z5508 u91 91) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2895,Z6322,Z2895,Z2895⟩,⟨(R Z3931 u103 103),Z7295,(R Z3931 u103 103),(R Z3931 u103 103)⟩⟩,⟨⟨Z928,(R (R Z5038 u15 15) u112 112),Z928,Z928⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R Z5681 u102 102) u109 109),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6642,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,⟨Z4220,(R Z7482 u64 64),Z4220,Z4220⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4505 u102 102) u126 126),(R Z7847 u64 64),(R u4 Z154 4)⟩,⟨(R Z1208 u32 32),(R Z5180 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2582,(R Z5834 u109 109),Z2582,Z2582⟩,⟨Z3546,Z6976,Z3546,Z3546⟩⟩,⟨⟨(R u68 Z366 68),Z4679,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u92 Z1650 92) 96),(R Z5426 u91 91),(R u96 (R u92 Z1650 92) 96),(R u96 (R u92 Z1650 92) 96)⟩,⟨(R u117 Z2742 117),(R Z6122 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3780,(R (R Z7157 u64 64) u74 74),Z3780,Z3780⟩⟩,⟨⟨Z737,(R (R (R Z4963 u15 15) u91 91) u124 124),Z737,Z737⟩,⟨Z1937,(R Z5538 u103 103),Z1937,Z1937⟩,⟨(R u57 Z2917 57),Z6374,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z4106 u15 15),(R Z7397 u64 64),(R Z4106 u15 15),(R Z4106 u15 15)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5056 u15 15) u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2230,(R (R Z5703 u102 102) u126 126),Z2230,Z2230⟩,⟨Z3259,Z6680,Z3259,Z3259⟩,⟨(R Z4314 u91 91),Z7602,(R Z4314 u91 91),(R Z4314 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4364 u91 91) u126 126),Z7658,(R u1 Z14 1)⟩,⟨Z1090,(R (R Z5100 u91 91) u126 126),Z1090,Z1090⟩,⟨(R u106 Z2270 106),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3372,Z6781,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4548 u103 103) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1364 u28 28),(R Z5227 u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2659,(R Z5857 u124 124),Z2659,Z2659⟩,⟨Z3633,(R Z7062 u74 74),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z431 65),(R Z4714 u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u106 Z1752 106),(R (R Z5473 u91 91) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2780 117),Z6214,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3830,(R Z7201 u64 64),Z3830,Z3830⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4998 u15 15) u102 102),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z2040,(R (R Z5569 u112 112) u124 124),Z2040,Z2040⟩,⟨(R u57 Z2947 57),Z6486,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4158 u109 109),Z7432,(R Z4158 u109 109),(R Z4158 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4401,(R Z7756 u94 94),(R u65 Z33 65)⟩,⟨Z1132,(R Z5134 u102 102),Z1132,Z1132⟩,⟨Z2413,(R (R Z5793 u109 109) u124 124),Z2413,Z2413⟩,⟨Z3420,Z6853,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z268 78),(R Z4616 u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1509,(R Z5264 u103 103),Z1509,Z1509⟩,⟨Z2684,Z5962,Z2684,Z2684⟩,⟨Z3686,(R Z7101 u74 74),Z3686,Z3686⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4910 u15 15) u103 103),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u4 Z1822 4),(R (R Z5493 u91 91) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2836 117),Z6296,(R u117 Z2836 117),(R u117 Z2836 117)⟩,⟨Z3876,Z7269,Z3876,Z3876⟩⟩,⟨⟨Z859,(R Z5025 u15 15),Z859,Z859⟩,⟨(R u57 Z2100 57),(R (R (R Z5655 u102 102) u103 103) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3039 121),Z6570,(R u121 Z3039 121),(R u121 Z3039 121)⟩,⟨Z4186,Z7466,Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4484 u102 102) u109 109),(R Z7807 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1178,(R Z5166 u109 109),Z1178,Z1178⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5819 u109 109) u112 112),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3488,(R Z6916 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z335 4),(R Z4653 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1589 96),(R Z5300 u124 124),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u53 Z2726 53),Z6042,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3739,(R Z7137 u74 74),Z3739,Z3739⟩⟩,⟨⟨(R u78 Z633 78),(R Z4933 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1860 68),(R (R Z5525 u102 102) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2901,Z6330,Z2901,Z2901⟩,⟨(R Z4056 u15 15),Z7317,(R Z4056 u15 15),(R Z4056 u15 15)⟩⟩,⟨⟨Z940,(R Z5043 u15 15),Z940,Z940⟩,⟨Z2198,(R (R Z5686 u102 102) u109 109),Z2198,Z2198⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6652 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩,⟨Z4234,Z7509,Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4512 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1217 96),(R Z5184 u124 124),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2602,(R Z5838 u112 112),Z2602,Z2602⟩,⟨Z3574,(R Z7015 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z377 68),(R Z4685 u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1659,(R (R (R Z5443 u91 91) u102 102) u103 103),Z1659,Z1659⟩,⟨(R u117 Z2747 117),(R Z6138 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3787,(R (R Z7162 u64 64) u74 74),Z3787,Z3787⟩⟩,⟨⟨Z742,(R (R Z4968 u15 15) u103 103),Z742,Z742⟩,⟨(R Z1949 u46 46),(R Z5551 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2922 57),Z6402,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R (R Z4112 u15 15) u124 124),Z7409,(R (R Z4112 u15 15) u124 124),(R (R Z4112 u15 15) u124 124)⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5066 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2236,(R (R Z5707 u102 102) u126 126),Z2236,Z2236⟩,⟨(R u96 Z3299 96),(R Z6706 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩,⟨(R (R Z4324 u91 91) u102 102),Z7615,(R (R Z4324 u91 91) u102 102),(R (R Z4324 u91 91) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4374 u102 102),Z7673,(R u65 Z20 65)⟩,⟨Z1114,Z5109,Z1114,Z1114⟩,⟨(R Z2316 u46 46),(R Z5742 u103 103),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3378,Z6791,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z213 65),(R Z4594 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1450,(R Z5232 u124 124),Z1450,Z1450⟩,⟨Z2663,(R Z5862 u126 126),Z2663,Z2663⟩,⟨Z3642,(R Z7070 u74 74),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),Z4720,(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨Z1787,(R Z5480 u91 91),Z1787,Z1787⟩,⟨(R u53 Z2807 53),Z6234,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3840,Z7224,Z3840,Z3840⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5003 u15 15) u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z2046,(R Z5575 u126 126),Z2046,Z2046⟩,⟨(R u57 Z3000 57),(R Z6538 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4164 u112 112),(R Z7448 u94 94),(R Z4164 u112 112),(R Z4164 u112 112)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4408,(R (R Z7762 u64 64) u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1143,(R (R Z5140 u103 103) u109 109),Z1143,Z1143⟩,⟨Z2446,(R (R Z5799 u112 112) u124 124),Z2446,Z2446⟩,⟨Z3427,Z6872,Z3427,Z3427⟩⟩,⟨⟨(R Z302 u15 15),(R Z4626 u109 109),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1553,(R Z5282 u124 124),Z1553,Z1553⟩,⟨Z2695,Z5978,Z2695,Z2695⟩,⟨Z3706,(R Z7109 u74 74),Z3706,Z3706⟩⟩,⟨⟨(R u4 Z557 4),(R Z4916 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1831 4),(R Z5498 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2859,Z6304,Z2859,Z2859⟩,⟨Z3880,Z7280,Z3880,Z3880⟩⟩,⟨⟨Z887,(R (R (R Z5029 u15 15) u109 109) u112 112),Z887,Z887⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z5660 u102 102) u103 103) u124 124),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6606,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩,⟨(R Z4195 u91 91),Z7472,(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4490 u102 102),(R Z7822 u64 64),(R u4 Z144 4)⟩,⟨Z1182,(R Z5171 u109 109),Z1182,Z1182⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5825 u109 109) u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3495,Z6934,Z3495,Z3495⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4662 u112 112) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1599,(R Z5305 u126 126),Z1599,Z1599⟩,⟨(R u53 Z2731 53),Z6070,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3758,(R Z7146 u74 74),Z3758,Z3758⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4952 u15 15) u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1871,(R (R Z5529 u102 102) u124 124),Z1871,Z1871⟩,⟨Z2906,(R Z6345 u64 64),Z2906,Z2906⟩,⟨(R (R Z4074 u15 15) u102 102),Z7340,(R (R Z4074 u15 15) u102 102),(R (R Z4074 u15 15) u102 102)⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5047 u15 15),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2213,(R (R (R Z5691 u102 102) u112 112) u126 126),Z2213,Z2213⟩,⟨(R Z3234 u64 64),Z6662,(R Z3234 u64 64),(R Z3234 u64 64)⟩,⟨(R Z4242 u124 124),Z7536,(R Z4242 u124 124),(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4524 u103 103) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1231 u84 84),(R (R Z5190 u124 124) u126 126),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2610 u122 122),(R Z5842 u112 112),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3589,Z7028,Z3589,Z3589⟩⟩,⟨⟨Z387,Z4692,Z387,Z387⟩,⟨(R u65 Z1698 65),(R (R Z5450 u91 91) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2752 117),(R Z6150 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3797,(R (R Z7171 u64 64) u74 74),Z3797,Z3797⟩⟩,⟨⟨Z746,(R Z4973 u15 15),Z746,Z746⟩,⟨Z1986,(R Z5556 u124 124),Z1986,Z1986⟩,⟨(R u57 Z2929 57),Z6426,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z4120 u15 15),Z7416,(R Z4120 u15 15),(R Z4120 u15 15)⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5070 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2240,(R (R Z5722 u103 103) u124 124),Z2240,Z2240⟩,⟨Z3321,Z6725,Z3321,Z3321⟩,⟨(R Z4334 u91 91),(R Z7622 u64 64),(R Z4334 u91 91),(R Z4334 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4354 u91 91),(R Z7632 u64 64),(R u1 Z7 1)⟩,⟨(R u117 Z1065 117),(R (R Z5091 u91 91) u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2249,(R (R Z5727 u103 103) u109 109),Z2249,Z2249⟩,⟨Z3341,(R Z6742 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z180 1),(R Z4536 u103 103),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5216 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2635,(R (R Z5847 u112 112) u124 124),Z2635,Z2635⟩,⟨Z3599,(R Z7041 u74 74),Z3599,Z3599⟩⟩,⟨⟨(R u1 Z398 1),(R Z4698 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1718,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1718,Z1718⟩,⟨(R u53 Z2757 53),Z6174,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3808,Z7190,Z3808,Z3808⟩⟩,⟨⟨Z752,(R Z4978 u15 15),Z752,Z752⟩,⟨Z2003,(R Z5562 u109 109),Z2003,Z2003⟩,⟨(R u121 Z2939 121),(R Z6453 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z4134,(R Z7424 u94 94),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4385,(R Z7686 u64 64),(R u65 Z26 65)⟩,⟨(R Z1124 u94 94),Z5114,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2402,(R (R Z5748 u103 103) u126 126),Z2402,Z2402⟩,⟨Z3386,Z6815,Z3386,Z3386⟩⟩,⟨⟨Z228,Z4606,Z228,Z228⟩,⟨Z1484,(R (R Z5251 u102 102) u112 112),Z1484,Z1484⟩,⟨Z2671,(R Z5870 u124 124),Z2671,Z2671⟩,⟨Z3671,(R Z7079 u74 74),Z3671,Z3671⟩⟩,⟨⟨Z517,(R Z4728 u124 124),Z517,Z517⟩,⟨Z1805,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1805,Z1805⟩,⟨(R u53 Z2818 53),Z6270,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3861,(R Z7237 u64 64),Z3861,Z3861⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5008 u15 15) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z5580,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u57 Z3011 57),(R Z6549 u94 94),(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨Z4175,Z7454,Z4175,Z4175⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4415 u126 126),Z7784,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1163,(R Z5147 u103 103),Z1163,Z1163⟩,⟨(R (R Z2453 u103 103) u109 109),(R Z5808 u124 124),(R (R Z2453 u103 103) u109 109),(R (R Z2453 u103 103) u109 109)⟩,⟨Z3446,(R Z6883 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z321,(R (R Z4640 u109 109) u124 124),Z321,Z321⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5290 u109 109) u126 126),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R (R Z2716 u84 84) u124 124),Z6002,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3727,(R Z7115 u74 74),Z3727,Z3727⟩⟩,⟨⟨Z619,(R (R Z4922 u15 15) u91 91),Z619,Z619⟩,⟨(R u4 Z1838 4),(R Z5505 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2883 u64 64),Z6316,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3885,Z7290,Z3885,Z3885⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5035 u15 15) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u106 Z2164 106),(R (R Z5678 u102 102) u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6628 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,⟨(R Z4206 u102 102),(R Z7478 u64 64),(R Z4206 u102 102),(R Z4206 u102 102)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4500 u102 102),(R Z7836 u64 64),(R u4 Z151 4)⟩,⟨(R Z1203 u32 32),(R Z5177 u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2560,(R Z5831 u109 109),Z2560,Z2560⟩,⟨Z3538,(R Z6958 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u4 Z353 4),(R Z4672 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1640 96),(R Z5312 u126 126),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u117 Z2739 117),(R Z6112 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3763,(R Z7153 u74 74),Z3763,Z3763⟩⟩,⟨⟨Z732,(R (R (R Z4959 u15 15) u91 91) u112 112),Z732,Z732⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R Z5535 u103 103) u112 112),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨Z2911,(R Z6361 u94 94),Z2911,Z2911⟩,⟨(R (R Z4096 u15 15) u112 112),Z7385,(R (R Z4096 u15 15) u112 112),(R (R Z4096 u15 15) u112 112)⟩⟩,⟨⟨(R u4 Z980 4),(R Z5053 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2223,(R Z5697 u102 102),Z2223,Z2223⟩,⟨Z3247,(R Z6672 u64 64),Z3247,Z3247⟩,⟨Z4250,(R Z7577 u64 64),Z4250,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4359 u91 91) u124 124),(R Z7650 u94 94),(R u1 Z11 1)⟩,⟨Z1082,(R Z5096 u91 91),Z1082,Z1082⟩,⟨(R Z2266 u42 42),(R (R Z5731 u103 103) u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3355,Z6758,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4542 u103 103) u124 124),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5223 u102 102),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2648,(R (R Z5851 u112 112) u124 124),Z2648,Z2648⟩,⟨Z3613,(R Z7051 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z427 65),(R Z4704 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1738 u42 42),(R (R (R Z5461 u91 91) u103 103) u124 124),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2761 53),Z6202,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3827,Z7196,Z3827,Z3827⟩⟩,⟨⟨Z756,(R (R (R Z4995 u15 15) u102 102) u112 112),Z756,Z756⟩,⟨Z2036,(R Z5566 u112 112),Z2036,Z2036⟩,⟨(R u121 Z2943 121),Z6474,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4144 u102 102),Z7428,(R Z4144 u102 102),(R Z4144 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4393 u112 112),(R (R Z7747 u64 64) u94 94),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R (R Z5131 u102 102) u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2407,(R (R Z5752 u103 103) u126 126),Z2407,Z2407⟩,⟨Z3415,(R Z6828 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R Z254 u14 14),(R Z4611 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1497 u94 94),(R (R Z5260 u103 103) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2679,(R Z5914 u94 94),Z2679,Z2679⟩,⟨Z3682,(R Z7092 u74 74),Z3682,Z3682⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4906 u15 15) u91 91),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1816 u103 103),(R (R Z5490 u91 91) u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2822 53),(R Z6290 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3873,Z7262,Z3873,Z3873⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5021 u15 15) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5584 u124 124) u126 126),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u57 Z3015 57),(R (R Z6565 u64 64) u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨(R Z4181 u126 126),Z7459,(R Z4181 u126 126),(R Z4181 u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4420,(R Z7790 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1174,(R Z5163 u126 126),Z1174,Z1174⟩,⟨Z2472,(R Z5815 u124 124),Z2472,Z2472⟩,⟨Z3472,(R (R Z6900 u64 64) u74 74),Z3472,Z3472⟩⟩,⟨⟨(R Z332 u103 103),(R Z4648 u109 109),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u96 Z1583 96),(R (R Z5295 u112 112) u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u53 Z2722 53),Z6022,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3735,(R (R Z7134 u74 74) u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u78 Z627 78),(R Z4928 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u68 Z1854 68),(R (R Z5521 u102 102) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2897,Z6324,Z2897,Z2897⟩,⟨Z3958,Z7301,Z3958,Z3958⟩⟩,⟨⟨Z932,(R (R (R Z5039 u15 15) u112 112) u124 124),Z932,Z932⟩,⟨Z2189,(R (R Z5683 u102 102) u109 109),Z2189,Z2189⟩,⟨(R (R Z3179 u46 46) u64 64),Z6644,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,⟨(R Z4224 u109 109),Z7486,(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4506 u102 102) u126 126),(R Z7852 u64 64),(R u4 Z155 4)⟩,⟨(R u96 Z1210 96),(R Z5181 u126 126),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2585,(R (R (R Z5835 u109 109) u124 124) u126 126),Z2585,Z2585⟩,⟨Z3547,(R Z6981 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z367 68),Z4680,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u92 Z1651 92) 96),(R (R Z5428 u91 91) u124 124),(R u96 (R u92 Z1651 92) 96),(R u96 (R u92 Z1651 92) 96)⟩,⟨(R u117 Z2743 117),(R (R Z6129 u74 74) u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3782,(R Z7158 u74 74),Z3782,Z3782⟩⟩,⟨⟨Z738,(R (R (R Z4964 u15 15) u91 91) u126 126),Z738,Z738⟩,⟨(R Z1945 u46 46),(R (R Z5539 u103 103) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2918 57),Z6392,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z4107 u15 15),Z7398,(R Z4107 u15 15),(R Z4107 u15 15)⟩⟩,⟨⟨Z1023,(R Z5058 u91 91),Z1023,Z1023⟩,⟨Z2233,(R Z5704 u102 102),Z2233,Z2233⟩,⟨Z3260,Z6682,Z3260,Z3260⟩,⟨(R Z4315 u91 91),(R Z7604 u64 64),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4366 u91 91),(R Z7659 u64 64),(R u1 Z15 1)⟩,⟨Z1091,(R Z5101 u91 91),Z1091,Z1091⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R Z5737 u103 103) u112 112),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨Z3373,Z6784,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z207 65),(R Z4552 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1365 u28 28),(R Z5228 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2660,(R Z5858 u126 126),Z2660,Z2660⟩,⟨Z3635,(R Z7066 u74 74),Z3635,Z3635⟩⟩,⟨⟨(R Z436 u74 74),(R Z4716 u126 126),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1761 u102 102),(R (R Z5474 u91 91) u112 112),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2783 117),Z6222,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3833,Z7212,Z3833,Z3833⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z4999 u15 15) u102 102) u124 124),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z2041,(R (R Z5570 u112 112) u126 126),Z2041,Z2041⟩,⟨(R u57 Z2948 57),(R Z6492 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4160 u109 109),(R Z7433 u64 64),(R Z4160 u109 109),(R Z4160 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4403,(R (R Z7758 u64 64) u94 94),(R u65 Z34 65)⟩,⟨Z1134,(R (R Z5135 u102 102) u124 124),Z1134,Z1134⟩,⟨Z2415,(R (R Z5794 u109 109) u126 126),Z2415,Z2415⟩,⟨Z3422,Z6857,Z3422,Z3422⟩⟩,⟨⟨(R Z277 u102 102),Z4620,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R Z5265 u103 103) u124 124),(R (R (R Z1521 u14 14) u26 26) u32 32),(R (R (R Z1521 u14 14) u26 26) u32 32)⟩,⟨Z2689,Z5970,Z2689,Z2689⟩,⟨Z3691,(R Z7105 u74 74),Z3691,Z3691⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4913 u15 15) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u4 Z1825 4),(R Z5495 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2843 117),Z6298,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3877,Z7272,Z3877,Z3877⟩⟩,⟨⟨Z864,(R (R Z5026 u15 15) u124 124),Z864,Z864⟩,⟨(R u57 Z2102 57),(R (R (R Z5656 u102 102) u103 103) u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3050 u91 91) u124 124),Z6578,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩,⟨Z4187,(R Z7467 u64 64),Z4187,Z4187⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4486 u102 102) u112 112),(R Z7816 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1179,(R Z5168 u109 109),Z1179,Z1179⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z5820 u109 109) u112 112) u124 124),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,Z6920,Z3489,Z3489⟩⟩,⟨⟨(R u4 Z339 4),(R Z4656 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1593,(R Z5301 u126 126),Z1593,Z1593⟩,⟨(R u53 Z2727 53),Z6044,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3741,(R Z7139 u74 74),Z3741,Z3741⟩⟩,⟨⟨Z637,(R (R Z4934 u15 15) u124 124),Z637,Z637⟩,⟨(R u68 Z1862 68),(R Z5526 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2902,Z6332,Z2902,Z2902⟩,⟨(R (R Z4062 u15 15) u91 91),(R Z7319 u64 64),(R (R Z4062 u15 15) u91 91),(R (R Z4062 u15 15) u91 91)⟩⟩,⟨⟨Z956,(R (R Z5044 u15 15) u124 124),Z956,Z956⟩,⟨Z2207,(R (R Z5687 u102 102) u112 112),Z2207,Z2207⟩,⟨Z3211,Z6654,Z3211,Z3211⟩,⟨Z4236,(R Z7511 u64 64),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4518 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1222 96),(R Z5185 u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2605,(R Z5839 u112 112),Z2605,Z2605⟩,⟨Z3575,(R Z7021 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z378 68),(R Z4686 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u1 Z1663 1),(R (R Z5445 u91 91) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2748 117),(R Z6142 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3789,(R Z7165 u74 74),Z3789,Z3789⟩⟩,⟨⟨Z743,(R Z4970 u15 15),Z743,Z743⟩,⟨(R Z1950 u46 46),(R Z5552 u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2926 57),(R Z6409 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z4114 u15 15) u126 126),(R Z7410 u64 64),(R (R Z4114 u15 15) u126 126),(R (R Z4114 u15 15) u126 126)⟩⟩,⟨⟨(R u53 Z1036 53),Z5067,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2237,(R (R Z5717 u103 103) u109 109),Z2237,Z2237⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R Z6708 u64 64),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩,⟨(R (R Z4326 u91 91) u103 103),(R Z7617 u64 64),(R (R Z4326 u91 91) u103 103),(R (R Z4326 u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4376 u102 102),Z7675,(R u65 Z21 65)⟩,⟨Z1115,Z5110,Z1115,Z1115⟩,⟨(R Z2318 u46 46),(R (R Z5744 u103 103) u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3380,(R Z6792 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z214 65),(R Z4596 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1455,(R Z5233 u126 126),Z1455,Z1455⟩,⟨Z2665,(R Z5863 u124 124),Z2665,Z2665⟩,⟨Z3644,(R Z7073 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R (R Z4721 u124 124) u126 126),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨Z1788,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1788,Z1788⟩,⟨(R u53 Z2808 53),Z6246,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3854,(R Z7226 u64 64),Z3854,Z3854⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R (R Z5004 u15 15) u103 103) u109 109),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z2050,Z5576,Z2050,Z2050⟩,⟨(R u57 Z3001 57),(R Z6541 u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩,⟨Z4166,(R Z7450 u94 94),Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4410 u124 124),(R (R Z7767 u64 64) u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1146,(R (R Z5141 u103 103) u112 112),Z1146,Z1146⟩,⟨(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R Z5800 u112 112) u126 126),(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112)⟩,⟨Z3430,(R Z6873 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R Z303 u15 15),(R Z4632 u109 109),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1564,(R Z5283 u126 126),Z1564,Z1564⟩,⟨Z2698,Z5982,Z2698,Z2698⟩,⟨Z3719,(R Z7110 u74 74),Z3719,Z3719⟩⟩,⟨⟨(R u4 Z561 4),(R Z4917 u15 15),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1833 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2875,(R Z6309 u94 94),Z2875,Z2875⟩,⟨Z3881,Z7281,Z3881,Z3881⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5031 u15 15) u109 109),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z5661 u102 102) u103 103) u126 126),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6610,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩,⟨(R Z4196 u91 91),(R Z7473 u64 64),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4491 u102 102),Z7824,(R u4 Z145 4)⟩,⟨Z1186,(R Z5172 u112 112),Z1186,Z1186⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5826 u109 109) u126 126),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,Z6937,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4664 u112 112) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1605 u91 91),(R Z5307 u124 124),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u53 Z2735 53),(R Z6098 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3759,(R Z7147 u74 74),Z3759,Z3759⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R (R Z4954 u15 15) u91 91) u102 102),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u53 Z1874 53),(R (R Z5530 u102 102) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2907,(R Z6346 u64 64),Z2907,Z2907⟩,⟨(R (R Z4078 u15 15) u103 103),Z7341,(R (R Z4078 u15 15) u103 103),(R (R Z4078 u15 15) u103 103)⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5048 u15 15) u124 124),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2216,(R (R Z5692 u102 102) u112 112),Z2216,Z2216⟩,⟨(R Z3235 u64 64),Z6664,(R Z3235 u64 64),(R Z3235 u64 64)⟩,⟨(R Z4244 u124 124),(R Z7551 u64 64),(R Z4244 u124 124),(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4526 u103 103) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1235,(R Z5191 u124 124),Z1235,Z1235⟩,⟨(R Z2611 u122 122),(R Z5843 u112 112),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3591,(R Z7030 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z389 1),Z4694,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1700 65),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2753,(R Z6160 u74 74),Z2753,Z2753⟩,⟨Z3799,(R (R Z7172 u64 64) u74 74),Z3799,Z3799⟩⟩,⟨⟨Z747,(R Z4974 u15 15),Z747,Z747⟩,⟨Z1995,(R Z5557 u126 126),Z1995,Z1995⟩,⟨(R u121 Z2935 121),Z6430,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z4122,Z7417,Z4122,Z4122⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5071 u126 126),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2241,(R (R Z5723 u103 103) u126 126),Z2241,Z2241⟩,⟨Z3323,(R Z6730 u64 64),Z3323,Z3323⟩,⟨(R (R Z4338 u91 91) u109 109),Z7624,(R (R Z4338 u91 91) u109 109),(R (R Z4338 u91 91) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4355 u91 91),(R Z7643 u94 94),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),(R Z5093 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2259,(R (R Z5728 u103 103) u109 109),Z2259,Z2259⟩,⟨Z3351,(R Z6746 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z181 1),(R Z4538 u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1279 121),(R (R Z5219 u91 91) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2639,(R (R Z5848 u112 112) u126 126),Z2639,Z2639⟩,⟨Z3601,(R Z7044 u74 74),Z3601,Z3601⟩⟩,⟨⟨(R u1 Z401 1),(R Z4700 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1724,(R (R Z5458 u91 91) u103 103),Z1724,Z1724⟩,⟨(R u53 Z2758 53),Z6176,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3809,Z7193,Z3809,Z3809⟩⟩,⟨⟨Z753,(R (R (R Z4991 u15 15) u102 102) u103 103),Z753,Z753⟩,⟨Z2030,(R (R Z5563 u109 109) u124 124),Z2030,Z2030⟩,⟨(R u121 Z2940 121),(R Z6454 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4141 u102 102),Z7425,(R Z4141 u102 102),(R Z4141 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4388,(R Z7687 u64 64),(R u65 Z27 65)⟩,⟨Z1125,(R (R Z5127 u102 102) u103 103),Z1125,Z1125⟩,⟨Z2403,(R Z5749 u103 103),Z2403,Z2403⟩,⟨Z3390,Z6823,Z3390,Z3390⟩⟩,⟨⟨(R Z249 u14 14),Z4608,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1487,(R Z5252 u102 102),Z1487,Z1487⟩,⟨Z2673,(R Z5871 u126 126),Z2673,Z2673⟩,⟨Z3675,(R Z7080 u74 74),Z3675,Z3675⟩⟩,⟨⟨(R Z518 u15 15),(R Z4730 u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1813 u103 103),(R (R Z5487 u91 91) u109 109),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2819 53),Z6274,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3862,(R Z7251 u94 94),Z3862,Z3862⟩⟩,⟨⟨Z833,(R (R (R Z5009 u15 15) u103 103) u124 124),Z833,Z833⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5581 u124 124),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u57 Z3012 57),(R Z6557 u94 94),(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨Z4176,Z7455,Z4176,Z4176⟩⟩⟩,⟨⟨⟨Z88,(R Z4416 u126 126),Z7785,Z88⟩,⟨Z1165,Z5159,Z1165,Z1165⟩,⟨Z2459,(R Z5811 u124 124),Z2459,Z2459⟩,⟨Z3469,(R Z6886 u74 74),Z3469,Z3469⟩⟩,⟨⟨Z328,(R (R Z4641 u109 109) u126 126),Z328,Z328⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5291 u109 109),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R (R Z2717 u84 84) u124 124),Z6006,(R (R Z2717 u84 84) u124 124),(R (R Z2717 u84 84) u124 124)⟩,⟨Z3729,(R Z7116 u74 74),Z3729,Z3729⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4923 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u68 Z1848 68),(R (R (R Z5506 u91 91) u124 124) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2890,Z6318,Z2890,Z2890⟩,⟨Z3886,(R Z7291 u64 64),Z3886,Z3886⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5036 u15 15) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5679 u102 102),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6630,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,⟨(R Z4210 u103 103),Z7480,(R Z4210 u103 103),(R Z4210 u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4502 u102 102) u124 124),(R Z7841 u64 64),(R u4 Z152 4)⟩,⟨Z1205,Z5178,Z1205,Z1205⟩,⟨Z2576,(R (R Z5832 u109 109) u124 124),Z2576,Z2576⟩,⟨Z3539,Z6968,Z3539,Z3539⟩⟩,⟨⟨(R u68 Z361 68),Z4674,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1642 96),(R (R Z5420 u91 91) u103 103),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u117 Z2740 117),(R Z6114 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3776,(R Z7155 u74 74),Z3776,Z3776⟩⟩,⟨⟨Z733,(R (R Z4960 u15 15) u91 91),Z733,Z733⟩,⟨Z1928,(R Z5536 u103 103),Z1928,Z1928⟩,⟨(R u57 Z2914 57),(R Z6362 u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z4098 u15 15),(R Z7387 u64 64),(R Z4098 u15 15),(R Z4098 u15 15)⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5054 u15 15) u124 124) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2224,(R Z5701 u102 102),Z2224,Z2224⟩,⟨Z3257,Z6677,Z3257,Z3257⟩,⟨Z4251,(R Z7594 u94 94),Z4251,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4360 u91 91) u124 124),(R (R Z7651 u64 64) u94 94),(R u1 Z12 1)⟩,⟨Z1087,(R Z5098 u91 91),Z1087,Z1087⟩,⟨Z2267,(R (R Z5734 u103 103) u112 112),Z2267,Z2267⟩,⟨Z3357,Z6761,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4544 u103 103) u124 124),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1358,(R Z5224 u103 103),Z1358,Z1358⟩,⟨Z2649,(R (R Z5852 u112 112) u126 126),Z2649,Z2649⟩,⟨Z3620,(R (R Z7052 u64 64) u74 74),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z428 65),(R Z4710 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u106 Z1740 106),(R (R (R Z5462 u91 91) u103 103) u126 126),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u53 Z2762 53),Z6206,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3828,Z7197,Z3828,Z3828⟩⟩,⟨⟨Z758,(R (R Z4996 u15 15) u102 102),Z758,Z758⟩,⟨Z2038,(R Z5567 u112 112),Z2038,Z2038⟩,⟨(R u121 Z2944 121),Z6482,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4146 u103 103),Z7429,(R Z4146 u103 103),(R Z4146 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4396 u112 112),(R (R Z7753 u64 64) u94 94),(R u65 Z31 65)⟩,⟨Z1129,(R Z5132 u102 102),Z1129,Z1129⟩,⟨Z2409,(R (R Z5789 u109 109) u112 112),Z2409,Z2409⟩,⟨Z3417,(R Z6845 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z256 78),(R Z4612 u124 124),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1498 u94 94),(R (R Z5261 u103 103) u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2681,Z5954,Z2681,Z2681⟩,⟨Z3683,(R Z7093 u74 74),Z3683,Z3683⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4907 u15 15),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R Z1817 u103 103),(R (R (R Z5491 u91 91) u112 112) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2833 117),Z6293,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3874,(R Z7264 u64 64),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5022 u15 15) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2083,(R Z5585 u124 124),Z2083,Z2083⟩,⟨(R u121 Z3036 121),(R (R Z6566 u64 64) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩,⟨(R Z4182 u126 126),(R Z7460 u64 64),(R Z4182 u126 126),(R Z4182 u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4470 u102 102) u103 103),(R Z7796 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1176,Z5164,Z1176,Z1176⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5816 u126 126),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3473,Z6902,Z3473,Z3473⟩⟩,⟨⟨(R Z333 u103 103),(R Z4649 u112 112),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u96 Z1587 96),(R (R Z5296 u112 112) u126 126),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u53 Z2724 53),(R Z6026 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3737,(R (R Z7135 u74 74) u94 94),Z3737,Z3737⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4929 u15 15) u109 109),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u68 Z1857 68),(R Z5523 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2898,Z6326,Z2898,Z2898⟩,⟨Z3959,Z7304,Z3959,Z3959⟩⟩,⟨⟨Z935,(R (R (R Z5040 u15 15) u112 112) u126 126),Z935,Z935⟩,⟨Z2194,(R (R (R Z5684 u102 102) u109 109) u124 124),Z2194,Z2194⟩,⟨(R Z3180 u64 64),Z6646,(R Z3180 u64 64),(R Z3180 u64 64)⟩,⟨(R Z4226 u112 112),(R Z7487 u64 64),(R Z4226 u112 112),(R Z4226 u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4508 u102 102) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1212,Z5182,Z1212,Z1212⟩,⟨Z2598,(R (R Z5836 u109 109) u124 124),Z2598,Z2598⟩,⟨Z3548,(R (R Z7000 u64 64) u94 94),Z3548,Z3548⟩⟩,⟨⟨(R u68 Z372 68),(R Z4682 u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1652 96),(R (R Z5429 u91 91) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u117 Z2744 117),(R (R Z6130 u74 74) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3784,(R Z7160 u74 74),Z3784,Z3784⟩⟩,⟨⟨Z740,(R (R Z4965 u15 15) u91 91),Z740,Z740⟩,⟨(R Z1946 u46 46),(R (R Z5540 u103 103) u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2920 57),Z6394,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4108 u15 15),Z7402,(R Z4108 u15 15),(R Z4108 u15 15)⟩⟩,⟨⟨(R u53 Z1027 53),Z5059,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2234,(R (R (R Z5705 u102 102) u124 124) u126 126),Z2234,Z2234⟩,⟨Z3261,(R Z6686 u64 64),Z3261,Z3261⟩,⟨(R Z4316 u91 91),Z7609,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4367 u91 91),(R Z7666 u64 64),(R u1 Z16 1)⟩,⟨Z1093,(R Z5103 u102 102),Z1093,Z1093⟩,⟨Z2308,(R Z5738 u103 103),Z2308,Z2308⟩,⟨Z3375,Z6787,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z208 65),(R Z4590 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1367,Z5229,Z1367,Z1367⟩,⟨Z2661,(R (R Z5860 u124 124) u126 126),Z2661,Z2661⟩,⟨Z3637,(R (R Z7067 u64 64) u74 74),Z3637,Z3637⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4718,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1765,(R Z5475 u91 91),Z1765,Z1765⟩,⟨(R u117 Z2786 117),Z6224,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3835,(R Z7214 u64 64),Z3835,Z3835⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z5000 u15 15) u102 102) u126 126),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z2044,(R Z5571 u112 112),Z2044,Z2044⟩,⟨(R u57 Z2951 57),(R Z6533 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4161 u112 112),(R Z7444 u94 94),(R Z4161 u112 112),(R Z4161 u112 112)⟩⟩⟩,⟨⟨⟨Z35,Z4406,(R Z7760 u94 94),Z35⟩,⟨Z1135,(R (R Z5136 u102 102) u126 126),Z1135,Z1135⟩,⟨Z2418,(R Z5795 u109 109),Z2418,Z2418⟩,⟨Z3424,Z6869,Z3424,Z3424⟩⟩,⟨⟨Z281,(R (R Z4622 u109 109) u112 112),Z281,Z281⟩,⟨(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R Z5266 u103 103) u126 126),(R (R (R Z1523 u14 14) u26 26) u32 32),(R (R (R Z1523 u14 14) u26 26) u32 32)⟩,⟨Z2692,Z5972,Z2692,Z2692⟩,⟨Z3692,(R (R Z7106 u64 64) u74 74),Z3692,Z3692⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4914 u15 15) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u4 Z1827 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2845 117),Z6300,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3878,Z7275,Z3878,Z3878⟩⟩,⟨⟨Z871,(R (R Z5027 u15 15) u126 126),Z871,Z871⟩,⟨(R Z2105 u42 42),(R (R Z5657 u102 102) u103 103),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3073 u64 64),Z6592,(R Z3073 u64 64),(R Z3073 u64 64)⟩,⟨Z4188,Z7468,Z4188,Z4188⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4488 u102 102) u112 112),(R Z7817 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1180,(R (R Z5169 u109 109) u124 124),Z1180,Z1180⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,(R Z6931 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z340 4),(R Z4658 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1594,Z5302,Z1594,Z1594⟩,⟨(R u53 Z2728 53),Z6054,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3750,(R Z7143 u74 74),Z3750,Z3750⟩⟩,⟨⟨Z639,(R (R Z4935 u15 15) u126 126),Z639,Z639⟩,⟨(R u68 Z1863 68),(R Z5527 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2903,Z6340,Z2903,Z2903⟩,⟨(R (R Z4064 u15 15) u91 91),Z7329,(R (R Z4064 u15 15) u91 91),(R (R Z4064 u15 15) u91 91)⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5045 u15 15) u126 126),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2210,(R (R Z5689 u102 102) u112 112),Z2210,Z2210⟩,⟨(R Z3232 u64 64),Z6656,(R Z3232 u64 64),(R Z3232 u64 64)⟩,⟨Z4238,(R Z7528 u94 94),Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4520 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1223 96),(R Z5187 u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2607 u122 122),(R (R Z5840 u112 112) u124 124),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3577,Z7024,Z3577,Z3577⟩⟩,⟨⟨(R u68 Z379 68),(R Z4688 u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1689 65),(R (R (R Z5447 u91 91) u102 102) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2750 117),(R Z6146 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3791,(R (R Z7166 u64 64) u74 74),Z3791,Z3791⟩⟩,⟨⟨Z744,(R (R Z4971 u15 15) u109 109),Z744,Z744⟩,⟨Z1982,Z5554,Z1982,Z1982⟩,⟨(R u57 Z2927 57),Z6418,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R (R Z4116 u15 15) u126 126),Z7411,(R (R Z4116 u15 15) u126 126),(R (R Z4116 u15 15) u126 126)⟩⟩,⟨⟨(R u53 Z1038 53),Z5068,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2238,(R (R Z5718 u103 103) u112 112),Z2238,Z2238⟩,⟨Z3317,(R Z6710 u64 64),Z3317,Z3317⟩,⟨(R (R Z4327 u91 91) u103 103),Z7620,(R (R Z4327 u91 91) u103 103),(R (R Z4327 u91 91) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4378 u103 103),(R Z7677 u64 64),(R u65 Z22 65)⟩,⟨Z1118,Z5111,Z1118,Z1118⟩,⟨(R Z2319 u46 46),(R (R Z5745 u103 103) u126 126),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3382,Z6797,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z218 65),Z4598,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1469,Z5234,Z1469,Z1469⟩,⟨Z2666,(R Z5864 u126 126),Z2666,Z2666⟩,⟨Z3647,(R Z7075 u74 74),Z3647,Z3647⟩⟩,⟨⟨Z493,(R (R Z4722 u124 124) u126 126),Z493,Z493⟩,⟨Z1789,(R (R Z5482 u91 91) u109 109),Z1789,Z1789⟩,⟨(R u53 Z2809 53),(R Z6253 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3858,Z7232,Z3858,Z3858⟩⟩,⟨⟨(R u96 Z792 96),(R (R (R Z5005 u15 15) u103 103) u112 112),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z2053,Z5577,Z2053,Z2053⟩,⟨(R u57 Z3002 57),(R Z6542 u94 94),(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨Z4167,(R Z7451 u94 94),Z4167,Z4167⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4412 u124 124),(R (R Z7768 u64 64) u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,(R Z5142 u103 103),Z1151,Z1151⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),(R Z5801 u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,⟨Z3441,Z6875,Z3441,Z3441⟩⟩,⟨⟨(R Z306 u15 15),(R Z4634 u109 109),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1566,(R (R Z5285 u109 109) u112 112),Z1566,Z1566⟩,⟨Z2704,(R Z5989 u94 94),Z2704,Z2704⟩,⟨Z3722,(R Z7111 u74 74),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4918 u15 15) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1834 4),(R Z5502 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2878,(R Z6310 u94 94),Z2878,Z2878⟩,⟨Z3882,(R Z7282 u64 64),Z3882,Z3882⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z5032 u15 15) u109 109),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u121 Z2123 121),(R (R Z5662 u102 102) u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3078 u28 28) u64 64),Z6620,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩,⟨Z4198,Z7474,Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4493 u102 102),(R Z7831 u64 64),(R u4 Z146 4)⟩,⟨Z1189,(R Z5174 u112 112),Z1189,Z1189⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5827 u109 109),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,Z6940,Z3500,Z3500⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4665 u112 112) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 (R u92 Z1637 92) 96),(R Z5308 u126 126),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨(R u53 Z2736 53),(R Z6100 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3760,(R Z7150 u74 74),Z3760,Z3760⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z4955 u15 15) u91 91) u103 103),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u53 Z1877 53),(R Z5531 u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2908,(R Z6348 u64 64),Z2908,Z2908⟩,⟨(R (R Z4080 u15 15) u103 103),(R Z7342 u64 64),(R (R Z4080 u15 15) u103 103),(R (R Z4080 u15 15) u103 103)⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5049 u15 15) u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2220,(R Z5694 u102 102),Z2220,Z2220⟩,⟨Z3237,Z6666,Z3237,Z3237⟩,⟨(R Z4245 u126 126),(R Z7556 u64 64),(R Z4245 u126 126),(R Z4245 u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),(R (R Z4528 u103 103) u112 112),(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5192 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2613,(R (R Z5844 u112 112) u124 124),Z2613,Z2613⟩,⟨Z3594,(R Z7035 u64 64),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z392 1),Z4695,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1706,(R (R (R Z5452 u91 91) u102 102) u126 126),Z1706,Z1706⟩,⟨(R u53 Z2754 53),(R Z6162 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3801,Z7182,Z3801,Z3801⟩⟩,⟨⟨Z748,(R Z4975 u15 15),Z748,Z748⟩,⟨Z1998,Z5558,Z1998,Z1998⟩,⟨(R u121 Z2936 121),Z6440,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z4123,Z7420,Z4123,Z4123⟩⟩,⟨⟨(R u117 Z1059 117),Z5072,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2242,(R Z5724 u103 103),Z2242,Z2242⟩,⟨Z3327,(R Z6736 u74 74),Z3327,Z3327⟩,⟨(R (R Z4342 u91 91) u112 112),(R Z7626 u64 64),(R (R Z4342 u91 91) u112 112),(R (R Z4342 u91 91) u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26680 ok26680)
