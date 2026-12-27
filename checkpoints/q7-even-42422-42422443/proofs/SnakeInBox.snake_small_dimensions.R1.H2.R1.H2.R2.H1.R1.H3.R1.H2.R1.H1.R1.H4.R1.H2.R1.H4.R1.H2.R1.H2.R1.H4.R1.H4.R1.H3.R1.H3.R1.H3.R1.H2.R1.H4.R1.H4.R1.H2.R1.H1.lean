import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s36471 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195163) (lf 7010609509406131847194) (lf 155653)) (node (lf 55528357437477) (lf 1035951068658057312) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228325425) (lf 9298167918430513791028) (lf 4228325425) (lf 4228325425)) (node (lf 1843361) (lf 1022424877887946778) (lf 1843361) (lf 1843361))) (node (node (lf 1384601) (lf 3375437) (lf 7969849215037097885734) (lf 1384601)) (node (lf 11745452195) (lf 1035926877187244060) (lf 11745452195) (lf 11745452195)) (node (lf 15638012101) (lf 9298122885732774887482) (lf 15638012101) (lf 15638012101)) (node (lf 893027) (lf 1022438073504071728) (lf 893027) (lf 893027))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 11879702697) (lf 1144050653250650140) (lf 11879702697) (lf 11879702697)) (node (lf 1761491) (lf 8412724221582542372950) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 6493947545257412608012) (lf 958547) (lf 958547))) (node (node (lf 14698373275) (lf 1008905281503756340) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 1135002771930923054) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388745191374922) (lf 1022435872064864268) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2089211) (lf 5903651739295679725588) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3211559) (lf 7010510433512864399392) (lf 1597579)) (node (lf 8412526040113757855876) (lf 1144039658604183652) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11806195463340117327904) (lf 1008918473160097846) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 107598678076773038304280644) (lf 1022420480244023328) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 13624369291) (lf 3440987) (lf 7969849227131725791292) (lf 13624369291)) (node (lf 103915728511147) (lf 963872580610506780) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 9371981919621785370682) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 1130507972691607612) (lf 2056431) (lf 2056431))) (node (node (lf 10182836929063844724740) (lf 119855827861532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 1135001672419295276) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832672917) (lf 9150593986731289870426) (lf 14832672917) (lf 14832672917)) (node (lf 1859763) (lf 6789140486433576091660) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521685) (lf 139646903238710) (lf 51129505521685) (lf 51129505521685)) (node (lf 4094124061) (lf 8265069182209072152622) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605901) (lf 1022424877082640398) (lf 68725718605901) (lf 68725718605901)) (node (lf 1148555360443678910) (lf 7010501419716539875348) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 188423) (lf 3309873) (lf 7969840204539308245024) (lf 188423)) (node (lf 1035920284480454790) (lf 810742494416699420) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907840311491) (lf 1026940568519524406) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1022421580024102948) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891447050372) (lf 3539303) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 1144026463994478620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832738445) (lf 8412724216084984234060) (lf 14832738445) (lf 14832738445)) (node (lf 1941709) (lf 1022435875420307518) (lf 1941709) (lf 1941709))) (node (node (lf 1253401) (lf 94566925910060) (lf 1253401) (lf 1253401)) (node (lf 846777897163571364) (lf 9298086849239174463532) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384967) (lf 9371981940512506298464) (lf 14564384967) (lf 14564384967)) (node (lf 7986798679) (lf 8117396131735627300876) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819112079) (lf 1117004866834595916) (lf 12819112079) (lf 12819112079)) (node (lf 68723570810909) (lf 9298276001523035996206) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353229) (lf 1022425976996937748) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 6125039690877872898070) (lf 3326211) (lf 3326211)))) (node (node (node (lf 335897) (lf 3506491) (lf 6789194542823244169252) (lf 335897)) (node (lf 12416524455) (lf 963865983540641820) (lf 12416524455) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 1135043453861691446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757233557544) (lf 1022435873809694758) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 2214731791) (lf 3252619) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221903) (lf 1035947767908483100) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 9298140911126400680014) (lf 13893165199) (lf 13893165199)) (node (lf 2089199) (lf 8117206980551277395980) (lf 2089199) (lf 2089199))) (node (node (lf 12416393365) (lf 963865986695086126) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136309) (lf 9298167914032467279916) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691792317210438467608) (lf 1022399588180606988) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 66527500640313) (lf 6936696425724523053070) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 53328528777241) (lf 1135024762902249558) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228309039) (lf 9298077846437966217268) (lf 4228309039) (lf 4228309039)) (node (lf 17114521807) (lf 1022425977131155478) (lf 17114521807) (lf 17114521807)) (node (lf 3326221) (lf 6493974574551758274586) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 8117423161029972967450) (lf 286739)) (node (lf 88255274414891845003001860) (lf 1117015861950873696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516145) (lf 9371981916323250487348) (lf 516145) (lf 516145)) (node (lf 15101272225) (lf 1022438072027676698) (lf 15101272225) (lf 15101272225))) (node (node (lf 1138699) (lf 3457359) (lf 7010591507102250238000) (lf 1138699)) (node (lf 12550758539) (lf 102258474139676) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 1022420481854636088) (lf 909387) (lf 909387))) (node (node (lf 10403094675) (lf 94567060045852) (lf 10403094675) (lf 10403094675)) (node (lf 797232803100295312) (lf 8412499018511429255212) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 9371954913417183887446) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 7969687071156861091852) (lf 811091) (lf 811091))) (node (node (lf 18143888236565) (lf 1135006071204577332) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399648939) (lf 7896044228741662457902) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388194831515674) (lf 1022398488803180558) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8389369917) (lf 6936669407425293664276) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 7010555469509138186272) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1135033558861054054) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624713411) (lf 1144026463994478646) (lf 13624713411) (lf 13624713411)) (node (lf 1062977070778040516) (lf 1022424878290599968) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 42334217805837) (lf 3342685) (lf 8117540273311982485564) (lf 42334217805837)) (node (lf 103915460059277) (lf 1035930175722176540) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124504285601153092) (lf 8043708269816829296716) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1859755) (lf 1022425979681292348) (lf 1859755) (lf 1859755))) (node (node (lf 12147925139) (lf 125351036682247) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 7896044227642150830124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 120960373522580) (lf 9298185953719744233562) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121131109) (lf 6789149493632830849036) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537050976269) (lf 1035930177802911802) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 9298122879135705120814) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555702301) (lf 1044959917650018318) (lf 53332555702301) (lf 53332555702301)) (node (lf 8523817057) (lf 6789194534027151147028) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1237127) (lf 3522869) (lf 7969849211738563002400) (lf 1237127)) (node (lf 2751782949) (lf 963864884028997660) (lf 2751782949) (lf 2751782949)) (node (lf 15369576645) (lf 1026943867054456886) (lf 15369576645) (lf 15369576645)) (node (lf 9076843046387410583718) (lf 1044959919126413348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9961448974183116652550) (lf 3359083) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1433647) (lf 1117005965339246620) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 9371954907919625748556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1022425980218163268) (lf 15906676909) (lf 15906676909))) (node (node (lf 5972893719) (lf 1008900883457245228) (lf 5972893719) (lf 5972893719)) (node (lf 846777897163456660) (lf 8412679162496524402732) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311441649815) (lf 9150621013826612281444) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 7969849200743446724620) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819062935) (lf 1008919575154917454) (lf 12819062935) (lf 12819062935)) (node (lf 139100906021037) (lf 1008905279020384308) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114603739) (lf 1044959918052671508) (lf 17114603739) (lf 17114603739)) (node (lf 3547567) (lf 7305631311597431685142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1106053) (lf 3522881) (lf 7305739405685070168100) (lf 1106053)) (node (lf 15637749925) (lf 1035923578652311580) (lf 15637749925) (lf 15637749925)) (node (lf 4899528773) (lf 8265060181606887161914) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 1022418282294476848) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288604689) (lf 3375485) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1026943867054456860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843407) (lf 9298167932724164952142) (lf 1843407) (lf 1843407)) (node (lf 16040911023) (lf 6493920523659648335884) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139161) (lf 1026916381478387758) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280873) (lf 9298185928430976794668) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272279) (lf 1130491476795719692) (lf 15101272279) (lf 15101272279)) (node (lf 136904835801273) (lf 6936768483318561112078) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813465) (lf 1008926172358901850) (lf 15100813465) (lf 15100813465)) (node (lf 69823216705591) (lf 9371873829932193398836) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465285902542) (lf 1022405086678351898) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3293455) (lf 7305631313796454940698) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 6789140497428692369440) (lf 1335429)) (node (lf 125906229436579) (lf 1144037459580928096) (lf 125906229436579) (lf 125906229436579)) (node (lf 499769) (lf 981886979388424246) (lf 499769) (lf 499769)) (node (lf 811075) (lf 1130493677161185312) (lf 811075) (lf 811075))) (node (node (lf 9597722763) (lf 3490135) (lf 7305766433879904206896) (lf 9597722763)) (node (lf 26941055082509) (lf 123151745204252) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 8486511182484352008250) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 1022424879901212728) (lf 614443) (lf 614443))) (node (node (lf 12013723795) (lf 98965106622492) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9297969755648862617644) (lf 3959873587) (lf 3959873587)) (node (lf 14832836819) (lf 9371972927815693402198) (lf 14832836819) (lf 14832836819)) (node (lf 2056439) (lf 6789122472035066576908) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 123154228576310) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 9150422825756193669166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698569931) (lf 1022407284896333838) (lf 14698569931) (lf 14698569931)) (node (lf 139105000063164) (lf 6125039689778361270292) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 303109) (lf 3506477) (lf 7231952427191074488352) (lf 303109)) (node (lf 88858040197222780681601030) (lf 1135043454465704056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8338874188302428700867) (lf 1144027563506122806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 1130522264463933472) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000834017453136196747268) (lf 3375461) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915728511117) (lf 927853678659469340) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832738507) (lf 8265105227498765598796) (lf 14832738507) (lf 14832738507)) (node (lf 8389501029) (lf 990895278759051324) (lf 8389501029) (lf 8389501029))) (node (node (lf 47832446984211) (lf 136348368306204) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740181) (lf 9371783753541599313964) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 9298276025712291807322) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 6936768482219049484300) (lf 7852564533) (lf 7852564533))) (node (node (lf 85837127663781805736280076) (lf 1135009369739460666) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 9371927869829187059758) (lf 4094074925) (lf 4094074925)) (node (lf 15101305051) (lf 1022407285298987028) (lf 15101305051) (lf 15101305051)) (node (lf 1024121) (lf 7010591491709087449108) (lf 1024121) (lf 1024121)))) (node (node (node (lf 204807) (lf 3522871) (lf 8117450185926272122912) (lf 204807)) (node (lf 3288670245) (lf 1116987273641295900) (lf 3288670245) (lf 3288670245)) (node (lf 47834058006599) (lf 1144037459110920246) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 1130504672680280102) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9961593105863866925062) (lf 3539307) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34637770711055) (lf 1008923970718318620) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 9371981929517390020684) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1957999) (lf 1022435875957178438) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 1116987274514333740) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 8412697176895033917484) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577650887) (lf 9372081021903331885156) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 8117234003248553295886) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564827) (lf 1144027563976278094) (lf 1564827) (lf 1564827)) (node (lf 138551150198964) (lf 1144013269854765108) (lf 138551150198964) (lf 138551150198964)) (node (lf 1843415) (lf 1022408384944848918) (lf 1843415) (lf 1843415)) (node (lf 3227913) (lf 6789194535126662774806) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646727) (lf 3260741) (lf 8117360117232259432486) (lf 1646727)) (node (lf 1400875) (lf 98959670804508) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 8265069188806141919290) (lf 7047028805) (lf 7047028805)) (node (lf 15638241481) (lf 1130506872374657072) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187983) (lf 3473789) (lf 1187983) (lf 1187983)) (node (lf 8781505959233624260750) (lf 1144037459110920220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679505) (lf 9371981930616901648462) (lf 1679505) (lf 1679505)) (node (lf 16040927409) (lf 7969660049559096819724) (lf 16040927409) (lf 16040927409))) (node (node (lf 50031738724379) (lf 1135002772535476270) (lf 50031738724379) (lf 50031738724379)) (node (lf 136351858458776) (lf 9372062976718496792620) (lf 136351858458776) (lf 136351858458776)) (node (lf 16711950553) (lf 1022413881831981068) (lf 16711950553) (lf 16711950553)) (node (lf 1121531562716496056) (lf 7010609502809062080526) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11208532131) (lf 1135026961925505114) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866543) (lf 9371909858729212428340) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321697) (lf 1022413882771505178) (lf 6510321697) (lf 6510321697)) (node (lf 3293461) (lf 6789194537325686030362) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 8117306070738196004896) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1035953267681312868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 3825606689) (lf 1116994970222805046) (lf 3825606689) (lf 3825606689)) (node (lf 1859779) (lf 828750299010629664) (lf 1859779) (lf 1859779))) (node (node (lf 10403045515) (lf 3277145) (lf 7305766438277950718008) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 138546787041308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198019) (lf 9298185936127558189114) (lf 13893198019) (lf 13893198019)) (node (lf 2056429) (lf 1130524465097834552) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 102263641554972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 963864884029079596) (lf 12550824099) (lf 12550824099)) (node (lf 14832787605) (lf 9372062999808240975958) (lf 14832787605) (lf 14832787605)) (node (lf 2056419) (lf 7969714092754625363980) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 136348368306230) (lf 51129237069837) (lf 51129237069837)) (node (lf 9224227823600260169882) (lf 8043699246124900122670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 1130500273023090702) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 7010483405318030360596) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3440943) (lf 8560118000500578123808) (lf 1351813)) (node (lf 127005338443943) (lf 1144052852743716988) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953940559313576148996) (lf 1117010363385823286) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563297027211302) (lf 1022408385884373028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 112711552868493) (lf 3408231) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 1026932871938015260) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738501) (lf 9371909871923351961676) (lf 14832738501) (lf 14832738501)) (node (lf 8389500973) (lf 1044959920737026108) (lf 8389500973) (lf 8389500973))) (node (node (lf 10256777044238889312262) (lf 139646903238684) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 103916265447589) (lf 9371864818334892130348) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788950) (lf 9298185957018279116896) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 8560081960708442816524) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319067) (lf 1008918475777507404) (lf 1319067) (lf 1319067)) (node (lf 8389107757) (lf 9298167915131978907694) (lf 8389107757) (lf 8389107757)) (node (lf 139103053766861) (lf 846758100450377748) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 5903651740395191353366) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598021) (lf 3359035) (lf 8560280130087163756576) (lf 598021)) (node (lf 7046832169) (lf 95661135872028) (lf 7046832169) (lf 7046832169)) (node (lf 98531217821732469624815622) (lf 1144039658134208566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1022421580158320678) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13892968591) (lf 3391859) (lf 13892968591) (lf 13892968591)) (node (lf 97318524510351) (lf 1135024762163740700) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040714439) (lf 8265105228598277226574) (lf 16040714439) (lf 16040714439)) (node (lf 8523735119) (lf 1044959922616074328) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780631) (lf 1144008872412823596) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 9371927868729675431980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 9372081032898448162936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528306077785) (lf 7305586271203111387150) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1564815) (lf 1035945570965700694) (lf 1564815) (lf 1564815)) (node (lf 1564735) (lf 9150422829054728552500) (lf 1564735) (lf 1564735)) (node (lf 17114554583) (lf 846759199962005526) (lf 17114554583) (lf 17114554583)) (node (lf 3178765) (lf 8117414151631694954518) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646725) (lf 3211591) (lf 8560118003799113007142) (lf 1646725)) (node (lf 11745468587) (lf 963869282075574300) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 9371873833230728282170) (lf 14564270279) (lf 14564270279)) (node (lf 16712016073) (lf 1130511270421233712) (lf 16712016073) (lf 16712016073))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 1117019159478976540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 8265123247394833252438) (lf 1728595) (lf 1728595)) (node (lf 1908913) (lf 7010438364923710062604) (lf 1908913) (lf 1908913))) (node (node (lf 12550627475) (lf 98964972421172) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 837765192095285294) (lf 1531963) (lf 1531963)) (node (lf 136904298930377) (lf 1022420478901846028) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 5903633724897170210836) (lf 1040507) (lf 1040507))) (node (node (lf 12013854883) (lf 1026943869269082208) (lf 12013854883) (lf 12013854883)) (node (lf 4228358201) (lf 9371927873127721943092) (lf 4228358201) (lf 4228358201)) (node (lf 1843421) (lf 1022420479841370138) (lf 1843421) (lf 1843421)) (node (lf 3227927) (lf 6936804518712649908250) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 7969840201240773361690) (lf 286725)) (node (lf 55528894341157) (lf 1117015860944044037) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325409) (lf 9371954894725486215220) (lf 4228325409) (lf 4228325409)) (node (lf 15101305049) (lf 1022425977399590938) (lf 15101305049) (lf 15101305049))) (node (node (lf 1646745) (lf 3457357) (lf 8117423167627042734118) (lf 1646745)) (node (lf 12550791339) (lf 1116991671687872540) (lf 12550791339) (lf 12550791339)) (node (lf 1777865) (lf 9371909862027747311674) (lf 1777865) (lf 1777865)) (node (lf 1007725) (lf 1130524464560963632) (lf 1007725) (lf 1007725))) (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (node (lf 11879702673) (lf 1144052852273938460) (lf 11879702673) (lf 11879702673)) (node (lf 1794259) (lf 8486511197877514797142) (lf 1794259) (lf 1794259)) (node (lf 958515) (lf 6789095450437302304780) (lf 958515) (lf 958515))) (node (node (lf 120409073868947) (lf 1026919680013271092) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 1144009971319881774) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388745191374874) (lf 1022438071088152588) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056411) (lf 6125012668180596998164) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335443) (lf 3227943) (lf 8117315077937450762272) (lf 1335443)) (node (lf 1368103) (lf 1144039658738401380) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 1026932871938015286) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 1130506871300915232) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7453250302387237781643) (lf 3473755) (lf 8117423179721670639676) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 981886979388424220) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 9298276008120105762874) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958091) (lf 882808887701962812) (lf 1958091) (lf 1958091))) (node (node (lf 10182836931262867980292) (lf 123154228576284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538930286613) (lf 1144008871808253996) (lf 33538930286613) (lf 33538930286613)) (node (lf 120960776290500) (lf 9298167939321234718810) (lf 120960776290500) (lf 120960776290500)) (node (lf 1728691) (lf 6936714439023520940044) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 139647037456438) (lf 33537319477261) (lf 33537319477261)) (node (lf 8389107771) (lf 9298086850338686091310) (lf 8389107771) (lf 8389107771)) (node (lf 51133398229021) (lf 1022425976594284558) (lf 51133398229021) (lf 51133398229021)) (node (lf 8523849849) (lf 6494001592850987663380) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 319495) (lf 3375413) (lf 8117414157129253093408) (lf 319495)) (node (lf 1035923583082487942) (lf 94561624227868) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15369543875) (lf 1117012562409111606) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 1022424878559035428) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828891648401540) (lf 3178857) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 981897974504865820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15906480269) (lf 8486511192379956658252) (lf 15906480269) (lf 15906480269)) (node (lf 1941677) (lf 1130522266477199422) (lf 1941677) (lf 1941677))) (node (node (lf 1677910037) (lf 837764097751072812) (lf 1677910037) (lf 1677910037)) (node (lf 846777897163571348) (lf 9371873825534146887724) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16577667287) (lf 9298276029010826690656) (lf 16577667287) (lf 16577667287)) (node (lf 7986798647) (lf 7010609501709550452748) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319055) (lf 1135019265209892940) (lf 1319055) (lf 1319055)) (node (lf 68723570745373) (lf 9372062977818008420398) (lf 68723570745373) (lf 68723570745373)) (node (lf 1135030266232520908) (lf 1022435872601735188) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3416479) (lf 6789122477532624715798) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3522875) (lf 7010555471708161441828) (lf 598041)) (node (lf 15637749927) (lf 981880382318559260) (lf 15637749927) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 1144050653250650166) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257893) (lf 1022438072832983078) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473615) (lf 3449251) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 1117012562409111580) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695949) (lf 9371927887421373104206) (lf 1695949) (lf 1695949)) (node (lf 1958095) (lf 5682263784414951669772) (lf 1958095) (lf 1958095))) (node (node (lf 14563877013) (lf 981880385204600878) (lf 14563877013) (lf 14563877013)) (node (lf 8120639543) (lf 9371954890327439704108) (lf 8120639543) (lf 8120639543)) (node (lf 12691900407449987498008) (lf 1022401787203895308) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905775456473) (lf 8117288046444081840142) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214830097) (lf 1144031962022789206) (lf 2214830097) (lf 2214830097)) (node (lf 8523341879) (lf 9371864822732938641460) (lf 8523341879) (lf 8523341879)) (node (lf 1761487) (lf 1022435872735952918) (lf 1761487) (lf 1761487)) (node (lf 3162383) (lf 6789122479731647971354) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 8560262112390119358490) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 1135030260326170720) (lf 99517145063587) (lf 99517145063587)) (node (lf 516129) (lf 9298276004821570879540) (lf 516129) (lf 516129)) (node (lf 1859683) (lf 1130524463084568602) (lf 1859683) (lf 1859683))) (node (node (lf 1006739467) (lf 3490127) (lf 8117396151526836600880) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 113254932594716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 9298140900131284402234) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 1130506872911527992) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 95666437472284) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 9371729710346070769708) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8486529212276024311894) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 8117261023746805940236) (lf 811059) (lf 811059))) (node (node (lf 18143888236557) (lf 1144013270325116980) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399648923) (lf 8043618181331607306286) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853203) (lf 1022399588314824718) (lf 14832853203) (lf 14832853203)) (node (lf 114852565098911132447113276) (lf 7010456383720266088468) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3391789) (lf 8117360113933724549152) (lf 1089541)) (node (lf 30239724199971) (lf 1135033558995271782) (lf 30239724199971) (lf 30239724199971)) (node (lf 13624729795) (lf 1008919572671742006) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 1130511269347491872) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 8117459209618201296958) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 1116994970222805020) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124504285601153036) (lf 8265069198701746569292) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056363) (lf 1130512370738184252) (lf 2056363) (lf 2056363))) (node (node (lf 12147957909) (lf 125353386082332) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025198314593337364) (lf 8264979109117012951084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120960776175764) (lf 9371972930014716657754) (lf 120960776175764) (lf 120960776175764)) (node (lf 8121131061) (lf 7010510422517748121612) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237020685) (lf 1116994971095728186) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 9371909855430677545006) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057693) (lf 1022399588717477908) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040505) (lf 7010555462912068419604) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1368199) (lf 3408183) (lf 8117423164328507850784) (lf 1368199)) (node (lf 3288670247) (lf 981879282806915100) (lf 3288670247) (lf 3288670247)) (node (lf 15369609413) (lf 1035951066443415606) (lf 15369609413) (lf 15369609413)) (node (lf 9076870067985174806694) (lf 1022413883576811558) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593089371192508422) (lf 3391851) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637904994343) (lf 1135020364117164060) (lf 34637904994343) (lf 34637904994343)) (node (lf 1695823) (lf 9298185946023162839116) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 1022435875822960708) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 1008900883591462956) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796967) (lf 9298122878036193493036) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134471) (lf 9298194966416557129828) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 8117423153333391573004) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269911) (lf 1008919575289135182) (lf 1269911) (lf 1269911)) (node (lf 139100905971885) (lf 1035926877187260468) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843419) (lf 1022401787874983958) (lf 1843419) (lf 1843419)) (node (lf 3383707) (lf 7969714098252183502870) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187975) (lf 3547567) (lf 7010609514903689986084) (lf 1187975)) (node (lf 12416589993) (lf 1116988373152940060) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 8486421110491804434490) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 1130504673351368752) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 8781442908838841073806) (lf 1035951066443415580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695889) (lf 9371954909019137376334) (lf 1695889) (lf 1695889)) (node (lf 17114718383) (lf 6789068428839538032652) (lf 17114718383) (lf 17114718383))) (node (node (lf 7969822190145161576596) (lf 1035923580733145134) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614280857) (lf 9371972904725949218860) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384969) (lf 1022407284762116108) (lf 14564384969) (lf 14564384969)) (node (lf 136905708339416) (lf 8117360104038119899150) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 15100813457) (lf 1035947769988956250) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705583) (lf 8265105214304626065460) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1130491477735243802) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 7969714100451206758426) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 6936714450018637217824) (lf 1597573)) (node (lf 99517413531813) (lf 1144037459110920199) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094042145) (lf 1008908577555300406) (lf 4094042145) (lf 4094042145)) (node (lf 811043) (lf 1022408385615937568) (lf 811043) (lf 811043))) (node (node (lf 10403029131) (lf 3178841) (lf 8117423173124600873008) (lf 10403029131)) (node (lf 33538124849165) (lf 125351036895260) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 9150593969139103825978) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 1022435875017654328) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161207443) (lf 8925921308) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 14564352197) (lf 9298194958719975735382) (lf 14564352197) (lf 14564352197)) (node (lf 2023651) (lf 6936696424625011425292) (lf 2023651) (lf 2023651))) (node (node (lf 33537051025429) (lf 123154362794038) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 9297996778346138517550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569883) (lf 1022408384407977998) (lf 14698569883) (lf 14698569883)) (node (lf 139104999932092) (lf 6493974571253223391252) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 565253) (lf 3522861) (lf 7305739403486046912544) (lf 565253)) (node (lf 88859811084653856798556166) (lf 1144050653720461432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1008923970718318646) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1022438072430329888) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017453136398098436) (lf 3424613) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812916909) (lf 963882476215304220) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980237) (lf 8486466156383682871372) (lf 13758980237) (lf 13758980237)) (node (lf 7315693645) (lf 1022438074309378108) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256632912558071889926) (lf 136348502523932) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103915996995749) (lf 8043699245025388494892) (lf 103915996995749) (lf 103915996995749)) (node (lf 65426915254295) (lf 9372063002007264231514) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 7010555458514021908492) (lf 2023543) (lf 2023543))) (node (node (lf 10805797015) (lf 1144016568860000314) (lf 10805797015) (lf 10805797015)) (node (lf 4094074909) (lf 8412724199592309817390) (lf 4094074909) (lf 4094074909)) (node (lf 139103322218715) (lf 1022408384810631188) (lf 139103322218715) (lf 139103322218715)) (node (lf 1024097) (lf 7010609506107596963860) (lf 1024097) (lf 1024097)))) (node (node (node (lf 139269) (lf 3178809) (lf 8117459193125526880288) (lf 139269)) (node (lf 3825541157) (lf 1135001672419213340) (lf 3825541157) (lf 3825541157)) (node (lf 56630687899719) (lf 1035953265466703926) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 846767996055027750) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11745239183) (lf 3285391) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 1026938369496236060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893198023) (lf 9298276018015710412876) (lf 13893198023) (lf 13893198023)) (node (lf 8523735143) (lf 1022438074980466758) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972959257) (lf 1135001673023848492) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 8486484153190006341676) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430036119) (lf 9298276032309361573990) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 5682272792713718054926) (lf 2039929) (lf 2039929))) (node (node (lf 12819030159) (lf 1144027564110495822) (lf 12819030159) (lf 12819030159)) (node (lf 138551150198956) (lf 7896044232040197341236) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843407) (lf 1130494776001740822) (lf 1843407) (lf 1843407)) (node (lf 3260681) (lf 7010555464011580047382) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1187973) (lf 3293509) (lf 6936804525309719674918) (lf 1187973)) (node (lf 3154485291) (lf 837768490630152220) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 8486430117691059191866) (lf 7047159881) (lf 7047159881)) (node (lf 15638241449) (lf 1022421580829409328) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1117018059967332380) (lf 1450033) (lf 1450033)) (node (lf 1843401) (lf 9298276019115222040654) (lf 1843401) (lf 1843401)) (node (lf 1958065) (lf 8117234002149041668108) (lf 1958065) (lf 1958065))) (node (node (lf 50031738707979) (lf 1135002772669693998) (lf 50031738707979) (lf 50031738707979)) (node (lf 1116994424494424216) (lf 9372080991117006307372) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101272217) (lf 792710508485935116) (lf 15101272217) (lf 15101272217)) (node (lf 136904768684216) (lf 8117414147233648443406) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 11476967587) (lf 1144034161046044762) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 8265123228703135580212) (lf 17114325179) (lf 17114325179)) (node (lf 6510288929) (lf 828747000475746330) (lf 6510288929) (lf 6510288929)) (node (lf 3326229) (lf 6936768489915630878746) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 6494001599448057430048) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1117018060839911524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 466993) (lf 1135009369000722486) (lf 466993) (lf 466993)) (node (lf 1859747) (lf 1022418281220735008) (lf 1859747) (lf 1859747))) (node (node (lf 11476787339) (lf 3342681) (lf 8117423177522647384120) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 139646432886812) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698537163) (lf 9371972912422530613306) (lf 14698537163) (lf 14698537163)) (node (lf 1941707) (lf 1044959920468590648) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 112159246352412) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1008900880973873196) (lf 12550824083) (lf 12550824083)) (node (lf 14832836805) (lf 9372081014206750490710) (lf 14832836805) (lf 14832836805)) (node (lf 2056403) (lf 8117288045344570212364) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569883) (lf 136348502523958) (lf 51131384569883) (lf 51131384569883)) (node (lf 1548349) (lf 8265060175009817395246) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 1022418280012775438) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783983) (lf 7305631310497920057364) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1613957) (lf 3457327) (lf 7010609512704666730528) (lf 1613957)) (node (lf 127005338427555) (lf 1144052852273938439) (lf 127005338427555) (lf 127005338427555)) (node (lf 11953940561512800755716) (lf 1135024762163740726) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407277777095) (lf 1022418281489170468) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 774698310208405636) (lf 3424615) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884109) (lf 1035940071326973980) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480325) (lf 8265123241897275113548) (lf 15906480325) (lf 15906480325)) (node (lf 7315497005) (lf 1130531062436134972) (lf 7315497005) (lf 7315497005))) (node (node (lf 14429659287) (lf 139647037456412) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447573) (lf 8043708252224643252268) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419007622332438) (lf 9371972933313251541088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800679) (lf 6936804511016068513804) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805764239) (lf 1026932874287022156) (lf 10805764239) (lf 10805764239)) (node (lf 8389107741) (lf 9371954891426951331886) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 1022420479438716948) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 6125012669280108625942) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204817) (lf 3391803) (lf 6789149506826970382372) (lf 204817)) (node (lf 7046897705) (lf 837765192095219740) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821735768226848774) (lf 1117019159478976566) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282128667113555558440) (lf 1130507971215212582) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600842263877932630150) (lf 3424627) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 1144031961552699420) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893165199) (lf 9298122896727891165262) (lf 13893165199) (lf 13893165199)) (node (lf 8523735087) (lf 1044959922884509788) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393367) (lf 810743599364210734) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 8412724198492798189612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 138001326563388) (lf 1777753) (lf 1777753)) (node (lf 8121032793) (lf 5903651735997144842254) (lf 8121032793) (lf 8121032793))) (node (node (lf 855771900466610318) (lf 1135024762163740677) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4228341815) (lf 9297996781644673400884) (lf 4228341815) (lf 4228341815)) (node (lf 1794263) (lf 1022420479572934678) (lf 1794263) (lf 1794263)) (node (lf 3195149) (lf 8117423158830949711894) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253521) (lf 3260743) (lf 7010609516003201613862) (lf 1253521)) (node (lf 11611234467) (lf 981883680853491740) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 8265105217603160948794) (lf 15638012103) (lf 15638012103)) (node (lf 16712016041) (lf 1022425978875985968) (lf 16712016041) (lf 16712016041))) (node (node (lf 1319057) (lf 3408255) (lf 1319057) (lf 1319057)) (node (lf 97318524526761) (lf 1135033558256893980) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 9150566962934502342742) (lf 6107619411) (lf 6107619411)) (node (lf 130857723297968) (lf 8117243009348296425484) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14698111123) (lf 837768495663366196) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 918829986595913774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930329) (lf 1022421578413490188) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007707) (lf 6789077440436839301140) (lf 1007707) (lf 1007707))) (node (node (lf 8338730055520019054755) (lf 1026943867054456839) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228358193) (lf 8412724202890844700724) (lf 4228358193) (lf 4228358193)) (node (lf 15101304993) (lf 1130506870898262042) (lf 15101304993) (lf 15101304993)) (node (lf 3277079) (lf 7010591495007622332442) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155659) (lf 3277083) (lf 8117414153830718210074) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1117015861816655968) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 516153) (lf 9371972909123995729972) (lf 516153) (lf 516153)) (node (lf 123709890961569) (lf 1022435873004388378) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1646761) (lf 3490125) (lf 7305793449980110340134) (lf 1646761)) (node (lf 11745452171) (lf 1135006070465789980) (lf 11745452171) (lf 11745452171)) (node (lf 1908937) (lf 8265123232001670463546) (lf 1908937) (lf 1908937)) (node (lf 893003) (lf 1044959919931719728) (lf 893003) (lf 893003))) (node (node (lf 1812127763) (lf 3277185) (lf 1812127763) (lf 1812127763)) (node (lf 11879686313) (lf 783720896786710572) (lf 11879686313) (lf 11879686313)) (node (lf 1728707) (lf 9150593984532266614870) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 6936669403027247153164) (lf 974947) (lf 974947))) (node (node (lf 120409073868939) (lf 1116991672560844852) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559979) (lf 7527109347266800336942) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388745191309338) (lf 1130524462145044492) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056379) (lf 6493947549655459119124) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597587) (lf 3260711) (lf 6789194540624220913696) (lf 1597587)) (node (lf 30239724216359) (lf 1117019160351539302) (lf 30239724216359) (lf 30239724216359)) (node (lf 4765294659) (lf 1117004865827602486) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1022421579755667488) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1155085) (lf 3490139) (lf 8560145037491505184828) (lf 1155085)) (node (lf 103915460059301) (lf 1008908577555300380) (lf 103915460059301) (lf 103915460059301)) (node (lf 1679437) (lf 9372062984415078187066) (lf 1679437) (lf 1679437)) (node (lf 1958059) (lf 1022424880169648188) (lf 1958059) (lf 1958059))) (node (node (lf 10182836931263069331460) (lf 123154362794012) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638464533) (lf 7527109346167288709164) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960776290452) (lf 9371954915616207143002) (lf 120960776290452) (lf 120960776290452)) (node (lf 1126035161941164210) (lf 7010501415318493364236) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 51129505521677) (lf 1008908580038639674) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504365) (lf 9371873826633658515502) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605853) (lf 1022435872199081998) (lf 68725718605853) (lf 68725718605853)) (node (lf 8523849825) (lf 6789149498030877360148) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 581639) (lf 3424565) (lf 8560136014899087638560) (lf 581639)) (node (lf 1035923583015338118) (lf 837764092583575580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758963909) (lf 1135026961187029046) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394278) (lf 1022425978070679588) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1008919572671741980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 9150593979034708475980) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 1130524465500487742) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214797335) (lf 927836090164428844) (lf 2214797335) (lf 2214797335)) (node (lf 828761849185206420) (lf 8043744281021662281772) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564384919) (lf 9372063005305799114848) (lf 14564384919) (lf 14564384919)) (node (lf 7986667575) (lf 7969840193544191967244) (lf 7986667575) (lf 7986667575))) (node (node (lf 1564833) (lf 1135019265344110668) (lf 1564833) (lf 1564833)) (node (lf 103916399665325) (lf 9372080992216517935150) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101288663) (lf 1022438071625023508) (lf 15101288663) (lf 15101288663)) (node (lf 3449251) (lf 6936696430122569564182) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598057) (lf 3350935) (lf 6936804524210208047140) (lf 598057)) (node (lf 11879653541) (lf 1008901980485435420) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 1144052852273938486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 1044959919260631078) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (node (lf 131403384938639) (lf 1135026961187029020) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893214353) (lf 8486511193479468286030) (lf 13893214353) (lf 13893214353)) (node (lf 1958063) (lf 5903624713299868942348) (lf 1958063) (lf 1958063))) (node (node (lf 12416458905) (lf 1008901982968873006) (lf 12416458905) (lf 12416458905)) (node (lf 8120639541) (lf 8486529189186280128556) (lf 8120639541) (lf 8120639541)) (node (lf 12691900403601495359512) (lf 1130488178260787212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775456441) (lf 6936723447322287325198) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6509830173) (lf 1144031962157006934) (lf 6509830173) (lf 6509830173)) (node (lf 8523341871) (lf 9150512901047276126260) (lf 8523341871) (lf 8523341871)) (node (lf 2089175) (lf 1022438071759241238) (lf 2089175) (lf 2089175)) (node (lf 3211535) (lf 6936696432321592819738) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3178785) (lf 6125057710773940551712) (lf 1138821)) (node (lf 99517413499043) (lf 1135030260460388448) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094107697) (lf 9372062981116543303732) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 1044959918455324698) (lf 827491) (lf 827491))) (node (node (lf 1812045835) (lf 3424599) (lf 7010609521500759752752) (lf 1812045835)) (node (lf 1417261) (lf 117653515976732) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 9371927876426256826426) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 1022421581366280248) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 95666571690012) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 6862999537914772619308) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 9150611998930776129622) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 6125039685380314759180) (lf 679987) (lf 679987))) (node (node (lf 33537319477275) (lf 1144013270459334708) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399583387) (lf 8264979110216524578862) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853195) (lf 1022405085873045518) (lf 14832853195) (lf 14832853195)) (node (lf 139104127525053) (lf 7969687075554907602964) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 106501) (lf 3440941) (lf 6936804522011184791584) (lf 106501)) (node (lf 56628003266595) (lf 1144040758115811430) (lf 56628003266595) (lf 56628003266595)) (node (lf 14161600707) (lf 1117005965339246646) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 1022425977802244128) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 81000833945388945089052676) (lf 3375457) (lf 8117540274411494113342) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1135009369000722460) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 9298086866831360507980) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1663147) (lf 972880880249536572) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 126452763508764) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447603) (lf 8486340038001930223660) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 9298194960918998990938) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 8117315066942334484492) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569877) (lf 1116994971229945914) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 8265123225404600696878) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718491165) (lf 1022401787740766228) (lf 68725718491165) (lf 68725718491165)) (node (lf 1040481) (lf 8117360107336654782484) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1630343) (lf 3424567) (lf 8560145022098342395936) (lf 1630343)) (node (lf 3825541159) (lf 1008900880973791260) (lf 3825541159) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 1117015860944044086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1130500274633703462) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723237347941498886) (lf 3457387) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189316623) (lf 1144027563506122780) (lf 26941189316623) (lf 26941189316623)) (node (lf 1504262753983479878) (lf 9371972922318135263308) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16980484269) (lf 1022438074846249028) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410069) (lf 1026915281966759980) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796951) (lf 9371909854331165917228) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134423) (lf 9371981942711529554020) (lf 14430134423) (lf 14430134423)) (node (lf 17114783975) (lf 8560262104693537964044) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819062927) (lf 1135020364721520718) (lf 12819062927) (lf 12819062927)) (node (lf 103916332548268) (lf 1116991671687888948) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101255887) (lf 1022405086409916438) (lf 15101255887) (lf 15101255887)) (node (lf 3178761) (lf 8117288050842128351254) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253511) (lf 3178821) (lf 8117423166527531106340) (lf 1253511)) (node (lf 15637815465) (lf 1135002771930857500) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 9298077849736501100602) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 846773493613166640) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715087) (lf 3416479) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715651726) (lf 1117015860944044060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679561) (lf 9371972923417646891086) (lf 1679561) (lf 1679561)) (node (lf 16040714415) (lf 6936642381429482881036) (lf 16040714415) (lf 16040714415))) (node (node (lf 1269787) (lf 1116988374025961518) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 9371981911925203976236) (lf 101716906541208) (lf 101716906541208)) (node (lf 16711885015) (lf 1022408384273760268) (lf 16711885015) (lf 16711885015)) (node (lf 136905708339384) (lf 6936804512115580141582) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 123156108083344) (lf 1117012563281772634) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216672815) (lf 9150548929844295155764) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321753) (lf 1022407285701640218) (lf 6510321753) (lf 6510321753)) (node (lf 3227925) (lf 8117288053041151606810) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 7010501426313609642016) (lf 1138823)) (node (lf 125905692598437) (lf 1144037459715145824) (lf 125905692598437) (lf 125905692598437)) (node (lf 499761) (lf 1026922976333217846) (lf 499761) (lf 499761)) (node (lf 1876195) (lf 1022413883174158368) (lf 1876195) (lf 1876195))) (node (node (lf 11476770955) (lf 3211609) (lf 7010609525898806263864) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 126450682740764) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698520779) (lf 9298167921729048674362) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 990893079735795768) (lf 1958125) (lf 1958125))) (node (node (lf 12013756563) (lf 9060139036) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 918828887084285996) (lf 12148170915) (lf 12148170915)) (node (lf 14564352149) (lf 9371981935014948159574) (lf 14564352149) (lf 14564352149)) (node (lf 2023635) (lf 7010483400919983849484) (lf 2023635) (lf 2023635))) (node (node (lf 51129237069845) (lf 125353251864630) (lf 51129237069845) (lf 51129237069845)) (node (lf 9224227824150619963546) (lf 9371783754641110941742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698504347) (lf 1130494775464869902) (lf 14698504347) (lf 14698504347)) (node (lf 1139548160517701820) (lf 6789122476433113088020) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1155205) (lf 3359023) (lf 7969822190140798730272) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 1144050653854679160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953832472922519257092) (lf 1026938369496236086) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 1130524463487221792) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95117487743115) (lf 3457381) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 981896874993221660) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 9150548943038434689100) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315693613) (lf 1130524465366270012) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256777027746147745798) (lf 138547391594524) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 103915996995733) (lf 8265060173910305767468) (lf 103915996995733) (lf 103915996995733)) (node (lf 47834326425623) (lf 9372081016405773746266) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 7231916387398939181068) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797007) (lf 1144016568994218042) (lf 10805797007) (lf 10805797007)) (node (lf 8389107765) (lf 8486511175887282241582) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 1022413882368851988) (lf 14832853197) (lf 14832853197)) (node (lf 991329) (lf 8117414150532183326740) (lf 991329) (lf 991329)))) (node (node (node (lf 204805) (lf 3277113) (lf 8117540257918819696672) (lf 204805)) (node (lf 7046766629) (lf 1144008871808172060) (lf 7046766629) (lf 7046766629)) (node (lf 56630687948871) (lf 1117018059967332406) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 1022420480646676518) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11745222795) (lf 3482023) (lf 11745222795) (lf 11745222795)) (node (lf 97318524510375) (lf 1035945568885194780) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695947) (lf 9372062994310682837068) (lf 1695947) (lf 1695947)) (node (lf 7449927759) (lf 1044959921408114758) (lf 7449927759) (lf 7449927759))) (node (node (lf 5973155865) (lf 1135001673158066220) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 9150566939844758159404) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 9372063008604333998182) (lf 16577650839) (lf 16577650839)) (node (lf 8121131113) (lf 5903633721598635327502) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237135) (lf 1008923973201428566) (lf 1237135) (lf 1237135)) (node (lf 1135011022429913260) (lf 8264979113515059462196) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2089185) (lf 1022413882503069718) (lf 2089185) (lf 2089185)) (node (lf 3293449) (lf 6936804516513626652694) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253509) (lf 3342661) (lf 7010591501604692099110) (lf 1253509)) (node (lf 3959791659) (lf 918833285130780700) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 9150512904345811009594) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 1130507971886301232) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (node (lf 3288719405) (lf 1135032458745249820) (lf 3288719405) (lf 3288719405)) (node (lf 1843345) (lf 9372062995410194464846) (lf 1843345) (lf 1843345)) (node (lf 1941737) (lf 5903633720499123699724) (lf 1941737) (lf 1941737))) (node (node (lf 10404224881745549475850) (lf 1144009971790233646) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 136351858360472) (lf 8264952088618760306734) (lf 136351858360472) (lf 136351858360472)) (node (lf 16711885001) (lf 1022418279878557708) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 7305766415188206534670) (lf 2056315) (lf 2056315))) (node (node (lf 12013838499) (lf 1144034161180262490) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 9150566944242804670516) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401323098144) (lf 1022418280818081818) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3162391) (lf 7010555466210603302938) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 6789149504627947126816) (lf 1204363)) (node (lf 8412526037914533249156) (lf 1135032459349426276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 466977) (lf 1144016568389681206) (lf 466977) (lf 466977)) (node (lf 1876069) (lf 1130504672277626912) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3359067) (lf 7231979464182001549372) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 918836583665713180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893197963) (lf 9150620990736868098106) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 855787289937690684) (lf 1941675) (lf 1941675))) (node (node (lf 83417800140907063963435012) (lf 113258757996572) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 837768498751226002) (lf 1026915279751790636) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14832836757) (lf 8412724223781565628506) (lf 14832836757) (lf 14832836757)) (node (lf 2056371) (lf 8560009903114404757516) (lf 2056371) (lf 2056371))) (node (node (lf 18143888187405) (lf 138547391594550) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124085) (lf 9298077843139431333934) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057755) (lf 846754801915494414) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783935) (lf 7969714097152671875092) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1105927) (lf 3522863) (lf 7231970441589584003104) (lf 1105927)) (node (lf 783718705347707014) (lf 1144052852877934716) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13490495683) (lf 1144031961552699446) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288167) (lf 846766896543399972) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 918813498284261508) (lf 3457383) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6936768500368374268044) (lf 1117004865827602460) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758931085) (lf 9298140910026889052236) (lf 13758931085) (lf 13758931085)) (node (lf 1941733) (lf 1022424880303865918) (lf 1941733) (lf 1941733))) (node (node (lf 14429642899) (lf 783720902088310828) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 8265069181109560524844) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384979) (lf 9150621011627589025888) (lf 14564384979) (lf 14564384979)) (node (lf 8523800663) (lf 7010591487311040937996) (lf 8523800663) (lf 8523800663))) (node (node (lf 12819112087) (lf 1035940073541779532) (lf 12819112087) (lf 12819112087)) (node (lf 33538661785629) (lf 9298185929530488422446) (lf 33538661785629) (lf 33538661785629)) (node (lf 16980386013) (lf 1022421578950361108) (lf 16980386013) (lf 16980386013)) (node (lf 3260675) (lf 7010456384819777716246) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335889) (lf 3440955) (lf 7010510435711887654948) (lf 335889)) (node (lf 11342766245) (lf 918829986595848220) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 1135033558256894006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 1022424878693253158) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (node (lf 97318524477583) (lf 1008926169741606940) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695887) (lf 9371909873022863589454) (lf 1695887) (lf 1695887)) (node (lf 7449731119) (lf 5903597691702104670220) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877015) (lf 95666437537838) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 8486511174787770613804) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 1022395190134030348) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032761) (lf 7010456380421731205134) (lf 8121032761) (lf 8121032761))) (node (node (lf 1318945) (lf 1135024762768031830) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 9371783757939645825076) (lf 4228341807) (lf 4228341807)) (node (lf 1794255) (lf 1130507970141470742) (lf 1794255) (lf 1794255)) (node (lf 3244301) (lf 6051252716781923729434) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384593) (lf 3293511) (lf 8117414160427787976742) (lf 1384593)) (node (lf 12550774955) (lf 1008905279020367900) (lf 12550774955) (lf 12550774955)) (node (lf 1646789) (lf 8486466146488078221370) (lf 1646789) (lf 1646789)) (node (lf 9150634525732254580904) (lf 1022435874480783408) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1450129) (lf 3441023) (lf 1450129) (lf 1450129)) (node (lf 97318524526737) (lf 1144040757645852700) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107586627) (lf 9298140915524447191126) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 5903651734897633214476) (lf 974965) (lf 974965))) (node (node (lf 12550627467) (lf 837768495797583924) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 1008901980485500974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9150593986187843141784) (lf 1022424876948422668) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007675) (lf 7969669061156398088212) (lf 1007675) (lf 1007675))) (node (node (lf 1351717) (lf 1026943869403299936) (lf 1351717) (lf 1351717)) (node (lf 4228358177) (lf 8486511179185817124916) (lf 4228358177) (lf 4228358177)) (node (lf 1843417) (lf 1022421579353014298) (lf 1843417) (lf 1843417)) (node (lf 3293463) (lf 7969822186842263846938) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286731) (lf 3375389) (lf 7969849208440028119066) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1117015860944044039) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228259873) (lf 9150620987438333214772) (lf 4228259873) (lf 4228259873)) (node (lf 15101304993) (lf 1130522264061280282) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379454317793767374980) (lf 3440975) (lf 6936804530807277813808) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 1144013269854748700) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 8486484160886587736122) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 846777891659677752) (lf 892971) (lf 892971))) (node (node (lf 10134659219) (lf 138547391594503) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 8264925065921484406828) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 9298167937122211463254) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 7010456379322219577356) (lf 974931) (lf 974931))) (node (node (lf 981886983751221386) (lf 1135006071070359604) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 7600896323561772761134) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584816600607743361050) (lf 1044959917515800588) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2072701) (lf 6789095454835348815892) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 3309863) (lf 6936768493214165762080) (lf 1597603)) (node (lf 56628003282983) (lf 1117019160485757030) (lf 56628003282983) (lf 56628003282983)) (node (lf 13356277955) (lf 1135019264605519926) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1130507970812559392) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 24740957888523) (lf 3539291) (lf 8117459208518689669180) (lf 24740957888523)) (node (lf 95119232770189) (lf 1026922976333217820) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 9372080998813587701818) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 891816086956720188) (lf 1859787) (lf 1859787))) (node (node (lf 99516071190675) (lf 125353251864604) (lf 99516071190675) (lf 99516071190675)) (node (lf 33538661720085) (lf 7600896322462261133356) (lf 33538661720085) (lf 33538661720085)) (node (lf 118761350267028) (lf 8486529214475047567450) (lf 118761350267028) (lf 118761350267028)) (node (lf 8389599349) (lf 6494001588452941152268) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384602653) (lf 1008908580172857402) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504349) (lf 8265105211006091182126) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057741) (lf 1022438071222370318) (lf 68725987057741) (lf 68725987057741)) (node (lf 1040509) (lf 8117315071340380995604) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1171591) (lf 3473717) (lf 7231979448788838760480) (lf 1171591)) (node (lf 1384489) (lf 918828887084204060) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 1144034160575987766) (lf 125907840344261) (lf 125907840344261)) (node (lf 8781695141208057757862) (lf 1022435873675477028) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 43433863553039) (lf 3309929) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488437388) (lf 1035941170838618140) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 9298167931624653324364) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676941) (lf 1044959920871243838) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825410071) (lf 963864887183458348) (lf 3825410071) (lf 3825410071)) (node (lf 846776247694688404) (lf 8265105209906579554348) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804250415303) (lf 9372081019704308629600) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114800375) (lf 8117414146134136815628) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403111055) (lf 1144026464464650316) (lf 10403111055) (lf 10403111055)) (node (lf 139100906021045) (lf 981883680853508148) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101288655) (lf 1130524462681915412) (lf 15101288655) (lf 15101288655)) (node (lf 3514795) (lf 7010483406417541988374) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3375425) (lf 7010591500505180471332) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 1026916379263352860) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 7896125300132025040954) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 828759095103651888) (lf 16712016103) (lf 16712016103))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 7010555477762724118670) (lf 1144034160575987740) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1695945) (lf 9150593980134220103758) (lf 1695945) (lf 1695945)) (node (lf 17114718439) (lf 6124985642184786214924) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563942553) (lf 1008901983103090734) (lf 14563942553) (lf 14563942553)) (node (lf 94300641405253634983526424) (lf 9150611975841031946284) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12691900407449987383320) (lf 1022405085738827788) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775325369) (lf 8117315068041846112270) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10625756950164750401552) (lf 1008926172224684122) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 34638576148527) (lf 9298086853637220974644) (lf 34638576148527) (lf 34638576148527)) (node (lf 2089167) (lf 1044959918186889238) (lf 2089167) (lf 2089167)) (node (lf 3244303) (lf 7010483408616565243930) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 6493992592248802672672) (lf 1204357)) (node (lf 125905692565667) (lf 1144037459110920197) (lf 125905692565667) (lf 125905692565667)) (node (lf 4094107681) (lf 9372080995515052818484) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 1022407286104293408) (lf 843875) (lf 843875))) (node (node (lf 1812062219) (lf 3473751) (lf 8117414165925346115632) (lf 1812062219)) (node (lf 33538393350181) (lf 119852807667740) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 8412724206189379584058) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 1130507972423172152) (lf 811051) (lf 811051))) (node (node (lf 10403111059) (lf 98964972404764) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8264952087519248678956) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 9298185951520720978006) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 6493974566855176880140) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521691) (lf 102263507337270) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015911211163) (lf 8486340039101441851438) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853147) (lf 1130491476929937422) (lf 14832853147) (lf 14832853147)) (node (lf 139105000063196) (lf 8117261028144852451348) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 172037) (lf 3457325) (lf 7010591498306157215776) (lf 172037)) (node (lf 56628540203047) (lf 1144040758250029158) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 1135020364117164086) (lf 14161633475) (lf 14161633475)) (node (lf 1044961022799544484) (lf 1022435873407041568) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 8560280146579838173246) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 1144016568389681180) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980293) (lf 9371873843126332932172) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023323630321834) (lf 1022435875286089788) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1237015) (lf 126452897726492) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 9297996777246626889772) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587159) (lf 9371981937213971415130) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566517) (lf 6789194529629104635916) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569869) (lf 1135009369605242938) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 9298140893534214635566) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441746460) (lf 1022405086275698708) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8389599329) (lf 6936804515414115024916) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 139271) (lf 3473719) (lf 7305793446681575456800) (lf 139271)) (node (lf 7046766631) (lf 1035922479140667420) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 1135030259721961526) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1022418281623388198) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105863934074886) (lf 3506539) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637904994319) (lf 981902372551442460) (lf 34637904994319) (lf 34637904994319)) (node (lf 1504262753983479822) (lf 9298194953222417596492) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 15906480301) (lf 1044959921273897028) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893717) (lf 1035922481221517356) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 8265123224305089069100) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 9372063007504822370404) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 5903624714399380570126) (lf 17114783959) (lf 17114783959))) (node (node (lf 1269903) (lf 1135020364855738446) (lf 1269903) (lf 1269903)) (node (lf 1135011022429913260) (lf 1135006070465806388) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 17114603735) (lf 1022407285433204758) (lf 17114603735) (lf 17114603735)) (node (lf 3211529) (lf 6936723451720333836310) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384583) (lf 3195205) (lf 6936768496512700645414) (lf 1384583)) (node (lf 15637881001) (lf 1144009971319816220) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 9371864826031473524794) (lf 5973286981) (lf 5973286981)) (node (lf 16712016101) (lf 1022420481317765168) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456911) (lf 3441021) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 1135030259721961500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1843405) (lf 9298194954321929224270) (lf 1843405) (lf 1843405)) (node (lf 1958121) (lf 7010429357724455305228) (lf 1958121) (lf 1958121))) (node (node (lf 50029725442059) (lf 1116988374160179246) (lf 50029725442059) (lf 50029725442059)) (node (lf 136351858458792) (lf 9298276000423524368428) (lf 136351858458792) (lf 136351858458792)) (node (lf 136904298930391) (lf 792710506875322380) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708208312) (lf 7010591488410552565774) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2617548835) (lf 1135026961791287386) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 9298122882434240004148) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800609) (lf 1022408385213284378) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277077) (lf 7010510430214329516058) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 7231862355198526914592) (lf 1204359)) (node (lf 125906229502117) (lf 1035953267547095140) (lf 125906229502117) (lf 125906229502117)) (node (lf 499745) (lf 1035930175722176566) (lf 499745) (lf 499745)) (node (lf 1892579) (lf 1130500274231050272) (lf 1892579) (lf 1892579))) (node (node (lf 13624254603) (lf 3227993) (lf 8117414170323392626744) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 136347495350300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 9371954898024021098554) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 1022438074040942648) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 102263507337244) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 927836086473244716) (lf 12148170899) (lf 12148170899)) (node (lf 14832787653) (lf 9298276023513268551766) (lf 14832787653) (lf 14832787653)) (node (lf 2023603) (lf 7231844329804901122060) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025421) (lf 126452763508790) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224218816401005428890) (lf 7896125293534955274286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 1022413881966198798) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2089087) (lf 6936696429023057936404) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1220741) (lf 3408175) (lf 8117396142730743578656) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 1144052852273938437) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 1035945568885194806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1044959918857977888) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835723) (lf 3359079) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304812884133) (lf 1008918473160097820) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 9298122895628379537484) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 1044938474623098940) (lf 8389501005) (lf 8389501005))) (node (node (lf 84023517546404981246148614) (lf 138547525812252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 9298077842039919706156) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 9150612004428334268512) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 8117360102938608271372) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819112091) (lf 1008918475643289676) (lf 12819112091) (lf 12819112091)) (node (lf 4094009373) (lf 9150593962542034059310) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 1022418280415428628) (lf 16980353243) (lf 16980353243)) (node (lf 1729451534465302624) (lf 8117423157731438084116) (lf 1729451534465302624) (lf 1729451534465302624)))) (node (node (node (lf 335877) (lf 3309881) (lf 8560262115688654241824) (lf 335877)) (node (lf 3825606697) (lf 810743593928343580) (lf 3825606697) (lf 3825606697)) (node (lf 98531217785703672605851654) (lf 1135032458745249846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 1130506871703568422) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113811198697611) (lf 3359091) (lf 113811198697611) (lf 113811198697611)) (node (lf 105015240155307) (lf 1117010363385823260) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695943) (lf 9372081008709192351820) (lf 1695943) (lf 1695943)) (node (lf 7449927727) (lf 1022438076188426328) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 1144008872278605868) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 9298140892434703007788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 9372081023002843512934) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131097) (lf 6936651389728249266190) (lf 8121131097) (lf 8121131097))) (node (node (lf 1564823) (lf 1008923973335646294) (lf 1564823) (lf 1564823)) (node (lf 138551150149804) (lf 8486340042399976734772) (lf 138551150149804) (lf 138551150149804)) (node (lf 14698602703) (lf 1022418280549646358) (lf 14698602703) (lf 14698602703)) (node (lf 3326217) (lf 7010609507207108591638) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384581) (lf 3162439) (lf 7231952430489609371686) (lf 1384581)) (node (lf 3959808043) (lf 927840484519739420) (lf 3959808043) (lf 3959808043)) (node (lf 1646791) (lf 9298086856935755857978) (lf 1646791) (lf 1646791)) (node (lf 136904835899561) (lf 1022424879364341808) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1187981) (lf 3359103) (lf 1187981) (lf 1187981)) (node (lf 3288702993) (lf 1144039658134208540) (lf 3288702993) (lf 3288702993)) (node (lf 1008919579920498832) (lf 9372081009808703979598) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1941681) (lf 6124994649384040972300) (lf 1941681) (lf 1941681))) (node (node (lf 10404368996933625331722) (lf 1144009971924451374) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1116994424494424216) (lf 9371756733043346669614) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16711884953) (lf 846753702403866636) (lf 16711884953) (lf 16711884953)) (node (lf 1024123) (lf 8117423154432903200782) (lf 1024123) (lf 1024123))) (node (node (lf 11476983971) (lf 1026943867054456837) (lf 11476983971) (lf 11476983971)) (node (lf 139650796044462) (lf 9298140896832749518900) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101305049) (lf 846761398985261082) (lf 15101305049) (lf 15101305049)) (node (lf 3211543) (lf 8117360110635189665818) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 6936723457217891975200) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1135032459483644004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 401441) (lf 963882476215304246) (lf 401441) (lf 401441)) (node (lf 57731139018789) (lf 846764697520144416) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11476885643) (lf 3391835) (lf 7305766440476973973564) (lf 11476885643)) (node (lf 97318390292645) (lf 927843783054671900) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 9298194943326812946490) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 1022421581634715708) (lf 1958115) (lf 1958115))) (node (node (lf 10182728842672787832836) (lf 117656804573212) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1482805) (lf 1035922479140749356) (lf 1482805) (lf 1482805)) (node (lf 14564237461) (lf 8486511200076538052698) (lf 14564237461) (lf 14564237461)) (node (lf 1859795) (lf 6493992581253686394892) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477269) (lf 138547525812278) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094124077) (lf 9371864819434403758126) (lf 4094124077) (lf 4094124077)) (node (lf 53332555816989) (lf 1130507969604599822) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114718399) (lf 8117288049742616723476) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 122887) (lf 3211569) (lf 7305757417884556427296) (lf 122887)) (node (lf 8486285992611741450374) (lf 783720896249823260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758931139) (lf 1008926169741606966) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 1022420480512458788) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046280383705464964) (lf 3506535) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1135019264605519900) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906611405) (lf 9371927886321861476428) (lf 15906611405) (lf 15906611405)) (node (lf 2072813) (lf 1022425979815510078) (lf 2072813) (lf 2072813))) (node (node (lf 963853893275631750) (lf 810742499852582956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996881045) (lf 8412643133699505373228) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 9298194964217533874272) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 7969822179145682452492) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319063) (lf 1117004866700378188) (lf 1319063) (lf 1319063)) (node (lf 68723570810925) (lf 9371972905825460846638) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103322218701) (lf 1022424877485293588) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293443) (lf 6051252714582900473878) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598033) (lf 3473723) (lf 7305658340891777351716) (lf 598033)) (node (lf 11879653543) (lf 927837185984806940) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 1144040757645852726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757367775272) (lf 1022425978204897318) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1140973581) (lf 3539315) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155279) (lf 1026940568519524380) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893198023) (lf 8265123242996786741326) (lf 13893198023) (lf 13893198023)) (node (lf 1958119) (lf 7010402336126691033100) (lf 1958119) (lf 1958119))) (node (node (lf 10805780629) (lf 837765197128482862) (lf 10805780629) (lf 10805780629)) (node (lf 3825655861) (lf 9150593961442522431532) (lf 3825655861) (lf 3825655861)) (node (lf 12691900407449987498056) (lf 1022398488668962828) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8120901689) (lf 6051252710184853962766) (lf 8120901689) (lf 8120901689))) (node (node (lf 2214830105) (lf 1135024762163740679) (lf 2214830105) (lf 2214830105)) (node (lf 8523341883) (lf 8265060178308352278580) (lf 8523341883) (lf 8523341883)) (node (lf 2089179) (lf 1022424877619511318) (lf 2089179) (lf 2089179)) (node (lf 3260685) (lf 6125039693076896153626) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646737) (lf 3342663) (lf 7231979452087373643814) (lf 1646737)) (node (lf 11611234443) (lf 1026919677798285340) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 9150548933142830039098) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 1130522265537675312) (lf 909421) (lf 909421))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 1135043453861691420) (lf 11879702701) (lf 11879702701)) (node (lf 6107586579) (lf 9371927891819419615318) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 6125012663782550487052) (lf 958563) (lf 958563))) (node (node (lf 14698111115) (lf 981883683739484212) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 1116988373153005614) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1022425976460066828) (lf 1794139) (lf 1794139)) (node (lf 2072827) (lf 8117243013746342936596) (lf 2072827) (lf 2072827))) (node (node (lf 29140078338083) (lf 1035951068523839584) (lf 29140078338083) (lf 29140078338083)) (node (lf 516157) (lf 9150593965840568942644) (lf 516157) (lf 516157)) (node (lf 15101272225) (lf 1130507970409906202) (lf 15101272225) (lf 15101272225)) (node (lf 3326231) (lf 8117396139432208695322) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p36471 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db2687cbbd1a1d46a671384171d41343e0408083236a46a40b48d0ea3531e048da8d510e221dbc2bd91a8a36b1e043d391bd0af646d28dec7850f021e9c64d87110ed61dbc37c836b02ca30141d491bb9ce2107c71151b98f4e46d63d98d3aa34f01043fb81349d8727e44fe8086977b1c448d3876f1d862ef43d387810f6615c469d51a7a36a469c33c826f1d862ef48d9c781236546d63c291b4a36f038c0748d8ea36b0dac1e851b38f4e42e43d984f51a7546c685e884aa35f159c3e9c0670fa622628d5c33b07a1469e7618bbd0f021c4435086fb0ed609ac07e848302d21e9c85c513b808e0bc285cca211446021a761c7190d421e1433791a70df618ac15583ce9c0f03c40434dff810e13d48d44d0f943e1e046a8871b0f5a34e427a911d0bf2149264cc169010d2ef63c28c990f0634a43c08d5107361dd457a8171217216645de8d0f07be22925decbbd0f0634a43c28c9915ea05c43c08d511c0e0f7c6ff4e07977a1e0c694878519322bd40b881c50ba237ac69c85f30ada381a5dec1d11779229639e84fb0b062294457886112020dfc3458798977b46ac85c8af50f0a32643c18d290f0235441cd86ab039e06e471383d31d8646942e88bbd1a1e1b6c39e913a9d871e0c3c08d390b8617cc761856d235b138c2f451ab8f0a32643c083df1aa142e63c08d51217246a63d68d38a1731e0c694878519322bd40b88a1d0f02354435584ef1996168c70590b9235236148d58099235a074476251ad87b20fac8d28bbca3571e0c3c281870212371c0ce81b91c6946a604984f5017942e63c18d290f0a326457a81711996168c7058a1d16d202a485c8d84a34f1c64388866f0eda0ce431551a585fe468e37282eca3430dfc8cc8588a33f10b42138522a33b07941dd9042a3370c6c18c9156a2cb1e043759164a333218c43588a6a32f1e043a686e70f4144de3c19136a26b1dfc89a5173a2e61e82446c8e311194656457888aa32705a4135919181fa021a875c77d02e2168c875518f90d6218a8c6c84f2317235445e513d8d2644f442f51398efa0fa489c5189a1ae23a28c3c77d07b644e28c2d1510d5d450e3079142a3071a9c38f8596a303115431a517f8d7e1e428bec5a90d7602a4869517b831e06847c5517984d60dda433c8f910cd45662408086a16f125428185b50b2d14363c2850d072e42dc18c831b22b145de27d8580a2eb1f4c033450d8f0a1ab414382890a19215e45588568a7313ec29c51738e2e0e42466c8cd0d2545c6361849b22d123ae37282e88f871f0c475516f85061aba8b6c8f9113945ae3c28289030a0e5a283c5050a0e00a28b4c6e30d5d126624e84990051459e3078638a2cb0fc43d0516384c6097431548c98c2e186c11f47cb8f96232434948cb8d260b4c46588ed106d45863c5869311d223e4464515f910a22bc41847c78f8e22928aec78507de0e6244fc8ed113d45662509158a2b702840c19159893e00a28abc497092600a286ad0d5113d4556050842f022e00a28a9d14711f9454630c861b0051220e46a8882a29f05e40be8028a29b1b3c88a514181b20a0c1f782ec907b0a0c17647c98f9220f2896c77922811f163bc879911fa1f1442688fb0f86216c13b8311225a0dec8a5c40d06ad452641c914791c622ea8a2c27705a5450e22a8638911f22f446a888ea28309cc1f282f5225b1e6489682d2a27f1a4c451913d91aa233289dc77b04ee0fac0b890d1a1a21e6289cc31106f544de2db878ea26b16f43c751338b0212ae255889d11f22202898c16906ed44be44e88f911d120ee46a883aa25b20ec46a88fea25708f43748240a253012c11e86e921e51f4e46987d2a24f109c22f5125807209740f8821ca24703e40f640bb806a0ac405d51218fd60436473880e821704340858724a23f0c4c1c8453d8a7a150c392511d806e058404345518c7e11ec2a846418c2e1904357511b83e2086a88cc04d0856124422e51178c2a186422650b588ee135c23144df89be42d288ac78504fa1aba889c169090e4432888c24b04a24032887c0350572130c05f455180961542886c04b04c2021a885c109025944262ca86aea20f04240b0812ca20b1e0c87a80bd220709e43679101892a1aba2a8c241004e11822a5c5510a961c9287fc04d08f6021a87ec2b521e943ee1a3836ca1f3042419e812ca1ef43d405e86cf057d43d601a80ba902f239c40b50ef809643ba879c25d009607c412050f185b643b2877c2410022021a876c04b04be090a43bc8e510ed1a163bb885910c21f2c3e388e9114a160c2c287010d0a1e2a874c77d091a05c487487cb10b22274875c3810e1a161a874c8810955439e3bf86c50f2143962428086a1c743843c588e90f96216446b837b0d1e1c3a870c6810d0e1c3c1bd90df91b6238c42e50dda17e1e6286dc29b0d2212b286cc17b02fe00a286bc8f910b143563e188faa1a7122c255429b8d760a6a868d0bf06fd433e1898346a19b185431450cb8ff223843f350c985e60a5a863c783092a165a434c7c910d1431623f876aa187085c860c615089618c285fc8fb217b23b442d429b81520a6a85dc30f06f50dc634988fb11da232a1b7c37101020dba47bc8f911ed42e604980c0a16f165c39183968a1f0edc05481b08a1b165c286850f005142d62158464a167122c858c4550999) (ReplayFast.packedGroup 6 0x36567148da108160b7c75e49dd8e261dac30b8a290e3e241c01b80690022004c01d807700f208fc8e591cd13a615b450589dd08c2470c78e8d950c3e3b543d684551472473e2f389cca38701cc00680692386187c6d484dd01b547360398077051a0c228e5c653239309247324d95806e00d4015803b1afa38a46df8ecf0116052c0ce86511b291f6e3ed8066a38701dc0348617002208fc039800d007636847678e5d01b618cc26d8ec8a3830b6416f8398a37b019c3ed80b2a37701cc03b83089e3b00d401d80e101be3c5c30f8f1ca36b0f641f28a39210b1b843d050798d4a0b0283bc5d51471417e01c803b20b641e430f9076911f1b7c322456f807639c450e82e30ade28e43a386e10ed61e842ad860d00d200440098039007601dc03c85df0bca179c1fa89ef13ba273422e8971047a267427d86dd0c8628a422a822f111e417c30f90848c7309cc169456f8ade27342748eaa8adf1eb450586d90ef200ec7388a1d0c1a15bc36f86e5145225c439d83e50f3223fc46a88bd0c72222e2b8876a8c7346ec4ce822f0c7115be3d68a0b0db21de427789c3091615bc266888b115e24042b8876b0e661e641f1899c8adf113c8dd876b0c8615bc8da51bb8e921d2c8daca2908aa2772738c6151ce146a645d88e3110d3aae3d68a0a9ce319bc31442e385c639c43c08a39006e00ec38d87ad13a6282a738c2e3006e00ec38d89d30f4e1e04708c7b31421287e46a88b493a715c429347d191c21f44033498982b6021a4bec2db047d250e5de87750edd224e44987f591ca1fd22bdc57b010d23668c588a28eeb059450f47118866149a1a6c8ed11b21c3a171c94305c62624333867b0c9a187473887110df20d343b78e110eea1c6c0248711009a156400d87810f0a1e9c718897d13ca26d427784e9074611344e9852708aa46ac75547758e221dbc39686b10c1a1dd438d8087223a059429385250866166431088b311c623bc3c58415082e385a728c1e723861fe26e9cdd3023e2254726c8e70fd538c63d387b314293846738894313120b8c1a686f90cf6193407b80fb09ea13c4388876f06ba1cb4358861d0c1a1c6c35587851c9a16643c485250a46046c219844d0c42009c45a88d5108e46a47188e171ad2388c2f6833b043a38441608e50a35317c43d387830f0234942d08cc89ca30a445878b2b061e0caa726ce4d1d06107c71a4e4d8f06170a6e9c46f0acd365603380ab0fb7343c3e7434d869a13d43ed4841908222ac3f4434d8ed21be4333867b0c9a17f4396860d0f021dd435586a10ada15dc0438049008e012c8da82eb235246ec8de86d70e8608bc31b8d951ca239346e988b911760b3c1a688ed11c6236447e870f09f61e644f251bd945e1e9450051bb93261e944d151b58f061e044f487a513e946a64bb87a512cd395e08081349b33347c66f845519f12c4622a8d4085c72624333867b0c9a250c73887810eea1c4435586a1236a0b8c3b78b111b3238ac72b8577010d395e388876f0fb71e0c3c084eb0ada17a2086c10d0fb538ae2bd8e2789ea021a6ccc60d008e012c51e8a2b05d61b4c39d8973133e08bc72b863685c72c441714d8f87be0f745e24b118f021e1475d8ca712ab0f6c63243cf91c62132171c9890ed246d4333867b128639c43a98d991c562554036814106d605940b091bd2382090401382e30c3a1c6c271844d0a4d0b8e8de91c10482009c3c2861d079e46a41718e2709de17e40e8844d1b1e46ec1d983b7162138ae8da84eb01e213d407d806b13121da4333867b1ce2389e71386ab0d4246f41758241004e117c3c187810e361c440eb8e2aa36f1e141e94d99931246d4333867b1ce21aac6cc895501ee0b0c8db82c092ab1e0435586a1010e44340238a3d05d625528e3c73111b7238c46d870ea36f0ce41b64e2b8ab217a26ccc6ab0f0a01b41b58165237a470412081f107a20afa6c7c2c91c4e0b8c6cc8e311c2e363c71a8e2b1bd646dc01f808f0bda11bc06485670fce225e47088969cff203473cc8e50fc5366620f8e7f1cf236642f9846f01c2159c0f391c5912e470e4708810a3831aac35091bf85d6076417451bd8f021e141fb8e279cea107c71351b58df2262275dc3df07c6306a72bd1530f3125563c0878507ee28ac4b9899f07ca255270ed18b10bd223e3a08537111e18d2687c8e70fb52ef60b38a1f81f2021a4c4ce710f021c4435086fb0ed61db48da826b01fa262450f8087147a17f43d68a0c943f1c443b5878114721eb42fe8a0a93131c443b5878113121e9c3d985fd1421262607e87110eda09ac8da80870e221dac3c087a70f6617f450a4955845e396a4a1ce710e321c443508bbd1a1e287c33786fb0c521db4315826b01fa00ec043910d12aa1a8438c87110c8a01343c08785128638744bec7a7145d250e1dc83b50746250c10b897c92ab1a8438c87110c8a01343c28a2b136238741cf839d12aa085c4c44e1d9d76395c3198eaa943f39c43508e1d143e09ac8d9c67b0df539c63888dff8cf2120c3b54a1f9a1e1e048d98d51143a287c6ff4e6b81f6021a70ecd0f177a1e04388876d0cf619e470e8e8b0836107473891bd1c45387668787110eda19ec33c8e1c87530ea457a4e1d8f02105420b84111cd638748dec0f921721e9c50e8a1f010d343e8da866f1a1d46d6388876b02d2)) (q (ReplayFast.packedGroup 6 0xd401c839b0772272449f4f278ea636cc6b68e5d1c72384c6e88def0f66187c0a2819d083a04146e98e651c9e1da473048359e4e077441a493f858a24fa433c84d04020b8c3d387130c2e00ec73891df20bd213610082e3109a219a8f0c6e30df5272601b8039219d219e3d3886700d201dc008823d1f4a00ec7388e1d0e8e42141ec85e50baa179c2ef877720fe27244b4895d12be25ac4b1896112ca1cb48eec3110e8613ec2ce90e2a36b0c4427d859d0e8a438a4e4c9c920ff0eec1d1891693931ddc3d989a5139227544f3892304ee13ec2478171234141763d989909c3b01a403b8011047a00e401d89a112ea288451683f713660f8430686d70e8608bc83f905d074609dc30f91871c3a18da433c06900ee004411e8fa5236a07748f08835806e00e44d08975131628b41f083130dae08bc1a3834507360f141ae895704e60bd4169842110ce20d28dac06900ee004411e8fa523c23c9a7d1cfe11f2606447874f2780d201dc008823d00e600dc01a8039134225d44c58a2d062608bc1a383c50612255c49c82f51e4e3e8c0ce901a909b08043d3806900ee004411e8fa5007639c4171884d20be1d1c8ee505f80ea0c7c03b836d00d2004411e89a112ea2884794ca2d132f0f84186835f0c1a1b5c3a1822f20be0d5c32688510c6e21ac460484d80d201dc008823d1f4a01d418f836d040200ec73882e31e5221344d083f712ea28b41f091b4931f08bc83a484d8e8e42141ec85d503a201a403b8011047a21343d98964909b0ed403a831f00ee0db4397877700e600dc01a8079109a263c1e8899706be3ebc83986f3045e24b24cbc9130b562642426c8e9109a23e44cb89a910b2478e13b9186931f1ddc3c587b30d623b0a426c8ef11d2238c47c884d10b23f7c4c78743217708bc86f4fdf84ee42ea7c8cfdf1e1a06447c84f2980d201dc008823d1f4a01d418f836d05c63ca48f0c74723bf0fcc8424f2980d201dc008823d134225d449c8a2d06be08bc7944fa58cce1d244474f29806e00d47d2901d033a3ca28eec1c52109476e15086aea3b31e9c51051d78cce475636f86faa14b13ec2c1509da13a4292444c8d51111474e1f283df12bd427630f909c8de715bc78981911fc915be0c4819d1e0914fe37986ae85af14fc392420185ae1c7c39082010c9a00ec7388a1d006e00e42b7883912a6267445a8987068a47463b48526916b080c45a482d840620b286ec037006a241e6de8d7b033a389216bc03b1ce228742b7883912a61b9448382010cce01d4039803900ee01e417182d723a6261c86e899d21de47444d783db073e0f4c83551d392a6193445a899ca3a30a0c18982f1036a0e6286ec56f107200dc01c83ef21ba241c100803b00ea01cc01b87690a56473630381eca3970c7439251c38c0a448a8dac22f06be41d2792d18d21bd241e01d8e71143a15bc41c89530d6a1b94100864d00720b8c16b899d116a261c4838f25135e09d41cf83db1176405442c88f9083e20a414b4f25806e00d401c8313068a1d9449a91b51f4240540ce8f24920f00ec7388a1d040219342b7883912a60b5c4ce88b5130e00dc01c83ef120e43761e98348920f1da448348b58d6a183439883b1061a0d7c3118329116a2354423485b87ae0e4216bc56f1072254c37282010cce28a401d8e71143a01d40398037007201dc03c82e30406261c4ce90ef0e860b5c86e83450e2e1c8c189876f236a26bc3be88bb10b2218c47c886b115a240c8e1885b083a107c84451c38ab600dc01d85fd141617d42cc852890b70fd442d50dd92a626743a187690eca46d48e182e90f420a0c51c89af0ef21b4c86e51c392a6080c4c383ef120f00dc01c803b0a4e1c8c1e9834685af08043338a29007639c450e856f1072254c1018987133a1d0c35a86e50c1a00dc01c82e3120e0d1438b8313236a26bc3be88bb10c621ac48182d70f42216e42d8a3885af20e44a9899d0dca0b5a483c07300ee01d403c90ef133a28a43b28907236b0f641f187a11471241e4ce8203130e1d0c35a860d05ae1e8451c87790da6241c4d790dda1ba22ea483c31305060e6445ec1cf05e10b5e16b83ef07ea1abc4d78a3909121df413a88bb0da644f245dc275073e461a459c77910b71b4c3cc4839806a00e417f8279058120b6398860d0d6a0bd413983b10c460a5c45988e3105915be1008667145225c436b864d007639c450e860d05c6241c4ce8743045e18dc45c88bb117a23b447188d510b620e442790df130e46d42b789530c730bd431c51b592e201cc01a803900ee0bcc18482d304e209dc16283c5135d437e186835f06ad3c7639185269b2b20ec42f49dda1be1c3a483c3e5236a1d1c51c47eb91f220d22b7c03500720b04163827104fa0e6c4d791871339080603a80730ade1c4c3b582010fc718240f642018ade1c4c3b68617145200ec7388a1d120e01d401b8035005600e403b82011c92383c6b58db10ca61944072814b033a019c3e788e70fd6049418f836c840315bc34f86fb0c2e28a401d8e71143a241c03a8073006e00d403b807913ba0b2417f8953040243bc6ca8f1d0fc6187c6c38e371b92067449a47e38c2e00dc01a802b00d2004c01d80791afa38a46df8ecf1cba022c0a586510c66019c76487cd08be239426587e3019936566ca861f1c6e36a420582df1d8d) (q (ReplayFast.packedGroup 6 0x1a0c87046298c2a18a249fc741230123e62d5919c91db1e048b948e78db644b2472c04d2169238e36a90b291c312c48ec48df8c1e46d244ec783113923760d0893e91af1e148e0456f833e15ba46ac77d1fbd234e0208e5691a3012c4be477584d61dd2466c7792149231e3bd9176916f056c1b648af82c243e21bfc77d06fd18863068620823b00bc08e46358c1e18d2103c031040d08260188208840b00c41024437806610da21ac033086910e60198438815f00b405740b1805a02c2055c02d015502b601680ac816700b40594137808204da09ac041026904e60208138826701040994121805e0482064c03f0191033601f80cc819700fc06540d1807e0342067c03f019d08ce0218232846b010c11a4231808608c2092c02f024910ee019843a846f010c11b4123805e048a08fc02f023d115e022845688b3011422c445b808a116a31bc60f0c6d20ae476882a8faf23e43eb487b91f222da3dec8d30f7921c64698870904b234c412481991a620623efc8d30fbd21ae469887a9047238441147f991c21fe23f6c8e10fd921464358850909321ac424483390d620ca405c86b101522464578890910b22bc4424809915e2022454c8d511992116471884490cb2194454487590ca21d244dc865113521fe432887e915722ac46348279156209a40dc8ab10351eee47387ba90df239c437480191ce20023dcc8e50f71207e472881e8e1f237c38748cf91ba1c3a3ebc8d70e1d1a4e46886928fab233c34940678fae019a3e7c7d500cd1f363e780668f831f34033400b8f82002a3dec7bd00151efe3df800a8f771eec00550d187d61b6c3bc817104ee4342431c86310d6240c3cc437b8efa0dea1c1c77d07050df63be837c87031df41c0478b8eee1e2a3ccc7790f3116163bd85848b131dec2c445818ef616022c1c77b0b05161e3bd85868c47183431150c5809a4312100c781040142163c09084911f185c44742e38efe0b8a8d2c279234945fe3bf917ea2530974894512b809644aa05dc0f50175458e30a9162a24f013489351418dda450288fc785223d137e02684dea237097488d5107806e441a2a8c2630aa1442e01b910aa21f03dc88750fd812643f211ec04b047908fe025823e8483012c120424580960912230c04d08c11196026846488bf013422f445d809a1172231c04d08c51e863c087a08487012c121421b8072086a1ccc7850731165e3c185968f271dfc3c940c1806a030205ec035017907ee30d81fa88631864218412d806e04b206dc04701b5192e30b864a827f012409f40bf806a02fa061c035018518ae30a862a8c5f185431746498c2e1922323c6170c8d191630b86448c87185c321421980720862110c0390441087601c821c843f00e410f444d807611321c8c78507210e4e3c28392872b1e141ca43978f0a0e5a316c6150c5918c630a86308f2b1dfc3ca47918efe1e423c7c77f0f1d3e963bb8fa4a16f1e0c85b4e718d7a39c241cc6c31071460e3c191829193012c46451178076445a3dcc7b90015027604e86aea3cf118430c842d0e493ee677a8f7903223ee28f2c7250232477a285c6a905120a1c39285098a12142c01451df8d52477a6e9c14f0066374a8efc6a7014645428eed1dd205a106c81351dd883a107c8435069804a0074251505b86be22d410190690c66416a8ecc4d50bf213da8dac6d30c6d43be13c80f101ee0bac87982c0a18b134c215845ea0ff1c4c3b5505d808e012c17550518cde1daa80cc6b504060a5a7d2c77b0ef234d27adc61b0d5208741604f4f8916133a793c5770edd18a686286289d87107420f8f2f03163fc270ec74b0ada1dba4f5d0510c3e40624eccf4b1f6e067482549a982ce07b22bdc5790af524fe0c4819d1e1522f63b5876d02d20db228bc5170e492276281872490cf3c547cc81ab209521667ad8edd03223d3a421c60f0dae1d0c117863680d300dc01d8068906b185c7d242018e8e4212015c2010f4e08040158839106a0b8c4218777007639c401b89b31442255c4d083a30d621cb445d885911f223a43c587b3142213bc4e385a113e6140c4e948438e8e219a41ac8350056080417188430f4e0a0c49f86e5007639c401b803913162884189834507de227438a87670a4d22761418313073205b449c872d0d621ddc03a807300ee01e40c089f30b4a1e2c47488f9113a26a430b90ef117926a63578725091213e42c3485b81523c6a421c74722c920d610083b50e5e00ac41c8777007639c417188350f4e216c3a38a210d62210a42dc7a710b6219e1fa908490b720e401d8e7114420ed439787770d621e9c421c9b312ae210c187820304ea1014204884d86520a5c423c847105f235441748439366255c187820304ea0dec42c88f91052210c14b841b065120d618f802b10720b8c14183ef106a1c5c42d48358056080401d8e7122ca47640159165040220e43d38075063e01dc1b689a112ae22d4326876c80d315c4295402b840200ec73882e3109a20d43898617005642143d38e1c805701dc03a807300f20f641fb85e5038a07440eb85df0baa00ac3d98ec2805741fc03480771192185c3bb8037006a00ac01c803b0e5a3c9c433895d12be25ac4b0896323ba2592433c77720ba08bc4d489ff13d646d44ec4835909a1c4c30b820105c6219c3d391df1069417e0c88de8927f) (ReplayFast.packedGroup 6 0x176c09f46f782c6442a29fc6f70a7d4d3607c89a8a69707441cb5181a30229ba9a4c83523ae097c99953418c2e1d449a044c58a4e131429248b58c9a22d29a3c6bf268b0f1c3c853418a021c9252bd18114de17541f98a650402295a8c0d345268144be8c085a1225d4d1699693438f4e29b2387c2030e1d4d063d68a64927f183c49f533fa5c601fc4d4533d8b26143299dc48b09994ce60498394a66f09941845335862e042c1a3533381fa0c22998c7cb10511c3e957830d0e1d4cbe8b68580a2ef1afc3c74a3f947e29948bb8a670e5a29b4996c6bf22694cae38a85050ed64ca6240844ca64f148c295871506761dba8bbca3f14ca45dc53686c522694c963e38580a647222426652618d7a19bc315833d0ee545de51f8a650e4e29ac33792610f4e29ba51fca3f0f6629b251fc6bf147e295e3da8a6a947f1e441cd878f0b321eb453787030e0245dc52b83c70796296c51f827504020f641bd88610f8e179c52f91732437177c53151778f5a29bc89b8a6322ee179c52f5177a34229743d68a6f0e0245dc451888924361794530521b8f5a29bc3a3873114ce468490d8a5d11c629a2990c27506f54c7e13a8a3ea63b112c738531b83e208f298cc26f06e9430e36790c2a62f125424f844ca62b1c5c1a053138a0215f2988c181216d4c3e2258528a4971b24925530d8cf600ac043530b8ec61c92102c3250409044e09f811302221c92263c4c7096e1aba984c319050e0e5a983c63304654c16364862a8c4b1fd409944bb8c4a12ec226530381ca00b402081010f9a393497f5301833a02ca37ac6f50dde1aba97fc19d023d4bf60818189023d4bee43f87fea5f30f941ee83e118394b469688814a5ef02042be52f5890a120c042808325e71dac1ba52f180f615f2977c133001208c2976c16503d94bae23d8462a5d31c5429252e78d9e4992972cd0f01614b8e0b3857ca5c303cc4d452df88da1f4296ec69b0d5a0afa96dc6cd0f29130e25984c30d5d4b6612980310082051c8ba52d78afa1d2439252d58a261c92969c11501260e2c0c352d1903e08ca967c1150e494b36080811ea59707d410e52c9866e04b2963c6f50c614b160f9821aa587024c05e47f190361fc2960c35303de08d295fc08b019602b495ecd0f0fc94aee817841b20514ae60828177026a1fe440152b78a82117295ac09501ee02f2959c26504394ac6133821aa55f0c341af8328a55b16842d28ab6a2b300ec8ac52ab8a0e149a954c10502654a9e0b0833b06ed4a9604780caa54705841a347cf9da239843198ed88cc31f3c4558660a543056c1ba50ef88ea43ba94fc1ef04094a76156821aa5370e741d883b314894a6616f80ef06114a5e13e8394a52b03cc06152939c9a1fda948c6db0f314a3e422832aa51b0f1c18987910d3a0e5a945c6d90e7a1e62944c3f10506459438b8398a50f0e4c1ca87170d4a1e82942c7df0fdd4a0e187839d06f94a061418398a4ff1234256527da2ea49f2403d16d100d49f644c8564a4f71d1c3b552798a160e4293bc6cd07921e421acc35f061a0d6293ac217068949ce3668790a4e30c3446d526f8d220e0a936c73511b549ae343878aa4d309e4161526784f20bb2932c2790d5d498e1018328a4c31d1c445525f891e1b74268525d87161c9292dd0d50b09496624c86aea30b0ebc0b89184a4af1a342c052458e5e1ae492252558c9a210a929c091005149460b888a4a41b1cbc906524f8d6e1e2a14bc6b907860a5a897c6b7225d49361898396a497085c3155249845e0b4a923c743045e210c8c6d18d06ad49161df878aa487183c3a188daa4830c4c1c950f78dba43da91fc28907291f5e3eb88e8a47b1f443f3523ba332161291cc31106f94616342837c90931b1c10d470f90921c3a0c2c2610485060e0c28183071e461291bc16506e948d621f8522a4670c4c1a142b7856e1aba918ce4d0f9948be10b86c90c6148b61cf922b84ea0dfa914c6ed0d5d489e13e8390a44b0c4c392522384fa447a910c2870512141a90fc09521e9487610682be8c931d24324521b8d8a19943c7876b0a364332324c6650c91485e2fe91f68c93190c32486950dd2458c90b823ca433140c291521783e218aa90ac42708b9484e2da850323ee476422584870afa058c29445bf8b7e47ba336c6e70e9a11e424386428af315e4336876aa423098c11e520f82160cc4096520d87821e2a905c43510ea019a33ac6c50f1d18a633a8628888f1b1c22390cca4130a0c17852078f8e233a902c76d090e1dba8b0c48b22c1480e135836ca4030bb41778281048147fe29b888d114147f60b0812ca3f70a0c1c84fe99fd214c47f551f9821604b2897d12f0f1547de28185b523eb112c291500b9ffa1d7480551f38f761f928f8c7f50f8147be365878ea3db15c43b951eba2160e628f4c59b091a231a8bbc59b22ed4766363844b2199470636585b90f1d46f644488a2a36b1b2c3c851a18d9646762e0878ea30313ec2d09177891a16028b0c77704ee0ebc8b05173891e1602899c48d0b0944b6358878aa20b09dc1c150f9910e223429b50f784e622a2877c42708c143a62d190e8a1d700b48de50e38efa4682870c77b22651f161f587c4a16b1ddc87150a585fa43ba7adc6151eb538ae2798e2a9fbf123487548a58efa229272bc035220925f601a90f68d07)))) (q (q (ReplayFast.packedGroup 6 0x2ff41b28d75033a36da116c6150c2e186c146864f0caa195c5fd89fb13ee1f3418282ff06ca205c11f8bb31c76081c1168e4ea793185430b8aeb0c9e2ba29dfc1dd21ba4efc0d28d810ec235d29dfce970ec23b5a9c0d3c5274e182c1e586cd27024efc3a993bb84d60ddc0418169222e4eea9c0c6a90c2a186c160938b27014f169d386cd05624f129e3c41f1d094f1634f86faa74f182c3a993a6a787187c71453c1828a04d29dfc41d1d354ef602280411bc14eee3a9871f27624a9c29353b9803a04b29dbc7130e3e185c30c8559276b135c22f53b1a7624ece3ad875d1d254ec674d875f1db14ebe3da860aa73f185430d82690439474627d8582a22f468488b460b8c164e7c1e586cd23a14e3e30b86190a8211828e8d3af0df24742792c74307c2210c1178f24a3a3185430d867b043a19e438f86a90c320b0401a84c101ee02f4226938f003a37f48fe91d0a75f1c4c34f876d275622f29d0cd0f015524464878911010d242e485890d010d182e30583c907960e6c389869f0c2e1b349d08a8315562be43d68b010f420f649d386fb05e60bfc53582770dae235442f883b05a64eb61178a96a74f185c30a93a7090a19f29d3c07d01020c1413781ed1bf94e9625c93a388fa11329d0c6cd07960f2430581e527424e8c9d287ad181a4e9c63153ab860a4ea613786faa74f0d7c1b78e1aa74b1a7c30a86171eb64d9c9b981ed0106020433e86fb05fe0fdc3d68c0d18c60d7c1ed8e8ca7471eb465253a18e261a7c3d093a127462f640e2836f18320d7c70d53a38c2e186c1fa81c50bbe075c1b782451bd2373470d8e1302e20d4c621524389f6490a9d0c7130d3e07443d0539f8d9a1e3a9cec3531b994dd601b9374a73739246e483251d354d9e039807503d91f1603388750875182e9b387c50c154e169c28d83033a37129c2c1a1034a357a9c0ce9b08323a129bbce3b0c3e3a428d9ce331d2e106474050dda1ba38cc6c1819d0316371437b8e08a1bb43746b3818f0342358c37b8d5ea1bb06940cc81ab1bd21bdc6d74f5ba70a059403981ec991f3b6c0c793768f8b0f2c3668c8f236643743e282b107be39cc20d841f1d1a4e1471247c59bfe1f126ccc19d1b911f168d98c8f0796185c36693811eb63664500896713261cec369822f0f893d6e86e807d060e3d6a6ccd381191e46cc86e83cb0d521b349c78d99272a0f7c9ccce25083a3a329cac169010e09ac9ca4d99a1ba1c4c30b861b20fe1dbc137823f07be366472c8aeb14ca08bc5485391845e39626ccc3df1b314e3e389938513521dba86ec07300ea07b486e5381a3660f2c36682ff0d3e1aa430a82c1224a0ba286ec92307be43728d9c3cb0d52185430d86cd23664e3c9c09390a71f1e5c1e483f6a3671e5c1e483f705624e3c366869f0d52185c30d80d905d646cc12053978ada15629c0c6a90d9a4e0417d939584ce0b029c8c21d05fe0b029c7c6171bfe186422f86cd0f1e1e5c389871f03ae4e442ac938ea72703dc27b53918f2e1b343c7856d271f16dc2f44dff8e2637fa9c6c17f02f645429c5c26704394e2620f8db4a607052c1279302a7071cc430f8328a7031c4c3b7876d00fa09b44d48dfca6db386c70783251b5d37f66fe92839c36106c70a4dfd883a107c7344d99a70a389420f8e73056235ec0c5819d1bfa441c6de4c8f87921b341e58615191e2f5439889a5154a36649c088fd108a4a0c9c18e8d270a38949b69387861a304a9c2d37325d94e0e1f18c12a703185c64886d30e761e641f2840b08122e348d282ff26ff070c70a537d85fe1bea941c35f182536661e483cb17aa185c648873b0da60f643cc88fd079e07643cb869f0d52304c1fb830d06be0d5c17f822305d5182e1e487130d3e182c64b87a10c2e324430d861907ea179c2f28c13048a2e34638846518f608bc22a8e5e8c170f2c1cd87130d3e182c30a86170d9a36645758ae914fa2bc439887a10f1e16dc56e83d9061e1df41fa85e515222994568874311aa13ec4ee4d998d9a4a0c0b887130d3e185c30d86190f1e36649be87a107ea177c2f385e5187e09145d68d1f08ca08bc72f537d8b6e34926ccc6171b32350469285db0bba342422a8cea9b33185c2ef85e70bca3662941c3cb0e261a7c38f87210d9a1dfc94187a103ae07640e881c50bce37a420e8df526fa0584041807500da01ec08c91e522a202dc27b537d8d3e0db49bc937b84d61bea9bcc26f06d94a0e36692830f1d4dde7068edb034206946e48d8726eb04240499150a6e701f407c80f31eb54db61cd841d083e0cac739819d056235ea941c5990796300c366937126da4a0a9b8c3db18a14db643087c7226e4684692913319914da6453918f06f94d9e1e483cb07361c4c34f86cd17fe2bb4649878f0b324d9c6a287a126d221843e3936d0bbe179c6908ce726df123c2c2536d82e24dae2ef8d20a6d30f6446a83f5176d4d9e30b8d3d0d3e1cec1ef86d30f3223fc47d918b217a4a0c46a8171176e348417f85db0bba1bec6828ce70c9a24fa3e9c7d30ac121ae4358898a6cb07e418e53638d9243329b0c15d0a9204fa438c3311c39155e43888988a9f153c2ab8724a6bf0984120535d83e208629adc0f521e941be168906ea6b3087489282690c894d5e18c828707214d560af812ca6a7192c9088642a6a318c413490cca69f) (ReplayFast.packedGroup 6 0x4612a3ec311292d51c63739470826f052409b456788e6159aa2ec14d28f939ae0248e6a853b053414e40af81ce02ba22bc47108ad4fce0a493f293ef054c4fb53e381de4f8a9d5c6c327554bfe0a592fea57f037c95f5307849e4c1a102c25304094ab62ce92ac8af31d242bc543f84d250faa1dc47b290912ee24284ba89b311ec26c5439892e5172955c1292555504e137943aa8031204a0053fb84c650e29e9c60928254a7e124929ea53b062c9e9493f8daa24fa52dc2652539237e39d88de91a7050c46948d184be2342457c037115d295e52b8a5aa70302449fd531b84ba4c6a04dc0ef013548560759380a18b11d490a469988ee4312171c69905c544a60f89128a24f11d4893511b8072446aa4cc6ed01b20bc2a4bc27507d20deaa38c74d26a549a618b94708ce30bfc93444478ce2111aa4ac1710b09524e33184b9219952468cc8380a91f43543cc4c9984d63262a46c6e90c8d158e13282188aaf052421285310872155c2b2434d869a212c1ab455f8abe018c2b1548b81ee030a963c485258e502aa1fc481287d04de2988105026d21ae4358560a91301040a487d0a90f433410d409d81de036c04d809ca90b18fc22f54838206053c0ca811ea90305543e8456782aa1d842b3547f81ea517aa3ec325024951ee07d81ec858f03dc16354798c1251d2a3bc6950d4a0afaa3ac0fb135151ce07880daa1cb09b4872463b8142027c35744d98c76136422f541b81ee506aa38c31500514ade21392b6a8df009c10d546d89ba51ae07884f6a3631b8c24886c10d5d12a635b848d0b4212a2735c1591cd50d6e188835b23620deaa34c74f210948963c29224a8cf1bac1fa87a08faf483418687d6a8cb1c543b752f188ee117a865d2a5020a432a177c07f25e10b9e17786a505cd518e2ea85e519b1518634e8794874f0e9c1be545f812643d2a2ec0b704fe028aa2dc1b90b2d51660a192cca59f1d841928bec90af0d9c42b8132822f045c96754538116514a860c6c72181515e30081eca8ab020403e81eca8a7037c0565451854e1abaa27c1ef0461513626180bc801f005c00781630906021aa25c479010d51263b08564902745d440981e6a78b03dc9e2544789c61132a22caef0f622bb2163c4c125850af615e869d058d4aae00e8017001e008c9555443826e510697d8458a197432c099543f8c4e19f2a1ec6bd219950ee0b4876906e54fde22c93f7087150e631f8240a86f05a41ba54358bfa15f2a19c21926c60872a18c0f321e950be25e84f6a85b02340564e51828a394409a542b84de021aa14c5030b2d215e42b87fca84f022c06f80caa84b19bc35e86faa84705a4886542188f21172a0fc1012241507604880eb0179506e25e80bca1ff09a487f5419808a4b7aa0bc00f002e021a0fac1f5063950560068015010d504e24180fb09ed5046214844ca56f120c26b92b6a81f0014056540d808a1094905540b84de19f2a04c33b23f94bf60a592fca80f045c2818186a80b0cec8835403812a025c35754018c4e11322d7c7890b5d4ffe16880c8a6bb09749ae53fd859a03229ecc02f27b10ea655383a914fd115e212863308ad4fee07590f4a7f300d40798086a7ef21bc43c53f5873a0f7446a52db87964b6a16cc2d905c21aba9f9c53102690a760818325023902be14880ae852b0a54343829ca38b079c8e28560a7e3209c11a53ef88c6119403f802101b54fb612481ef04114fae13782670c554fa6280856d0a4d4f9e27b93e58d82132204dc09b05b2036a890c1a103ce448408f50e581fa43929f1c2dd047e007c06d53e1811e03222b7c56f1dc60634776422d8d9a08b43c853d7a7ae068c0c68d62a7bf0afc16280f501794f762988de6a7b74f6c73784191d114c060729300a7b7103c2098e68a79702648a853bfa79638ec74483271b6d47260a18101026539269df91c91c914f668ba87ef023d4f5e6fc818b1af14f5601c803505894f4e07293d1811a02aa959c6150c364aca9e7c15f03d94f360e182f0a7974f2c6dd83211b614f2e19183251c7d4f1626080bca5470dbc9518374a77f09541278e38a77700cc0188e42a7674ecc0cf818d1b594ece6dd81891bf14ebe9e48aec95772aec3278ab8a74f00bc0198dbea6e74dcc6bc819d1b754dce0cf9372a737005403580bca71f0cf432a538b808600fc6c953818122036a9b9c1a31abd4d9e9b38e85049639929b3c259049e392a941c479271d44c671481891c01374e0c481031ba5370e454885f07012ece03e807b06ed27de0a2814b1bc6182c6e14893826a224c2b0460b82ae182a086c10d03cd182e083812c845b08b43669134845b0f2c30a86170d9a182c3a993af045a27dc5d991311c3638dc941867d090e1d7c7175283845a1b341e5860b275e27dc5d991311c6e09b494151318ea6185430b861b26ce4dcc0f680830102057c10e867d27363a6c7adc36317912ece4fb822d275e182c1e586cd0c9a2ecc70d936726e626a49d84bb38c2a185c5d9864f06ca2fea5d9c36517f927ee23e911693ef08b436683cb1eb6182c3a989fb13ee38da4fdc6150c2e09bc33e808306ed27de3a9869f0eb64eac8988e2e845b182c3a983cb0d521b349d393c5045a19549dd82c08cab185430d938a845b182c9d793812792078c0ef93c503ba0f2c30b93bf276637f428e82ab045a)) (q (ReplayFast.packedGroup 6 0x574623f8528a9e753cc103555baab65622ae7c12b010d52d613c94b4ab9b1934311c7290d66188a92dd25b2b11571637695c4ab97449c2ac55c984f21b9417f82e8a463463c48188610f8e13ec3cc86890b1104869188120a5a307bc9688208ab8f05c491c55c581b20baaae1c17129a3168ca684e57a806395aae0d59310bd56de36d95b6ab7f3cec816818b1ff156f613c82eaab771a6c35186faab73507417542af853e0abc35755b78db22e8aadac2691c4d191e36f8646ab67462c42155b182ae04faad7c27d061149963769264ab5b1b0c37d55ab890a4e4a8c4c37b23121e2aac2c6df2b0953be373874d29dd56a64228328ab4f09ac88e55a58092011c0ed528fa51e23baa3ec3ab28f9568e133947727555686117885d079e0d5aacfc48501b213daacec07d2b37034c900525791de23a446d916d24ad5666a0e82c0a4d742f43e1926b06f5565e17382632401561635e9584ab2b121427b55938efa09d4a70c48b29c156461318242ab1f0f1c88f869d2689563631d8186ab17031417855898db21e62ac3d33916c1561633186faab071b7424587caaa27123ca8955818d860b02abfc44108614f8e12f93e29b87183c6e1557d83025362abcd5612af22a92a52c279294955ee36683cb0f2155e61d18aee812f0304a5580970b2d55de3a78724aaeb0f8c1ef8c12aae70ccc392524984e60bd492455718f562bc247bc8f7105155be01c8037068d55b60548f42aad70f8c548556987c60f945be5565aaca0ee41db8aeeaacf0fcc8cb48cb8c1e1b5c11788caaacb2d841dd8a4caac70364173556187760e8464a555f84f21b0c17f94b4aabb06047ef55558db65552881c7830dca440aaadd0d522e555661f28b8caaaf035405155558db22e82aa9c6e522dd55463d587b11a8d4ce63729338aa9f0f745dd554d84be0c22aa5c7810dd645baaa4c537089e190aaa3c7b11a0d55161ce9544a1c705c48715545874229f2aa1c3bb076a29f2a94d529073155061c686aea8c7179ca31442d885a1172a9fc6b7198154d61e39534a9e31df439c83db062253c4a8054fb8c7653eaa9ec1a91df954eea6a92ec906720cc453553987420e7c52643f187e247ea321c6e70c854996366822d24c9469e3dd8143234d54de01d80390c6154d61f894a69eb70d947ad55338dba5452a98c60f0daa123c454526d8c1e49b238dc71b0e3e46c2a97c27305ea0a62a96d403018154ae59c82f5173d54a613e83d6aa4f49a439255258d1e1c2c1bd552387320e5418983d6a1175424845552183223c6aa8fc28307de0e52a8ec3131fbd546e0fe92aeaa331d2432155178e2e1dc2a8ac48b1151458635b86dd22c1544e36e88a8aa23012c026864aaa1f1ab4160482584621fee41287fa900320040ba5509aa12424a73fce7f03cd54362008419209553d630794f4a397009401391ca93bb1df418888bb0e8a2772a85c1712a0d5426201902aaa0f0f7413b837eaa0b462c49f5503874209d414c83a1015248b420381b0aa030f6c91c54ff8c1e1b5445446918d220dfa24dc6ed09361abaa7ec093030d53ee08b8186a9f3423ca638f469013202441854f7a2da161aa78d4f110ba161c34688daa9eb1d0446d514985a6452431b54f390361efaa4dc31529351916373874d0c8953c63be88a1114e236c8c7868f0705526e13d949aa9df088c32254ed87420e7c52954eb88260fec82551018d824402a74c3cf21bd49c639c9270853302a435d8298a9cf020403d8308817f03d405f54e59f563fd40c88f32a9c73ed47a3819d2085538635d88a8a9bf09ac18454dd835206ac82154db8852128aa6cc27d06260f141cb5223878a488aa6bc48f0b11535603e807b06e952cea598c0b06be3182a59c36329654a061f89280a9a7183c1a6c743045e0d327a0cfff206e062c7a054d1891a161aa67d403017953369578a9aa99742548448413205d53269ef80930589531e07a80c2a97f09ac1ba5461a8c20e5aa5ec3b707662c4a4ecd4bd297e06844ec54c58cca1d243224ff39fe6409aa61c3ef294d53067f081971e1d3fce798818b1fe52766a5f81951fc1219e4ec88670342069477754bf9f0a063c7c954bda0563eb40c48ff6a96f52dc606835f18c552ee63283e1178952e607b945ea96f0d941b18bd0a96b0b0ca0e9266a2c7458c12054b386ca2f3aa58c37506894d463189351043152be8c59166a2bb0bfc8a04fdf85064572349c48d0d2622a48c788a31fbd52b642f8861105e202414c841f036152ae04980c0a95309dc188822f109f0d5c169883b109d487613d921ca94f0a0c88f54a58dca0bfc36186fb057e19340fe94a0a94712543608182a9431ac43968622a5474a8c1a0549f80520134a38549d804e10b4a38549b841a07ea6e1c2770dae1df46e1501987620bd41399018a92f1acc306820304e60ef43e58829053552561af83e12129524e117918d0c9e210aa0fc6e504f20bfc36182e9224a0afa99cc2790d861aba990c48d29293c8e05483bd1e45025606080952671389e2798e26874b0c3c1d29320a61b19e498652d78c2e4b5a93cc78524f1060e3c28182a81b0514a0f532b88d2503242bc14710ad44860a591208a27144c995450b8f0a142a8f3c04d23cd438624690e0a90b1b1ca49455788d6155a728c1051ca14ff604793fca67b162c99e51858b4a) (q (ReplayFast.packedGroup 6 0x34149218d3ca4b7496c1e48d430d62060c5ff8aed283e34842d2920d11d245b4a5285e51a0a56ce74585e719cd529692d83c92b31507e92d83c90bbe566292dd25b24e6566296dc845255d496e626861d03062ffc1b78aed07660fcca4a941f176d46d604980288307488c96d83130f0a46d450486c3078a281492d81831a42331457685a329b209f4a6482171a6e05b4ad9848d24460f642c288a30f8e287c48087990db62edc9a294a51a8546d657694d9236a55f60c08d20a36b1b846a286df1a7a1cec3718ce724460f64a6c816d091e562447d889f0b0a168c8da8cc4a4b7488c92d92db87e6351292dc3130f0a56ccabe8d43045a4b6c2cc925aaafb1e5ca51c7872b31496e91194d914122814a518d2107b205b413e878523624534673848924b546d61e291b51a8655f4690922307b253640b683130f0a1b843718d4519ce56cc247958911f6227c2c295f38b4a2bb2af8c6db07ca1e62ad9c73b0e7a34f49a08d04aa9b16642c2848d0b823312882c70d0e0e0fac4319104aa0b0f6c62654b1abba2abc1dd8ca6a91f00e401b8344a85701dc01c803700ea52c20c1c18329b14d4e1f99084a3271b7c9a9447b88f6117a870c60d21c119c63618670a2c353640e892228307060c911515b8df603f427b510181de0b74aa650e18d6a43da84ecb7f07d22e42650c2772a25327e14191b0993b42748354c918b5a4582643d505114531f6372910083070e3c0c194c9041a456a639c6c12aa531ae0548f3c982f523c4664bd78ae21dba5c7c6e10e8e18a2596c47908c118a635e866f284a414431491930ed92aa6242942a915b168c87045f58bea324464f88ad226917d62fa8c870f5a177c65045f5915a327cad98c7d09f656d42fa85f30aba32748d0879118d62aa41cd91e9114622844538889079e21a48708b2d2af62f5c3d68ca10bce1d1c1008c1718e6519c1ec874506be2e3c86f84210dba0b347a750e18d7602a487055b58b321e3a456c6bf193d17d62fa8c6b2342327a2fad5b318fa47a48b688ad0bea07945544c9f993e56d43d98c90ab73169474555b58f4e175465055b3ab6656d49968c90ab6b17943d68ca0ab6756d4ad98c90ab6b327c2e787a7194156ce3d98c9ea5df007c011818685ab097c0fb82d50479208e3fc882325dd56a604580c8ab3355446a187a71a89555e23f803b008e03bc64c5549856251faaa2c15f22154c86aa293208243053c0818120aa8b1ed49968c02a9e30a0caab548d9e2206ac7ca53218f62303a968c3b10e1d484e30a92130a7a47da402c0c129560a241cb47bd8ef647a427d920682eb1ef44028174a4ff1b047ef87212336554a1dfd245077e080cad488eea4530a0c91450cd8856128a745c4fb22e51d5e0b68fde8eab020c0f64751a2da1612394c8610f8e16a4990468382e219ce2cf936e8653168c93f41e983d255440f483290ce61eac86486bf0f6a468489b8b631992349413a88bb02e21a0a339c7ab0f6a2bc2194c1e90f560ca439587b52af6300a194c6cd045a1dfc0f4836307b61eac18883790e721d4c3da91a10f1e55ec89b8af12a8a16641b78c031a4a0e9c0b8885d29e221141e784fb06520d5c68481fd044619cc1fb8bbb1ff656cc3a88d408ce71b9413c82ff0ea915a6372827905fe56e416141e986c60f6c3d5831106f21ce43a987b1265a577458181e90e021cac3948757181e354435e8e8b07a62dcc13a88bb10be2174417918b079e43341ab86630ce6355cad08bc50ad2335ca4580a91e8a3cec2b983748ad316ec2b446838d7602a42d194ac8ad315a42e986829d171af4861924b042e48bc3318d572b422f14372827905fe0b04a0e941b05d6007c8b141e98f561ec499683110e7207a45b988bb0f62552442f882f10ba09d43d88b032bba1df4a468d510d7a43343318d5725a249b20f4c7ab265a57741b183db06f21d4cacc836f07a23a2484a8e8b07ee1b9417f95b503d24772accc7b10f564cb4aa487ab0f624cb458183db2b8e217443087c702e21eac188877d0e7252346a890c319ae168c899548d8c1a236c968c4fb0ba2346a866c62b23b207f414d8cd68003224c00087d2a1930e841cf8a548ea31b7c3a894fa8eab5664175468399ee088c68d82c90d061ca43aa8d510d7a24fc6ab8663219a4314a46468384ea1df446d868324da18346ab92d11aa24324ac255ef82024f62af6c48d1151568e18295a2a5a3092496855518f6a5542aa9c7852aa553b61db952ea9bb0674a6e53fd874653b224dc783093544063c19100a42f038c9fe5213a42e484a3ebc72f0fad57ae36086faa3eb198c8ec45698a0215a48fa55b38e72478cad0885f0eba56caad0c3112b42478aaf4c277227a478aaf3c48309ed4c7e13b931e8c871d34321468f9142229c46d918f0d1e0e02aa4c5cb1a6954de3a695488d8b1b14a9b462d8cc618b2af2c07b09ed578e0548f4aab6b1b0c99c827910720bfc82e86fb2b6a4b72af0c22f1aad577e13b837aabbb0e841d18b02ab9b07f4ae655c78742571aaedc3a1073a2a12aecc427089949be85e889f24dd4f360e293cca6fb1b0c372937cabaf1b9437d54e18db25382aeac66319dd496637192589127052444955cf8a46149422295ce874f05c41d3526fa4de1622a8ac6b72a29574eae981af034e3c52ae9d04b03463d2a932c77f24c9) (ReplayFast.packedGroup 6 0x2c02b02c7b116e1580e131823e9be337b46f882911ac5417e82f8daeac03097c46455ff80fe01f43db55fd9c7e39bc1488d78abf739a471d82911ae957e6389876eabef1c4c3b695f58df237f2af9cd4103ca2bf2af1c4bd0899152630b86190a92118271cce390c3e3972aebc69f0d2e1bea9e1d3c31c1d56ce354869705820bfc18288c8ab4335042ce8d2eab33098c464447b8c2e186423d53dba7b6388470d840d1c29562e30a861b055655f6132821a9b3336646c352ff800a4bfa9e5c10f279555463d580a6aa9b28cc51c87af142154d624287b6aa5316d485b84950d821324278945eaa4f0c0caeb5519aa321ec46ab55198c9e1ec46a85505981a30143278c08a9af1a7435286faa94f56643d695510f663562703c4831c0d529623b8086905720ac41b54a3aa520e4aa4ac7b11465512e41c83d6a83f1eb44a4536b93161eb44c049f994421eb44fc535192720f0c51c528f94661ec451c52818f561e9c518526fa316237a918d28f0f1548ae2b6876aa3e70cec1b651a991c646a449f51658cf219ec04346e78dce1d34a88514b8cce5462267d1a5018a133a448c4fb117222fc44f88911d1617b429b514588aa24fc45f9195099943fe01c90fea2871cfc1f190dea13347cc0655065817a030c36194029edb0cc49a04e5786a608d26cac04d2895214636e831107b61d1411783951172230485e87c910a2478c8a591449a8b0eac9154d438446562a69ec48f118e23641ca42d38dae0b4a690c73d24613416345829899cf1b341e48794998b1ae41e1878a993f123c74591bd09a1324e0ce8f4295db1b5c13b8aec870713ec918926f070623ec345879898d713eca6b4c4d8d7e44da5ffd0a509ed2d7e331862a814f2d7c6a186bf014e44dc6904bb788ee11825afc0a71a42177ca514aed85a6106cad043958e820e52501c7830d4e1284a9343a78e865682053ca031a861afc3c780a719262bb40b88a031a860e9c3e3954c94131cec459469187be1cf427d83a102e21624918869093bb13ec4ee4a03abe6528c2f28a031a09281e38486ff0e0a1c2c85a4a03874e1f1cad947b78c2e185433e47038f06395a1d3c0a719262bb43818d430f6e1b0c430957b17fe0c3c89b8d212a0a0e9a381c86115da029c64987872b32541462695c726d50eb61d686b904ea218447985a502e21e2c3818380931f1acc39685a10f151f5630686b309161f523dbc86116be029c64988bb189919d607d92ec85a70f9c8f1822f1b2a0b4a2b1c26f06e5114e98d823d04c20d020efc2690435060e18c82870731029e0ef8453189a3f7c1898bff06be0dbc1f780a703062d7c5048a0515da49fc662948b18d5114e2b18d45176e114c47f8c4d0e7e57c2229c5631a8a114c4c78d43078e2ffc5768bb70db61edc0c18b5f05ea09cc053882f1076406414c82d31a6e331433a94851a7a08bc626498fa946158e2298bb70ac60f1c6a18c4d03062d7c35c85df1a421dec1f982f504e6029c8cb8d3d0bce450c46549059e7a062c817456397fe0dbc62683f303062d7c5db82f5014e0d7c84490850e9a34f4876898e88a72edc3db818316be0bd40ef80a7189a114c1f98393211a0c4ca739179292a2ffa229c1df189a4c243db818316be0bd42298bff06de0d7c84395990ac6439c83282031a6d114e22995988f6f060c5af81df07620ee45ff928d1a85114e0ef928c8263123409841df83be55f2214c6bd26ae554c214935088470d1c1a18267246d077e2118d4507e62bb42118d4502da029c3c28a071406327c6a18ce70e661c4c3a7874d1a0a34f46268f6d0dc21afc8bf934503720e345ff836f2a9a1abc1af88a109be40bc1e790990f6e078c0ef90df08a6241411491749edb327c8bb8d4299cf108c8428d44993f2bb42118d450afe05b43c385a51eda331484285a503062d7c35c83b70f0a1c4c3a7874d1a0a34f4626916511461f1c8c588f30f161cb469b91d90c9a24fc4218ce7193e2eda8b2c74f1a0a13ec2d28582a287123c6734f6d894a029c0c18b5f15da52ac2e195e2900f09cc17a88ca8847108c5764443888614a2211c79702da5664211848d100d108e3cb9599268e2ffc35f818316be108c403d1a11989108e1db86bb0b4602a40988585083e228c441882f095a0a5421981fd040618c469b41318b461614403850e814f31341f18d45283e2edc2f28d050e8a177c69084fb0dd60a0c1ec8aed014e2ffc18995352502350c0b685a5232e179c0e78d3d0b06339c17888a30daa115411194ae814f313418f836f140a28241f18d45283e2edc57680a703060c7c1eb8131250205f40bc915102da0d7c2f28d050e8a177c69084fb0dd60a0c1ec8b5f0bce06e40e78ce705da0bc4247935b04461624451918b03fe02a466286cb2a96455c11d8d3d072b1b548a141ff88163c42098c3e31a8a507c8b28bb6814f507c5db828307b2060c5af8a09140a281c501935707220e54a53831b189a0dbc5ff835f07c60ec46a286eb0bca05f40e581b9039e341457680291faa40b41768f6d084604c40f1935b0ac63cec83280a72b5207fc8f9541f87c2313292dc6ff0f15459638b91648307496c69b81831a860f2487352438b5a1adc906418395da060c5ff872f189a0c343bb87872b32177c1f985e5210a348468285e72486169427d8ce7114245ca921c74f0e9a))))) (q (q (q (ReplayFast.packedGroup 6 0x19ecb1a808702ce57d275cc47b1d720d7c1b18c0d0e261a5c3c7876f083610747398e2502ce470a75cc34b29520d7c75c54a9945e08b41e64e9f833a35aa744c6170c36098c1204a2f945e3a2474f4eb987de2dda744ceb91bb611ec74481bd083a388275cd4a908f63a2438987210c2a185c30d83531caa0904879826306823ae43b69504a95311ec1af8e88945f28bca54822d297a2a1c1d88a54a95352a460783b3160552a61dd83b5150d4e766e88de70c6637826f7cdef1b960d4c6fa457b8af61dba517c61708f61c841a090f306961a7c35486150c3628bc037804712ee086c17f82ea945f11ec390834306961aa45178397273a1e1c1d196152c3a19c45ca539d8e421aa41a58a2f072e185c23d834121e61a7ca548b95194e08b4b0f93db05d607041744a2f945e4e74a54d0c9045a57729cec47b0e42523c9ce88f917294e7623d8721291e0d0c08491510132185c1a090f30d3e1aa417582f12c3e08b41f78ca6a22f4e747094a2f88f61c841a1937507760ee4537867114a90d2e30b861b05920914ad083f71cb208bca54834b1d3e0e8c1cf8d57045a2db21a5c6170c360b2412295a107ee3964117847b1d1a52a41a5839b2bbe217c4178a2f1aae08b45b68afd29da46846684a2f8c2e186c16482452b420fdc72c847b1d1a0d8c88b822f145e52a2ad0c47b0d521c8430a86172b4259041cb839b2c8e08bc6a68afd2c9a08b415894d91aae302439686b1061a0d7c6fa8d7503320644918564dac82568439086a9072e562cb23822f0c2e18546a6847b16da592460483c70c2e08bc6ab82c908f61c4c3d8962f222d59261af82031c75591e39086a92c820b241cc86170c36091423d8e4f038a107470956418c2e186c164824508f659047278e59070e06dc72a840f1c25590616486172c8208bc51688f8ab430b2430b95a12c8208bc51688f908f61aa439083992c8e39a41a98dd5037a37f2b23c7210d520e6430b822f08f60b3417a8b6d29b230241af8d9b2c8b07046fe55a18c2e186c16482451c96185c30d82c9048a11ec20d8e4e945f185c51686151a9a28bc13b83110c36186439686b123121664ad090d92305568623d87130c2e2f5cad054a98bea08bc5ca53918e861b5c1f394a8a22f3554631822f1785374e2f98eca88f711ec30a86191ba6445c27796492c8a020c22652f3810602141b651358d2e44d288bd3911ba6445c6e9847b0e26020c042847f25e5584eb098e2cac8b1a7c34b907f2c8d590e236846b1db14e9630a86192749584e70986331c6d4e4623d94a720fe4e44b09563b88e211cc765537b9c864fb472e4dd3ac864dec6e991f382c247ca9bdc47b0d3e1a5c9bd56118c2e186c9af55f38c2e186423085d708bd374eb218dd308f61c4c34f86150d2e185c30d86fb25ea09ac07e958b048259143c7963b2c2205a430190b91c724f0caf986332c96365450881e51271592e764861f1c89591623d86970d3e1bec07e826b0e264bd4b088169297e505ca0a802b22a228f4b248e30ac87590c2fe816908f61c4c34f86970c36186437d879125ea5912b24c1690d3e1a5c2b89647a97e1beab22c26b01fa52fca0b941500564e440144dd388f61c4c34f871f0d2e1bec07e92f504d658fcb22822d0f220cecb1d8dc91c6e149c135847b02d2374c6c3819d127624e464c564588f61a5c34f86fb04d6590c0b4961306ea28f42b88e30ac8711ec34b869f0df609ac389871f0ed60dd40b08526ac2711ec34b869f0df609ac38992f501fa05a464c802b2c2559064d18a2f045e25dab1fc713117a0dbab1dd2ed246e182483f5639a78638dab1bc415082e385247cc17902fa454223dc6f92c3219e447c87690c2e186c13782410e3e185430c84ef09d213d4226847b2c7258ecb1b563d883e38a2b1dc6170092268c5178977276e08bc4f28e611ba214c472f56398c2a1864b0c867911f21a7c277844d0e3e09bc27a86a920ba58de88e89d2ac6b1a7c354830301e20baa47cc8f90c2e186c13782412c6a1a7c35486f905d158d647c86170c3609bc120869f0d521be40ec82eaac3703e497653919c6228f247cd61b0c2e186c137824111f24e42b18ce150be639f247cd6312c36453c33a88f925f1453e35487210c3618644ba8b8312ee0f6c5ca914f073158c6b0c87692c363b042f986751c49586e30b861b04de090432683d907ee58c433a88f98d5209bcb0c87692c6e0db434b93450e3e1c8401588f90a4e4aac8f9839702fa58d48a848f9ac321a5c30a8769090a00ac137963706da1c7c30c844d097213c429295cf23e6586c47c8a3cac6f1c7c30a861901060584292852709721132b18c6970c2e35045dd8c512c621b5c421822f268a23046a38af10f920eec31c8e55078a2d8a9c8cd41177631441f09390ac6b1ecc51e56339cc217cc7095631980635045dd8f2518a158be37c876cac5b14741a24dd381ea505487a4db5ac1237c420f8e771cfa36d42f98dd2ac57121cb1056298f6a2c02b13c6f91d9d417e82f9625833a062c6d656238d3e1a5c37d96191bf9588613687b6ac3f185430d957c851f38541478e20ac3b1aa43909375072e52c2b0dc93b223958661379534ac2f1ec466a561587460ee45985613a51e389ca5356118e3e149ab07cbc52c1b1ec45e1560b9072255ab04cd671c2a0a4470756078f62) (ReplayFast.packedGroup 6 0x3b22001c003026e0d4c1188dde826f2de409b4231837a06ec75e86051b4104de1ae87130df21db476786170c32316c3198ec908ee118422f84e90bc2029c3d6834a8007093402186150c360bdc01b86511d362de475c841d1c5203e40af87fb046e0d9c6ef885310aa1fd440f8231000607bc8ba8e4304ca296c6be80df1b42011c7258e07010e38047658477026e3b2211bc2f702ae012474d8eb916f200dc12680f90ff60d9c87288531d9e207c118823703de18cc7218ec904ca529275cc14102a205547148ecb0bfe448a74dc65105ee00dc12680430d4e1aa430a861b06a60d3c6ef8ebd0092041c8a8913503a607240518e291b42380452d81511c764f849dd923c8ca30bdc1ae87130c2a185c5bc8e9b1bbe0d4c37c8ecf0eda31543288c5a9d3700dc024815713f643947674e3b81c234de0e98da085ef0bdc20e8e2893f7119cb1d846d0a923b2217bc35d0cb244d417b46598e42562c1a192b285ef36fc0a693a7049a088c0218e4303de0c941188821103e205c429937b06ce0bdc69b87c10cb23b3a3fdc31f2566390c1928dbf03de182c0968ddf01fe0d4c0a389fb0ff604ca69bc7532c42121c3af8eca85ef093469b8e4303de106c73b841d05ee38a440f89fb1d7208c217bc81505ee214c69b8e4300b6093420e8e291c76368406f8d7d1d364d6c00e913506ce0c7c19293551b7d44d61a98eb9869e377c0de8ebc9d370a34158929f06423a9271dc41d1c52205469b8e4303de1aa439080471c760a34116929f040a0c7c1908dbf1d4a392c1e881c1073138ee023841d1c52205417b88531a6e390c02d824d0d521c840e08ebd069e0fe41b38ea5063e0c946df8e4b07320f3217bc2f71a6f34dc73b80e301ce10346d08d7d1d4a374e15a93809a6f562c2088ea485ef0d94721929f05ee39dc5bcc6f90eba3b3a51ac51d1ba528be8f38ec893f709341a9823092ef0bc48df82ec90830f8c5bc46058c2e186c16482d1048a39722dfc0e101d2365a2bdc7ab0f5a34da23dc69f0d52011c02582f086970d2c2bd88410b7e0d2c1ec914f08f6181435487210722512c89d45bf8af60f841a5447b8af60d2c1f0847b06960f648a7447b86960f6434f86a90c2e11ec87982e905fe587a23dc34b07b21a7c354847b05fe3ae4174447b88f63a248df95d688f711ec3908345068218141a583d90d3e1aa417482f1008e392c2df46058af60d2c302884187b625da302c22d06960f6423d87210c2a186cac7821f108218148e1913a92ef0d2c202857b06960f6423d869f0d520f842058409172a386c73491bf05e2393c0dd895986aa375a420c57b06960f8451a46058d521c841a583d9073215ec23d86052c9225644ab88f88c0b1854510913a8af721043028b83060215ea2dfc8d707a515ee2df8c6510820d2c1ec869f0d5246fc3028b8305e203bc4d089a308f61c4c3d987b118a215ec63145bf86960f6434f86a9108246fc3028b8305e2185462c847b0e4208b4591961f12ee38ec101840b17a2386c1a28a9b2702057c2df8d7492ef10141a545bf8152448c2df8c2890830d2c1ec869f0d521a5c3028b8305d23a2437d46059342268c1a583d90d521c8497c88f907310d2e23d87130c0a37f44209135069651d43b7434b90820d2c89a8c510f6a318a420c34b10823192302c34b0d2e2104632878f0df20d2c30b8c5f0c2a316423d87130eda318c32793b11d361ed420e8c510c0a38da4a1c7b118c521061a5847b0e261ecc3d88c5117ae318a1a5c841145e27ec9029217246227ec420871308f61db433c826d0d2e00ac902834b12ee0fdc4a19398a46348141a59231172a07a45e15231a40a27ec4208a2f242f0bfc1e9520593f60d2c90294a7242e2f143d98bbaa42f1a5c015913aa40b11ec3898bd713f60d2c902928f242e44ec5e1521788f6185430b951906c63a6a902c9fb0696583c420962100f244ea8dfc6170c36097c120513ba37e012c89d5117a22e386a89dc69f0d520fbc89d91bea387523c4c551bf91f21c847ef48418d521a7c42091bf1d733a24aeb4e4b806e186c30c8099021200a26fac2752311210630a869f0d2e186c4208df503be1bea6fac34b108228d44fd86170c36091423d8721068a37d475c841b1ce6392c0de83531ba93ae623d8dfc9beb2c2c4ba897708f657ecb078dfd02be03cc8b295d6946b2c2c30a8bbf08f6186c10f964916ed210651a834b13f62f1430a8bbf0d621cb430b861b048a28bc1cd847b051a0f145378b77061a0d7c7468e691c9e0e1c1258df51d72386c0e08d9b01c6485c42082f89d73063c0c49230946b11ec1fb8e8d083639ca4fdd205145e3ae4116834b08f61c4c39086150d2e186c3c789fb0eda1dbc0ef962c93f70f1c116847b0d3e1aa41b18bc3194a2dc445d885f105e27ec74486f923860ba24fdc22d16e20f1c6528275160228d430a8d4f08f61c84a47839b0d3e1a5c37d952705e6562c18089fb05320d1466a841d09da58e40af8086a40b28bc75c83c708f61c4c34f86150d2e3a349028e9b0df61db4ac589fb26ee326c0f48d4ea40b0f1c74483f708f61a7c35492050df20baa902c2df2c89470eb2282ea9d731854116847b0c36087c75c8e3b0696470c9028e8d145e08b41f783cca40b2efc1018b0aa3870d2c5bb898b131a11ec3899321181a48143b6876f1d12)) (q (ReplayFast.packedGroup 6 0x4dd47004db585ee185c5758ad108aa28d62f38ac48c0b048c51a80031b7e0bdc389869f0f420714714865f0d2e08b43c8878f0a3a3b2c6da85f30c0936d617b87130d3e1e840018dbf06760fcc1e64b798e3e148a51ac5c30ff63b3232fc2f70246000c6df87b516f23b3c3ad93c91d96197c28e8a351d992de6389869f0f421d4c0018dbf1b6a3b2c3af8e9104de07149538b789b6b000c6df8163090e36562f2857c85ef0bdc69bc7ab06952aee0839150946b185430b859f0b4a34fc3278d388ff74ab46ca8a348ca3185430b8aba85ef000c6df869f0d2e34dc17b86510b8614747658db50df61fec05385f31c52057c8914db5800636fc28e8ecb1b6a029c2f98e29090a06fc9db4db5800636fc28e86970f2219e470e833b0c164eda328cd37000636fc28e865085ef34dc2f484e305ed2de675284171c510bde0018dbf0e26185434b861b0b8608b43c8851d1d960bdc5bc80a715d229343fd876f03be0cec721820314f92de60018dbf0d3e1aa430b85f31c52057c0e29123038606fc4728ebd05da39dc6d08ddf1d920b3c2988a6085ef3b2c34b8791045a0bdc2f98b7885ef522c6be8ecb000636fc38986170c32029c17b84e70ede118419d8ec90c1614c46ef4d3782461c7c34b8ecd0f1e148c5db856d0bd2138c9568d371b2b167c2d18cc69a6f2bbc2cd84e3157d2ede053859d0b3e2bfa51ad2ad15de166c55f4651806e185c30c84ed09c613042f4845f0ca24edc4fdc049020e072c8ef47fb8e261dac32fc6970a3a1e3a328c7130e3e17a40ea85588247000c6df86511d9a14747658a351c5217cc0918d23000636fc3288ecd0a3a170c3fd834b09e2197a3fdca351c52048c0018dbf0e261a7c3d08417083a3a9474883f32355197e4f480370e261e8c053876b0ede05848b246558f662b92091c6970caa1fec7148791045a197c0018dbf0676048a3fdc22d0caa292c3288ecd000636fc0af87fb1afa07b430a861b00fa03e410d8e770522390a32ac6511d9a19544fd8b799c5228d607d8003279e36fa517c4c1291527ee0018a351b7d195611686511d9a2d3c32a8d7d0152170465d485582be51ea3fdc5c12529195611686511d9a1704a4546518caa1fec4f48add0b32000c6df86a70e3e1a5c69185ad0a4632ec0b1865109911fee2cc86a70d2e19543fd80a5099220fc429cae50b4e2ad241fc5a90b5632f2328d3751c0203dc0c786508ff735f42cc871f0a46000c6df816301ee17c432847e38d2e1e3a32fca4b0c2a2b7c30d8a7b043e080c72146558d2e56d2328c1ed1c51181e0238e4a8c0b1dbc05343678c2e18645db42f7968e02a4658423782be03cc0f641d38a3a3b2a0e3c61b0c3200d48da411b84be0b7446440038006071c714400382363a440e98003237e39720e9ce770236106c74841c9811a039c05541c78236048e20e8e908237046c73b81232c7904de12c9418824706e4091411b8246046c0e38123033a06846be82c71d99046e09181c91c9a046c39086150c3604dc6be80350126296caa48e431d4a0d1c19383671c52052c08e80ff020245440248dde826f048c09b81c7837238a209bc1d30392343c0e38da1011602ac14680fd04d6587c721830905921be47678255026e1814726802f029604740808ddf13f61f443f395a8838f04dc09181c91c9a06d4714814b023a04040e38dde83a7074c0914137824604dc0e9c0e501be38a40da8da0826f048c0e48d0f026e02ac04581cf1b4104de18f86551c861be476782550c0a00bc1018137028205a4765963b0eb6198209bc31f0caa390c07e826b0df2080c76782550c0a00bc30a91790ea641fc3f18e290296198449381368247074c0e48e0105ee35f40c881031c9a048a0e9c1c91a1e380417b8d7d0322074c11b8e7683a7039c0e993d0846f08dc714831f06cf059490142379c020bdc6be8191020607247268d0f02964a7408e81d3063e08da17bce0106ce0bda302c0432c2239721b3c0f70392393497686090c0e3b2ca418ecc85ef380408181c91c9a38a4898814b023a0c7cb1e82379cee09ac37c963e83a7185430d828d05224ac472141c9ac2207246ef810103a61fdc2418477046e3b2a0e9c1c91bbe1fdc08087130e421c6430b81d31d964edc8f38237a7e63b220e9ce5d0392377c11b87f703a6231438987210e32185c0b4824d1d9e234c29691e71d9217f4319857d0ea6197a0e9c6170c32119c0e9824d1d9e11b49da8ec8849b09bc3b4953483a7119c38987210e32185c765846b276e28ba0e4c2f71d7a07246be83671a6d07263f282f71d7a09340e48e7703a601e407e815b297e012472e88210c2a186c52d8e4303de092411991651d9e18cc23b8ec886cf1f9412682f981be56a20e9c0fd04d6056c0248087037a074c01a8e291b4235f471d95a883930bdc75e81c901d218120e4ce5d0496093417b8ebd008620fc08d802f06ce1fec0e486510f9907263a982f302b6012423389fb1d9e09bc3b48087037a072401c80351b6a0be23fdc2f71d7a3974021802f0c2a185c32887cd08ce27eca058ece8ca3052c302c1bd1c510d9e039807d00fe39acb1e424d85ee3af472e824d1cee0b3469b42f7849a102473b424d82b609ac1ba87130df24bd407e907f282e151409f42378496093cb138e768463010c12787cc826f58ec23680fd1b2a) (q (ReplayFast.packedGroup 6 0x39429887d28fd301140218e5e8fc3054c3efc1511d2516be018802d1ad5159e12388c91c91152676c93dd1da9074e72789591d19033e56b8cfb187231fc0b88dee8167041444940b180da07b2057c0af00061c7c30a861911323634023847d274a197c078844d1c66359c25280cf1c6e02c4059828d03a638bc29285ed0c0e4e3c6f48e1b033202342d7856683a702cc01d869f0d521a5c28f93950cb21bea059c69f0d2e587c37d40b1819e38dc23e80f10cbe1c4c3908e0f0fc2147c6d781d301625824aab8e1b0eda4db41a2875d150502c628f8daf0c2a186422684a51ace00ec2a487ef0fbe206405980b101ce001c70a82052aae386a2a4cdaf008e1aa434b861728b251746e68e1b0a9205749ca910d2c26293a3f0c0cf1c6e185430c847d089a4e947198e2f20fe17b43ad860989de029a2d7d2e51129033e32f8d67005a185430c847d089a12949d28e3301e2011c38f86170df2385407380cf0c1238bc29285ed0c0e37a40cc93d10fba1f8443285af1c4213748938e2d008a1fa470782511c02386c3f6c26f22391fa619f939e8c13197c23e86f9019e359c70a80e70c2a186422684a50a3e09346d78e1b03a6053405987dd0fda049418f939f26d9033e30a861b051a077cb0440cb89b6449a057c003015e032c30480ce8caf1eac49946098006195c38f93a50a4a03ec304871f1352149232bc0030cbe031401d86570092041c0d991de8caf000c26586568eeb1e9c56c46578a3e185c893871f0e2615649d2869f0d4e18040dc85970bd215960e287a0819f185c265912700761c4c38f86150c3238b423e93a50cbe11346b384a5005a037ca2987dd0fda225c067851f1c5e11ac3ba8dcd0ab214c4a44814915aa091c2b286570ea61edc71b4775818a27ea067c7130d3e1a9c38f8daf0a4a51642fe8dcd0a8a072c2cb85e903ae1e82065c0af0196000c30a861908fa197c22684a5019a4afc6bf40cd8c2e055a065c0af0006377c06786150c3211f422684a5257e197c6c380cb1ae206e40664159828657ba066c0e308fa197c01d8d63019a358495287e70fda1fe471440cd9ac6023c12c80e308da03ec01f80c5009239ac0ac91df01fe041c6af93d9029a35d488682671ada35ac16681ef019a4c1c08fc8270fd1032e32f847d018a00ec0dc8d63011e047c02d80cb0fce1fb43fc8e291ac201248ef8775020e35d40a68d5e823f197c08f82c92c0235b416881c51af5047e32f80c50076358c04780d10fce1fb43fc8e291ac201248ef80ff020e047c6af40cf819e037c071865f0df235c2067c6150c32120422684a51c761f743f394530cbe1be46b880cf05920b34acc8d6c9c77185430c8481089a129495f87f90fda197c0dc8d631c5206fc6b04e29a8b204146af93f30a3e3602700c46b2901377e30a861908fa197c2268d67094a4afa6dfc71f0c2a1864226847f0a4936d63c48e20815f000c05788990cbe37a46b3905f03321484719489980064e9430a861908fa03ec2268db502ce22626dac60128f5055e0ab91269b43197c0014ca99952337c2d28ce89a6f1c4c34f87a10bd1226601d871f010201b4ae78898995316ac2cf8ce091331c7c222852502be505c0964803900632b42d28ca89007168c2d68ce08cbf185430c847d2bc50bde024810f038d074e30a861908fa4e942268e33097a074a057c0af0006185430c847d274a113425e81b91b5e38cc0e9c1ab1acd055e2f190ee815f000c290851f0c2a185c30c847d089a12f40e99127094a00fc30a861b037238bc6b38e331c5a022c06f81af08d63884a028e1b02aa02bc0408157025608746e68e0f2bf214c496c87b71132512471b40af8372501470d815508d600b488581cb067e3734707853104a64b643e888990fba159405787611c2a1be471b41d38c2a186423e944681574af4055400383a617f400141d396f217e400141778e261c7c024804d0ab1048e02392528007000c6df86170c32048c2bf8d370cbe163c70082f71c5236d42ee81c3037e11946d08ddf1d92023c082817710061fe49f981d29b6b176c09142f78246176c0018dbf05ee377c6bec1072b610bde6da8ecb02a6048c32f858f1c0234dc2bf82f72be63b2429892b9011202349e28d7c85ef37fc17b4db58cbe000c28e8dbe8cbf3b3432f8e290be2000c6df81230e3e1a9c2cb8d37006e186c30c892521b134de09186a70e3e34dc76685971b6a516c7144db5800636fc0d381a51d4a35f4aa494051cee10647484d3785ee048c0018dbf0e26163c7008d370a3a2154714818d1d4a50243b74d378246163c70080031b7e00749e28d7d03162154714465f82461a9c38f945a85ef197c71482f7014e000c6df85f10be6074c7664bb782c6252e241857c85ef0bdc69b465f85ee048c32f81c51d7a070c6d080031b7e057c1a5869f0d52448c73b82ed0f521e8c1678c4d1771197e17b834b02461aa439086170c3217740dc81c50bb611941cc8ebd1d920f7c302c5f518fe115463a42f78bbe048e34b8605233a18140018dbf05ee1c4c34f87a1038a38a432f80370d521a5c091851d09823b2c6be85f3014e41fc3b78dff0df205849c7826f1cee390c16084f1010e0a444a541238c0a000c6df82f70e261a7c3d081c51c52197c09186a70d2e3b345bc84c9176e17c4941856d1d9236d42d2818f141a) (ReplayFast.packedGroup 6 0xec07e86f9021a37240658dc1024a096c1278db7284636ca065cda10006055c28f810d1abe146c6df8609094a185c89380cb09964afc6c44125815e043400181570a3e04946db81511b42357c072802d0a3636fc37c8dc90c121294a0c87dd0806514c1498dbd1b1207346d64125815e368400181570a3e04346af80e5005a11fc28d8dbf0df2372407e8609094a00ecaab8c991b12012401e804d28a636ac6e087dd028a4b7a086c2310006055c28d851f1b7e368437c80af0e42185c08680e501c2361c6ae80cb0236555c6bf8d6d0cb20d146ba86331ad60c942778bfc821b182409280af029608c408641258006055c28d851f1b7e368430b846d024a18845278d7e8c4311b409280af0006055c28d851f1b7e1824252865328a6055c00186170c42032c0e78e028c434a0c6d1446d8006055c28d851f1b7e368437c8609094a02bc6c3865328a638340e78da8824b0114057814b005e000c0ab851b0a3e36fc6d080fd0c12129423f803b08da18840ac87cd27b239340028125015a0c7c6b092b3009235ac64c945d1ae9188600181571b4203f423f803b04b6095412786211aea508c6b646218006055c28d851f1b7e1be430484a5015e514c980828d2c3e392408d8d908463368400181570a36147c6df84a5015e18843e88d8301ca033476982310c6e3822118c0af0006055c28d8da10fa2360c072851f1b7e1be476d8621029600bc30484a508da1f4c6d394530fba343ca0c823104b6398cb088e968fa7000c0ab851b1b421be43e88edb1b061884057803b008e046c9e58e63260637923e8c5f1015d194e0728637a5fa4a1414946218006055c28d851f015e17c46e246098006055c28d851f015e4e1430495490c4237140d38dba8c43000c0ab851b015e06840cf8eb28c13000c0ab851b0a3e2aec057415780064e940ab46078c2a186c9b38a5b1c9116be9b9958b1d3e36c2149c18b2859055e0ab80af03ca055c38f8525015e0a4c01680e5034a062c0d18ed71c123acc0a98607280a369c74b803f0b5e3b6c239876104b646ba2d7c0af02ae069438f8525031638240d18eb3280a077437c91b28527055c38f800308fa149430a8619089a36840578d83031e069c6b18d79280a35d414986f9083235c2149cd751b021c4c6c387710ec218220abc71f000611f429286150c3211346d080af0526055c27885af1b0617bc3ec86210f6e4474afc4621815e1be46b8826f083235d22d7c0af1b42055c37c88191d120a4c016864d015e054c001847d0c2a186422686970c2e13bc271878f224e1fa42f98a9115d22b145778aeb0e861b54358872d0c4222c443d8637127e18d4114846b0fa5055e30a8619000611f422684f1015e0a4c0a986150c32000c23e844d094a1c7c2928da10e26185c30d865310321fbc1209611048e1dc46ef8d7b02ae4edc8778865277a1f4430389f682af02bc6d086150c32000c23e844d05261c4c3f796110ee2377c30b90f30b5e186c1208247048a194c40c8153094a1c7c292803b12b2022406a80ad19f6055a3f7c65305261c7c001847d0a4a185430c844d1b4202bc38986170fde361c6b888131bbe11cc02380c501961dc4449911d06d2182a3f7d367015e368440c829302a6185430c800308fa1134252871f0a4a00ec30b861b005a37bc9db90ef10ca1fa43e690eb1a1e0a340569453011202343f791510252042410f8df08fdf185430d806f008e086c3f746538526368430a8617237e37b4024804d02ee24bc495891f273a1524298865313f635fa6f6d1bf05261c7c001847d0a4a185430c844d1b4202bc01d87131bda27ec6ef95a70ee127ee8df80af0526054c30a8619000611f422684a50e3e14946d08617005a03946f793b721de21943f487cd21d6343c14680ad28a6587c04687ef0c0e382470685ef13f537be05780e5005a054c001803b12b202240568d0f101e079c2f78edb1cc611cc1184d7b9d0a35ec740415782ae1f6a6f6c71f0c2a186c1238e492b9e08723e8c02d0c2a43ac3e8828d05221f7488d942d1bd9377e6c38d831af717bc27793ae99f7185430c847d089a185c022803f1b46293e271912693ef00b430a87d121d61f74146829128a6446c6c841578006185c0ab886490271aa434f82f305d6360c6ae8d6d059a17bc2778a648fb313bc49242938fb20a4a3f0c26f22b11f6637c8e7d083e02ba149c71f000611f429286150c3211342528da11b0202bc07287e11a1e03340168ed90fb221943e78e61052608c23f0c0ad28a602346d286071c090a4e6c086a90d2e185c4fb87e106764e3c1628eaf1c8e0a4c52747d99b42360406688651db23b4402280af01ca00b430a8619000611f422684a50e3e149401d804b0fb2369407886070236381473e808d04b202b440987dd0c1633ecae747d981ca00b430b861b28a61f743ec8e7919f608fc16495a899f7091c13087e128310336066800295772aec70481891b892aee0c781a11b5927ee30b8e051bda372c018825500821f4c296853121de380a44cc899031e0634759495980922aea44cce09034e37e2449cd5d1b02360c6b08d7f0c0e17bc29880b31ac5206607480e51ae1204e40c88130f9a343c0568d810bde360a432d6431da211cc76a481982a605146f147ef8b5e4ef46d48da51b4e36446ae8d8b1b4611cc0a985ef04aa)))) (q (q (ReplayFast.packedGroup 6 0x185c46881da8017000c0568e2d084a38dc027805d0066384cb0981ef00161eec43f882108ae031c1194157801202b400184330c2a185c30d8157038e032c025804d1b1a038c70a8a5b0df258e4b098a1882af0024084812580060b1c091c4330e3e14a2007c00901ba003ca2f822d000610cc38f82c7024604242944123815a185c0e380cb009601345158d8d2c26038c37c8e14801f002405680030866185434b861b001e032c6c680e31c2a296c37c9639024608b4a4584c10f1d048e37c81370245003e38f86a7001200743908119278a165c0568e3301ba43d41168de9000610cc30a85230252003c0ab8125056a4e3c8928e21222e066c54c412581ba002405e84a521ea0414056805b00be000c2198125056238540718d8d021a38b4212843510da58e41268263222e18920abc61515ea34a42cf85fd1a71049606e90f50d520c144be41238c2a185c30d8d4b03b62344b0940cb806a186c30c81228013032c00480e701be365c056937e801308c409c8367024a032c06f80ad01ba000c21986150c2e1be40ab8009237e4bb46e68d8d1c5e38dc70996131c5a0d542988e251a164f0c0e6938f20be2b52004c157024a032c06f80ad01ba002408d92ed1b1900260ab86f9046204e41b38125015a016c02f805d01ba000c0e092ed1c5e384cb098e2d084a14c422c944310fa00249f841c18196037c0568dcd0386362a0abc6f9046204e41b380cb01be02b438986170ee246fc0ab82350382378c6f38dd7273a074a11ac7130ee2386c30b8e2f1c6e584c0e9c76118b507068df87130df21dc409c83670c2e4ec462d8c390f9e14c40e18da282af46fc37c813906ce445c0e081572b16074c1a984111ca9074e2088dda82af1c4c3b886150c2e074c6f18de7273a08d40ab41d38e261dc416f8292838346fc6cd81c103a50b7e00184330c2a0d4c72f8e651c7214c43b08d0c82731c4c38f81390ab10a4e74983531cc108c606e8125135208c211ac0030866187c71c937706a6373a118c4830196039c06f80ad01ba000c21986150c2e363470a8047021a1be408d8e132c2608c464c80392c72285a118ce371b9a1c4c30b8e1b0eda0d4c3ae8c5a824b17f4389871f046215642e681248463032c0568367046a08c412dc6011b9908d63008e2e846317ac07380df015a016c02f80030c02363470a8e2d0df2046c21285312c2621ac22c4173800610cc5bc40cb819635fc9418367027311dc9db40cb815a359c06581c31ab9032e0658d61015a359c06e80e31ae2180409c81ed0df2361c6af87130e42020c0b28167276e19646ba83450ee236049678d6a8273038c6b880ad1ace1804298934d1b01032e0568d6702be0374a2b40ad80be037400180e501c202b40658d5d0df2046c6c38d6d021a35fc2128633027235840e78d63020a05cc118845925f64f02118c10d1afe000c21986a70a62360426e85fd090614749f341738196039409c8d6100be03846ae80ad023635b437c8d87021a35fc31981730006109402380dd0e42185c6af82310a6236042418c990cb235d41a28d6b064a0d4c5e54231a882234a0b9c0030c2a185c01c8a170c3e35aa09cc0cb01ca03840ea8d5c819702b48df80e1019604e46d281371b46000c05686f91b52186c30a8a5b1b22187c38986171b2618cc0b9876b1a9105ce37c875b1b51055e3b08d488273038406581371b46000c05686f91b52186c30a8a5b1b22187c01a80dd0c2e120c09c8d8b237e364c3198a191932366c1a98c528273120c00180e1019604dc6d18425015a1be46d4861b0c2a296c6c8861f006a017c06e804902ba32640438d9b04be364c319813910e610e209cc1ef00be0174413881b115608d49f683610cb904de26b8124821b136c09240cb839e032a07fc0030866592c3198e38819b1cfc18883828197011c01a809122a202b408d86f90c36185452d804f01ba1c8406584dd01b60b2446b810d024a075407f80030d4e1c7c30b8dcb1b9e37446f0939d278a07bc21293070bea165c0668820824b185c30c92f0821b02b406586f903aa379a066c0030066185430b81ef0c3e1eec0b98d268197024406e80cb09ba036a065c0ad0122011c01a91510e3e1c84097811905be032c07f80ad0236011c02d80dd278204cc2968367019a0d541a98ebf1d1a4fcc13581611c0e3b02066c0ff1cb2397c1a893f31c9e3984135800e819702b416f82c9012202ec023811b0c36185452d805d0ffa209c06580cd1cb20ff472a40cd8c36185452d803500ba03741aa83531c823a340f7826b0df2058411980871d8e11dc3198ebe8197209c06583fd1c82513c72c40cb9caa513c71f40af904a04ca056c0e90b7e206404880ad278a3a02056c0e9103216fc0238599015a000c21986a70e3e14a429193750b2e5074252809100b6017c06e80030d3e1aa426e85fd2506036c73d81d905d210947399611086a39a469b886d06a214b43fa8138815b07546ea4003815e032c00181570a3602b420f8e80815b1f44057810d029600bc065800302ae146c28f8dbf094a197c40c9385024a0334118880f102202b46b881371afd08c6057800302ae147c28d865f270a032c40c810d0296079a092c0af019607746fe80af02ae032c12693c6815b343c72692ff0159043605780cb0006055c28f93888197000c0ab851f08fe) (q (ReplayFast.packedGroup 6 0x284401d803727d2278c8f488a7231e228c41786c5144201a44ba93f5203226cc93b89568fa7138c4e847cf845e0e52349c77b0d2516f635f86e10df500363ee85bd001a1f3c36287ad0f2e1de40348037007645fc1cd87d913f2259449186db053a4fa44f389d5091a1cf48689497134a49dc4a445bd8f9e1eac3d685bc801b1f3c3d587ad001a16f699680a6801b1f7400687cf0fa616f4a0f47d38f9e45fc1cd86bf0f1e00343e986b30c1a1e5c3bc80692af649dc4ad936b121e25ec36d85b304ee1a4c4bf47d38f9e1b144c1957b129900363f587cf0d8a1e5c0348035051a46ec3ee800d12d2249c4c182f50fa51f763e787ad0fb246844db47d9a65a1f3a006c7cf0f5a01a400687d900d20a348dd87cf0f5a00d401c8f1f01524cb4491400d8fd61f7400647eb8f9e01a41f291d30526256a3eec0690f9e1eb43ecc2f5265a2592006c069051a46ec3e7879700ea01cc01a807700f20034485895b0fa702a49a383f71e6500363e7917f073601a414686bf269201d4039807700f20034488892d268e1cec48b8aed1225003613986db0f9e1afc35a860d00d20a348dd877f0ef200d40068011007653b405488291e6a3ccc6b887cb0c3e122479c86ef0d5e0e1414547cf8f561e9c034897125021b6c1f2802b0d821b0c4e18953126a53b441487eb0f9e18e2316c60d0c1e28743168a288fa30fac13b90e28f9f088c5188835145208bc4ce47878dbe199c8eb8749106a452c150876b0c82180c26984b122b51d8636f914a8c5b1af401c803b0c590ea601d8e71106a285a1b9c30d0cb9074e38b86bf0cce0ea43b641cd807200ec363863080d3074c0e68797006e00ec9f480690d8a468414e85bd13f21eb44c889d5136e279c27d848d1072507c49180a90b461d842c0936b114e4d1c8c788bb134901a60e687a703a607343c38571007600dc4e987150ed613e403485990b760dcc4ce89c313de0f8c39f848d0b02199c3e38a29120222ca3c3c7a71d551d8603a8035007201dc18f820306be0db479045bd8b7a01a20acc04102b11d5e3a486670ed5189641a894e8c4307944984373806e00ec281862483a7074c99692810399074e0e681d306c31eb405341d38f56073631081cd03a6271c1b083730b7655321b9c075006e00ec03c852b0a5213bc989436180ea00dc01d8079265a170429593130a51074e310960b039a28cc03a80770eae28e44d0820513160dcc1b081d28eaf18840e694948cbf00e401d86538d7a18c2312c5b10a510a762818037007618920e6c621006e00ec0e685030a5216642db85b5147224e44e386b72c1639c4054935114421cb43c588f11106434c2ee89d0839b18844f981cd138e0a748d08a38853b18843298e10839b18844f9803b006e4fa44f18653142247a43e388f3114212944d0874509f61dec49c865f1316073429485c3114e463cabd8957268e22ec4d941cd8c4227cc3bd803b006e4fa44f184fb13421d143298a1123d222843e388f31272197c2cd807300721c8c0e6852b23861da4976862f03ca0a74510465f861a490c51c86c51442197630691c6839b188449c89f30ca612942e186210d8a288428887150e4600ec01b93e913c6194c50891e9114e463c40588a3105e166c03a8035007201dc32e81cd21f6255c8e182031e45197603a80770ede0db41e3957b1366255c0b895028ca7188401d803727d2278c27d806913a616642dd85bd0e4624e44e38a390d6e194c3e388f3241a262cab7839b0c6d194e31095c329a21d5c4d9463780ea01cc01d807700f2263c73890b88c431754310846d00ea00dc01d80791b2a149a312c5b70a51188638a94668c133e7478c81911fd517de01b803b0a5217dc29345cd8b9a26141af89988b9b0d8c1b289788b7f1c8c29445978746576a23fc7150a5111d69b4858288db1d1ca3344579f3e54847f643a9865a1e4216fc6cf05810a764f5905885270f1c4e4425b9dda3e5c0c58f88846b175405342318d7237d2055c08b01be02acad4420594662684a1581e9062626ca0e9c03500721b145108939040602a479041cd84f21b349ea41c78096011c35686a305e1070623a95d882af05e418d8fde824708143f8829c821b01f404093b921e9032e89592670479013e28a8724802f1e9c557400b8f6a2aaa004c04f015a002c6e68009000610cc38f810d09824a5411685c30196005a086c00b009e02b46e680dd0219013e056825b0017002c3008009009e522c26080dd0016043600184330e3e26a4291404f801603744d48173045a002c00484c10b86013c065c5dd27a5013e38f800b000610cc00bc8550a4d003e0918002801702b40ab8de9020a003c00480dd0e3e1c840058017003a046487a81c1019612143f680ad0012003c0ab8de9020a002c38f87210232037400e90f50f0e013c70a80e31b1a07040658e89000604347168425017a129402d805f222e18944368434819702b400184332c72032a0e0c01d278a38cc15a8db48197000c05680090e3e1a9c00e93c50b2e38cc2198615019616ac2d28d1d0bfa148a065ce33000610cc38f861515be148c2ce85fd15d1013e00e93c51c6637a400184330d521c8430a861b14b61be405d96391c420e5c0cd81290751002e0568de90012185430d80cb1b1a038c0478e1514b61be4707804f026e002a027c61b0196) (ReplayFast.packedGroup 6 0x1d0422a86d5091e13ec87c84cc92b31fec41f8d22801b00344ac4979801a44ea47cc00d11f125d6006916492e30034501496d801a2e3a314c00d0c5125ae006927e92d30034ae74965801a49624b1c00d21b12586006949e92bf0034713495d801a39aa4adc00d24d1255e0068c9892a700348724951801a323a4a7c00d2719253600692209293003499e4947801a49e2284c00d0a11142e006850a928b00348f24941801a455249ec00d177924e60068e2a926b00348cd450d801a143224cc00d093124c600691568a0f0034283492d801a4542493c00d2219248e0069112805300340144087801a021a48bc6db10f9244e38b876e912708bc449490fa13a0fb41f58c189217028425148d78e5a44b2459c7812aed22c6006871d06360c6413e925891270e548a9928a90ff0034241919083df07bc98d43838e7a0e0a43ec73d182d21ee3bd8ca0877f1cbc1df45698d8615a2432c785245120fe2cf883e90731b6c882449d82fa53c208ec143023900e624e8038905b03cc976462b8a0218aa412c16102c61dca40cc3b729591f5e3bb87d690271dec92b47fd8eee54523f8c77929c11fbe3bd95128fa71cac93846edaa1a542234ac033265519ae1ed95c68cbf0034243826d17790476080811c8ca70ab4a3f46378816101481645a78776169a316c5010ada1492315c04d009215b43a585588c4b47a48de88e283df003437290f30e92199c9be86292235048e0f781228c430f4c1eb838b068918763608761106a185c17191d709da0b5488c853e8bef19ac8ea45cd801a2aa22d3c3b5077229022a0c02d01be1f0229ad41b278a14aa230c0d90dda0fbc9044293805e00b47724235859e0b3484142059ed63d9c1658f76839b07346a385a9160507362d385ad15e1035e3a5922a80f314d48b34077801a1c748cd916e80eb0084012818680e71b3c13f80b7058101a618b83468077052409a4039850a035c0514037801a03f48728c990ed900d635e866f0c5500aeae3919929a1004e00680491311004634a86a505890036034803900760044006865312d10036008806900f225b401a872d0c1a257401b895f001a00ac36185e50bbe24f44b089dd12c5004600980110d8600ac039401180ea0034034801100ee01e44a8823d128217942f38625128e21444a240798f6200d203ac013006a1ecc17a83b9001a01a40088077047a01cc41a85d513220b4c4ff4073806a1ec43d982350019004e01a87b3001a00dc2ea89a4801b003403489750026255c17a81cc802700d410286b7001a01a44ba803713660f741d18277002601d4039803b00ee01e491790b90e5a24e42d6918906222682102c00d006a271c2778e10839b00d401b800d13660e8c03489750026004403b823d040a26841698835145900de01a877700260034034807500e600dc01c807700f2433c1cd83c5052625d44ab89390d7209cc23089f30b4a15044e381cd21721834396878b11e2544c3e94541802600dc01c90cf001a0a4c49c803508c227cc1e2895700d225d41cd94ed105e23c43d88637146511860068293006a172c708429380260c4c362942a806b004c149800d00d200dc01a8039147225c42e689c308c2150486783c512a624d435d827305ea02a4a768d6f1ae620a4ac191ce8a830a4c4d78461006a00e42a0839b073e0af44a945418a820a4c4d7899d00ee01a4008823d12e20b4c51485f7106a28c22fbc2930c39150614989af00d225c44ce83e70622004c03a8037002200ec03c82f512a6197c3618a1d005628c4a15873906c61c5c39194930a4e17dc514857d0a82464a30ec7ef0526003483b44618026187414986c300561184505942b0e4617da30ec0692375118614986c3005611822e6c2930d8200ac51884ef0fdd00ae149802a88c31ed451843a98d2a1e8211fcf6f059a41d2009c293001a004c4c589870f6617544c0401385260034009823f251d0dde27d8586847f00e401d83a90c5e004c03b807506ee11843d883a90b9a28940088069047e25b450d899713311736034801100ee1d3411e888e8753004c03b807506ee11843d8865f1436173403487b112da0ed403b80790c3a0ea433e89510fe218b431085d514091fc63d98a0509de17244df898f13d918b6361806912da00d401c88e911ea435c43493f5135609f416082f308420f648cb4461852600e401d84610ca62872230c013052628c4316806912e201dc03a837708c226bc3be93f504ee217c3da8a0b09de13a44e189cd0d6654ca3f7c7b514151186149806912e2004403b823d133a265cab38a28875301a401c828d05ea080c8dd9060802700ec01b93e91ce20034034807500e60044009807700f208f41b6883508c21fbc1d489a11e5242e21d4c07705261d1c01588bd0d86193403b8069002208f401d8e710fe220b41d48f2513291fc603b8069002208f44a08f250c491fbe03b8069002208f441a803b1ce20a4c01c896912ba25ac82d802b0d8624f2149d32d00e60a4c03c85e7234213da1d3c3db074d1fae0ce81891e011f763c786cd07990b4e13b82d28fb3238435746c587e6080214ec73124c50a4e006932d14220a4c3da8a32852700349968a1100d225d401b803b053a46849f489f3138e278c8f488a3105e1b144c5957b0526255c4d98939219254ba362c00d053a27cc8d089c7265a))) (q (ReplayFast.packedGroup 6 0x256c01481f1068d33960a781431f952b4e0a281531ef92b3e30d86970e42521c1a2410f821e04fa563c08927412b0e2be852d11a64a4ca2c4337991a0f6c62343279e32065c7f542ad866e1c9205fc2ad017d0c8e191832720cd116e29893f325f6116a54ac25f0479290691f80288adf096c0d1856e946b4a6c539839f14811bce0c981971dc9096e379825a800b0b34002484399ca31c45d083a718551a26532885115210d867978fa903223fc2199c74703a71b842b24007aaf64cb419980170efa1c5c00383611522293449286bf22fe074c01a827511760cb45758ae910be1db435a91371e4e2b744ba953109d62b121b0cc4d000e074c199801706c20dec34487ad15351a2634487ad15f91a2601a86890f5a2952344d1770b321df413a88bb10be21843e387ad15ee1ad4a988acd10861a2446385e315b5210e307899109c62b021bdc7ad15cd0d860e980170e2e0d845478ae10bca179ca338acf158621445314361a2fe0e6c199803503a6005c3be8d4906160d845218a95152609d435a85e706f62a2ca98885e86c345fc1cd80171a921c5c1858361231e0deca33931e86c31c5c8bf832d0eda19348bb859907360ccc01a81d3002e2304453877d0bca179ca33931f230e217c3438e8b06c22922343cac71086297a1b0c48f1d162b4c8708a60800f001c54887b5152d001e00b83611aba1afc3c785991ac2001c3da8a34800f1afc3c785990f220e6c00b8d490616468489b80071af635ca003c8a3114e463c1bd95df0d0e1a2c13a8007148d35ee74587b50bca2b426b9c7b515b9358652888bb10c21f1c2f38ac91ac2177c5714d619d16179456b4361802e1e5c6b081e906c135863d68a9086670ccc8bf4d5d953607a458040178626005c55686bf0f1e35742db8aa29abb0c4c5448017155a358455287b51556074c2fa957b148a1afc3c88333006a2a9c35a87ad155e35246ae91a1153935763bd8201091a201c6ae4d718baa2aba6b0c313002e4cb455640178626358400b4d6f887e00a26b0c3130baa1ecc5524d5d87ea295a5b4cb690be935266a4831315121c5c1f083e314ae519c5574d498e2e35241ed83dd28ce29626a4c3db07be2a6a69bc4fb23fe3a2a432c97910c926ae3a489aa9a4f24c48a64d0d82ca03ec2e640778e4201da685c1f3043133ee391852299433c5c14890168c4f189ca379400993312f407b847d02be506ca45939b010e008410a93a2992703dc23e942e991f054c8e24c5381e2011c0b485cc982f0dcc2d94bfd8dd253125e5c58f03b52ef67c58fe7033a3c1a5c7d04b1f6e0624804431d803e0c725bcc1f904812dae187831117a12da61178d3c93a3020c09689d096cf16dc89b869b28512d96a32852696b7076c06c85e896a30c3c9c34b498322062c7cc40ef81de021a59fd00d1ebe3efc7ee835321950c7600e831c963b03043c694029613012c131808695db1b6ca4b48ad89f622b24ffd0d52b1127b64f68f15207606a47cc49ed93fe067c4f646938da61a4a56fc7450f791a4e1d5869287d70facaa78c9687d755641f583e916f92aee87681fa9553088c527c73f06ad28e60b884fb08e928ce30195e69463413430f9046945b40bc80a83251f3128a684085f320412896012802706392886a0a9417030d287636c87992516282439f8c368d2709d435d86929437187c2388660942f30741868bdc9423077c1a04a0b86260f1ca304a05a0d642541928fb293ff324c7d949fb893e1284014497b862a086a2d9c5b316d61e9c3d689ff16d116ce4bd85cf16b61ed42d9497b969225ec5a885c916b627ec2d9c5b316cd27ee4bd8b510b9228124bdca0b13f62c245088b6528ce179c3a38b3f16ce15744bd4a1193f62c243a6946693f72c742ea85e50bbe2d6c5a887b513f522463a2822f08aa22441ca45b38f6616cc5b44a0b8baa2d6a502c7b516b50dfe13b83eb06fd280e24685888b6716cc4ffd32d16b516ce2d98b5114061d4c3a385d50bca519c5ad8b0913f62c722d9c5b30bbe2daa2d9d1770b6627fa501c7ad16d527fe3d68b5a92e3127c4b849fb96ce0b245a487b316d245dc35f859926922d941178d3d0bce2cfa4fcc7250a4610cc00149f7a646228a4f9c07b06d927be10d834087270c6c0bc839293db3e640d18eee93d708f413082630ed9279e134826f0689278e3d880a693bb113c3b049d58cc650f24e8d5d10a49273626b85e893930a8c26349c786820c5411e482381ee0a9c064d403289902be0a4846b0a621582055c39726121c8418d8964800f222444190d301563d3a002c24b10461f9c0648005000e02ba4e1c4fb1a7a11541aa853a937f1c5c3c1921323b21d8c8fb49b787d64a424d9c48d0b4616024d7c2650681136e23b84db28d526ae33391d72a221db43b5848302d200da4d2c1711a8926863a487610cce113c3b5855b0a6d223e3a4866723ae223c45e480190021f92447c26d04be223a364c3c50d91267631e90f2910347a40b894908e53435c440438182e21ca41c049998f6a34624cbc7b31a35265635d882f110602a486d49918ef657b24c5c4930861262601389878a0e10c2364c217218609f436494c929b126163a3876e930719bc925498186d244724bfc3e32ab5224e1f1928a8c6b193431a43ed87da224a3edc3e509f61cf4aad41c981ce092c3ed81c892f7) (q (ReplayFast.packedGroup 6 0x36126cbcd971add082e18a820a9dc7138c2e14d919b223f32770c2a9272612cc3574edd816e35ba6decdbd1ec53b5e64b81e918a13b467968fa7033a408a767cfb7201206447a54ecd8f562c0a765cb4f0b462cd2764ccc90b4634926faccc901522d8a0f1c8670dda078ca4646ed8dda37d481b4ec78d821ab414484c909e243d23d4cec70f5e1ea45814ec795fe1e945804ec19b520b0413f89869beb1bb46fa908a9d7f1b94acb86fa9d7b120ca364eb9800611c42348ed49d671da46fe4eab8f4e3252752c30707ad0e2618c831b0712259274fc3010606021a183c305060e021a74dc48b292d25fe39f897e9d2f1b9406992669d2722ec6284e918cd62e0a746c3dd2bbd3a2646b86b110f623c26bac369010d35ae35885b29abf0d141eb41239aea358c6af8d6b024635b273ec6eb0506373c1784361881210141b04e41883e390259fc291167e39f2742c87708b1343e406880f0fea343ca0781349ce704149e048b18e4222c25b5c1851ce5285e5b58a1693571afc4d541ef809607ba2a0c03f0a813a0612492c092ef1a7c4bb4ad382962b4a5afc6bf16bd189e13486268cef124cabf42158cee0852000c149000100de2418036885318542144dc78daa4512090c02f0241201e1f0880685fb371c17e8e349cfb40441488f109b07063c0c58d8293cf021c4ad89e69cc3500c7304b9997322e6c2d18bac973316a42cf8b989cf71e1492e438b8f0a0e2c47c87249cc3398487a4e778d5a07ec24c4e698e3a1c841364e3b9a7e169468f490f921e0f9e71d8ca507ce318a71dc90f1785195e32b893a85fb06840c48e0a85f70bf417d80868e7339dc39c8e3b1f3e06347c74e3b9c76066c7c047399cee39a40cf87389cef39dc7cb8e3b1f6939de7349043031240126fdcdfb031a069c7054dfb9d6a063c6fd4e73a636091418a834093f7042437b8313030d23764fd9428846b08d446e8e731dfa06ac7c04e73833206547724215842a4c12110c97b04412c360ca8b0c889b04240c3441587a60f4415a8344882310542084025804a11323eec7dd07a11a1e3438a8a800b3c4476e8ef5000a3c32208c41123b937be6f7818b03123baa508ca110ed9110e982820f088539ae03e836c9cd306b471d81951fc939969fe8a4507722ab2730c6cf05521aba3f5c7eb1f45397e4288bb89cbb1c8438f894491bb237411a818f034a3b8a6aec0e91ab92c360d581ad1e090b0e36782c2946b1b3c13d82c0876f28d42cb929b076e2c32208c417082240926edcddf1bb6410a3fdc9590ff53966038806d0af9393e397912e9c970cec3b64e138562531a2b7c7250eda0cb445e44578042007ca109470846b15bc22b4205846a081470990929c87548c1e94e41881610748444e3b8342069c0c78f889c7348946d04e159c7238ec0d38e149c773c3c0d7902a9c73423c81381a51e6138a60a380049bc3125c0514805862620126efcddf1bc23d1c0c590049be3066c0d78efc9bbf06340d38dde96f343cc5bc8344965f0eec1db8b2e9b7736ec71481a503423ba23f5cdf10fd6062c7744e2b8512036a6decdbd1ea138a679b819d1f59389e20090269c4b1a5c35384c892f725ec1a14d6f926235bc4c34a41a6ae0e4c520497b92f60d2270ac1a31e6d214e4b894288ff71fec4298adc92ef1aa44bb4e1385a241c2708c58f0b85256641f89590b5a169465d492d8e421c7c4964c3787fa100c84b473983263fb239ac7370e721cd461b4e0786860d2439082b8800b0d4c0024d6180823582702c3150689380e02280411f9138060ae810e9beb101c84d46f38566476a2b7c8dd1f1e062c779425b8ade096c379953d1f0137c63f58f849bdf3c0c0ce8f869bdb021497b4de3a0be359cb128d5f0312358a6f0c1a5031e3c12136c04f066a3682077c26d01dd377e0d18f0a9bb73c6c0cb8fec9b233bec0ce8f7e83c7078c6c84dd59c6638840cd8de8846b08d41024dbba05636ec7c94d9183ca36426e8c33f0581373e12f8b78858b1a5c35482c49b97045c1c3958c8b7f4c5c2df4dc18c2a147c6e086309b8b1a5c35482c29b83058c08592c9009d110e28384429b1b37146c68dc11dca06bc7cf4dc59b8a068c0cf81a71de53716a7181a1034a3bb26e0c1ad29ba3c6a6c6cf1329ba3e5a0a6cd8d029936fe3c0811708f3177cac642b788f2118a152c2a5056d36860b191f88c871e0432286431b4219026dec19d03423b826ddc1ab1e1d36462038d909b4f18343078d4c9b23422c6c8940d1b4d110e22180289b6f3f5484a835520e50ae615c94509b531a6ca874987930e00a26d3cda91b4d3696a1992cb1b4935860228d60829b05347bc81471f2936d61a88355203936ce2f39214925b04644964db18c32472a6d6d35d26c644926d5c34f1f8136a620c84071f6136360a58d8c9b4f3eac2018fa89b4b186c3924da1885611723e2c0310c3e11c43e24d9580823652518ca312029366e025825f010d365e4ad81188aaf187c2ab4d95807e3d520a6c14d0296050c7e140ef808e03ba6c9c26504d60d22105c20b068936467e884031fa536360a881451ef5362e10d83449b130994135834489030f841ee8c188383120421381c10cca117a20ac41523b933960a58ce49b03007409f4d7b96f243cc1a34d49809635226b9c2910b65358601f8f589abb038c0738edc9a93) (ReplayFast.packedGroup 6 0xf8c43e481987be48b413a8861231e1f1c4818a0314121ad440c80a91985087693b84eb043a0c1451040f581ea55941bfc53322c2558207ac37f0bd215d42bb81d102da51e44a78ee3134a3aac07a947f09c61fec3d38a0d16c2331c74f80a917720f947a540f58996138c3fd86ed0f4e03d42758a0d14360f5a4d2c7a707be341c6918b611a4226924a7c37f05b717a42ba85770d861b8c3d384eb141a25d416d437f830255840c08eab0b2a17743c1816d0f4e0f7c6838a0d19d24a2c4a788fb217a0dfc6a295871771341620f840b114621f44178d049e2b0f9448b4e13a342384a777cbbd060e138ca634bbd89c64e6a5a4cbbd16923c540c48eee9ed70f441e98315041a0d127b3c76322b53246306872d19222eea7afc7eb1d86106c7accf951e2206447f14f078ec656ea588cb1115dd087635f91770efe49dc116957b058e4bbc51987630cf653ec10e9078946756eca6b8e4505823c1c5194f558ff61bb22b7c76d06d215ba786d30b0cf64b2a4f5c57705c620d43a492d703f227aa5fdcf0d11ae48345fd4f51a702096a4ffc287063207ea348c73d13fe1a42714c3112309038e0718e289e9f0d0c79dc7170ed93ce62d28f3588aa34da64ecc9d21193cc68008fb303223d0a429c5030f06147442991f89e5f3cec7d781911ff1272e6928171192d259e4f48a1512ce43444d349939402275c4c98a1513960fb44b34dc595a633947ce47118e3e1c4400142ad9b8a0ab415e49f98e421c7c4fc421984ce08626b9d4eb21260ff48154c9d993a41ac6b98f429e5b07ccabe4f298e2a1be43b54f25a2ee529a713d0c522324f923b2c7650e4908a6114903b1c4e40b268ec7830b1a177404d86ae9407340468e8a0319813c8e283923500513c866748c4f17720fb469f444d8126113278fc10900513c5e27d89b2940713ec5014f0d8d6254fa066cd231a0e3254627817101990ffe1ff8d469e173c4c0cc8fe49e0f01f410e41cd839a332215cc2b91e0b03dca45921f0985342e9ae8d0b29313bf638a8522812f140c85b80969deb04a446e4ef381ee4b0a6b5c6b91ad53b363d58cd29d973b3457f40ab82e602aa73fc73d0e7e30ca732cb2b169e2d1c76583df2a7249426bac1a5207514367e690530a624152055c793015505ee0e890b6815702ac286817a96231e9c5784533aa862bbc1d98c0087f737d47a3417b87f63bec05585dd02f60fec29794a70a661e9c6848ceb1622431490c4b11a14e1d84588420f841e00d2299cd071a8e0f7c85190a90bba486486281d7214e14c47ec452f87463bd20bdc3fb1df614bc6ba83fb015614cc3d38d09039a33242ee90b72a5207440bd817f0396431421f802918fa2eec1ee90a11fae14c484f4c7d850231f2299cd071a8e14cc2ee8ce88a672d841ef86d9251623fc47d90bd2a4a48b4ac9816d216e331a297c3fb1df602ac6ba83fb0efa399473f8d09039a332488190b723ee2eec0b681d1039634ec1ee95071d3a42847eb872d10ba14bc29988db0622314273fc7a71ccb02ac2ee8d7507f6341c6a38ce907be1b6494588ff11f6222485e8aef1cfe39940c790412076075c7e28531285212242664e7f82da07440e79507234a2ee2732d239189d35d61fd9578965f0bfca5a4a1b86d635d2509ce6527fa2cba4e6c36b06d220024c0c9750ed522c633d83690ee522964c091fc900313c427680868ff3020caf2466184b219823f7c3f703b51f9e132948687f702ac1fd850d830214321fdc3fb1399095612a8a1a882f09ec01443fb914a1fe216dc3070df508a611483fb07f24092114d4cb081a40a2068c78322e102ae16d80d1045202ac2f484cb01eb410c1bc840b083a107c8519097211e075c0ec81d107de537c7ec8f73200a037407a8105254a023c6ed8800845308a4ab280d1015702ac2f4422985b608a48d682db01a217a4055948b082e1eb43d98f1b19ae2c0c0548b7281571e1413e86c3116202ac0e8922685b70b6c06887e70ff6341c6918d470e7a284c138827d05063b1c5b08bb9089657c469c88ff0c1a1ad43f784e319d1284e3fd8785141f46c42f4459b8e7a22843e3888d120226845048d3e85b71fe43c488b70b361eb48d68cd681a3034416d89cd914a08a245bc7ad1a6922963d694b085b70b6c06888a50f5a329a452c0d10ff2034416d83a10f5a2c0a3fcc5ed0be2410216dc7b301a108a685485f32085034606887f92152410c0a982291a0e32546918d470e7a13ec1ef955b2146229492881d91ee6038473f92a48453034445b87f92152410c0a994a70ea6102c3d3841f083a428c5098a0f211e425c62883f704d60bfc94c830305b60dac7b9883520fa021c0708d410452119c8d747f98fce341c64a8d231a8e0f7c62783110ff122de4e68efb01a242a4821841f083a102c847909704d622dc7ec8ef31a0e348c6a3925115dd3bce3d38ef31a12300c27d8533061e1cbc85a49cd939a3bee7558c96939b1f9c6838c011a46351c18783df0ff30e0c0b88aee8fcf1e9c1ffcef30b4a2bc2068cefb082e0ffc82a904b0bd207440eb81d907ee132c7f68fcd1ec60b24082808f01a21f9c3fc93f3139a414a77dc789192a3bd61d08aee9de71e9c6924ee981e2579a722c6c322d11f1600187c50d2a3912772c6fb09d62c220f4cc4703d23232705d56b15e136167058e350316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29941ec8b5a814b2c44002c005014a02fca3c857709ca2d8c8bb877f1a1216642db85c11a4a332427d89b31146229c417880b231e53b45dd851b07de110a28dcc971396540a272c005014a1b343c78d090b6e17046928cc909f626cc453918f24ee349464b84ad8cd6314210ac35f061a0f84a6940a5800a351c1a58d09142a02fca3c80a5042a2d8c1e184ad046a147c7388d3b0e5a146c2ba85770bba42dca14869b10a512b610a80a5017e025c2f484e32915085605280051a8e0d2c50a80bf28f212b48b08c030a661cbc2b7821509ca08d22b7c51b1a1112b605280051a8e0d2c6848a15017e51e464b83af095a08d428f8e711a761cb4272851b8bd23494271912f199113962ba8577060e50a47838852895b15d42bb80bf042a0b6c2f442158aea177485b9392814b00146a380bf28f2166428d851d014a2d8c1e184ad04b639c469d88d711e208542b7851b1ce234ec3068d4716c61ae43bb8cc90b86177467583d709160c4c87b955d177508566a38b630786085464b44ad800a351c0528b630786146c2cc8577017e51e47388d3b0c1a235c4788215192e15bc9c08d4716c61ae43bb8cc90b8603042ee801d19d64d3c24581db21ee0fbc5dd42159a76235c47490d71d262d8a052c51b0b3215d42bb80051a8e285410a916104fa314460185330e5e12b40528e710d860c1c69d82c111ae07f496d88ee895b00141a5821518a202fc8b08c0306be0c3468487450a66146c2cc8d471ce21b0c69d860d0d62235c3eb88f111de13ec441918b108a34942ee90b70b1a33ac6649115091612b436f9383127e350210ac51b0b3200146a3834b017e325c3518c97075e15d42bb8d09142a42dc2f489cb1a4a13ec2728583010e1f1c10a88f311ae34ea351ccc90b861e0c2ee858d1ce233ac99c8c911a7505363e388f311ad00160a69177000a147493b86bf22fe1e1405f94790aee15d45b385c10bd23484a458de30d46135429f83852ad22d22351c6e30f0a13ac37d84d512ea1bd41c295a4829b02fc0a6856fa16e46b20a6c56f029a001405f9479291608d435187fb1bb60f5c19d8f410f4e1074663885b16c11a8e28a85750bba460ca1486d10d371a6c3518f668da31e1471c456f829a001405f856f216e16fe77185e88adf147428885750aee1e14a3c85c30bba522c12d83d70626557496b80ef8f4e03ba0a6c00522c21b0ca3c85770aea05342f486e309c6170c16d90dd09aa445216dc4eb0dc61b0c5de8eef261a56b20a6c575000a45843618785017e177485b8503029a460ca1486a322b61d8c337930b1b4216fa0a6c0bf216e17742ba94790a3a253c28d8e71000a458428e858d0a0602fc85b85dd0aea15dc13e8e7f0a661b0c3c294790f0e4e4c6f191152aa61b444c98ea505823c342cc86c30f0a28cc0c183d90f3223fc47d88890f862fec6838ce91a7e42cc66340ef9e42341a002c2db22fe20642f486e313561cec4b383cd0d7e139c8bb859907361dfc05f94790aee1704288851b0a3a522c7388de31cca00140a6876301de044c0ed83d907ee3a7c4eb89e924a2269a0a6c6e309aa15bc35787170ece3cb41a240059bc6139c37184cb0df63b943f587630ed23af46ae957302263b0c0a68b3f0009259e35f84e722fe0e6c8bb85770b822e6417f8967060d2e6627584e70dc61bec7728ebd12ea56f44b342db903217a42719479017e20642f48ee305b61fec1e9948b1bb50b6e40c82da93734ecc710473b8e7a1cec68148198bba1e0c05f94790aee15d485b850316ce20648c194290d361a8c24f915b0ec619bc994930b0a5239a44298a0d13724e6c2d68dda903302fc5b390b70aea1774a3c851d10320f4c4a748198a3a163405f90b70aea17743c194792726378c99c8818929f4e4c12d481987ee0fac5a446fd996253b45d344439fbe25e45ad871702250e0e67c873d129d0dfe1e49296843b31ec6348f17190903d65c68bad173249445d340bf82da02fc5788ad101ea2a940c085e915ba15dc2ba8d2114ca0f9448b859922ee138c3fd40f5817e08745788ad102da0f7c07a838315b908761888a9081eb163c8bb8b10817f05b42bb857501ea342440c85e91a4a13ec05f91772342166428d8cc90b0639c445188a7043a20bc405918f16c653b4a818bbb1a42325a05fc0f51a12206469284fb0bd21b8c2ba857702da51e46a383ff0b0622843e3888d11e60dfc5b18ee307860eb466288d7192e1bf469d817d1a4200d4738931d284a26845dd8c5121da02fc28f8d41045e3b421bfc0f51a12206469284fb02da0ffc2c187c711e6229c8c78d470bd228542ba8577039e0744a3c91a506fe0c1c5dd88d709c6541c69d85c3192e00d433786ed02f205f44578442903303d4a3c858f030245dc64b8d47075e20641e98aed2a52147ca5c8d8c95db07346fa94ab1e8d206607a8181192e163c8bb8d47075e17746758d09142a15d42bb81cf03a205b436191a5060e2eeca8383dd10be462c8eb82b71a8211541ca8f75059a424207ac5750aee05b43bc80f522ee46842cc85b70a3617a473886e31356087440c93471a42280c67c8cb1168e2e9c6808beb091a2bb2690d14108c2012c74f4a038e7a253c46687c7120257c45838b9b176a2696098840b1411253e65d8b4f175a23deaf888f729d920667328819190a31ec2fa8c130da6) (ReplayFast.packedGroup 6 0x4ce424fc183093d15be372905d00ed12862488864893f128424f81c7005103d6a76882b249101e603c91a101ea00142b7821d0f8e240464b957514121eac2fa8757014d1a4e2c0818f0b1118860fe90c081eb03d405386211dad1a3e2718cea8c4303d4aa8456f989a01e228dc77d0d1d13965d68ba7174212b60b88c6a893713ecae140f5874201e435f9137234203d46848cc91396349427d94d1114e463c25640f580f245dc2cc80050eae1cecaba80f52af6399424d8d0319f232c430786928937494461f8d1f28fa1b4c43140f580f255d48bf86bf0efe0f34116849b0e7603d436d88630a35126e372937d05fe09e499c8679214a13dc83295c5089307bc6d440cd8fba1e4a03cd5611df6529c002875700f234fc6a38449189e0fa4066849b0c9a17746a38d0719d228248a9893e8937140c18883e90dca1d5c69f860f141a41fc9be877309ca2d841ae8cc728fa09d442f885d105e1fc41e7829919d2293c17980d90446535c17544498eae34fc5dc8c4f074e478c1ae885f0ee6462c92a4079800a01e431087a7142a342462883db0892314418887571a821d04396856f0e5a1ac462883110696285437287570a0613940e6823123122d8c13886c326fa126c336c67917fd11268dc86bd0cde39c4a9387730892286a310c7570f4e35045dd8c5106b70e9c20d82d280f300143ab83d100f21e9c6848c031a820c3c397874118a20f6c1ad856f9a4a0ffc27d90b486b7300c397830f069628543ab850306b613945b181cd04610d6e37286c305fe09e49be8671057e42949cf870280f31e9c6848c031a821cbc6288745142e1df45dd83eb04ee146c36b822f10be21741ad918b00f253d2299c71313f1146e8f188d5179113962da90b718fa48d44b1444f84460e52061d31d1a7502962d685a518d205ec64240058ab6001405380c3014a2b4439b84e507e6177c56e844f22ee166422b44e5800a029c0528ad10e6e030c2ad8aa5089e1afc8bb87910b3216dc2e0839b15ba2adc54884fb091a115c1fa8a6523c64c944304457a32e2bac2f38f351589113e052800528890e266f78f5883c713ec01540a5800a030c052917705de17042f395e6814b030c00282ef28f2078c05283f30712179ca9182830512036c2994389818602941f981e303060e243c0800505de3964a3c827d252e0e6438b8721063639a43708d270b86419411a40a58712078c061800528f2156c05283d907ea113c1e984570bce139222bc6e10f02185c336857d02c63c1412d444f8186179c06180a50ab6001405386e12a8e1cdc6f6943707ea0f641c481e30f020bbca3c84e50c2e19b42be816308ae096c11a8f6b0b321ec4a388d2319d2113c69b4457a0ca115c20889c90e71115e3618ee0814b078c061800528f2179c05283d3129605740b18f5103b5029600280c30d8637b4a1b80a504f20bfcae484830afa058c8cb824121e63dac15f40a58ab6001405395472ac20e240f180c328f2115c27280a50a35115e177866d0afa05740ed845701b514ce0ed831982ba252a0f1c0c3000a39646f694790a660fcc2ef88f902f250dc37081cf03c6465c18c8283107a0bc473e90f307222edc31043198186179ca3c80050a660fcc72c85df039e23e40bc81e3232e0adc3708ded286e05f43c082ef0612090c2b786c11ade120c9ab8287063207ec1eb86af042219f4add456f8b863d520f1c6e11bda50dc70082ef1cb21b0c13e9223234a445437b9197048615bc693893526ae07ec87e82ab0962078a2b7d2c30b861fec4338ed11b7a3644168835516f914ce0e880c3000a0e24370807525de55843c082ef1bda51e42ad9437039e179ca108533234a25dca2f83d3232e0904178869d2b1a042431b89ec8a675584a3884e50a3602941ed8c328a37304c1f08b8c8713177c061c005014e55c436885330d4600141778e591bda030ca53877f0d7e17a42b783c9061225e41c48fde818714cc351800505de51e43e187850a361afc1e480c30bd21b8c241857d02ba058c11a8de310a60e143ec40c38d7e0bbc72c80c28f8714cc3518005014e51e43e184830afa05a40b187eb1d86106c3d589cb1fc5214e26e81da8f87529c35f877f05de39643e180c3818643d490f85c1003e00745db800f103325942f447c3a94e1dfc177822d0552283c83286e30bd11e1e5b08cc719d230045dc8e9b1a711a8e35186d1a2fe146a366c2832b5d1a8e28d856f000a06041c68e5911f21afc351878e83c736ec0f188668d471afc3bf82ef090617a437187d88d371b9490a41e38802078a2b7c0050a73029c3d58ed68a67313428dd4a7000b156c00287470bce14e4a33820122fe45dc28d83f30736166429985df0bce15bca318cf918f630cc2478171247619aa2b7c12f18e2321460985f50e8a3cd229cc0050bbe179c2ad820107b20fcc1fa851b09cb1394299cad1158a2a445528a6510a22baa272d56109c9146e10083f50ec250842ba850513d513962218c7b18e2304c6428c950bea1d1479c4443814a33e46838e291865029609780a5195238ec2d28e5f189d04be05284fb02e2160c453918f017f541ca808b7c814b30fc5d68d1f10a2337a002c005014a2bc4568873d017e51e42ad917716ce46842cc85e915ba2adc37184fb091a26ac2c08aeb11421f1c369888d120214e4af88799025e)) (q (ReplayFast.packedGroup 6 0x13ec0b885831146229c8c7866b234203ba220ccdf1a3e30fc36a91a10c1e32ec1c18b4f2b8222ea1c1c2ff234a572499c941d21e636a205fc735074202fc1c188610f8e1104221c59922ed110624c8e8b06c6210a097c3570bbe0e84100917707ea26142cc835d025e1a346194357a32e0fd42ef83a1017e21843e391a122ee16641ab8cf902e21c0a1abd19707b21b844d580a7074202fc43087c709ca09dc8bb8599234221741e7885f105e1d343c0873708821bdc188836319760d5ca768223169e1914325957b0cd21174a4e8db0888330fc2208c2a81871d1c24784fb0ed6030c3268c868883123c27d90e28187087406185808787465c03c40a580f20f0c0528d3f0882179c627807907e6080405385df1a46341c3a086e119d2123c22a86d506c6110c5dc82830a36228c444918b09a2350c8b3451b99d201e42ef8d23141a341c3e1859b1d15110e36a83e1045e0ffc1ca830d118230043e4922324922d82220d561014a32541e18d3f00f2177c6918171189e0c4422080a70bce341c69184fb0e8233a43e184551146228428d918b111a24fc3ac8536888308042f383d907ea110a052c079014a1d1c4f143839a3e30fc66f8383175a115436a822f295e217a077d18b189630ac610860f0daa0e54ac982232b922c6a052c07926a601e41e180ef2ac21ec405382010bce0f641fa844318f632140528c711826110446c8e8a8d1b31ec68183a7174d11062fa87cf17190f0e03c874d26a6110403c8c4f0bbe348c64a866b02e20f0a2cdc16d12d61fea24ccc331d1630aa05fc38302e202fa220c0050eae278a1ffc745045e0f848c68394878721843e385e70f850e0e5d691e3187d03be2ef807981de1afc03c8af115a21cf4002913723421e3c56e8ab70b321eac27d848d014e16043ab87c715d624043698e0b0f31073617f942481df01e458840c38b3247ba03cc1cd234207340778d0900f20e0c5b19311294e0ffc6a383c30882235c061444187fe3494474916d1d161a3a1c1c0ef1a8e07341a58d0900f20e0c60194d90d9205b40c08d3b1a4a0ffc358872d07761e2c474916d06ee3a2c2448ceb0dc645321c1c1cd00f203bc6a38d0907821cbc9888d2507fe13ec6288745061a204c46b94a7263a46e2194c72f07821e2c3eb88e90d1a53da0e6c0ef093201e468481cd06522d8c6fa84410d7e0d2c50a87850b363324692848d1a1213ec7648b6317760e0ca76459b8506055c1f784ab8306206224cc07901de34240e6832916c637d45b3844199921aec0b681811a4a3b2427d848d09565342194c07924ee07360778cc91a1201e40028d47039a1adc2208b631bea0f0c2cd8d250b8613ec24c83130db63f7c5dd82f529da53e44188885065210cc99394a68db7351c5b183c31bea0734664816d29562bb4a688387114e3d2c405840b0a1d12662cd85c31a8e2d8c1e18cc907ae2bb424c459b9a8e2d8c1e18cc90d6e1ddc0e681810bba33ac2458499062655745dd827329da1b74414882f0f9623c492d449996c6351c60183d72486547c4788bbb105e53b2220c0ef1992342450a8079000a11042e1849929b2488c1e281b7015512660778d0900f233242208d251a8e0eec7278c028883351c0c086a329b22eec6288c030e8a0f8492188ef079e437c111822f1a8220d4a534383a65e20a214cc97907de31cc0e3896a81df03bc8d695510532166c03c8441268e1afc077888f07061fc436d897902ae0fbcaa981c7030612642f446db8e761b6c1f1877911ee2e9c5da84fb0df91de65cd87d919851b6e3bc8c2116fa312c35d848d0db609ccaf8860f06e11fc65a38b3516ba2c6c27d83e30dfb26cc345d0d514110e0e077807908824d1c2cd86bf111e0a6465d8b4f1a3e30fc36983e30bd21e144f48d1f187e03d45d689790506055c1f7818312c90a662cd8079088203bcaa8816d268e1afc8bb917f111e16641cd873b07061fc437e89792aa612242c288a30f8e20bc480882b07c61e64504868b19860a6420f8130905730844d28c4a8dfb280c37e88330e051fc68bb859902da2d1c5ae86d310fa0f8c58d43838d7e27a41c188f92aa61e1e26a85e88b3701e493b844181de01e400294a70882166c3c383131cfe1d5c7ef87f08f0f0f5ca8f8e7f0f0e18743f8c7a716c234fc6278bb90fb308bc473459b81de529c0b687d90f4e341c6918c4f09f60f8c2cd84e30f851f660b687fb0f4e341c6918c4f09f623341f1859a888303bca5380790882536473f87870c3a1e9c5068c01189e34fc4b583e31772282411794e911f91e1e3d38d071a46331c62784fb07c6166c4d94441a94e05b413e87850f0e1e9c6838a0d1a461cf447c91b119d21f0c36c848f11461f1c44489012be24a2c5dc83d9099d083e1078e71088200a23c3c7fb0f4e341c6918f1517720bfc8ae937d0cf213dc1f78e968433123c89f8e8a81df01e40c08b6700f2060485b8079000a177410c83132aba529c3ab80ee843301e40c085dd0ef20014a5387d907ae547c984955504321e9c3c347d98d4639fc3d38d07180233a45dc8c4f07ca57c41af830d07da23f469f83cf155220d210cc66f006a08643b947c39a0e348c6358ce88e0733e48998cb08def13ec74589b31955127e4bc815707de127caa946d192f2055c1f78c7326ae071c49846a383021e144bc815707de) (q (ReplayFast.packedGroup 6 0xbc40e795228d23172c5fb8d3519fa1cf46708baf07ca57c447e83cf188a0fb486f8d2d04461eac41a8d308c8f2c845c088f7184d16b60a680790c8e1e9c2e58cff09de0eec6718313197e16b4348828307de3f7c0be86db06961ec446b8d331a561af473886f7a9b6554a36dc48b13ea23c437287b11a6608e469786d38daa1342348cce3197e122c35b85ad0eee2ec436e869116b253b41398829105e1f2c47886ff19891a465d88cbf0b5a0eec671834b04fa0f1436494d91a5602940be88d711e2287c8c586c30f9e532469781fd0dbe528488a868f8c9a10aa346cbab197253b45a6468996462e0ca768c2889a31154444918b09a2350c1ca46858ae2414493092e88c8f053403c87a70b96338c67f87b11a6613bc5fc8cbf248623c48c5834b0f0a15c43ab8d2f127e19344458717188e1f3c5d883ef07060f5c8fd46218f9e302228dc3650a3503163bd86d5018914be29789b2852f20bc13982f529da438414b8cb90c423442215c6c32992128c98d842b0c8d19a65f783bd1695192e24688068a5f20cca76451b97ea0d7c62144ad97a655ec59444a9a66253b20a6c079265a053224ccb4329da32ba015c1710055115e75d8954889f3b3466b402b87b600aa0a6c0790ba605320f1cc631a6633541ed817103c50ebe50d876e84830f9442041cd87c630420a6c0790baa01e42e58241029a073468d8cf7194e34d425688a7231e19ac63243ad89de335a0e6c1cd075a320463b84fb1836192c4bf40c588aa183c27d9173193e086445180c504e2462c22782f0875b073475d83ad19b630ec39f866b217e56221d6cebb0d220e841ef9251046313bc40141cd99fa338429b8c8b07be4a2c47d90bd11fe462c622947d16ae1b0c17f937d23ae12620a6c5cb029a1e9c6468c8318f21694adc88a30f8e220c47994b111ae14bc64d8ca51ce213bc21984a918dd05362e583af0f4e05342d28171039a337461e848f2a0221848c787c711ea13bc2c38cb90e02493a0e6c1710b4a0ebc0e686850cd6250a0e6c4fb02e216941d786e5046256e43e38685075a19ac05281cd164508c661884570cd507a6337888a829b1e9c1a585cb1f4a338c4fa8c4703d234cc2b887571a5e183c36a823109de32fc35b848b0a3605345ac451b8ae20b8c9be8983267219ec33c84f512be504450d812b16c908c63d385cb19fe311c3a28bf907a213bc39783db06220ebc65f85ad24d608c44258b5921be088c2b4424180f2172c120851b194e31dc5c98c8b190213ec39e83e52ab6192e2d184ef18d9166e33387491115146e12080790b96146c5e28d1b19ee34d425688a7231e52c4a85451b8a3605c42cd8cdb1752123c41c83a10fa1166e39e859b095a1f1c48083df2515166e5d183a121a1146e67e851b175d14de3d58d308a370e8439e89b711f642f413b913918891266326893f1a59090603c85cb0932146c1208c8d19063294a58852f8e4e44bc2778c6e848314bc12085a50e7a13ec3d18c7517220f94aad452f8f46322228dc7a70a3605c42d283af0d0a1ec4a858bc28a371e9c2e584e58f6234ca24cc0790b9612643d38b95191a320c63c86dd0b4a123cadc88a30f8e222447994b111ae326c73890c50ec242c42fa44998b960ebc3d384991756337467f82770dba1694a8583dd10be281c74487fd099b344498e8cb889330ebc24c84cd0b4a05c4342950b1d2113361d78c471762478c2b8885f0eae462c3e78d2e89330ebc6718ba509f6542c22bc5a5075e21848c787c711ea570c1e1c8d7195e4c7467643578f563182180c7ab178108e641a823912721d5a120c7a318fd053613a913d117503d63d88d1881df0bccad640bf8f6233d2052cc47186231642d2814d2b7101e603c85e7000a2b4403c8ac5014a0fcc2ef8add0ef613ec10080a72ace2bac30780bf0d7e4d1c3c78a9101de29f205fc00500f202941f980f4814b00145628ad100f22a943be80bf15d61d040528201014e09042ef917715222b742cc831109f63a2c22b88a31142462c9368759127d090605280f58402511205fc079000a2b443a680bf0d7e519c2ef8a9114ca2b743c89177073616648f191991d1502fe002807915de14bc1e183f5152229948f1918f11ea278c002892500f225b430e85df15d22adc4c78adc814b0fd4344400580f2029400283f30bbe1b8435f8201210a465c9a39277014e1c4c2f391770b3202fc14192892a96073c75f82f10602090401391a1121502fe8d080bf1a0633646198ba7168e0d5c65886d501e902fe7ad84990ef613ec37b88a3114220bc266860f017e1f4c5ef8b7529da2c3a05fcb7d163653b405f44cd976a330ca768b5c8933337c68f8c3f175a030c5f9444187c203d21abcc3307c22e9a10ec3e1025f1b5c07a40c3861a0ffa002c0790bce001205fd1a11841001603c80a5000a02fc63d8c710bbe321427d848f0186468410e88a3114220bc444812f0bea115436a84cc825f211435f80a70f220e6c8d08c6918260d8c2ef8c850ef61b843c08617232e1d341fa856529f62e34a768b2b2af60dbc5ea872b16a21f4c1958e19031237ca061cc8518f61b8406189ab0be903be3e9859911423a2a05fc079014a177c05f8c3319f219ac0b891a110c245dc3e385990e0502fe0028079014a04bc05383570bbe1e0405f83f528ce1c4c8bb85990882) (ReplayFast.packedGroup 6 0x4df48d29339138a098c06a84a329b6257c21785730a45031e27d80c682df1cf427d83ef050625e43bd857f018e123c36c8e8b1146228444484cf07ae548c8fd86d102fa0c2c113816f0cba25fc5e742278d7a10a4251955282df25fc62b40c787de25e43c28be70766031c1eb8b410da202546178cad01eb0f8cab640c789de57249be82ff234a4ce465682230c9a50746d489b3224a228c93795d4817f02942d6814d00f202fc0638d1b09f603d44d983ac81eb2f1427d857f02de228444688a32316287c5e28cf7069609f41e286c929b21b0c6a8817d18ca1d143e78d570dbe268488a8d5909de1b0c66b93df2b9a10aa063c0c70b4608ac2d182970b46458407a848f0e7a1decaf888ff09de166459b90e119961a1476640c7ab6e031c66d8ba907ca089c5a582310d7608aa113c48f29b205b41a685850e0e0ca2063d5b709f61cf406380f51d16556c3e383e51202224c5c040f58e7a2e8c5a088e72be21eac11188ff19e620d441d80f4818f488ca6c83d902da21f205fc0a50b5a01e405f8d1b178a031c2d183ac82df2dcc29783ac818f33dc74588a109f6303c3bd80c71ab20d94632836f0fa617e474a40c79d16228444688a32316222427d8a3b146e1d4c2b887571aae1d0422a893f072a34dc92f853b08e6089c0638149235d02fe05285ad00f202fc66d8ba902de0cae2d1822b89de32da0b7cbef07ca0ecc4ed89df069a1c04383870d09fa13fcac488fd11f621141e7889f26de05bc61d835f22860d64195822b234d0d364bf8c3a846309cc247877b04621c1c38483712b1108c6247877b22e6556c451870521ed02fe05285ad00f202fc2d18231052f13bc5ce42318b4615fc11884ef052d0ca63e389012be10a5e247873d09f62f841d995f107ca23ec481889f10d21a4c14b8b3705ea191c1af8420852f13ec247873d2be223ec44f8693120621a41f283b30d86309c1af83ed0842333c76682f323ad02fe2d680a5017e01e207acc2f0c4633ba05fc4fb017e1f6c4bf8b80817f1cf427d8ba32be223ec44f89b309de32b2052c5ad0afe053403c85a5014a25e405f831329863f7c1cd817d0f4e03d419488d70f62344414b8d18865316941898fdf19ba05b4247868e81eb0c4c7ef817d02da530c1cd83ef244625e42d2857f01ea56e43e388f311ae1b9419496050d72331406287271a9e355435e89d523ea1bda194c6e507de25e42bf82970b66288c35c8239018a353214bc6bd1ce2554c27794da81eb16942bf80f50f8e23cc31088d719da1af4738931d0ded03d627d837729a212246398cae817f053405283ef02ae0a0c2d685a50f4e02fca9183d70b4e05b40be91fb26ae0c2c07a8bf113ca2d3461e802906be0efc2148d1081eb47ec18593570b4a1dec27d80f52b721f1c47988d7052e2634602842900510a5e4798681248a1d1459140f589f616945f48b4318621ae43a28328817f01e40a685ad014a1e9c05f80f507de25e43c284ef2b924df417f91a5267219bca0e91251b5102fe1f789790b4a15fc3c280bf091e56e445187c7111223cc37284ef099e57249be82ff234a4ce433f86d501aa5074251920d181236a401386630c7a4d6205fc0bf07862fa2052c5ad029a01e41a687a7093202941e080f5169a1ae45d582730dba0eec24785a50ef60a5c4788cc511ae1bfc68887cb263a20a434642979756123c3bd8296878312642d295b90f8e23cc216960507821332216c4992b721f1c47988a30b4a10b4585864b077600d498e8e7103fa2e7c2198994885b1264adc87c711e6228c8c5834b0b4a0f041dd88d70b662c8c3e78b6d0af21d24324842d2449029603c814d0932123c2d286c929b205b40528d110776235c347c75111d102962d295b90f8e23cc32580a507761ec446b8d4e8c972efc1dd88d6814b56e43e388f311422234451918b09f616942bf83bb014a235c3a287cf1342353224cc5a50ef62e941dd916116861ae424c862111ae33b42b88757263a30c4678864b195d12668b088f1017e2e945a1882f093220ec61886230c3a33c2311c3e10dae4922266c4cd178518865a18cf5099b1c9c66243c1891e16943bd86b9198a188c38088a322e50d362d680790f4e0f045f88bab01ea1cbc1dd85a5069a490c46b84cc869b1dec47783cf0ae21d5c68a860f0c4230f41f0830d06be0d32310c707187a0f8485d43c18b4a01e41e08b7717d256e41dd88a30f8e462c47988d7180a1ec46068be91ce243143b0862087831a3c34883c10e5e44bc27796168d231694adc87c711e61cbc1e0912f11ae228442284ef199a00d40fe92af18511a3e05f83c387821694347924307851a3e477872f09f61dec6188571061a1d5ca7a8cf08c4318845e8468191e61cbc9068681119d188e66286ff21ed16b60a680790b5a172c69a8ce119fa27c436c862312f20a0c1f786910dca31cc62284890d1d1a4669a8ce10db227c467e8cbd09161b94622868f912623fc3d584d11a6208e469646238d22172c69a8cfd19c22ebc3118c4507da34b430e85368c4734d439e8baf2be223fc50f89f119c232f447b8b5704fa0f1436494d90d865324694817d11f207f498d8c4507da34b441a86df1a62445434786228d23172c67e8ce10d2213bc1f7828317ee34d439e86d9197a122c62283e3112623fc47e8889079e437c11186e5099e)))) (q (q (ReplayFast.packedGroup 6 0x17aca538cf70dba09841d68d5680ef1b0427d8a3d0696055c3688c7309420f5c24b820f00ee31946a880c7114108e609780a50536071c1b883b30f6634d465384fb061e05c422b8474838f0a6c09780a5132e04bc05287b3038d089e372955e838f0a6c09780a50bd608e466b94a7038e177467b8373178a0dfc5b9822729d90dfe67b86c318ca0c341af83ff1aae1d8436f866706ef11dc8ad437383020e520e3c12f014a17ac11c94a70bba0a6c0978ca719ae33dc0e38bc527ea1b7442f888911c64cec4ee8d56838f0a6c0978cf7194e0f4466b80a508ae071c5b9917d0e520e9211cd31107660a6c09780a503ca0f4411c8ca707a212542cc942902f606e422b903a853704bc3d680a48473125428185b528b6410a0f1c5ab0b52309a0e3c6c304f20bfc2b482bf03e244941df9162825f0d643d6812f085e1eb409781c717f22fc427d81e303ca0f0493b8c09162646845f186250a5e04c45f48b7702da45042308dcf1fbd071e3d6812f03c610bc35f842b16ee17745f486dd22ee0f0493b85b918122c4c5e8844117c504be3d6812f038e2662113d15f22f9071e3d6812f03c61afc0f285eb0efe45dc1e092771a2a2d340e38cff0ef6170465c848d04722eac14183ef02ae2d3467f89e5069604c40b684aa838f49dc5a683c11a2a1afc2158bab187a06c617a827301eb1d0c07a412f8766078c3d681e5025e06c40e391770b82089c3da8d3319aa2f0c5b884fb0a5d089e1e494b706de40b40dc81c506fd071e2db81e3030204bc3d685eb19ce50a404b86ad296e0dbc19581c50732060c18d88dd016301ac05841b1825e078c3d686bf07de10ac0d8842d0f6a34cc66a88ad16e106c635f81e3085617ac21485e8825f078c3d683c124ee313414d81c706e604bc8f488a3114220bc1e781b10d1222b45858b6d044e42ea1b9ccd116722e7ca95874104e630a407ac6d701e908c6a739122838f1eb40f18c4d22ee0a6c2cc927707820ecc1a586bf03ca1dfc0ab83ef0506554c0e3848903620dcc230896526ba060c01a816d1b4e0ddc2108b5904622024287442183ca13ec3bd85810262228460b8b2286ef32fc59c8c29199a1dec27d87310e1d0dce2f585e8853731342f591ac852b0c341af83fe83c71eb42f591a10842078c5f88bdd17f22f8c1d0849b02e2229c8c787b52a0e303414a8b7683c71eb40f189990f5a078c8d0842106ee2d346418cff02e232e4246830f076617ac8bf83c1052a34545d593f51b86218435987c71a2219cc22486e319b9078e3d6829b08ca0a6c3d691a108421ed40f1429b8f5a468421085eb22fe0f0414a83cd053631bc64685f50ef613ec8f487410c4a228463c86e30892326c1b98c1c889300d4155942485370ecc14d830f0892126413b88811a5e0d6c6234499861e0ecc5d884fb02e211d41ed8b8288930a6c65f8b9f09f605c422444658f6a3292224c3dd08e910be3da8c0c885b1b9435f83c9165d10ae0c0849e852b1b9435f917f07820f349be82950cd910a636584a0884316dc06643c3a3321a0a1e0c6df13550efe332864917fa43146d6862e8757115436a83aa877b167c74543ad88aa0eae24789f71d150e5614183ef0d46548a130c667106a1d243b682611179030e15b80c287030eac13a80a90d7643a21bbc3bd1972320c67f830f04ea0e0214dc5a90b3e32fa14ac22d0dc61dfc275906501b2499417f84492b7908c65ac8cbf04620ddc14d829504e60bcc8a08bb086ef07f410180351a5508c61188b5886e316ac2cf8d3486b301e41abd32d01490d361a68357034a063c78043579fee062c79b434d9fc240ac0cc8f0e86573d0419581a5031e3c0a195cfe303323c42194d4c1031a068c78042639b7610241314297a6f21daa111c6bb04e612a2097cb59176234bc6238223025e32fa131c235070e219a11cc6bb0c1e09cc36b84a8846302a465f422b8c1e1b5c4c8422787c22c8a111cbb107c2311a0d8c7410e8a317a0b7c51b178e0d8c5fa40a580f2174c05240f5845e0f84186835f109d031e3a28372814b01e42ea80a48187467c23240bf9a2e302c6798bc11aa63184a5980c2814b053403c85ad014a02fc1f780c701ea488c5b983ad115a346a07acd1b07de25e42778095981e0ecc27d82830f0a335c2d189b3114e202c07a8b7307ae548c054809502da3d0c20581b081eb572417f91a5267250741c18da92b0a449203bc6cf1a3633dc24784fb147a0fbc0ab8e8b0b1216640b68fdf03061c8c49a807713a21ba42318edd093a35ba063c14d017e02942d68079018e0c4c7ef816d01ea336c0b788fb113e0cac9b7416f99b627843d58d17047230ec1f18a1c81eb02fc0a685ad014a031c37283131fbe05b41f7828309f603d424786d90b12228c45087c709a22234480816f11260d5a0b7c73d1342224c62e40f58e7a13ec1898fdf02da530c1cd83ef244625e45a080f518e61224617858907c622843e3888d12021eac5048cf3134233ba07ac57f100632b44668d050261031e05285ad029a02fc1f789790f0a01e40638cdb091e05bc3348b4b07ae1b4404a8c3b01ea32da0b7c6d909de57249be82ff234a4ce426782230c9a50746d48887224a451cac288df1a25031e1f7828312f215fc3c284fb02de168c063848f044e0f5ca9186d102da309c2c490d51125089e2cc84ef2b92) (ReplayFast.packedGroup 6 0x34e28091a12b2a12d203bc07701a60b6409d822306dd0b6603b85e301a60dbc16c80d70cce1d2c28093e90ada572a16cc36f02c2088e9bc80d683233ec479e81911ff507fe7fd8fb103264252069c4fd00ee174470e80d3025b178c8d0812e81ab1afc1e6879081a7034c03b85d10bb6179427e80d502da074416c812d24ee51fc11180a70f5646846fa81ff1e79088e3da87ad03ca34cc5b8813123423352096c5390f6a1eb40f28c63194a0f6c81740d581a601dc2e885db0bca13f4250927704460b641c492770d7e178c2ed877f0c16119406a83ef29ce04b48d0879120d20e1409c853e85b311043d694b684474684a6340d5a4ee178c2ed877f0c16140423281db01360e6438b872123f215648d094e705b2035486640d389fa01dc2f285d10d7e13fc20885e30bb6034c0e881cf044649dc29d422387360f3429c83b30f6a243c1e140d389fa01dc2f285d10d7e178c2ed84a124ee088c1f780d2894314e43da87ad03ca52dc6528d3302e23f8a069c28312f23f7c29a95530ade034c25044ff80ee178c2e885db0bca13f427f9277270214ee11183ef0a69088e29d80a708821eac8d08bbb19d634945b18cc90dba1dec24782f51cce088a29dc7b50f5a0794a5b8bc316e20bd481245358506468a1e1c7b50f5a33d45e18c0d194a34cc1e188d489ff13f420883cd05521dfc11680770bca174427f82b50bb614d40e8844d0a7514d620883cd05520ad427e822d00ee178c2e885e50efe13fc29a860b03ae14ee8d185390f6a1eb40f2890f145a303229ac4ff03b60fdc372937d098656aa297d34b072113f603b85d109f906567d99001032a428a28dc27d243d143e43d885e89fb01dc70e84fc89ff5074271869b098513f603b84cf8bca529a240c4811b6e3f5c1a9907a899b112c29343bf877e1822232c77f0a3a1f8c23244b58d7e1bec37184ababce13dc23e8526893b127411e44a99f564224192906289435654add449f9dbe3cac77c80e31e7912762fb824489373ee40718858893317cc93e846b08de413a24bc497032e06a47c344979dd6064c78144819b6e0d441a78fce88eb18fcb0144658a863682180c3011789032607b80c888833d6c05342cf88820b3c7884441831a068c78142cf832e3f8a165c2cb059d0e5684a8395211910be0b08562885b1e14aa043cf95a60f3a124d1112036092480743bd877a3e42215c2a905761aba130cf4704c240121d9c27907660b02000c041000110a68498f7721363f6c071908286db04ec1b644219bb6377c6f88f0a87ff3f9c0ca8f9885af151c16b43cf99ca37140a48f78877f0efc778818b1f190efe0ce81891e110ef61de8ee703163e0a1dec19d03123bfa1d9d26722520b9a191d0410646400a1d6cabb05810eae020803f1ead0ea681d900103123eca1d2cdab1f850e869eb8e208647062c7a2432186463e841908fb0872b3dc47eb80e320f50b3e1678f6484830f7c120437fa0fa428c1688f7284733d8481d82d1203d05be9ab92ee80ff01fc3aa4095a146425c200908e80ef01dc2ef807702de0dfc04a80770bce0e541ec83f304721ed45fa8bed179a2f642cf8311074228e211cc37f234208e21cad197040245dc2cc87b517ea2fb45f283ab180d0dfe05287b3012a2fdc5f780a500ee179c5f383bd179e229c8c7866b0f6a2f6c3628c0a86e70c4451c431ba0de3da2130c1911f69074e29284b50a4d02fe1c48405169102560e980770baa00140f285e704c202541d983950636073c1b9919723420dfc1eb87b50f66469405f439587e646841e8836f205a1ecca59431b83a601dc2ea800503ca02541d995a506e6468418d837f8c6e40ea1b9c26106dd0c6e370831a83a701dc2ea8261267e02540e9871510aa14941b8c4b90a4d074e0e98076863b01f44f9431b87a20f5ca5181830e420c6c693426180ee1d1c04a83b30f02175400281e50dc208042b283f303a209841e88e21063a47e40b088250df2104218ec6e10d821e0439c825b28064f12130d1a10129083e1308b48812b01dc04a816f8baa001204ac0770bbe01dc2f385eb025e083c8bb85eb063a01dc10781e506e21fe41b786bf0f6a16643c8816f07e6465c84280950e2e1c548178409204a03f427b808508fa1b348f5852682df17ac3fc836f03ca1e041e6822d06e61d343ce88e5012a0e0c1bf409586be05bc6128c2d18b6189404a437fa05e40cc240860507b62dfa1b9c36f0dc21afc1d98781210a36fc8fc83d906e60e241af816f18320c3c51c809486e7500c29a437185de579a18ec239041d098620487ea847301dc11c83330e8e179c3c086bf22fe1b8410083f303a20f3411682611e4e1dbc8fc85111b621c9418e84a30d5e1bcc1548f5e8537106c1c442618bd64eac3fc836c84731d1c066878f07e60ea2107c3b300ee177c05287b30f6a079403b883f0bce17ac2e182391a2e083c10042398bd6170c0e3820f87e60f440e29042838f08048cb8d3119e6334c3128d52825f1fe4a3d40c7a5da0594735409586be0d9461c4077825e029414d80770f66303a03bc29b025e02944cb8239025e029414d81c70bd6529c3d98d3509f601dc66b91e911420f3c4468095178a3194a5d874521be2684af04095853604bc69a834b07de025203bc1c7053604bc05287b31a6a17aca53823906e23e9403b8bc509c6)) (q (ReplayFast.packedGroup 6 0x358a07cc039017e1c8403b958b068a0d2c00184330c2a1be4a5387e30a3a4ec405381e52c7215ea05fd623007101ce0398e1b028e3732039c14502a2375a01cc07700e600e40dc811928aa02fc07c83092a3a04b41e940bf807204642ed85e3038a06e4039807710aa02c407d947901a6083c05f411980e601dc01c81b9032203e4a2a83092a3a0f4c35f86e52246057c91b81c5038606fc03f80b10566179c8cb908516f2118c38b871505e20d1408c86ad05020a1479680290cee10c4a1f915a856701cc03b80390372064407c9455061254741e982b3007206e4039819101f2515418485dd00ee547400284e30701064601c88550072071403b81910bce1b84a2a9237267e465c84287170e2a04bc1a295eb287e149a0c8c039038a06e4039819101e64a54271921f0bd2470472141918072515491b81c503720d840c8841b29c90ace5b385e884c7345c6988c6119e6354c4488bc0841f1c5497485270972170a01cc07300721dfc8db40bf87a6390c189850a807302fc2ed80390bca098c03980770936076403b94a70bce0aca05fc0730072098c00281d503b201dc10785e7017e0acc8d09177210a1c54177833b067e148435f86312702136c07895950b7a44041b881e5095e0ef42028fc3206640c4808855720710ef62b78a29146215a41a98c5486e30f0c22085f30eb640e2177c0f109550ace07882b2817f076410785e7270201dc6f682ef056645dc28e9437017d0ace1e98e4306263f7c715420f83aa0764a538b6710a617a201cc07300ee0ef401c842d0bca176c2c483d280730ef40eb804904c601cc01c91a107a6390c0c18289129a35f418c8371056500e61de81d704c601cc01c85e70b4e42146be8715095603f41074039877a098c0398077294e3c941e3878d1afa529c5b385e906321b8ca96800503ae01245a483e70072135427586af0502141c29380bf02b61f84a5f94d6877b0ef413181db00e6468425f43bd84c6076c0398077097e133c2f385e507ea1e743cf80050a7245dc58e83bc8a730cd4392851922ed0ef611a878d0ff2252c1df85f30a1a16f41de94d52b29143637c80fd22b6021418443bd871216f43f5850d0779133e039826303b612fc03b83c716ce14e225fc3d307e6529a257c441080a15e2216c5550a9a4892131c07300ee098c2f285db085a126e1e38588885b133c131c263021201dc19a849b0bbe10b41e391770a321e34392879b2b1910b624d85e70bbe074403b8263066a01cc1e9842d0a323844392879b097d10b61e98005038e2edc37090850d821c5421684af0a45071e3d987b5038e345a24dc07704c60424a5383c71e4a163c3c685e90dc65632131c5b704c601cc03b849b078e1e342c785e700ea07448cb91a11216073c97790850dc21c5431d86af05163afc18184aa893716dc131807307a638441c6849a8b6f098c2c78077294e0f1c0398589a34214e629c83818f5a1ed45b88cd5194a0e0469943e78f5a1ed41f3426380e601dc0e88f25039e1794a5c917707a60e341e98313232e1b8484282631b124ba4177943706122de4178449b8f021b8425843bd89360ef2286d31b1c0a4842258c6c109621aba04dc1db10a6026a250c69d03ee12721d9c54506310ace283852480e701cc15485f70f02162427e407380e60a8415985f70f0201dc1e585d880e717dc03b8609056617dc3c08077078a01cc19a833f1b52146445987251afa1e743c086e10d86181499c86af04fe179ca3981da80e70acc2fb878100ee0f141e586e10d861bec2ef85c3096212e497382a5146a01cc2f687eb041e1b843c0879d05364eac1969437258e1c94955949d12c10ace2fb807709420aac15991232c3607140af83450e2e4212159c07707960f142fb84a105560acc15085b706761e041cd86e105fe0c14302832b0bca179c002809d1afa076c3ce826d076604ac37c83c30a1a13b44008643133625bc513835b13591436370915b08ee1ecc20e850d1a2d16de03b82350dc20c146df85b7022a0d14a1b92e8894317dc03b84a10c13071442a945500fe465c37086c3210a1bec91b871724ea19f2250c5f700ee0f14250833b0c120d361a6841b0655182603b83c50bee1284302c1090f021b843618478894308d46dd86e10d8636fc3ce84a08bef01dc1e594a68bdb01dc039818725560c5c08b8543129605a41a245d98b7214fc25885c28b731e0c2c6853e822b1c7408a958c8b6f1e0c88445ad8d3e1a5c37d84c12a6a1c442e185d91bd9169e3708f048b131b84261457f8f0a52e4779827d098515e6824900703163d221a7c57906a20d3c77b8fbb03163f022bcc56f06a63cac810818b1fdd0ca61948ff2888311047fe43b38bda0eca2b9d17f294d0b3e16795be8adf3f1c77c818b1f7915a64828ffa8acb1b8c26a86ae87871d7c1e141a9a6e6359c71081a91b5d158e7138d6e8a8f000c04388c902824e2c29dc6950f8a3b5225fc4bf096210b227fd02f06a6408200ec01f002a007413f896489fb1b0c37080f7299d12d634a8ea889431024433449784b6163c6c6446589824e4a193cb0d1dda06647c4432386460c9c0d1818d1e11110681a818b1e7d0f0e3ae900b1e9a062c82b43b387663c240d28fea8767063c0cc8f188637125c79742d99cea367c7478e5b01c63772165ca4102fa00a2111c2cb0635) (q (ReplayFast.packedGroup 6 0x50149c7815b024a0b1c83f86970df21e440e4963103a658dc71041d38826083a0e4c2c52aca57f452641559c1e58e414785b280871c44b08938f0e261dac37c812503be055402186970f220b14354872103a50556389876b04de47ca021c00300663abc6fc81551af238fc7378e5508de0a4402181c8849b000c21987130e3e1c6430a826706723692111c07100d613da107c5f31d5d07ce1f985e882b71c4c3b7815b02c2049438986170ed6193413784e909de257c4978177123e24748d4891a83bf41fc0b0871903be14ca0e9c3971425055671081531d5d04b60aa87df1c5d0116022803f1b4504960e9947903a60494096820f022a000c21986a70d2e147426481630e261aa40f986f9006e03f43b6806f002a4e3c9ef830903a211ea0f9c6170c32074c092812d041e15b459681f30e261c7c39087190c2a186c1568a110a3a385434b8795049a4e3cb08841f04c5083e096812503a6147410793750c56074c09281510c2e186459680f7025a147410792c3094a0bdc0049375009600f434b87950006088c32986f90c0e098c00281e10a75098e00184330c2a185c7198e212c2658e43c48d4a8447049409681d30a3a083c04980f70d5225f49c793da841f22646ea412d824a1c4c03b833b2bea392a092c20f03520494096420f801e083c6f187130d3e073c0e8890704461e841a58077078e25dc1204223841e378c0e881d302a215b42c787130d3e1e842df420f83a605442418a2f08ca08b42bb82da83e7147486e41d38e261dbc0e987130ede1c440f9871902c2441ca02853306d2163c0a886a90e421a5c3c88e1109e237fc2978a2083e71c4c3b7871103e6045419d807683e71c6429987110e261dac0b081df898203dc9cd85cc83a703ec0a892ec82ab05540a98e1a838f1c8430a861b03be357a0adc00308661c7c4e941518bfa17e40b9412d93724ecc6f481931b5d04569eb83a11ace065c6f440b78bd617440a6409b80ee003405b917f0dc21e0402381cb0136177c2f28d7d00921ce42e186c1098e500c18c84c50e46141c0f983468137096c2f28d7c80d3083414f8964808f026c05b86e10f0204b43609403008e4d6c15180c8808f026c05b8077001a01a409686c10f0204540238db32702487499c84b7126204a439c4115816e1e0404d86e100ee003403485e5025a1b04a0181db0f3a045478284bd10464cd439c921d176e3c8c67d806f254504b6370878101ee4192034c077001a1b842bf80930dc21e042ef844d29fa01a4a5c910f1045046690a87ee822b03dc2609064817f010401f83ab1b2a06347a940b59bf638d46f5819b1c45026e05a800d017e01dc05b842104b645fc2ef812b297e0b3c2f2851d064600142f387810ebe1be42ec809b05aa0fd432287b304c502fe00680b50842096c03b80bf016e1b848bf85c30d8204ac08a93a906e904560068410817f177c05b40b5801a01dc0e880b50b1e05bc05b87810dc245fc70886c102320454084812b0a42563405f8313297e0d0437c87e6822b05bc6c98115223e03f436641159b261e0431d8187022a501c0348343286e13340e982af2af9046605b87810dc202d40e8800d22fe3844360863b0b1e05bc03b81190212146409585212b1a48942f2911f0e9a1ab4472898700de0dd420841198f021b84006917f1c221b0431d858f02de01dc08c92232466447c86786ad0bca099c10d9485089623940bc898700da0dd208cc7810dc23844360863b0b1e003403b818729f60454034834304ce50dc10740f9860a04ac40040cf872a12041118241170502de0068572816b074400680b7019e177c2f385e5000a00340b78077016e45dc37087811b1a04240e386c10c7602d488f80fd09da1b340378562819f01dc00680b71b1a07442ef85e70bca001405f8077001a02dc8bb86e11b1a04248429197038e1c5c36095eb016a447c763943f0682058498c40bfa2c2181205bc793294d02d63c084788147029c4fe864f140100e6ae98d751e85003600681bf001a00e403b80a301e64f3c41687210c2a186c1a282b528aa086a051c039001a06e442a87130e3e1c8438c80b103862512006c0cf007202d405f8e130d4e1aa40e58de30146003205ac0cf00721aa405a80b7056255240a840b7807202d4ac580cf0d4e1aa403b80b7001a072c051c1d5014502de07c80490e42378c6c483451c22056c40040b5819e00e41d98173023204b4517800d016a02dc2e185dd0d3e1a5caca86fa825b033c01c83b30e21046606780390d5201dc08c812d02a3075c72141198396033a07cc1cb0231033e03b80cf067603e40a88039001e1c4c84281d11bc606461588a2e82a3033c01c869f0d2e586437d413980e201bc3db412d8d521a5c160833f1bc5033e03b80390e4202fcac583450c361c4c07c90850c2e234403980090d3e1a5c37c8e49025a08b41e387e30a3a4ec409c8367277a179c2ef946703a2033c286412d807202fc37c80770e42562c1a2861b0e2603e4842861711a201cc096851d276204e41b393bd1c9200242ef81d107e6170c067c0cf094a1f142a4412d80721c4c07c9085025a0ac41f983d2825b074408cc00308661a5c35384c9230604644ac8e3281f300e403b80bf01f20cecac5834b0c2a529c2bd822d0fc6000c21986f92c7228bc2d7861f1b3104666c18e09034a) (ReplayFast.packedGroup 6 0xc412a400f80362622004c46b08b5000e00481510162000a004c009022a0544001869f0d2e1bec2419455127900260a881150006034c4d44003808a010c00184330c2a185c30d8151001e01bc025804d0272002471996131c6e280450c93c3043608b451585ab125d002600780430c2a185c0398009125624cc327892e8013003c02580430272000c219804502a21c642998e590a5a00f403986170c2a028c0568e250c0e12940248009009a069c0f0800d096902b6035804d009600540018617025a02f42d484a71ada35fc319892e80e7003c0248009008604e4026804b008a000c2198de71daa051403984a51c4a181c34a4073801e010c0a88719008a14cc72c852d007a04e40358015000602f46c381af094e246a01ec0430272013475c80490012012c01e8045000600cc6f28e631da63b6c0a2824f084a18cc74287c0801f01140018433026e389407b8115090612940a880430c2e186405681731c6e11c40078163176e021c296807309c64bc47168425086a21b443b84592c2609746cd815480e704540228003086604dc2418e2501ee003c0b18087048e010c0a880ad176e05cc71b8471094a00cc30a86170c32056c9e1843b10e622ac32d80f91252138c9788e2d2c2615142128927001201cc90540f982a2010c00640ad826e01140018433015a0544712800f26ea05742f8814101f102b605685f102b902b60228003086604dc7128151022a003c9ba8043176e05cc022852d015a25447068e510a8a379a0b9c043022a58acb11400f808a003a09bc04502a205740bb800f0086000c0c881731ace129c0d4813682e701140a8815d02ee003c0c885f102e506be02181a7034a06ba0b9c1510086000c0b980f9094e069c0d7c00d1af106a60d7800d1c4105de0ae8151008a003c0bb8e37008a254400181911b0e129c2f88ab6832301149ba948b230608b43fd417780860454022800f02a22edc0ae80d32b2a1f8c2eb87fa82bb04540a880450086000c01984331c6602b4007816302ba3b6c23881771c4a120c5db80f726ea14b40438e09048e15146f28041028a47c47394177808a0454007815d02a2010c5db8483008a010c34f869722b6178479241738086029c30a86171982193c661415d808a010c30a86172c56121ca0591b282830114021800d113104de3288043157904b602186150c2e27044de864f137504560b980458bf204540588044822b0114036806b00e2010c2fc8115025a15f42e085e32bcd04b60228043022a17e434b8791001a04b208ac5f9026e011400a93c5022904de0228043126e24cc3d78924822b17e4022806d00d601bc03880430d521c8400681150a5e03fa096c177008604e402680490c2a185c48f8933125624bc327854881ff163c51040f980864eba069c0432bfd011634b80ff0f22034c09692b30bf201dc022961b01fe03e442a93be825b034c02285f92c3603fc390812390aa0d0a07cc0430259011607c80d3026e011409185f90a3a03fc0e381410392587c28e8137008a072430a861b14b6010c30b93b1014e2be4338960114d64eb4b1940f981a6048c2fc80ff0e42185430d807702820d0452d961f022a08b407c8e108283048c0b081df01a5048e07f86970f2217e406980ff0246010c3908191068619649df812d94fa2a143d78a82824b03f40ae41238e42185430d80770352296c1a340ff81a617e434f86a90246448c0dc91bf02be4f3407f82b10461048e069958b0bf2010c00681c7000600cc21986150246049428e8137025a01140a041c9825a010c0018033086618540a0d3b1014e2bccb1c80ad0be63b6412a8e468247034c09181410e2608b4ac5871f0e4206441a2838b0799064606980fd0e22057624189568283048c06981910bf2010c389871f0e421c6438885c11d7a0ecc4a2412381a6064407e958b0bf2071c389871f0e42048c0a08e1109da1c444ab838b03a5050600184330d521c841eb8e431b120724567412381a617e40e380fd026e562c17f83050ace048c70881cb039e129427680090a8d048e0e380d32b1617e4021800d05fe159c0c895b3060a0a3409b8eb9008a000c019871110fe05040ae8169001224b40918ac70f99077e02194be838f1be4069c0d303be17e442a41558d521a5c15f8003086618540aa40d38bf21c440e381df00864cfc07d85e301a5071e38881c70bf2010c24192e30bc606e423280fe838f575c0e387110086185430b848728164f6a0e3d5d700861c4424387b704d217e430b86152816010c3548697038e529c2d682c083bf010cb1141d3868a0f520e4c26b00861c4c38f87210e324a8494c8944824b09ac953411b8f561e9c57f4043808651e40218719023617ec299411b823602c4021411b808651e408d40ff8e261c6407f411ba0fe010c3898d0d0edd03fe0e181bf1cb9010eafb811b01fe010c09287130d2e05a43c88037039224943d9893681ff046c07f804302c61c4c37c876d1c96480a0e4c5710085056e30a861b056a056a08dc69f0d2e046c37d415b867e087a08dceb3008503fe38980ff2c5e046a0acca2f05b6119208dcdfd01ff010c3b486170c3215b45968eb9049a05a4b088e49024a1c4c30a811b006e0124497892b00124e7407f81591b91046e02187692bad010e02195f8808b011408d87e880871c6429987110086))))) (q (q (q (ReplayFast.packedGroup 6 0x254532877d147e24342f38a5f0bbe298c27d896d14ce183456f88db14ba2284745859d234229b204ad32d0baa107a034c2e7013900e61c58a12802301dc0738011038a06e40e181bf0072025406580690bce04ba034c0cf0d8601a490e945500fe089c9209237013a08f416c80a901e60a3c9fc86e30ff102a605480bf032e3fd47de8f5d01c63fba034c6c32c36448c0af834906861c7418b80690ff1033e1139241019e586c891815f0692085c1068a5b0233027479840cfa8aa089c3619241243a19d411e80ce8197004407380b0812b0044073867500224a5401c8077038a06e492080e722fe284c08c815f2246032c2e189590129046601c80110372039c19382610b86032e2ef94a6817f3ccc77c8edf01c63caa054cf3d032e3fea01cc01101ce01dc03f80b1007203ec50d4039802201dc0738123002207141008077037249040df80e7038600e4113809d28aa02a4361921d01960b64058807f0e2e1c8c05f815f27f20ab205fc0e70022515403b80a9038a06e40e181bf00721b0c90e80cb0402490411380cf013a02c403f81ff017e4fe420694e4817f059c48940a9a69a586c891815f077900e6a2a8039269a586c891815f007b25ec1a1866f2a2d00e6920917f14264a54a2a8201007a00e404e8f431e623a848008331067a066401a90a30b86162c29083191939027697c83c2807b515437292010ec2135c097403980724c6c4e340399426033a008c039291600443618039013a02d401e822d0dca0bfc15992dc807b00e404e80b506e200e401e941d07ee02d439c80e7013601dc0ed8d7d0aaa1534438815a813b3bcc01c403d80ee4584402403981ce45fc01c80a9007a02742e1842103a20ff4ae940a98072039c04d917f017e170c4ac80a90842068c0e88f4b0402284ca588671048102fe01c917f0bbe284ca588671002210840e882412ba502a604e803901ce026c8bf85c312b210846c68e3503a20424100904b030e284ca5880a1045a090204ec0e722fe01dc189852f29864584143803d0b8625642108f1b03a2073c0e5904b1ec63f34229902306aa0b4458280a916f500f60c08011084100e6008809d01ce026c8bf8421208607440e781cb0ff600e410081190bb605342d4803c813b039c04d80bf084236340e881cf0396046404e8201021245fc03b895925de061c75a90a3013e079403c83eb0dca30dc1788f6d26bd046603b820122fe0c4c1c8828326ae0604229895906fe41f48518fd906aa2e0c5c087a516f9039e03b80b7268e034a05fd17f0b8602762e585db03ca001201ec5ab08ae31b2008c5f922fe38442e185dd0ff200f40088158807b00f451785f9013645fc70885c3092e1474191878300ee140c2ed8d7d0a4201e43a981590eae0cc419e83190be623948b58a131f8a40f4809903f0aae411201eca2f0bf2026c8bf8e110b86125c28e83230f0601dc2ed8d7d0a42177411180790bbe16343a980bf0cf211dc08c930914260274140838102b20ca419e85f31e263f1481e90131c064114073803c817f0c8c04d80771afa088c03c917f0ea613dca3680dd01fa076c05f811926120fdc50982810dca0e0c17581ef0be63f1481e9013208a00f60a4803c823304a44c3875711c9027604d8e7122fe0fdc50981db28e651b4078801f010a19e4184821b0652102464e40118bbe16342ed85dd0f0601dc3619161045a10d408c84971afa0cf40ed82bd0022027208cd3c51b0204620acc5f9013645fc2e185db0bba1fe43c180770bbe1634708842d086a10ec12d8f4f0cf2056221dc5f90a3a35f43b981db0cf251b221ad161086308b41fb442d8b1a1e0c51784970a3a14843b787731ce24c5413492c50705047e08f82f888573904215840508124092215ce412575109603b8a0b0299107e9a18a6e878709041e1441784fe105a209caaf07b62a6a1f3c7a7150d05ae361816a879b539cabe94bf06810f0e5c183db17290ef64898342839b0f7c0e643b3aafa0d021d5c74b0a12083a1d0c5d315990e561b8948a87170e6c3c8411594da1ec45354099813251ca00ec3d1022a0f4a001c00300390e0e00186f48703000c2dc40c9800603221bac003096101a6001806886e3000c27e40478006011a04dc00301350d9e001856485af000c16b4361800610aa1a5c00307050c660018764860b000c68e42f7800631f2177c0031e09034600180d085b7000c72242b980060ae2136c00304d90b560018e60859f000c73d42cb8006533a089c00302250b160018dca854b000c15242b5800653ea159c00310450abe0018c72853f000c459404f8006013a147c00320c9098e001896484ab000caa9424f8006440a126c0030c7508b60019338813b000c04e421f800646c2107c00324490786001940283bf000c8fc41178006045a0e9c0030a7d0726001854e838f000c97341af80064b520d4c0030985069e001889c8323000c28b410b8006042a0bbc0030a9505ce001853c82d7000c88a415d80061aba0adc0030e49055652a9245150d0546409878a8283034c08d41398c4e0d1208dcecb0236581a09bc6b90d6e291a096d35705950456361827905fe374433840f9825605aa069c5eb0ba2029205ec00302c2483c3b240ad9a92526a051c3df1511008654a849c801f0084007407385aa1282022c2ff1d2d010e3a289c2807b) (ReplayFast.packedGroup 6 0x55c7ef82990306005438b908514aa2a1c54d81fd081a126c45a8af683fb01dcb1441b1878e01dc1e4839b03620fcc52a8a8715360bd4139835f061a03d410b8afd15ee0f045af91f5160207f4560872b0d7621320d8c3c700ee0f2413883c104022bf454d8a5503622a1a138d32d078e01dc0e083c9094e42148cb8717073209c43da832314a22a5c1aa8af886c70d8c54b836306ca29c2253c3c700ee58a40e044a38f5a0702225c5250a2614aa1d7c4eb0749020e1d78083089512863da81fe893b193433391a90be9126e3b6876b063a579a24bc6d529fe09c4268414d829a2e343da8496829b126c2f5814c8937126c2f28b9489371eac24bc49b171a2e4424b87ad1729126e2f585d1029b053404a4497892e179c5c34497892e17545c64497892e177c5c591a107822e142fa86250bca2e2224bc7b31725120615481a887ff2e3c8bd83fe88f73f9c0c98f9888f355ec03b447788ca535a05ec74b017a035a0e3c071038d02f62808e1d017a18b2178d27b0eda04942de4015802a0bc220bc015082d0eae00a83aa825b00540964125802a04921d7c015075d119600a8d0c88c7005477a4461802a273222dc0151b2d114e00a88a4889700544c04447802a286a055c0150155110600a8800887700547604307802a0c1a17dc01505f510d600a89e6885b005473b4425802a261a20fc0151add103600a8628879b005443f43cb802a197a01bc015006d0f0e00a87ec874b00544ba4391802a25c2145c01512d9098e00a8968849b00541314211802a258a0f6c01512bd05e600a895a82e700549fc4127802a254a08ac015129103fe00a894681a7005428440b1802a142a043c015128101c600a893080df0054283406d802a4472014c015005101ae00a80868097012c6da84fe80970e947e3404787e613bc0239347040251a4024804a809b1ecc56c404b80f21ed43d98afe8093080400640478092179402340498bca005437084ef09c61b0437d848509e201243c083f3210a465c94393570e2a4bac12681cf0096502c33b81790051012e00a848506261b041a1834104d250fc400867d245e262c093821100520bbc12682891bc1012600a83130f021d1c100820f075e05cc4a481f2808f0fcc37088ed250e027c842871526ae465c911820106260fc42f38015079a539c22394bf08c60d0c33b8f1e803717ac8e88585091a045200cc0d3251a02da00ac04b01ce006471880148033175400a87b303fd00560258019016200540268049008e1d84515899f00d6006c1f985e70bca0fd44d889cf13c221444b9401b8032005400d406b802a012c00c80b10092011c506820103d9006e07f8a0c8033039c0254015989a45dc035806d00de0e440388a21078656942e0804b0722039c8bf800d0c56001403b83cb073600542cc801907b2006c14583f50819006e025917f01ce003431586bf0efe005400d841f094617a4370815c883f012c1c880e722fe00343158005073616642f3840d881a1eb402589b513ea0dcc4f2440d8f5a268a1e1c06d00d647321c8c04b268e01da120c8ff251507b671880ff8f5a28f2025c04b048245fc49b404b81fe24641cd804b048224dc036806b00de01c448a81ed12120f2c488835f07220fdc32b83b18efe45dc194c6e506510e4602586e707ea24bc1d3809483db245407f8919009622ec42f918f1076240c0f686e707ea24bc311809483db012c1ec804d1276195c3b08a09125d03fe0258241126e01b4035804d00de01c41f983ef07920f1c49d8095122a242448882f504e61eac07a83b11265012e1e1804b00da01ac037807101fe4734ad2404b848224dc036806b00964cb40f6404bab4a05b40c08921078616641c889330096080449d404b8096247436c936f0f8e2404206873f122910363cc83e312290e4620683908097012c23085e3012a3c5448f440d8dce17542f285e7125e249448f891d0e82157479a43c3848245dc49b43918f5624ea120c39104810ec63b0892e872317543d9892487031e9cb0b40ef86224e44077924686db334c68b91e91a610d8e1b1835f06450d6e03b809486ab0bd407a42b7856e4bac3b543298d864df411682ff23ae429424288e0864701dc541426f8f5a5542111c0070445070603c85e515e255448d085010efe1d2c2b680bf1c3a035c05e826f27d2178c0e08559000e0db2178c77f0d7e098a077c64d01dd0b660c78e5085a31b8c9c942b386a6051495442ad890a2c2214fc11729f90a76a0e81c727010a0626b90c480071b0c00142278e86089a132ca9916062b6456583ed15f509063d3893a826704141aa8132844f1b5c11791488447140414f421787624064423829c83ff179403c41ef8c1a123c36e877d2bd1029621280a4836f342c9ae82652ac5056618f80768247048c63381b702b232e2091c123196e4d1c03b8ab2836f175408ac1b7196a04543d68cb0836f1ed465841a3836e53620acc3790f5a053455941238f6232d43d3811599721d1c2ea8cb128ce2e5c10083f3183e319c3d98cb722fe0f041cd835b1965033e00680108197198ca7740bf8e9614040ad40a9a3ee37049874095a302486c0548a6b012a29942f28a610aba29643a28a57062228fc27d80bf234229743de91e90c1a183c4508a6714d222343319536817f0454054ca590bca29843a28a570622)) (q (ReplayFast.packedGroup 6 0xbc6dc8101000201040188d770116037c02a403f80664adc751403180663a8c23e8d5b097a03dc2fe82d1051d00be0198ea30a3e3ab401680331d46004c6ec80511ab6184c307860d0a423ac40188d77007e387c2f780e5034a00bc64781e71d4e0194239880d101e204468784271d6e052440f8817112e1294a008e530abe38f4740875304123a1c18f842e807f00c46bb805b005a00040098dd90082184c3088105011a1eec3fb803a806300cc75185211d6200b4000847d0026376402086130c22183425e8ef31bee04140188e1f02be32640b9941b252a38f41238089051a53ca016c52d005900c62f782d900be02ca017c46b10d600fa016c0331d46004c02e8dd8800300cc75180131bb200bc018802d00ae01640298db91c7a35dc64c8e1f0a3e3ab42908eb10bde0004296805d8a620a04753405b837237da02ac6130c22426201fc6110c1e14c422c40338c22183401f803300c23ab2004c4cb0012135c7534033807e18443068439090600cc70f816701f601ac12380551b7211c4234805b1d6e3a9c410846521fe205c74380631c7900ce0098dd900aa36e4080803f0c22183401985eb0c063ac4890805f087100ce02a8db90286120c01980131bb20104028860d083a3a1c0b48125158639b43a9876901d23adc238866080ab00fc308860d00aa3adc238843880ab00fc308860d0872121c0b186130c1a01942348ea7024e39b402a8e1f00b603ec410806b21fe205c71e8209040e0c7c1468291021a35da02ac0551b3a314c083405582c6049c73684870026376402a83c316123a1c0718e5280ab184c30780f71aee015472982cd023e08ca02ac4eb2876009c9fd403f90e621b443a88271cf21fcc01f8e1f00aa119c032846f08e211a47568eb71d4e017473680671b72023c07880f71b3a35dc17c942705920b342658e532876009c23a40678fea019a047c0131bb2184c307816307862c247438e571ca5019e0098dd90286472408e831f06be504c743405d80aa11c437c8eb680ab00fc70f886d0fea21cc40d80131bb2023c75680e11b72058c03380dd01d2015402e8e6d1ca637dc09282b31d0d019e0708db9006621d40478ead00263764020805100ce04cc7368257049609641288e871ca63adc71e876912460cf45d9413380263764020805110ea00cc0338247011e3ab40708db902c60f32081c1251d0d038601f8e1f10ea1fcc0098dd900a2050c96640db9ab6095c125825904a23a1c7298eb71c7a504c0f8899d065e01bc0ad405d8c26183402e80e901ca39b46bb945f0ca60a341038e3c811f00cc4368875007e387c0478df70866036c6bb8093278a024c2ad8cfb0a4601bca0382870a5d036e01f8e1f10de203c02880db1d6200fc2fc80511c3e03944378895101e17cc2b081e70a5a001206dc0e50bde06940f3408f8fea004c6ec804100a2184c3088e73020a14b429887b91d4e0224047808d1b3a35dc27080eb01b6076474e81331ca60b742a88e6d1d6e03a412c806680b7004c6ec860f08de11c42348ead1d6e3a9c0b380fb055a119487f8e531d0e3a0471e403f806621b40098dd90082184c30881b9038637dc6ce810500b5004e0df80131d4600cc30986111c3e05146dc81d503ae072c6ce8e9d1bee00fc070808f020606240ba87bb0fca0f749f0414580263a8c308860f0c1a35f429685450aa63ab4753846f27ed004e0098e6d037e05120a5c0f700d5051670f81d70289052621384d909764fec31f81f70d3205720a2c4071d39016e04787b88027004c74381451c3e06f402d41458026041e0838e86802709ac009410783ba041a0a1c19d031206846bb8df7058e3ac2083c41d1c3d004e23e80fd0025018e309860d064a0822030c46f0871016e2028e9c80ab03a4736825f079901460288e1f028a37640a58db9020e054c75680630c22183c3068d7d26c214b428f8ea727ee3a8a028c06300c218443068051036637640a181471b723a1c15f881d10ea0d52028c0511d0e051c0df8dd880a337dc02a80510c2618440a48db9029e050c0818ead1bb2016c1c588c30f72023c0dd8d9c80b7050c6ec810300b6015402880610c261844306831f037a06ec74e8d9d011e1eec3df87e510364f849ff82090592394c98d8e3c8293018c6ad86110c1e0d9443c81491bb235f4305852d066211640e48ea682930154028806300c2184c308860d0292041475683930426205440e87b910ea023c0468d9d1aee5074252843705f50e4e1b288c50717018c030860f0c1a504c32d8eb686cb018c03086110c1a205c43782130c1637641aac14908723ab417dc51f1d45084e309860d063e0cf410942bf8c261834aa288af057d0b0e0e18d9c857f0c7c109c2091c79067e23d818d033e3e2a0e0c1ff15e21e9c0e040b985f609e436782c3057e02e4109806a84df09bcb1442718a56149c28185c2842f175403c41c183822bba0d5c1ab28b101361388adb009a1754568404d809a2a841388adb042e0d5456b827108da2b6a10bc21701290d5699687b515a109c63ba87ad265a2b4210bc27114f20e74546835f074e2b541e0821684e31afc164957b14920e2c17a8a8d05a62b549a482178baa128456b412d872604b20fec2ff04f2560200ad17f078e01dc00a81b1a65a128a00ad32d078e01dc0e083c90362025414186e507de) (q (ReplayFast.packedGroup 6 0x146ca5385f91b1a046a058c08105060c4c13e92330682057c075841081030c4c297404f809e0dac91983130682458404088250cde086c9ab81d12611013e00788b1009e1d2c058404f83da0c4c078806b08fa139c73880db022a530c297916106120a1c02789ee81e30c4c27580fd01b6045402783410a5e45843528287284a086a06dc5e903e60802027c3130f0a0c64a6b852e801f0c4c3c280f12446447c920812d0d5a0a240c080ff02c6013c28f800f05ae040c3b18e7129ae1d9c06d4103890650d207fc0f1223e1a949ab922309060c4c1a1834702d2049413381ed043650942be854301fd03c60e885fd09060c4c3c294d9072e4c2435286ad051203c40b185150252147c21282d725ae2392078c48306860d1c078812504ce086ca1294d4820309ac4d740f186860d1c1338447286d03ae07e93368147104c1f180a281d3025407483e1153503a61f2809481630c4c058852e81cb00943b940e380ee023a070c7710e922de2033c06709ca34d206fc15b0a2a1dc206dc163221605bc4fd83b281b317e404d40d38702113a05cc7a7159902de2f58356804b0b8c27784f509e617e4012406d816e15c42cc82e309de13d42798025804a1af482893eb00da4ba2012c447089605840ef8453004a3bf205bcbd70ae2166497491ed0cf607b40af85d11afa03e433c84ef0cde3bf4a0882e3070602dc2cc841108560e143ee40b78df247b205ac123195a335c6138b9d07da333a057c7a7158102a601494310e7100b68d08a530f6613bc0e04013815e42dc24a8503014a177c27791a10026176ca2d818107a602aa009d529216e147c8d08445087e177c05280a9092a140c3c1817b28b606040e7821105ee13c405a911b03f206bc05b80130ece023c1ea809d005902de3d481c0816b02540e080b500261ea205ac3b707aa08e42f8837e8153140c3c189bf0d8e02a2059c0bf066a18b2057c0a509de07048bb8654814b17042da80a5015e2b92052c0af016a17040598aff0b8202943628b02816b16ec0e085c1015e02d43da8afe816b02942e080af16061d1c05a804d14a61dec2cc85e71596123c74588a3263a2bd4a3390e1012902d62e080af014a179458140b38b760212057c5bb011502962dd8090811302240e0408f81120704047932d15090226046808881231eb40e0408f87ce02362f28a7914e21d1402d85e714ee023404a94670e8e1d342ef8323150229ec2ae8f350b3216748bb8a84811b016c2f28a790bce29dc538808d150208bc3e788bf232a238c53a91a10bbe2a1453d859d1a7902362f38a770dba016c53885e5232e0fcc2ef8a7314f609dc0468a750c3a0c8c3d891a1150902363be85e514f247a445387c7231e1f548c38a7f0736439c2cb408b8f660702044c7ad150d02163da81c080df1e041ca40678f4e14da032c78106e1018e0cf83a880c30de422b403b87e600ea02fc74705e101762fc8e1080b717540ff405980de116a02bc27b075901563bd821880a70b54165405186c2381a020c97b0cde3d3a01fc5750aee01aa01dc1b9250d00ce489871707961db2018c11126c900b61908a0480530c9c130401983aa0764016938100ee488c01482b11ba6070c05b800d007e178c2b6803120123b147ed83ff20da424c01d90ad06760cd41288019213500c60169215005200343a5938103b20ac41548091283a00c470e832d00660b940d44031805a4e0401482b105fa0cec018403f814a070c01d802d270200a403b81c3056200fc19d840913b100fe0e1802d270200a415881d90dd900ee0ec81e5209500cea4d82e901a61a840ad40319d06100474c4029805200b49c081d9252e070c8259043007600c41708d7280634e04a0e86cf00ee4a5c01d803f03861ce405a8129038d00a603b802d2702076494b941d0d9e02440ee8dfb0e7200c405b803b01b200cc375829d092600fc0948028807f487416e949a806700b49c081d9252e00c401d81dd0e72507401985e9015614548634033a7025074075812b0a0200cc05c403b9b660272019c0850ad6098a018d009031a428a017c0b7013500b6016802f00ee070c7f68421067610747ff402f83b200ba00cc105028e14b409a87ff113600640bb8351015e42aa00cc31f020a215c3a98019001900be03b802f005a3d2c0c5904b03763f6c0cb90a3066a0cec84d803306a6420c0168ec502be00c489182dd0bd643b49a080a4806700bc0168f4b0316412c0dd8fdb032e428c19d909b067e41b4129831f020a215c3af875d215a42bc1e580318836424a017c07703861084016833b080a0caa016c1c30469004e2bb8447041601aa004c15f00d5000600480311d5a00b40098dd9005e36e4080800100663a8c02086130c2200ec3fb87bb007e0224a0d8d76807f004c6ec802f1b7239340d585f91d6100260098dd9005e36e408080311d5a00b401d87f70c1e00243088613002637640178db90202000402087bb1c9a00cc751847d192635dc0d5808b1d62367425c946a806317f40178db900a2387c0a1803f006236740198ea31dd212e475885f10381014601882c2807f00c426e8d9c8063184430980131bb200bc6dc8101000201040188d7701161eec3fb87e50f7200fc753805100a6234c8e482f908a20b242a08247044a394c11e931b003e38f406d8253020639b2029c0131bb2) (ReplayFast.packedGroup 6 0x2cac8bf8b1b005613e400281530ada0522005d1a10062313400d8b550016313401883c116a62ccc2f2805f0bce2d1432691a91675006e8d08007265a1eb400d800d22fd006e18f803100362cc459285e500be179c256849d164d006e018801b07b20f6c1008b228037001c8bf839b0b3e00c400d87470e962d341b98b228037001c3bf917f07360f042cf803100361dac3b780830292193404c80bf09f213ac01c8373162a2c5c8d48b1e8073001c018810d0245006e003817122fe0e6c8bb859f0efe15b4288815b06160df443087c70035002e3d68b58800f00e400380310016292200ac50f1d19001e00a8007011e047c0058039026a2b5a01cc5e5002b06c40058adb00722abc003808f023e00545804039800e00c41bc80d4800f00e40d8877f00162b6c99681c1000e02fc13740398016088c9a3804c802b1d2c280917f059e0052005c00b07b24cb40e0852d0f6a102c20286bf007609bc8cb8af900722a5cac783e106de025412a92890bce137c0dc8ac908aa40ca01dc00b07b20804074932d03821eb400583d9007631341008ae709f60f0457e87410c1e1b942068af7189a2b9c3bd803114aa0f640518a9b2b1e023c39892d08077313400583d904022b9c27d877b07822bf430791770b321afc018871701d2028c54d86e52b1e023c12a828307320c34244816d009e231c39888a315ee1b4c01a81b7159900e655583db152d002e99681c1189a002c1bd8c4d001600e499681c104020472005d32d03821ed401d800b09f64cb40e0826f006229441cf837922ee16642f3808c8077002c01c932d038200c48bb82010f5a295454d88bb10c21f1c8f480a51581002e996803b0382002c01d932d038200e41008160807700ec8bb808f023e45fc00a859909f64cb40e0816d0b06228c3d6838d0d7e00e429680850dca095424480890402465c57c85e70da62b22044c6bf04aa4cb46268786810b20ec0188c4d265a02540428a55160217a413983c109c62bf40998ac0810b00c4100919714a22be43118a96807700e4ac7402d805a291a01cc1b1189a00e4573932d038200ec08e82f3189a0fd404a917f07820e6c57083f315460b4c547403b989a00c4525803b15c60fd404a827305ea0f042de8ae10c9a089c547403ba65a021201cc039025a022401c803b02da00c452a809505ea09cc1e08afd07ee4a3404780f5153500ee018803914aa4cb40e083ef155e2a6c45d88610f8e47a40a7403987ea0fcc01886bf00721b8404a85e722ee1664066874707821034065803b15122da454f40cd8b3213ec99681c100621ed4046403b812a4c7ca9291e314862a2c01d86dd0d6a0152065c3c101de193402f408d95562a5c5288ac904ea461c8cc91728113110c27d80310b06229c8c78089011a29549168aae811b13ec2c188a7231e228c2f383f5012a20ec3bd80310d7e00e4a838a4515122a7c311848f0dba17d4870863901962a9a044c3f3265a070427d858307de0254451883b0062295454d862315fa0f041374031a65a11e40e087ad08f23134066932d006217a404480cd189a2b9c0188adb265a0704046927724e62abc1e084e3061e2bf456087410c1e1ef43128731159a2bdc3718448811311e4996808881c708a407f81030806106484640cdaaf601dc2f3808d04020f641d8809507821b84abd808f006249dc02680cd0b323134071805f0b82193407793f5153a127454f40ef90be21848c587c71d161a1a071caa3151e2b841af80ee811b313423c80e3024e02345714127a65a11e4044932d08f207048d08031023e49dc56b8abd155647a4453918f27ea025407183f523421dfc8cb834a811b047cabd808c81c74cb40934089aaf60222018d32d2af601dc0e085e504de178c01892772af605645128e1d25e60f0422f40318062056438b8723272d00c62f292772af601dc05180e302b21c5c09e813b0c16075c2a281bf03aa00c40fa816305ce025414b8a2d0952106411f4163a40638720b0c7ad155d05662f28158824f11e409341538efe054a0acd57b0efe02fc03b812c82a71d2c0ad414fa3422b020a4c32d1225051e5668afd08aa2b6a0a2c06b086a36248f04143a56a03220a0c1cd066d01ce074951d0145008617188350ec2199c03980210c821dcc26980270ada508209ac31f0d8a0a3406a41338d7608aa096d32d024f09bc0e0411fa65a1ed40ac81c0823b1ed457141118bd6016a086c02b1631041e24f8f32820b0cb405f410386ba0e6c207822882030ce40c281fa81ff08a4a6583fd080e421a078c313084503ae0d48ef2816350c494a801f1092078204cc32d02b5020605285c2809f1d1490391d080772a4c0738c490076013c2f28c34809f020462b87b3009d0206040957b0b661afc9a28c15009e2a4c0f28c4d2342310461181710261020603b8a92809f14b41ac8a9280771eb462c400f871e0202004c04f0626020407894d7090a003c07d8477084600241a0400fa68e00ec058804f001e02642fc94a681330504055400984d2002201dc5df26a60c4c1f8874d16d6011c8bf804f00760fcc2f385d5223e490404c805d0ff6026c0788205012902c62f283130a5e0c4c352869d016203ac0f6810127520c4c08086a50d3a0d0413486fa81e30c4c07e81010d9903ae0279347294d02c6040934700f6013c058816102ca)))) (q (q (ReplayFast.packedGroup 6 0x2d8c05380170bce177c3a3828b0bca2cf4a33803701b635ac2d98b0703de2caa00bc5df0f6617545a7400f8776003c08d85d50229003e051805f076a0ee41dd83a30736023c00b802d015e003c1cb40af8776017c1dc80a3076a023c01683f304fa02ba016c39b2986025488f93572482488c144816d149600b401b83ab07c2292448b820114a904561dd808a8147017c1da83bb07460e6c047801701465364007922681470eec1da805f011e0ee405180af8f4e2952051c39b00b60454107405f87760002026c015038a026a00ac19f0381000609b811b0002005400081c100be04f2000c4ef00be01340008104809b017c08f811d0f2e174402680a3024202bc3a4819102460254307814e8147017c08f85d10146171c09c40a3809a04741ef805f091a13ec057806d0e921604345812280bf04d402f87a70342132c0a887b30382049c08e83a30ba202bc03689830e661d2457b8a9b01462bf40a3872d0ae20c4493586d501ca22e431a405f8f4e05443d981c1023a0e8c047805f0e5e00042e884ef00da01345608a9b225e0d7c2b88ae7004a16c484b41a182a21ecc0e080010f4e0e820a8c11b026b1ecc09a81c0826f175400a4127824e00543d981358b9e085a093c11d07461ecc08d87a7038213bc0368a55026e09d40518a9b062215c48c480e50e5a01be3378af6802b07040cf80018e8e047405781c1024e02540d0816f02b21ecc0a88001026a0a2c03786b50bce04cc09085df0622005409c41a1824e025405781c1023a1b0c0d086e10f66179c09981210bca013442881230cce1d8430e8376834302bc0cbc1c102a31ecc09ec7ad0209049e09380af0115049e05781c10f5a519c08240af8ba607a42e8804d09de01b408e81271572047c55886b10e5a0e8c3c588e922da3a2c55a85c9015d049e0f485d1009a04740938121091601bc30686b3027a02540a785d50209053e24586d907be4a2c47f9593026a4df432686671b8e048a09ec77d04ee1b741ee85d51152090408241278f4e17540f48af70baa1e9c08e83a30ba20134396912f0b962b9a08ec11d038235c43d38126823b1ecc093402d949604d42d0802c81fb0c5c18a8179084e107a02dc5d500b5004e009816880b71d3c02d807881df1ec4089405b8f3a04f43a3805b0e9a1d3c3d987b501ea03f40a885df023a068407788910c46053c41b84e3113e065a0d0c7470e2e0fc4024819e827b1d1c38b813d07e6489c006819f8f661ed40a9413d8e9e01e202dc05b0e8e1d3c3d987b50279055e37286c304f203240fe40eb8d860bfc07591d7023503ae17f86e504fa1e141f78157069623ac0e3829921e603ac51a4085810a2b9a074c1a32445021604287b31a4a17441ac408d811a33243d380e8811b1ecc3d6808c833b1e043a3826c829751dc15e95a32b5a12140a540138382167400940ad8bca00c2011c5df0bb602aa00fc01f004602b2040c5910721001e003808081a7001c0694199800e09c20cbc00706d906460038264803b001c00e411b800e046a0c7c00703c5063600383008317001c6c74189800e52ea030c00700c105ee0038f6a82ef001c7714175800e10520b8c0071c8505be0038a1282d3001c3fd405d800e01720b3c00712b10596003952282c7001c7d24161800e35420acc00707a5054e0038afe82a3001c5b7414f800e33ca09ec0071a2d04ee0038ca28273001c5724135800e294a099c007153104b60038ad8824f001c5564123800e2bea090c0071595047e0038abe823b001c6984113800e313a086c0071a8d04160038b028207001c63240ff800e325207ec0071aa503d60038c6081df001c5e040e9800e331a06ec007177103560038bc4819b001c68d40cb800e329a05ac0071aad02960038cf6811b001c66b4089800e2dca042c0071a6901ee00383d680df001c57a406b800e170a033c31d25e613da02fc00707a1015627d86dd00aa1bfc3858150809f013c6f581991ad1013e0c781a51ac900e60038066806f001c01b8b230f4e2c8201bc0370baa2c6a01bc0070f662c82018c007294d006e189801b2aba0c4c0d387490f0a02fca6c90b700f2177400387b30f5a02d45818b73178a319410e8d568037001c3c28313017e53642e1951d00f2006c00387b30f5a138c67b401b800e3e9498e87b30f5a002c30e8bc516e6354463294bb091e355c13982f50d6a232a005c0070f6622da003c00b0ea61afc003932d0035002e996800b0d7e001c00dc00d0f21002e00d800b00721d1c041804f006e00c423694e6809f1dfc0038031001600e437082ef0666006c3a3808322fe45dc28e8c4d0d7e080416285bd0fd61da414d40398036002c01d8c4d265a00e42f4403b8e9615b4041400b803645fc996803b0016313427585e880771dfc0828e1c801701ec10081d9003617943bf874702260f042f382b71ac201f4236824322fe313400386bf0dc20b1499681ff066603748bb831f0016017c2e0806f03ca00ec3b7814906760ce418c8191077e3ee41e782931e521fac1248ca1093211bc7f4853102423e6a01dc0070a3a1da41c4841b01fa1faa01cd17f006200e4271802a80731afc27386e322ee111c03583a50ee61bec79d851d1b1100ae1b58577025605243b9813916c9002e005801b80ee001a005d3472342001c0188c4d265a002c0538b4f166a) (q (ReplayFast.packedGroup 6 0x1334110401980321a9435582ef0016036411a40198026005435686ab007208b404e81110135004e009801901060082016c27f00d603f4a3c8f1c803300c4009c00b02220064016801300ee03c42fc87388027044400c86ad0d56002c1fb8013050a17e4054402d8d5a1aac01c843080330e141fb827902b1005600580150032018ca9d80772466008200cc015009200c200ac00b0bf201541ff81110d5a1a94355869d0b9607ac0298ecf09de00da005c00b0bf2002c03b8019002a0cec2da8010802b00642ed8d7d001616342ee85df0f06215406c8077005a004419f833502521474290801b00f6056400a86c3045a076c90a805727de10ec18286f10ee500b685b80198016215406c80770a3a00644c28e1d001d0066005806b01b2146419882e302b602fc3a391ac801f05dc2f4400b8016003c07382368017039c016804f1afa002c0ed80190bd2138c027802d001635f400781db003217a4371807902ce0044a4586c3055203240f28e34803342dc3c18077001e004404b86c322c20aa41fb86e50191002e007941d003200b402790b700f2167c005404f81360b8c05e402d8bca1b843c0800f00ee016c04d820107ea00b40f086c30d82011e0ac8010805b1d1c3708781005a0194060402d8c3a2394016810b05de526c20f400f801e01dc03384210676039c02780470102005a027c0e700ee019c210833b001e138c02785e9218e0224006404f9c3a02b2007c0e700ee019c210833b009e01b40068081001e0cd403d90ed00c102060ce898480f7199c3a480de80c3018403380770256013c210806d001a02cc094813f03b6003c1fb8385067e0cd403d85e9085a074a03dc5df08c6069c1fb874921e227fa036c06700ee108419d834c80cf039c42a400f801e01da030c1c3003201dc210833f06760cac03085cb0bba176c03c8d7d08c650a40c7806f03b2060c3568081069e0564ac0874927c50186073816880ab0654086819b035a3e2a027c04f1b0901360e19438804f515403f817302be00d200fc027003d00d6416817480571b0c0e982c0804b0b8c010c031002f010c04d800d009a421438b88550845005603b83c50861004e218816e801f547400e400786ea01aa000c007001e172c09c8013025a04cc27d8007000204143d5815300da13a44bf812080271744007c007001e000608880010d8a0052007c0910209001e3d3808b0222046c08884ef0b962b9c2e88adb00da00040039161002e1ae454d800f012a0fbc37294c30b3615c40158afd01ca03141d780a4801f04442e88adb0e8a172c573806d0002001c8b080170d72003c13980550741001e00380210ba2022a003c00f000201ec01281110bbe1b14009800706de0d8c84b4025811e1cbc0078a550116046c046806111de00944228af7006a546c54d402591de211410194cc8043000401c86c5011e1cbc3bb8a9b000200e436280eb012a2b6c13e86c3011e1e140578afd23ae1874010812503a6009426a8066815f0a5410a8acd09f6177457340a789ae1d82052c0b902410236036811a8073458403b80150222046a01bc0370071022628a9464810b1ce411a84810576050a039c0850d8a01cc3d987a71776174405b8094810b02140694083810601da042c0730baa58343d3807380e6021404682010111023603983f3011303540668094810b0d6c04a818d0107011c03740738bca03542e887ad01b901be07380ce80931754024406987b201a2030c1550209011607e8528808701dc000402f83a20802016d591030a1db2011c02d00461e9c1f180e70265008e01680230baa039c2e884ef020a2b6c56085cb010a44bc3978073011d00b60168023040200bc0218061015e1e9c9b88c9680875474141807701d60592017c02d0402010a016c02d005e00c2016c5d501ce046a011c02302da00b40178045032e174403684ef010602140828adb158213ec24685870f8e15c447980e511ae01ba041c7a707c604ca022c02f005a046a017c5d500b6080401787b50f6604ec1ed80f4805f029c07787b107b603fa016c02d00b608040dc802e805b00b4073804380861eb4ab4404383121ecc5dd83e118a100b6016817d004605b407380770062020c00280770062488c0b1840b0f5a002c2cf87b30112040c063804523a21d2409888a1016a02344468043055e124405240838dca530c70e83ab00760ce44ff823b06065672022c07724461eb43d9808900621b9420681610d6a083c2cf8283018e474409888a3011a0abc38d861d0912029424b80b4805b008c204840508160114016808300c31eb43d980610195020e073803105c6056402286e506b21d2c14f82b5028202bc36087a70b4a01ac1fd404581061ecc1ac85d107d500b603b91a505fe06d481290271c2e0ce40ab40238302000401185df005a02748d2824f26fa0114acf4023881606e4204818102b2409c202902d04d64ccc20581b9081206040ac90270606177c205818102b21014816800100ee00b401884470b1e120c011410d832a3edc0c9900881a700c402dc05b26a503363d68358818f03343d68359025902be07f810d07d2044a051c5ff01f6120c0518447018d028e24180ad25c5020e0c5814d07ca032a02fc0830eda120c22340378b46034a016c5eb0b8a0d6200bc0170f4e17540738a54802f1e9c3d887b3001e) (ReplayFast.packedGroup 5 0x1c7438b8723062e09341c8822d07ee48545e5941b0a51003e005856d0036001c2c7800e8037005c0ac800703a2073c00cc867234a027200bc007002e00640dc8d8c8033010c1a18723000e024c0228010802f0044005856d0b6a003a00ac34505560d0a009c00b0aee0034005804306d6001c0e580f8801b06e4003400b81ce0082003c0e70016001c00b800d087e141407d89a90a4d00360068015002e087c003807700fe006c009817908be4d0422e4013802e004c003807701d20034005801b02f2006400f820d004e05ecb0d82de8037005c003804d0025006600b800700ee515403f800b12ba016200bc013000e005c011806a802f006c009800700ee03a4012816700320ccc00b40198026001c03b80e90032002c1fb809d1d9d0096009800700470034068812e8037004c003807701d2002c07992e125da01bc008891300690066003800d0dca004c17f81c3038a0bb200ac7850049001e03b809b05c6004c361800d06ce001c171801300161b941948084800f0b8c003801329b2002c016809d07ee0ffc26080f71926579c0cc40078026003400585df0dc2001c04240138016004c00a801900ee039c0ac86c50046006c11a4023802600340e28170803301dc00a801908c2522a00cc07700260564189878500160d1400c801500ee002ca4580f7097a12cc15c86ef08fe017a00cc013002a039c03b81590d8a006a00ac01302b2020c07380308027002c009825b145e1ce2009c0e700ee002ca2a8013002a03cc97092ed007900560098333001a01dc92680150dca004c073945500ee003400580410146586c976875701da35ec175401381ce51540068077249a05bc00580312a76108c3c085df0dc20d244bd8317062a02c435e802902ba01c4035400d80161aac3528013001a0064177825a8033003435286ab05de004c005839b001a05641c2802316910036009800d0d5a1a94355800b02d608b4021801905520a8411a85f9005a177c03594d709e212e42308b650cf600fa016c00b07ee02745a440198d5a1a940b5804300260034355800b04b60a8c153805106d6052a00ac00b07ee05bc08c4013801a002c35686a5002605ac0218601002a0064b0d80330685006623b94790779005635686a502d6010c35582a5054211dca3c81490689004e03b860100260564352828705060c4ca2a8231284a11dc6c540138c02004cb0d847680275154020400d8d5a1a94355800b0026005400c8037007208b4021809d0222177ca9d8051001a108c18d802d07f200a2006c111001900de01b815901a6180400c4037803203ec00c800b00ee108c39180e700de26a4a9d94550692))) (q (ReplayFast.packedGroup 4 0x1c001810900260054073800b0086003c3c1817f002e06e40e881cf0396176c2c78595000a00440ac801d066a0cfca0286c3013a01ec0618057084a107c1088245087a0c1c0838429034a012c0c74011800e003c2ca858f002a039c2ed81b9000602ac008851f27c9005e2ee800f800e000c08481870142027c00b800f00320b6c023401981ce001c0018109030e028404f80170706002c06b80150bd1003e003800b000604240c380a1013e005c1c180d701ce00548d640038086002c00a80e7001e0da400980030031005e171800a8007002c171801501ce001c0ac86c3001e010c196801700ea004c005801b0e9617a4275800309ce051200dc01501ce001c0ac8043001e0ce400b92ef00ea045c14f8099082e021c0154017802a039c00380430016003c1b480130f06164c00b8767013200662208010802f039c00a85db001e002c00381b903a2072c0e78bcb008602ac23081591de6006200ac00b005e001a007c00b001e005c4898043002a05641a14017802e073c0034017801e003400d80170026002c034801f074a03dc003886709e2017200fc00f0ee6002a00dc1d1000d005e0058043002e19ec12e95170689005e005804316f2199c070400f800e06e400580170ada001c009810f02b21b0c0bd8043001e024c0ba92d30552) (q (ReplayFast.packedGroup 2 0x39c0c08785039e036c10f806b02ce001429a80a700e608140c2842a800b000c0738007030200241c680db00061e1426a81d28007001c0dc8003000e00142268013002a039c005804303a2176c2c7800f002202ac28f85752a520c1c23080e28023001c0018005280a024c05d81d10855003e0038ef3000b) (ReplayFast.packedGroup 1 0x100ee000c07380d30006001c0be831300120e341c38005075600ec70e856d00fa1d5c08086e50606566a002c003000e00340048387071a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36471 : (runProg 6 (evenMask 217) (s36471,get4 s36471 0) p36471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h91 h96 h104 h106 h111 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36471 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3443,Z7353,(R u1 Z5 1)⟩,⟨Z877,Z4656,Z877,Z877⟩,⟨(R u32 Z1611 32),Z5401,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 (R u104 Z2489 104) 111),Z6262,(R u111 (R u104 Z2489 104) 111),(R u111 (R u104 Z2489 104) 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3671,Z7600,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R Z4794 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1860 68),Z5557,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2722 53),Z6478,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3885,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1215 120),(R Z4902 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5796,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),Z6767,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4286,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1472,(R Z5220 u91 91),Z1472,Z1472⟩,⟨(R Z2316 u47 47),Z6010,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7053,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7414,(R u65 Z30 65)⟩,⟨Z916,Z4690,Z916,Z916⟩,⟨(R u32 Z1627 32),(R Z5447 u91 91),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2581,Z6310,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z219 65),Z3737,Z7736,(R u65 Z219 65)⟩,⟨Z1104,(R Z4817 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1917 117),Z5580,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z6536,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4020 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1299,(R Z5100 u91 91),Z1299,Z1299⟩,⟨(R u106 Z2180 106),Z5820,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2943 121),Z6795,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z665,(R Z4366 u91 91),Z665,Z665⟩,⟨(R u32 Z1503 32),Z5261,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2356,Z6070,Z2356,Z2356⟩,⟨(R Z3259 u128 128),Z7086,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3550,Z7448,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z967 u91 91),(R Z4752 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1744,(R Z5482 u91 91),Z1744,Z1744⟩,⟨Z2658,Z6366,Z2658,Z2658⟩⟩,⟨⟨(R Z279 u78 78),Z3792,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1125,(R Z4848 u78 78),Z1125,Z1125⟩,⟨(R u104 Z1965 104),Z5687,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6582,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z546,(R Z4130 u91 91),Z546,Z546⟩,⟨(R Z1336 u122 122),Z5146,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u111 Z2220 111),Z5846,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3013 57),Z6835,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4504,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1519,Z5310,Z1519,Z1519⟩,⟨(R u106 Z2391 106),Z6142,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3327,Z7189,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3595,Z7501,(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),(R Z4775 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1815,(R Z5506 u91 91),Z1815,Z1815⟩,⟨(R Z2692 u56 56),Z6430,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z339 4),Z3854,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1165,(R Z4878 u78 78),Z1165,Z1165⟩,⟨(R u111 Z2021 111),Z5730,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6727,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z586 68),Z4218,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1398,Z5176,Z1398,Z1398⟩,⟨(R Z2264 u42 42),Z5962,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3072,Z6936,Z3072,Z3072⟩⟩,⟨⟨Z771,Z4616,Z771,Z771⟩,⟨(R u32 Z1558 32),Z5361,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2444 111),Z6206,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3380,Z7295,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,Z7366,(R u1 Z15 1)⟩,⟨Z888,Z4664,Z888,Z888⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5411,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u104 Z2498 104),Z6278,(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z175,Z3684,Z7634,Z175⟩,⟨(R u117 Z1069 117),(R (R Z4799 u78 78) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,Z5563,Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z6494,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3980 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u96 96),Z5067,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2123 121),Z5801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6774,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z653,Z4308,Z653,Z653⟩,⟨Z1478,Z5226,Z1478,Z1478⟩,⟨(R Z2321 u47 47),Z6030,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u64 Z3174 64),Z7058,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z7425,(R u65 Z34 65)⟩,⟨Z926,Z4702,Z926,Z926⟩,⟨(R u65 Z1692 65),(R Z5453 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u122 122),Z6318,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z248,Z3749,Z7759,Z248⟩,⟨Z1110,(R Z4821 u78 78),Z1110,Z1110⟩,⟨(R Z1945 u40 40),Z5655,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2748 117),Z6542,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4027 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1310,Z5106,Z1310,Z1310⟩,⟨(R (R u106 Z2187 106) u122 122),Z5826,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2948 57),Z6807,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z669,Z4402,Z669,Z669⟩,⟨Z1507,Z5283,Z1507,Z1507⟩,⟨Z2363,Z6094,Z2363,Z2363⟩,⟨(R u64 Z3270 64),Z7107,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3570,Z7456,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z973 4),(R Z4759 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1752 106),(R Z5488 u91 91),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2663,Z6394,Z2663,Z2663⟩⟩,⟨⟨(R Z302 u15 15),Z3801,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1129,(R Z4856 u78 78),Z1129,Z1129⟩,⟨Z1975,Z5692,Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z6602,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4162,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1340 u122 122),Z5159,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2224,Z5854,Z2224,Z2224⟩,⟨(R u121 Z3027 121),Z6851,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4526,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1535,(R Z5320 u91 91),Z1535,Z1535⟩,⟨(R u111 Z2430 111),Z6162,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3339,Z7195,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3619,Z7515,(R u68 Z159 68)⟩,⟨(R u68 Z1012 68),(R Z4779 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),Z5525,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2698 120),Z6450,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3873,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1177,(R Z4883 u78 78),Z1177,Z1177⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5736,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u117 Z2845 117),Z6736,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4230,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1435,Z5181,Z1435,Z1435⟩,⟨(R u106 Z2269 106),Z5972,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3098,Z6972,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z791 79),Z4624,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1566,Z5372,Z1566,Z1566⟩,⟨(R u111 Z2448 111),Z6234,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3388,Z7300,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,Z7400,(R u65 Z22 65)⟩,⟨Z899,Z4670,Z899,Z899⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5423 u91 91),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6296,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3722,Z7653,(R u65 Z202 65)⟩,⟨Z1088,(R (R Z4806 u78 78) u91 91),Z1088,Z1088⟩,⟨(R u117 Z1900 117),Z5567,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),Z6502,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3988 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5086,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2163 106),Z5806,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2935 121),Z6782,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z657,(R Z4342 u91 91),Z657,Z657⟩,⟨Z1495,Z5232,Z1495,Z1495⟩,⟨(R u111 Z2332 111),Z6046,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7069,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3533,Z7436,(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,Z4722,Z938,Z938⟩,⟨Z1706,(R Z5463 u91 91),Z1706,Z1706⟩,⟨(R Z2611 u122 122),Z6332,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z253,Z3775,Z253,Z253⟩,⟨Z1116,(R Z4838 u78 78),Z1116,Z1116⟩,⟨(R u104 Z1952 104),Z5673,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u53 Z2758 53),Z6553,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z509,(R Z4038 u78 78),Z509,Z509⟩,⟨Z1317,Z5114,Z1317,Z1317⟩,⟨Z2198,Z5835,Z2198,Z2198⟩,⟨(R u57 Z2955 57),Z6819,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z676,Z4416,Z676,Z676⟩,⟨(R u32 Z1511 32),Z5291,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u106 Z2375 106),Z6114,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z7119,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3579,Z7464,(R u4 Z145 4)⟩,⟨(R u4 Z982 4),(R Z4765 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1770,(R Z5493 u91 91),Z1770,Z1770⟩,⟨Z2669,Z6408,Z2669,Z2669⟩⟩,⟨⟨(R Z307 u15 15),Z3809,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1146,(R Z4869 u78 78),Z1146,Z1146⟩,⟨(R Z2003 u47 47),Z5701,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2806,Z6634,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z4178,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,Z5166,Z1347,Z1347⟩,⟨(R u111 Z2232 111),Z5862,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z3039 121),Z6897,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4550,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5326 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6182,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3353,Z7227,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3637,Z7574,(R u68 Z163 68)⟩,⟨Z1023,(R (R Z4784 u78 78) u91 91),Z1023,Z1023⟩,⟨(R u4 Z1834 4),Z5535,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2704 120),Z6456,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3877,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1181,(R Z4888 u78 78),Z1181,Z1181⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5746,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u120 Z2892 120),Z6743,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z609,Z4246,Z609,Z609⟩,⟨(R (R Z1443 u91 91) u96 96),Z5191,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u106 Z2280 106),Z5982,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3102 u122 122),Z6992,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u65 Z840 65),Z4644,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1594,Z5389,Z1594,Z1594⟩,⟨(R u64 Z2470 64),Z6246,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3418,Z7332,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,Z7407,(R u65 Z26 65)⟩,⟨Z911,Z4676,Z911,Z911⟩,⟨(R u32 Z1623 32),(R Z5428 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6305,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3729,Z7698,(R u65 Z212 65)⟩,⟨Z1100,(R (R Z4811 u78 78) u91 91),Z1100,Z1100⟩,⟨(R u117 Z1909 117),Z5575,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2739 117),Z6520,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,(R Z3996 u78 78),Z436,Z436⟩,⟨(R u121 Z1279 121),(R Z5093 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2169 106),Z5815,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2939 121),Z6788,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z661,(R Z4358 u91 91),Z661,Z661⟩,⟨Z1499,Z5250,Z1499,Z1499⟩,⟨Z2348,Z6056,Z2348,Z2348⟩,⟨(R Z3237 u47 47),Z7073,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3539,Z7442,(R u68 (R u65 Z64 65) 68)⟩,⟨Z950,Z4730,Z950,Z950⟩,⟨(R Z1736 u42 42),(R Z5478 u91 91),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2639,Z6350,Z2639,Z2639⟩⟩,⟨⟨Z270,Z3786,Z270,Z270⟩,⟨Z1121,(R Z4843 u78 78),Z1121,Z1121⟩,⟨(R u104 Z1961 104),Z5679,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2762 53),Z6562,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4046 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1325,Z5137,Z1325,Z1325⟩,⟨(R Z2212 u47 47),Z5841,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3003 57),Z6827,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4488,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u32 Z1515 32),Z5296,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2382,Z6129,Z2382,Z2382⟩,⟨Z3317,Z7173,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3589,Z7484,(R u4 Z151 4)⟩,⟨(R u4 Z989 4),(R (R Z4769 u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1789,(R Z5498 u91 91),Z1789,Z1789⟩,⟨Z2680,Z6414,Z2680,Z2680⟩⟩,⟨⟨(R u79 Z327 79),Z3835,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1158,(R Z4874 u78 78),Z1158,Z1158⟩,⟨(R u104 Z2009 104),Z5718,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2820 53),Z6682,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4188,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,Z5171,Z1364,Z1364⟩,⟨Z2239,Z5872,Z2239,Z2239⟩,⟨Z3066,Z6910,Z3066,Z3066⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4602,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1553,Z5337,Z1553,Z1553⟩,⟨(R u111 Z2439 111),Z6193,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3372,Z7253,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3644,Z7586,(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),(R Z4790 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1853 68),Z5541,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2709 120),Z6464,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3881,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1205 u56 56),(R Z4895 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2083,Z5789,Z2083,Z2083⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6755,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4254 u91 91),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1447,(R Z5208 u91 91),Z1447,Z1447⟩,⟨Z2285,Z5990,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7038,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4650,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1607 32),Z5396,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 (R u104 Z2482 104) 111),Z6254,(R u111 (R u104 Z2482 104) 111),(R u111 (R u104 Z2482 104) 111)⟩,⟨Z3425,Z7343,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,Z7357,(R u1 Z6 1)⟩,⟨Z882,Z4661,Z882,Z882⟩,⟨(R u32 Z1612 32),Z5402,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u104 Z2491 104),Z6266,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u68 Z172 68),Z3675,Z7601,(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),(R Z4796 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5558,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2723 53),Z6480,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3886,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1218 120),(R Z4903 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5797,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2918 57),Z6768,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z644,Z4290,Z644,Z644⟩,⟨Z1473,(R Z5221 u91 91),Z1473,Z1473⟩,⟨(R Z2318 u47 47),Z6014,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7055,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z7419,(R u65 Z31 65)⟩,⟨Z917,Z4692,Z917,Z917⟩,⟨Z1659,(R Z5448 u91 91),Z1659,Z1659⟩,⟨Z2582,Z6312,Z2582,Z2582⟩⟩,⟨⟨Z225,Z3738,Z7737,Z225⟩,⟨Z1105,(R Z4818 u78 78),Z1105,Z1105⟩,⟨Z1919,Z5584,Z1919,Z1919⟩,⟨(R u117 Z2744 117),Z6537,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4022 u78 78),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1300,(R Z5101 u91 91),Z1300,Z1300⟩,⟨(R (R u106 Z2183 106) u122 122),Z5821,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u121 Z2944 121),Z6796,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z666,(R Z4368 u91 91),Z666,Z666⟩,⟨(R u32 Z1504 32),Z5266,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2357,Z6074,Z2357,Z2357⟩,⟨(R u64 Z3265 64),Z7095,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3563,Z7449,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4753 u78 78) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u106 Z1746 106),(R Z5485 u91 91),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,Z6370,Z2660,Z2660⟩⟩,⟨⟨(R Z280 u78 78),Z3793,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1126,(R Z4851 u78 78),Z1126,Z1126⟩,⟨(R u104 Z1966 104),Z5688,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6584,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z548 4),Z4136,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1337 u122 122),Z5147,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u111 Z2221 111),Z5850,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3014 57),Z6839,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4506,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1520,Z5311,Z1520,Z1520⟩,⟨(R Z2398 u78 78),Z6150,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3331,Z7191,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3596,Z7503,(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R Z4776 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1816,(R Z5507 u91 91),Z1816,Z1816⟩,⟨(R u120 Z2693 120),Z6434,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3861,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,(R Z4880 u78 78),Z1172,Z1172⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5731,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6732,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),Z4222,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1401 32),Z5177,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2265 u42 42),Z5966,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3086,Z6942,Z3086,Z3086⟩⟩,⟨⟨(R u32 Z772 32),Z4618,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1560 32),Z5362,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6214,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨Z3382,Z7296,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z7390,(R u1 Z18 1)⟩,⟨Z892,Z4666,Z892,Z892⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5415,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2507,Z6280,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z176 1),Z3686,Z7639,(R u1 Z176 1)⟩,⟨Z1070,(R (R Z4802 u78 78) u91 91),Z1070,Z1070⟩,⟨(R u53 Z1874 53),Z5564,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z6496,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3982 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5072,Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6775,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z654,Z4310,Z654,Z654⟩,⟨Z1479,Z5227,Z1479,Z1479⟩,⟨(R u111 Z2322 111),Z6034,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3183,Z7059,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z7430,Z35⟩,⟨Z928,Z4704,Z928,Z928⟩,⟨(R u65 Z1698 65),(R Z5457 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),Z6320,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z249,Z3756,Z7778,Z249⟩,⟨Z1113,(R Z4823 u78 78),Z1113,Z1113⟩,⟨(R Z1948 u40 40),Z5656,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2750 117),Z6544,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4028 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1311,Z5108,Z1311,Z1311⟩,⟨(R (R u106 Z2188 106) u122 122),Z5827,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z2950 57),Z6809,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z670,Z4410,Z670,Z670⟩,⟨Z1508,Z5284,Z1508,Z1508⟩,⟨Z2364,Z6102,Z2364,Z2364⟩,⟨(R u64 (R u32 Z3271 32) 64),Z7109,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3574,Z7457,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z976 4),(R Z4760 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z1755 106),(R Z5489 u91 91),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2665,Z6402,Z2665,Z2665⟩⟩,⟨⟨(R Z303 u15 15),Z3803,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1134,(R Z4857 u78 78),Z1134,Z1134⟩,⟨Z1977,Z5696,Z1977,Z1977⟩,⟨(R u117 Z2787 117),Z6610,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4164,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1343,Z5163,Z1343,Z1343⟩,⟨(R u111 Z2226 111),Z5855,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3028 121),Z6852,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4528,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1544,(R Z5322 u91 91),Z1544,Z1544⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6170,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3341,Z7197,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3620,Z7522,(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),(R Z4781 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),Z5527,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2699 120),Z6452,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z361 68),Z3874,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1178,(R Z4884 u78 78),Z1178,Z1178⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5737,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u117 Z2847 117),Z6737,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z595,Z4234,Z595,Z595⟩,⟨Z1436,Z5182,Z1436,Z1436⟩,⟨(R u106 Z2270 106),Z5974,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3099 u122 122) u128 128),Z6978,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z793 79),Z4630,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1568,Z5383,Z1568,Z1568⟩,⟨Z2454,Z6236,Z2454,Z2454⟩,⟨Z3413,Z7302,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,Z7401,(R u65 Z23 65)⟩,⟨Z901,Z4671,Z901,Z901⟩,⟨(R u32 Z1620 32),(R Z5424 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6298,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3725,Z7656,(R u65 Z206 65)⟩,⟨Z1093,(R (R Z4807 u78 78) u91 91),Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z5569,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z6514,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3990 u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),Z5087,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2164 106),Z5809,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2936 121),Z6783,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z658,(R Z4344 u91 91),Z658,Z658⟩,⟨Z1496,Z5233,Z1496,Z1496⟩,⟨(R u111 Z2334 111),Z6050,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R (R Z3207 u122 122) u128 128),Z7070,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3534,Z7437,(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,Z4726,Z940,Z940⟩,⟨Z1712,(R Z5474 u91 91),Z1712,Z1712⟩,⟨Z2623,Z6334,Z2623,Z2623⟩⟩,⟨⟨Z254,Z3778,Z254,Z254⟩,⟨Z1117,(R Z4840 u78 78),Z1117,Z1117⟩,⟨(R u104 Z1954 104),Z5675,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2759 53),Z6554,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4040 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1319,Z5130,Z1319,Z1319⟩,⟨Z2199,Z5836,Z2199,Z2199⟩,⟨Z2999,Z6820,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z732 79),Z4418,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1512 32),Z5292,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2377,Z6118,Z2377,Z2377⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7128,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3581,Z7470,(R u4 Z148 4)⟩,⟨(R u4 Z984 4),(R Z4766 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1773,(R Z5494 u91 91),Z1773,Z1773⟩,⟨Z2670,Z6409,Z2670,Z2670⟩⟩,⟨⟨(R u79 Z315 79),Z3823,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1151,(R Z4870 u78 78),Z1151,Z1151⟩,⟨(R u104 Z2004 104),Z5705,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2817 53),Z6638,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4182,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,Z5167,Z1349,Z1349⟩,⟨(R u111 Z2233 111),Z5866,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3052,Z6901,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z748 79),Z4552,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5331,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6184,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3355,Z7229,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3639,Z7578,(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z4785 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z5537,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2705 120),Z6458,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3878,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1182,(R Z4891 u78 78),Z1182,Z1182⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5750,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6744,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z619,Z4248,Z619,Z619⟩,⟨(R Z1444 u91 91),Z5192,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u106 Z2281 106),Z5983,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3104 u122 122) u128 128),Z6997,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4646,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u79 Z1595 79),Z5390,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u64 Z2473 64),Z6249,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3420,Z7333,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7411,(R u65 Z27 65)⟩,⟨Z913,Z4682,Z913,Z913⟩,⟨(R u64 (R u32 Z1624 32) 64),(R Z5429 u91 91),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6306,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3732,Z7701,(R u65 Z213 65)⟩,⟨Z1101,(R (R Z4812 u78 78) u91 91),Z1101,Z1101⟩,⟨(R u117 Z1911 117),Z5576,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2740 117),Z6526,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,(R Z4004 u78 78),Z440,Z440⟩,⟨(R u121 Z1280 121),(R Z5095 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2173 106),Z5816,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2940 121),Z6789,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z662,(R Z4360 u91 91),Z662,Z662⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨Z2350,Z6058,Z2350,Z2350⟩,⟨(R u111 Z3254 111),Z7075,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3540,Z7444,(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,Z4731,Z956,Z956⟩,⟨(R Z1738 u42 42),(R Z5479 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2645,Z6358,Z2645,Z2645⟩⟩,⟨⟨(R Z275 u78 78),Z3787,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1122,(R Z4844 u78 78),Z1122,Z1122⟩,⟨(R u104 Z1962 104),Z5680,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2763 53),Z6564,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4048 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1326,Z5140,Z1326,Z1326⟩,⟨(R Z2215 u47 47),Z5842,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3010 57),Z6829,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4492,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1516 32),Z5297,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u106 Z2385 106),Z6130,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3319,Z7175,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3591,Z7490,(R u4 Z152 4)⟩,⟨(R u4 Z990 4),(R Z4770 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1790,(R Z5500 u91 91),Z1790,Z1790⟩,⟨(R Z2689 u56 56),Z6416,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z330,Z3837,Z330,Z330⟩,⟨Z1160,(R Z4875 u78 78),Z1160,Z1160⟩,⟨(R u104 Z2010 104),Z5723,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2821 53),Z6694,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4190,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,Z5172,Z1367,Z1367⟩,⟨Z2242,Z5914,Z2242,Z2242⟩,⟨(R u64 Z3069 64),Z6917,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u79 Z752 79),Z4613,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1554 32),Z5338,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6194,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3373,Z7261,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,Z7588,(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R Z4791 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),Z5552,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2710 120),Z6466,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3882,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1209,(R Z4896 u78 78),Z1209,Z1209⟩,⟨(R u57 Z2095 57),Z5793,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 Z2907 120) u128 128),Z6760,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u79 Z638 79),Z4258,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1469,(R Z5210 u91 91),Z1469,Z1469⟩,⟨Z2287,Z5994,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7042,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z859,Z4651,Z859,Z859⟩,⟨(R u32 Z1608 32),Z5397,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2484 111),Z6256,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3427,Z7344,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3446,Z7358,(R u1 Z12 1)⟩,⟨Z885,Z4662,Z885,Z885⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5407,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2493,Z6274,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z173 68),Z3677,Z7605,(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),(R Z4797 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5559,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2724 53),Z6486,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3890,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1221 120),(R Z5058 u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5799,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2920 57),Z6769,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z645,Z4302,Z645,Z645⟩,⟨Z1475,Z5223,Z1475,Z1475⟩,⟨(R Z2319 u47 47),Z6016,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7056,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,Z7423,(R u65 Z32 65)⟩,⟨Z922,Z4698,Z922,Z922⟩,⟨(R u1 Z1663 1),(R Z5451 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6314,Z2598,Z2598⟩⟩,⟨⟨Z228,Z3739,Z7739,Z228⟩,⟨Z1107,(R Z4819 u78 78),Z1107,Z1107⟩,⟨Z1924,Z5585,Z1924,Z1924⟩,⟨(R u117 Z2745 117),Z6538,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4024 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1302,Z5103,Z1302,Z1302⟩,⟨(R (R u106 Z2185 106) u122 122),Z5822,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6797,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z667,Z4394,Z667,Z667⟩,⟨Z1505,Z5267,Z1505,Z1505⟩,⟨Z2358,Z6082,Z2358,Z2358⟩,⟨(R u64 Z3267 64),Z7096,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3566,Z7451,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z969 u91 91),(R Z4754 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u106 Z1749 106),(R Z5486 u91 91),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2661,Z6374,Z2661,Z2661⟩⟩,⟨⟨Z281,Z3794,Z281,Z281⟩,⟨Z1127,(R Z4852 u78 78),Z1127,Z1127⟩,⟨Z1968,Z5690,Z1968,Z1968⟩,⟨(R u117 Z2784 117),Z6588,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4146,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1338 u122 122),Z5157,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u111 Z2222 111),Z5851,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3015 57),Z6843,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4508,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1531,Z5312,Z1531,Z1531⟩,⟨(R u111 Z2428 111),Z6154,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3333,Z7192,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3613,Z7512,(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R Z4777 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1817,(R Z5508 u91 91),Z1817,Z1817⟩,⟨Z2694,Z6442,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z345 4),Z3866,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1174,(R Z4881 u78 78),Z1174,Z1174⟩,⟨(R u104 Z2060 104),Z5733,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6733,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z589 68),Z4226,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1407 32),Z5178,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2266 u42 42),Z5968,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3087,Z6961,Z3087,Z3087⟩⟩,⟨⟨(R u32 Z774 32),Z4620,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1562 32),Z5370,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6218,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3384,Z7297,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3469,Z7398,(R u65 Z20 65)⟩,⟨Z895,Z4668,Z895,Z895⟩,⟨(R u32 Z1617 32),Z5416,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6286,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3719,Z7643,(R u1 Z180 1)⟩,⟨Z1076,(R (R Z4804 u78 78) u91 91),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z5565,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z6498,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3984 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5074,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5804,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z6780,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z655,Z4312,Z655,Z655⟩,⟨Z1481,Z5228,Z1481,Z1481⟩,⟨(R u111 Z2323 111),Z6042,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3204,Z7063,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3530,Z7434,(R u4 (R u1 Z36 1) 4)⟩,⟨Z930,Z4706,Z930,Z930⟩,⟨(R u65 Z1700 65),(R Z5461 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z6322,Z2609,Z2609⟩⟩,⟨⟨Z250,Z3758,Z7787,Z250⟩,⟨Z1114,(R Z4824 u78 78),Z1114,Z1114⟩,⟨Z1949,Z5661,Z1949,Z1949⟩,⟨(R u117 Z2751 117),Z6549,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4030 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1315,Z5110,Z1315,Z1315⟩,⟨Z2189,Z5830,Z2189,Z2189⟩,⟨(R u57 Z2951 57),Z6814,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z671,Z4412,Z671,Z671⟩,⟨Z1509,Z5285,Z1509,Z1509⟩,⟨Z2368,Z6106,Z2368,Z2368⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7114,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3575,Z7459,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z978 4),(R Z4761 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1761,(R Z5491 u91 91),Z1761,Z1761⟩,⟨Z2666,Z6404,Z2666,Z2666⟩⟩,⟨⟨Z304,Z3806,Z304,Z304⟩,⟨Z1135,(R Z4858 u78 78),Z1135,Z1135⟩,⟨(R (R Z1998 u40 40) u47 47),Z5697,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u117 Z2788 117),Z6614,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4166,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1344,Z5164,Z1344,Z1344⟩,⟨(R u111 Z2228 111),Z5856,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z3036 121),Z6876,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4546,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5324 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2432 111),Z6174,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3351,Z7198,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3632,Z7535,(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),(R Z4782 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),Z5530,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,Z6453,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z365 68),Z3875,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1179,(R Z4886 u78 78),Z1179,Z1179⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5742,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u117 Z2848 117),Z6738,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z599,Z4242,Z599,Z599⟩,⟨(R (R Z1441 u91 91) u96 96),Z5186,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u106 Z2271 106),Z5978,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3100 u122 122) u128 128),Z6982,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4638,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1571,Z5387,Z1571,Z1571⟩,⟨(R u64 Z2466 64),Z6238,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3415,Z7303,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,Z7402,(R u65 Z24 65)⟩,⟨Z903,Z4672,Z903,Z903⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5425 u91 91),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6302,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3726,Z7688,(R u65 Z207 65)⟩,⟨Z1097,(R (R Z4808 u78 78) u91 91),Z1097,Z1097⟩,⟨(R u117 Z1905 117),Z5570,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),Z6517,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3992 u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5090 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2166 106),Z5810,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2937 121),Z6784,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z659,(R Z4346 u91 91),Z659,Z659⟩,⟨Z1497,Z5234,Z1497,Z1497⟩,⟨(R u111 Z2336 111),Z6052,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R Z3208 u128 128),Z7071,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3536,Z7439,(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,Z4728,Z941,Z941⟩,⟨(R Z1734 u42 42),(R Z5475 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,Z6336,Z2634,Z2634⟩⟩,⟨⟨Z257,Z3780,Z257,Z257⟩,⟨Z1119,(R Z4841 u78 78),Z1119,Z1119⟩,⟨Z1955,Z5677,Z1955,Z1955⟩,⟨(R u53 Z2760 53),Z6556,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4042 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1320,Z5131,Z1320,Z1320⟩,⟨Z2204,Z5837,Z2204,Z2204⟩,⟨(R u57 Z3001 57),Z6821,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4420,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1513 32),Z5293,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u106 Z2379 106),Z6122,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 (R u32 Z3283 32) 64),Z7133,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3585,Z7479,(R u4 Z149 4)⟩,⟨(R u4 Z986 4),(R Z4767 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1782,(R Z5496 u91 91),Z1782,Z1782⟩,⟨Z2674,Z6410,Z2674,Z2674⟩⟩,⟨⟨(R u79 Z321 79),Z3830,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1156,(R Z4871 u78 78),Z1156,Z1156⟩,⟨(R u111 (R u104 Z2005 104) 111),Z5706,(R u111 (R u104 Z2005 104) 111),(R u111 (R u104 Z2005 104) 111)⟩,⟨(R u53 Z2818 53),Z6646,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4184,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,Z5169,Z1358,Z1358⟩,⟨(R u111 Z2234 111),Z5867,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u64 Z3063 64),Z6902,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4594,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R Z1551 u78 78),Z5333,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6186,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3641,Z7579,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R Z4787 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z5539,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2706,Z6460,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z372 68),Z3879,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1184 32),(R Z4892 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5751,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6749,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R Z620 u15 15),Z4250,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5201,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u106 Z2282 106),Z5986,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3105,Z7002,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z845 65),Z4648,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u79 Z1599 79),Z5394,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R (R Z2476 u40 40) u47 47),Z6250,(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,⟨Z3422,Z7334,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z7412,(R u65 Z28 65)⟩,⟨Z914,Z4686,Z914,Z914⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5430 u91 91),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2560,Z6308,Z2560,Z2560⟩⟩,⟨⟨(R u65 Z214 65),Z3733,Z7733,(R u65 Z214 65)⟩,⟨Z1102,(R Z4814 u78 78),Z1102,Z1102⟩,⟨(R u117 Z1913 117),Z5578,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),Z6533,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z461,(R Z4008 u78 78),Z461,Z461⟩,⟨(R Z1282 u91 91),(R Z5096 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2175 106),Z5817,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2941 121),Z6791,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z663,(R Z4362 u91 91),Z663,Z663⟩,⟨(R u32 Z1501 32),Z5256,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2351,Z6061,Z2351,Z2351⟩,⟨(R u111 Z3256 111),Z7077,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z7445,Z88⟩,⟨(R Z964 u91 91),Z4732,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u106 Z1740 106),(R Z5480 u91 91),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2648,Z6361,Z2648,Z2648⟩⟩,⟨⟨(R Z276 u78 78),Z3789,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1123,(R Z4846 u78 78),Z1123,Z1123⟩,⟨(R u104 Z1963 104),Z5685,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6570,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u79 Z532 79),Z4122,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1328,Z5141,Z1328,Z1328⟩,⟨(R u111 Z2216 111),Z5844,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3011 57),Z6830,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4496,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1517,Z5301,Z1517,Z1517⟩,⟨(R u106 Z2386 106),Z6134,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3323,Z7179,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3593,Z7492,(R u4 Z153 4)⟩,⟨(R u68 Z999 68),(R Z4772 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1813,(R Z5501 u91 91),Z1813,Z1813⟩,⟨Z2690,Z6418,Z2690,Z2690⟩⟩,⟨⟨Z334,Z3840,Z334,Z334⟩,⟨Z1161,(R Z4876 u78 78),Z1161,Z1161⟩,⟨(R u111 (R u104 Z2012 104) 111),Z5724,(R u111 (R u104 Z2012 104) 111),(R u111 (R u104 Z2012 104) 111)⟩,⟨(R u53 Z2822 53),Z6716,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4194 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z5173,Z1394,Z1394⟩,⟨Z2248,Z5954,Z2248,Z2248⟩,⟨(R u64 Z3070 64),Z6923,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z758,Z4614,Z758,Z758⟩,⟨(R u32 Z1555 32),Z5339,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6200,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3375,Z7293,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3649,Z7593,(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R Z4792 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5554,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2716,Z6474,Z2716,Z2716⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3883,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1211,(R Z4897 u78 78),Z1211,Z1211⟩,⟨(R u57 Z2100 57),Z5794,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),Z6764,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4260,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1470,(R Z5215 u91 91),Z1470,Z1470⟩,⟨Z2293,Z5998,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7048,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z864,Z4652,Z864,Z864⟩,⟨(R u32 Z1609 32),Z5398,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 (R u104 Z2485 104) 111),Z6258,(R u111 (R u104 Z2485 104) 111),(R u111 (R u104 Z2485 104) 111)⟩,⟨Z3428,Z7348,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3451,Z7365,(R u1 Z13 1)⟩,⟨Z887,Z4663,Z887,Z887⟩,⟨(R u32 Z1614 32),Z5409,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u104 Z2495 104),Z6276,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u68 Z174 68),Z3683,Z7633,(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z4798 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z5561,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),Z6493,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3967,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 Z1224 120),Z5066,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5800,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2921 57),Z6770,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4306,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1476,Z5224,Z1476,Z1476⟩,⟨Z2320,Z6022,Z2320,Z2320⟩,⟨Z3158,Z7057,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3505,Z7424,(R u65 Z33 65)⟩,⟨Z924,Z4700,Z924,Z924⟩,⟨(R u65 Z1689 65),(R Z5452 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6316,Z2602,Z2602⟩⟩,⟨⟨Z236,Z3741,Z7750,Z236⟩,⟨Z1108,(R Z4820 u78 78),Z1108,Z1108⟩,⟨Z1942,Z5586,Z1942,Z1942⟩,⟨(R u117 Z2747 117),Z6541,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z469,(R Z4026 u78 78),Z469,Z469⟩,⟨Z1305,Z5104,Z1305,Z1305⟩,⟨(R (R u106 Z2186 106) u122 122),Z5823,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2947 57),Z6806,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z668,Z4396,Z668,Z668⟩,⟨Z1506,Z5278,Z1506,Z1506⟩,⟨Z2362,Z6086,Z2362,Z2362⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7103,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3568,Z7453,(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,(R Z4756 u78 78),Z970,Z970⟩,⟨Z1750,(R Z5487 u91 91),Z1750,Z1750⟩,⟨Z2662,Z6382,Z2662,Z2662⟩⟩,⟨⟨Z291,Z3799,Z291,Z291⟩,⟨Z1128,(R Z4854 u78 78),Z1128,Z1128⟩,⟨Z1970,Z5691,Z1970,Z1970⟩,⟨(R u117 Z2785 117),Z6594,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4154,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1339 u122 122),Z5158,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2223,Z5852,Z2223,Z2223⟩,⟨(R u121 Z3026 121),Z6844,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4510,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1533,(R Z5319 u91 91),Z1533,Z1533⟩,⟨(R u111 Z2429 111),Z6156,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3337,Z7193,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3614,Z7513,(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R Z4778 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1818,Z5523,Z1818,Z1818⟩,⟨(R u120 Z2697 120),Z6449,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3868,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1176,(R Z4882 u78 78),Z1176,Z1176⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5735,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u117 Z2843 117),Z6735,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4228,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1418,Z5180,Z1418,Z1418⟩,⟨(R Z2268 u42 42),Z5970,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3088,Z6967,Z3088,Z3088⟩⟩,⟨⟨(R Z780 u15 15),Z4622,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1564,Z5371,Z1564,Z1564⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6226,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3385,Z7298,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z7399,(R u65 Z21 65)⟩,⟨Z897,Z4669,Z897,Z897⟩,⟨(R u32 Z1618 32),Z5417,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6294,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3721,Z7648,(R u1 Z186 1)⟩,⟨Z1087,(R (R Z4805 u78 78) u91 91),Z1087,Z1087⟩,⟨(R u53 Z1885 53),Z5566,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z6500,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3986 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5081,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5805,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z6781,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z656,(R Z4314 u91 91),Z656,Z656⟩,⟨Z1487,Z5230,Z1487,Z1487⟩,⟨(R u111 Z2325 111),Z6044,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7064,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3531,Z7435,(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,Z4708,Z935,Z935⟩,⟨(R u65 Z1703 65),(R Z5462 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u122 122),Z6330,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z251,Z3763,Z7792,Z251⟩,⟨Z1115,(R Z4825 u78 78),Z1115,Z1115⟩,⟨(R u104 Z1951 104),Z5662,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2752 117),Z6550,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z493,(R Z4032 u78 78),Z493,Z493⟩,⟨Z1316,Z5113,Z1316,Z1316⟩,⟨Z2193,Z5831,Z2193,Z2193⟩,⟨(R u57 Z2953 57),Z6818,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z672,Z4414,Z672,Z672⟩,⟨Z1510,Z5290,Z1510,Z1510⟩,⟨(R Z2374 u42 42),Z6110,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u64 Z3276 64),Z7118,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3577,Z7461,(R u4 Z144 4)⟩,⟨(R u4 Z980 4),(R Z4763 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1765,(R Z5492 u91 91),Z1765,Z1765⟩,⟨Z2668,Z6406,Z2668,Z2668⟩⟩,⟨⟨(R Z306 u15 15),Z3808,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1137,(R Z4868 u78 78),Z1137,Z1137⟩,⟨(R (R Z2001 u40 40) u47 47),Z5700,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u117 Z2789 117),Z6622,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4170,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,Z5165,Z1346,Z1346⟩,⟨Z2230,Z5861,Z2230,Z2230⟩,⟨(R u121 Z3037 121),Z6886,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4548,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R Z1548 u96 96),(R Z5325 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2433 111),Z6178,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3352,Z7217,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3633,Z7568,(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R Z4783 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z5531,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2703 120),Z6454,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3876,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1180,(R Z4887 u78 78),Z1180,Z1180⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5745,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6739,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z608,Z4244,Z608,Z608⟩,⟨(R (R Z1442 u91 91) u96 96),Z5190,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2274,Z5981,Z2274,Z2274⟩,⟨(R (R Z3101 u122 122) u128 128),Z6983,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u79 Z1593 79),Z5388,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2467,Z6242,Z2467,Z2467⟩,⟨Z3417,Z7323,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,Z7403,(R u65 Z25 65)⟩,⟨Z908,Z4674,Z908,Z908⟩,⟨(R u64 (R u32 Z1622 32) 64),(R Z5426 u91 91),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6304,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3727,Z7693,(R u65 Z208 65)⟩,⟨Z1098,(R (R Z4810 u78 78) u91 91),Z1098,Z1098⟩,⟨(R u117 Z1907 117),Z5571,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z6518,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3994 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5091 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2167 106),Z5814,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2938 121),Z6785,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z660,(R Z4350 u91 91),Z660,Z660⟩,⟨Z1498,Z5249,Z1498,Z1498⟩,⟨Z2346,Z6054,Z2346,Z2346⟩,⟨Z3211,Z7072,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3538,Z7440,(R u68 (R u65 Z63 65) 68)⟩,⟨Z942,Z4729,Z942,Z942⟩,⟨Z1735,(R Z5476 u91 91),Z1735,Z1735⟩,⟨Z2635,Z6342,Z2635,Z2635⟩⟩,⟨⟨Z264,Z3784,Z264,Z264⟩,⟨Z1120,(R Z4842 u78 78),Z1120,Z1120⟩,⟨Z1959,Z5678,Z1959,Z1959⟩,⟨(R u53 Z2761 53),Z6561,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z517,(R Z4044 u78 78),Z517,Z517⟩,⟨Z1322,Z5136,Z1322,Z1322⟩,⟨(R Z2210 u47 47),Z5840,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3002 57),Z6825,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4486,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1514 32),Z5295,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u106 Z2380 106),Z6126,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7141,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3586,Z7481,(R u4 Z150 4)⟩,⟨(R u4 Z987 4),(R Z4768 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1788,(R Z5497 u91 91),Z1788,Z1788⟩,⟨Z2675,Z6412,Z2675,Z2675⟩⟩,⟨⟨Z323,Z3833,Z323,Z323⟩,⟨Z1157,(R Z4873 u78 78),Z1157,Z1157⟩,⟨(R u111 (R u104 Z2008 104) 111),Z5707,(R u111 (R u104 Z2008 104) 111),(R u111 (R u104 Z2008 104) 111)⟩,⟨(R u53 Z2819 53),Z6674,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4186,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,Z5170,Z1363,Z1363⟩,⟨Z2235,Z5868,Z2235,Z2235⟩,⟨(R u64 Z3064 64),Z6907,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4596,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5335,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2438 111),Z6190,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3359,Z7248,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3642,Z7580,(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R Z4788 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5540,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2707,Z6462,Z2707,Z2707⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3880,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u32 Z1196 32),(R Z4893 u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u104 Z2078 104),Z5752,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6751,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R Z621 u15 15),Z4252,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1446 u96 96),Z5207,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u106 Z2284 106),Z5989,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7005,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4649,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5395,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2481 111),Z6253,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3424,Z7339,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z7413,(R u65 Z29 65)⟩,⟨Z915,Z4688,Z915,Z915⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z5445 u91 91),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2576,Z6309,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z218 65),Z3735,Z7734,(R u65 Z218 65)⟩,⟨Z1103,(R Z4815 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z5579,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6534,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4016 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1288,(R Z5097 u91 91),Z1288,Z1288⟩,⟨(R u106 Z2177 106),Z5818,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2942 121),Z6794,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z664,(R Z4364 u91 91),Z664,Z664⟩,⟨(R u32 Z1502 32),Z5257,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2352,Z6068,Z2352,Z2352⟩,⟨(R u111 Z3257 111),Z7078,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3546,Z7446,(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,(R Z4751 u78 78),Z966,Z966⟩,⟨(R u106 Z1743 106),(R Z5481 u91 91),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,Z6362,Z2649,Z2649⟩⟩,⟨⟨Z277,Z3791,Z277,Z277⟩,⟨Z1124,(R Z4847 u78 78),Z1124,Z1124⟩,⟨(R u104 Z1964 104),Z5686,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6574,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z543 u91 91),Z4126,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1331,Z5142,Z1331,Z1331⟩,⟨Z2217,Z5845,Z2217,Z2217⟩,⟨(R u57 Z3012 57),Z6834,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4502,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1518,Z5302,Z1518,Z1518⟩,⟨Z2388,Z6138,Z2388,Z2388⟩,⟨Z3325,Z7188,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3594,Z7494,(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),(R Z4773 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1814,(R Z5502 u91 91),Z1814,Z1814⟩,⟨(R Z2691 u56 56),Z6422,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u4 Z335 4),Z3841,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1163,(R Z4877 u78 78),Z1163,Z1163⟩,⟨(R u111 Z2014 111),Z5725,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6722,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z583 68),Z4198,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1395 32),Z5175,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2263 u42 42),Z5958,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u64 Z3071 64),Z6932,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u32 Z770 32),Z4615,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1557 32),Z5356,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6202,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨Z3376,Z7294,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3651,Z7597,(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R Z4793 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),Z5556,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),Z6476,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z387,Z3884,Z387,Z387⟩,⟨(R u120 Z1212 120),(R Z4901 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2102 57),Z5795,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),Z6766,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4282,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1471,(R Z5219 u91 91),Z1471,Z1471⟩,⟨Z2295,Z6002,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7049,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z869,Z4654,Z869,Z869⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5400,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u111 Z2487 111),Z6260,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3430,Z7349,Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36471 ok36471)
