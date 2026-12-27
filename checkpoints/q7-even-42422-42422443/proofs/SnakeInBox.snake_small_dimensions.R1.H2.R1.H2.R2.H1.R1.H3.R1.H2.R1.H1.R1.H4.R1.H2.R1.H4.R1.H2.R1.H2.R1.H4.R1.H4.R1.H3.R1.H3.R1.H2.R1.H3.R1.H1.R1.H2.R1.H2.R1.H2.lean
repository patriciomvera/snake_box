import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36577 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1693419988264353848) (lf 7969840199041750106134) (lf 90117)) (node (lf 10773132748219717271556) (lf 14630469637) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9224218816401005428890) (lf 139650460008506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 1130525561656688652) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1253509) (lf 3162383) (lf 7305766425083811184672) (lf 1253509)) (node (lf 12550791339) (lf 1144009971924451374) (lf 12550791339) (lf 12550791339)) (node (lf 13490495683) (lf 8855355984270085161004) (lf 13490495683) (lf 13490495683)) (node (lf 1585320401457250336) (lf 936839988602601510) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 11879587985) (lf 3244351) (lf 990906279042613296) (lf 11879587985)) (node (lf 91882494582086001678942224) (lf 1144026464464650316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 7231844329804901122060) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 50031738707987) (lf 3457393) (lf 8560289158177139441734) (lf 50031738707987)) (node (lf 93696104730989123407855654) (lf 1144040758250029158) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698602707) (lf 8486511182484352008250) (lf 14698602707) (lf 14698602707)) (node (lf 62129454063665) (lf 7231844334202947633172) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1335431) (lf 9187586568371679461560) (lf 8191327228716233981974) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 16644087928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548461) (lf 16643981390) (lf 1548461) (lf 1548461)) (node (lf 1558295504352788506) (lf 1130522263658627092) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 9597722763) (lf 3293463) (lf 999920074293493792) (lf 9597722763)) (node (lf 97318390243469) (lf 1144013270325116980) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 9371909854331165917228) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709622460577) (lf 138003474743352) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14161207443) (lf 3342663) (lf 8560181064089500958776) (lf 14161207443)) (node (lf 1466419) (lf 139646903238734) (lf 1466419) (lf 1466419)) (node (lf 44535523139655) (lf 8043744285419708792884) (lf 44535523139655) (lf 44535523139655)) (node (lf 909387) (lf 8560172032700990390284) (lf 909387) (lf 909387))) (node (node (lf 12684894363) (lf 3416479) (lf 12684894363) (lf 12684894363)) (node (lf 9076653869361651925142) (lf 131952938975276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775721031) (lf 9371954907919625748556) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 990893083023835156) (lf 974947) (lf 974947)))) (node (node (node (lf 1351813) (lf 17114718431) (lf 999920073890840602) (lf 1351813)) (node (lf 2751782949) (lf 918828890909671468) (lf 2751782949) (lf 2751782949)) (node (lf 140200551866551) (lf 126458467762266) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 1130506870898262042) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835723) (lf 3309861) (lf 1044956070835716132) (lf 112711552835723)) (node (lf 26941189316623) (lf 1035927978779656246) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047159881) (lf 7896026214343152943150) (lf 7047159881) (lf 7047159881)) (node (lf 134155989450916) (lf 120959030550590) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 10256777027746147745798) (lf 3227993) (lf 7969885255928744820796) (lf 10256777027746147745798)) (node (lf 1482805) (lf 1008923973201428566) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 9371864823832450269238) (lf 62127843418185) (lf 62127843418185)) (node (lf 1126030764565676202) (lf 8560009904213916385294) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 990879889287708812) (lf 9060335621) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 11511308765289616048152) (lf 100067638165556) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804250415255) (lf 1117019159478976590) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 999920073488187412) (lf 1728691) (lf 1728691)))) (node (node (node (lf 139269) (lf 3293443) (lf 990888685782564896) (lf 139269)) (node (lf 15637749925) (lf 1144008871808172039) (lf 15637749925) (lf 15637749925)) (node (lf 1597507) (lf 8486285994806401679404) (lf 1597507) (lf 1597507)) (node (lf 140202833862875) (lf 882793494539173920) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 2214731791) (lf 3424565) (lf 8191291208715307974694) (lf 2214731791)) (node (lf 105015105872015) (lf 1116994971095728186) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698520779) (lf 1116988373153251374) (lf 14698520779) (lf 14698520779)) (node (lf 1108016365720617126) (lf 1130531064717836382) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3825410069) (lf 3514795) (lf 8191327250706466537534) (lf 3825410069)) (node (lf 103915996881045) (lf 1144034161046044762) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353737) (lf 9371954895824997842998) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523751535) (lf 8191291195521168441358) (lf 8523751535) (lf 8523751535))) (node (node (lf 1843361) (lf 12483338298) (lf 1843361) (lf 1843361)) (node (lf 1531963) (lf 117659958689846) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 8486511200076538052698) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114800375) (lf 7674593214670058078230) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 155659) (lf 16712130745) (lf 8191210135125922136086) (lf 155659)) (node (lf 99517413499043) (lf 15033171973) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094124085) (lf 119860458373196) (lf 4094124085) (lf 4094124085)) (node (lf 1008925627905540248) (lf 936826794463068174) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1384593) (lf 3293455) (lf 8191210140623480274976) (lf 1384593)) (node (lf 6862972516324592599178) (lf 837768495663366196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1630279) (lf 1008900880974069804) (lf 1630279) (lf 1630279)) (node (lf 15101321437) (lf 846773493613166640) (lf 15101321437) (lf 15101321437))) (node (node (lf 1204243) (lf 3547567) (lf 8560289146082511536176) (lf 1204243)) (node (lf 11879702701) (lf 117656804573262) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 8855355988668131672116) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145161) (lf 8191075021639542636556) (lf 16175145161) (lf 16175145161))) (node (node (lf 1270064576834265106) (lf 3424627) (lf 999920077514719312) (lf 1270064576834265106)) (node (lf 101717107957911) (lf 1144050653720461432) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 1008918473160114252) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488242360368) (lf 990879888884105236) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1597579) (lf 3113068) (lf 6493974574551758274586) (lf 1597579)) (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705591) (lf 15033172052) (lf 69823216705591) (lf 69823216705591)) (node (lf 121510733439131) (lf 1130491477466808342) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 10403045515) (lf 3244315) (lf 7010591500505180471332) (lf 10403045515)) (node (lf 130303739076749) (lf 837769595309211702) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 8486511174787770613804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811075) (lf 1130511271226540092) (lf 811075) (lf 811075))) (node (node (lf 1220629) (lf 3178833) (lf 8560226100085774745656) (lf 1220629)) (node (lf 3691405347) (lf 123154228576340) (lf 3691405347) (lf 3691405347)) (node (lf 52232104501263) (lf 8265123228703135580212) (lf 52232104501263) (lf 52232104501263)) (node (lf 614443) (lf 999920072951316492) (lf 614443) (lf 614443))) (node (node (lf 14832328853) (lf 3539325) (lf 14832328853) (lf 14832328853)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 131948912214094) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 990895282047123476) (lf 811059) (lf 811059)))) (node (node (node (lf 188423) (lf 17114800369) (lf 7674584212968361459744) (lf 188423)) (node (lf 3288670245) (lf 94567060324396) (lf 3288670245) (lf 3288670245)) (node (lf 1564861) (lf 126458870415456) (lf 1564861) (lf 1564861)) (node (lf 53332690034767) (lf 138003474497562) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 7527046280383705464964) (lf 3260711) (lf 8191147093527231856678) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 1116992772072472630) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012103) (lf 9371765740242601426990) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 1130517868967493702) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 118209782145171) (lf 3359067) (lf 8191291220809935880252) (lf 118209782145171)) (node (lf 31339638464533) (lf 1080981567373705302) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 1008906378532257846) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194605) (lf 8191102044336818536462) (lf 7584194605) (lf 7584194605))) (node (node (lf 990895282853150860) (lf 11543085061) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12416639145) (lf 12080283700) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068439) (lf 1035951066443415636) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007221) (lf 6493974572352735019030) (lf 2007221) (lf 2007221)))) (node (node (node (lf 204817) (lf 3178761) (lf 7674674284960909033504) (lf 204817)) (node (lf 1400875) (lf 819750798618968110) (lf 1400875) (lf 1400875)) (node (lf 13624713411) (lf 7896017206044386557996) (lf 13624713411) (lf 13624713411)) (node (lf 123160269373654) (lf 936836690067718176) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 3288473613) (lf 3211577) (lf 8560289140584953397286) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 112159246368844) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 981896882577490058) (lf 8486484154289517969454) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129454243881) (lf 7674485122781442850828) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5973155865) (lf 3457383) (lf 990900782826569796) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 1035951068658057312) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080978823225868432) (lf 9372062982216054931510) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7449927759) (lf 8560289127390813863950) (lf 7449927759) (lf 7449927759))) (node (node (lf 87650737709102135901454371) (lf 13691297868) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576050203) (lf 131953610063926) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 9372063002007264231514) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783975) (lf 7674638250666331865110) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 548899) (lf 16712114393) (lf 990900779739562006) (lf 548899)) (node (lf 12148088997) (lf 15435874309) (lf 12148088997) (lf 12148088997)) (node (lf 12685107381) (lf 136353133035596) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454455960) (lf 1130491477332590612) (lf 1117015867454455960) (lf 1117015867454455960))) (node (node (lf 1646761) (lf 3227925) (lf 7969885240535582031904) (lf 1646761)) (node (lf 26941055082509) (lf 98964972617780) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687948871) (lf 981879282807242796) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321425) (lf 846777891659677752) (lf 15101321425) (lf 15101321425))) (node (node (lf 1812127763) (lf 3260741) (lf 8191201146618365050936) (lf 1812127763)) (node (lf 11879702673) (lf 123154228576334) (lf 11879702673) (lf 11879702673)) (node (lf 130306960629957) (lf 1008905279020580916) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803273) (lf 990888684440387596) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12550627467) (lf 3408249) (lf 8560289168072744091736) (lf 12550627467)) (node (lf 135802102669463) (lf 102266124582956) (lf 135802102669463) (lf 135802102669463)) (node (lf 1531272257522516036) (lf 1144026463994544204) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16175194289) (lf 990882087907393556) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 7158066364012550996100) (lf 25502253116) (lf 8191075029336124031002) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 810742494416699397) (lf 127005875298467) (lf 127005875298467)) (node (lf 1432213954964668462) (lf 17046683732) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 9224371956933029675210) (lf 1130517865746268182) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 13624369291) (lf 3244321) (lf 7969840206738331500580) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 100064484294710) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416071) (lf 7527082325669036064814) (lf 5436416071) (lf 5436416071)) (node (lf 16443580613) (lf 972880880249536572) (lf 16443580613) (lf 16443580613))) (node (node (lf 10182981044251920580612) (lf 3424597) (lf 1044956072177893432) (lf 10182981044251920580612)) (node (lf 12148170915) (lf 131950455947348) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929432590) (lf 8486511179185817124916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941707) (lf 7305586271203111387150) (lf 1941707) (lf 1941707))) (node (node (lf 10805747853) (lf 3441023) (lf 10805747853) (lf 10805747853)) (node (lf 66524279136281) (lf 11677630510) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610110882003) (lf 1144031961552699470) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056437) (lf 990899680093700116) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1237127) (lf 2040049) (lf 7305658338692754096160) (lf 1237127)) (node (lf 7046832169) (lf 1008900883591462956) (lf 7046832169) (lf 7046832169)) (node (lf 1564833) (lf 131956831289446) (lf 1564833) (lf 1564833)) (node (lf 69825498701903) (lf 792721501991600160) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 9961593089371192508422) (lf 3522861) (lf 8560118003799113007142) (lf 9961593089371192508422)) (node (lf 105015240155307) (lf 918836587625283642) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564335817) (lf 8855355985369596788782) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777063) (lf 120960238510160) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 963870386017198214) (lf 3162463) (lf 999920076172542012) (lf 963870386017198214)) (node (lf 11363464594523139899412) (lf 1144031962157006934) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 101553901283135817486237712) (lf 8855401025763917086774) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974509) (lf 7010609502809062080526) (lf 1974509) (lf 1974509))) (node (node (lf 158336117121048) (lf 11678031918) (lf 158336117121048) (lf 158336117121048)) (node (lf 12416622761) (lf 126455917625396) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 8265123247394833252438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 7969714098252183502870) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 598041) (lf 3293449) (lf 8560118000500578123808) (lf 598041)) (node (lf 3959808043) (lf 95666437734446) (lf 3959808043) (lf 3959808043)) (node (lf 14161633475) (lf 8264961094718503436332) (lf 14161633475) (lf 14161633475)) (node (lf 139652943790294) (lf 120957017284640) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 5436219409) (lf 3326265) (lf 8560118009296671146032) (lf 5436219409)) (node (lf 1450033) (lf 981896877879017548) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531386436) (lf 9371954891426951331886) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13282160193960348811304) (lf 7674521151578461880332) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 14563877015) (lf 3309929) (lf 8191327254005001420868) (lf 14563877015)) (node (lf 1499191) (lf 1144037459110920197) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1008908577555464250) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 8191029990041315360788) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476983971) (lf 638983) (lf 11476983971) (lf 11476983971)) (node (lf 11584834534455803985946) (lf 12482887738) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526963769369) (lf 9372063014101892137072) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781943) (lf 7305739397988488773654) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1335429) (lf 16712016089) (lf 990906277297782806) (lf 1335429)) (node (lf 30239724216359) (lf 16107217008) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685107381) (lf 14630469710) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 1130507970007253012) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1812045835) (lf 3162391) (lf 8191291205416773091360) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 1008905281503756340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821735768226848774) (lf 8265105209906579554348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961569) (lf 936849884207251512) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 12013707411) (lf 3211591) (lf 8191210153817619808312) (lf 12013707411)) (node (lf 16174686381) (lf 131950455947342) (lf 16174686381) (lf 16174686381)) (node (lf 8707800064226900869260) (lf 981883680853753908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 7969840193544191967244) (lf 893027) (lf 893027))) (node (node (lf 120409073868939) (lf 3187075) (lf 120409073868939) (lf 120409073868939)) (node (lf 135802505322647) (lf 117659287601196) (lf 135802505322647) (lf 135802505322647)) (node (lf 1531272257522401300) (lf 9371909871923351961676) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16175145137) (lf 990888684977258516) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 303109) (lf 1720444884563509310) (lf 990888685379911706) (lf 303109)) (node (lf 8486322021408760414342) (lf 819749699241558060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819292335) (lf 131955757547606) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956382669815962) (lf 1130531059885998102) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 9887797105876965343236) (lf 3178789) (lf 7969885242734605287460) (lf 9887797105876965343236)) (node (lf 1433647) (lf 981884783251111990) (lf 1433647) (lf 1433647)) (node (lf 5973286981) (lf 8264952088618760306734) (lf 5973286981) (lf 5973286981)) (node (lf 16443285669) (lf 1130525564877914172) (lf 16443285669) (lf 16443285669))) (node (node (lf 810731505810817156) (lf 3424599) (lf 990896384243122236) (lf 810731505810817156)) (node (lf 12282388627) (lf 139647037456468) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434573) (lf 8264979114614571089974) (lf 62127843434573) (lf 62127843434573)) (node (lf 1958059) (lf 6493974567954688507918) (lf 1958059) (lf 1958059))) (node (node (lf 14832279693) (lf 94567060045829) (lf 14832279693) (lf 14832279693)) (node (lf 11511308765289750364200) (lf 126455514972206) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 135804653084887) (lf 1144034160575987790) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 8191291198819703324692) (lf 2023635) (lf 2023635)))) (node (node (node (lf 139271) (lf 3162371) (lf 6789194540624220913696) (lf 139271)) (node (lf 12416524455) (lf 1080958476085460999) (lf 12416524455) (lf 12416524455)) (node (lf 1515697) (lf 139654083887216) (lf 1515697) (lf 1515697)) (node (lf 69825364418639) (lf 846764697520144416) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 95667176464518) (lf 3244337) (lf 990896382766727206) (lf 95667176464518)) (node (lf 131403519221927) (lf 102263641767994) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302231115) (lf 1144009971320078382) (lf 5302231115) (lf 5302231115)) (node (lf 1108016365787996358) (lf 120960775381080) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 2214797335) (lf 3408225) (lf 7969930293024530235454) (lf 2214797335)) (node (lf 103916265447589) (lf 1080983766262743130) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178579145) (lf 8855419040162426601526) (lf 132505178579145) (lf 132505178579145)) (node (lf 1941677) (lf 8191210130727875624974) (lf 1941677) (lf 1941677))) (node (node (lf 1319065) (lf 12080701492) (lf 1319065) (lf 1319065)) (node (lf 136901614280857) (lf 102266795671606) (lf 136901614280857) (lf 136901614280857)) (node (lf 1777753) (lf 8486511197877514797142) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 6789140491931134230550) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1253511) (lf 3244301) (lf 7969840204539308245024) (lf 1253511)) (node (lf 11611234467) (lf 1008901982968873006) (lf 11611234467) (lf 11611234467)) (node (lf 46734412161093) (lf 918828887621337132) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 846766896543399972) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14026940559) (lf 3473723) (lf 8191210149419573297200) (lf 14026940559)) (node (lf 62125695672361) (lf 1080976069681348684) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912724082885) (lf 8264979113515059462196) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 6051252709085342334988) (lf 16712016103) (lf 16712016103))) (node (node (lf 12416458905) (lf 3457387) (lf 8191291226307494019142) (lf 12416458905)) (node (lf 34638441930775) (lf 1080990363466727526) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933395) (lf 1008908577555513402) (lf 5704933395) (lf 5704933395)) (node (lf 17114718439) (lf 6125039689778361270292) (lf 17114718439) (lf 17114718439))) (node (node (lf 1351717) (lf 688135) (lf 1351717) (lf 1351717)) (node (lf 105015911211163) (lf 123157785346106) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509769) (lf 846753702403866636) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295481) (lf 8191183113528157863958) (lf 66528440295481) (lf 66528440295481)))))) (node (node (node (node (node (lf 90119) (lf 1693419987324829752) (lf 8191201127926667378710) (lf 90119)) (node (lf 10773132750418941878276) (lf 14630821978) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 9224227823600260169882) (lf 13690847308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930377) (lf 720654012348891150) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 1384581) (lf 3211535) (lf 7674701306558673305632) (lf 1384581)) (node (lf 11745452171) (lf 819754097153851444) (lf 11745452171) (lf 11745452171)) (node (lf 13758931139) (lf 9371864818334892130348) (lf 13758931139) (lf 13758931139)) (node (lf 12986944728738332016672) (lf 972868785621631014) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 14027071633) (lf 3277119) (lf 8560226095687728234544) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 1144026463994478599) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121509793849485) (lf 8043699249423435006004) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835915977) (lf 7674566187574735667212) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 50031738707979) (lf 3482023) (lf 990910679236673616) (lf 50031738707979)) (node (lf 93696104730989123407855638) (lf 1144046255673950320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134467) (lf 8855446063959214129210) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510992464) (lf 7305631310497920057364) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1597575) (lf 2089211) (lf 999920073622405142) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 16643981319) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058221) (lf 17046683726) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350227) (lf 138003474448404) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 10403029131) (lf 3326231) (lf 1044956070567280672) (lf 10403029131)) (node (lf 130304007577765) (lf 1144013269854748679) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044291) (lf 8265123224305089069100) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101272225) (lf 1130525564609478712) (lf 15101272225) (lf 15101272225))) (node (node (lf 12013756563) (lf 3457357) (lf 7969930289725995352120) (lf 12013756563)) (node (lf 3691421747) (lf 139647037456462) (lf 3691421747) (lf 3691421747)) (node (lf 52232238784583) (lf 8265105214304626065460) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 7969885229540465754124) (lf 909355) (lf 909355))) (node (node (lf 14832378011) (lf 3441021) (lf 14832378011) (lf 14832378011)) (node (lf 9076626847213796245654) (lf 136350985551916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317923927) (lf 9372026965513663807564) (lf 65427317923927) (lf 65427317923927)) (node (lf 974931) (lf 8560117993903508357140) (lf 974931) (lf 974931)))) (node (node (node (lf 1613957) (lf 17114718399) (lf 1044956070164627482) (lf 1613957)) (node (lf 3288670247) (lf 918828887084204039) (lf 3288670247) (lf 3288670247)) (node (lf 140200551866543) (lf 131956025983066) (lf 140200551866543) (lf 140200551866543)) (node (lf 123160135155916) (lf 1130512368456482842) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 11611021453) (lf 3162407) (lf 6789194543922755797030) (lf 11611021453)) (node (lf 34637904994319) (lf 1035927978913873974) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490512069) (lf 8264961095818015064110) (lf 13490512069) (lf 13490512069)) (node (lf 134156257886372) (lf 138003474792510) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 84023517546404981246148614) (lf 3277145) (lf 8191246184813662093372) (lf 84023517546404981246148614)) (node (lf 31339638579221) (lf 1008923973335646294) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192781) (lf 981884780365332534) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 7305658328797149446158) (lf 1941613) (lf 1941613))) (node (node (lf 990895282853200020) (lf 117656804573189) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12416639157) (lf 102266661453876) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 1144046255204073550) (lf 122609976631447) (lf 122609976631447)) (node (lf 1126035163149123762) (lf 1044956069761974292) (lf 1126035163149123762) (lf 1126035163149123762)))) (node (node (node (lf 204805) (lf 3416479) (lf 8191147090228696973344) (lf 204805)) (node (lf 12416589993) (lf 1144008872412823596) (lf 12416589993) (lf 12416589993)) (node (lf 4765294659) (lf 7527082324569524437036) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862871) (lf 1130511269347491872) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 3288473615) (lf 3522869) (lf 990910676418101286) (lf 3288473615)) (node (lf 131403384938639) (lf 1144016568860000314) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 8265105211006091182126) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 5903597691702104670220) (lf 1908841) (lf 1908841))) (node (node (lf 5972893717) (lf 3359079) (lf 999920076306759742) (lf 5972893717)) (node (lf 134702322458773) (lf 1144034160575987719) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353681) (lf 9150620988537844842550) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211023) (lf 8191327224318187470862) (lf 7584211023) (lf 7584211023))) (node (node (lf 1335331) (lf 12482723847) (lf 1335331) (lf 1335331)) (node (lf 34638710399027) (lf 119858981978166) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526426882073) (lf 8855446081551400173658) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 990883187553255446) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 286731) (lf 136905775456473) (lf 8191237156723686408214) (lf 286731)) (node (lf 11611185315) (lf 15033475168) (lf 11611185315) (lf 11611185315)) (node (lf 4094124077) (lf 123158993305676) (lf 4094124077) (lf 4094124077)) (node (lf 1117015867454570648) (lf 1130517865209397262) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 1646737) (lf 3326223) (lf 8560145022098342395936) (lf 1646737)) (node (lf 1417261) (lf 918833285130780677) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 1035922479140945964) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025179345) (lf 1130517867491098672) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1543675923) (lf 3178821) (lf 7010609525898806263864) (lf 1543675923)) (node (lf 97318524526737) (lf 119852807864325) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306960662733) (lf 9371864822732938641460) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145129) (lf 7231862344203410636812) (lf 16175145129) (lf 16175145129))) (node (node (lf 1270064576834265098) (lf 3539315) (lf 1044956073788506192) (lf 1270064576834265098)) (node (lf 105015777091751) (lf 95669054717996) (lf 105015777091751) (lf 105015777091751)) (node (lf 981902380672499858) (lf 981896874993287244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13577312604388730732592) (lf 8191075026037589147668) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1335443) (lf 25502253116) (lf 7010483408616565243930) (lf 1335443)) (node (lf 127005875314855) (lf 17046683655) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705583) (lf 15435874388) (lf 69823216705583) (lf 69823216705583)) (node (lf 121510733373595) (lf 1130500273559961622) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 11476787339) (lf 3277083) (lf 7969822192339821985828) (lf 11476787339)) (node (lf 130304812884109) (lf 918834388467810358) (lf 130304812884109) (lf 130304812884109)) (node (lf 1035945575462789254) (lf 8855446056262632734764) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811043) (lf 891816086956720188) (lf 811043) (lf 811043))) (node (node (lf 46732801122323) (lf 3244369) (lf 990910677626060856) (lf 46732801122323)) (node (lf 3959840787) (lf 126452763508820) (lf 3959840787) (lf 3959840787)) (node (lf 100949364644900102929465414) (lf 8486484157588052852788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13355938164704931299370) (lf 1044956069225103372) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 12684845197) (lf 3359103) (lf 12684845197) (lf 12684845197)) (node (lf 31339772813353) (lf 102266258800686) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151174) (lf 981902372551442510) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 8191201126827155750932) (lf 679987) (lf 679987)))) (node (node (node (lf 319495) (lf 2089209) (lf 990882088712699936) (lf 319495)) (node (lf 3825541157) (lf 94566926155820) (lf 3825541157) (lf 3825541157)) (node (lf 1564857) (lf 131956428636256) (lf 1564857) (lf 1564857)) (node (lf 69825498701915) (lf 1130525562596212762) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1171471) (lf 3309863) (lf 8560081975002093977638) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 1144014369836744758) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027399365) (lf 918829987132964910) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 1130525565549002822) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 819738705199775878) (lf 3391835) (lf 8560226102284798001212) (lf 819738705199775878)) (node (lf 33538661720085) (lf 1117010364392734806) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192721) (lf 1080963973643927606) (lf 62128917192721) (lf 62128917192721)) (node (lf 893005) (lf 7674638246268285353998) (lf 893005) (lf 893005))) (node (node (lf 1318945) (lf 11543814188) (lf 1318945) (lf 1318945)) (node (lf 12416639129) (lf 117659824472116) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 1080987063388209236) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 6789122477532624715798) (lf 2023543) (lf 2023543)))) (node (node (node (lf 335889) (lf 3211529) (lf 7969822190140798730272) (lf 335889)) (node (lf 3154485291) (lf 819750798753185838) (lf 3154485291) (lf 3154485291)) (node (lf 14161584323) (lf 8043591158634331406380) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465621479638) (lf 1130517866417356832) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 5435957261) (lf 3227961) (lf 7674674293757002055728) (lf 5435957261)) (node (lf 8781505959783715651726) (lf 112159112200268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679437) (lf 8855419035764380090414) (lf 1679437) (lf 1679437)) (node (lf 66527500755017) (lf 5903624713299868942348) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268893333) (lf 3178857) (lf 7969930296323065118788) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 1080987064797626464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653840) (lf 8855355991966666555450) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7449927727) (lf 5903633724897170210836) (lf 7449927727) (lf 7449927727))) (node (node (lf 11208532131) (lf 13691314252) (lf 11208532131) (lf 11208532131)) (node (lf 32439015923739) (lf 136351656640566) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 8855473106447699329120) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783959) (lf 990888685111476246) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712114361) (lf 8191246163922941165590) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 15436128358) (lf 12148121765) (lf 12148121765)) (node (lf 12685107373) (lf 139651667968076) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1130500273425743892) (lf 1794139) (lf 1794139))) (node (node (lf 7379454317793767374980) (lf 3277077) (lf 8560181050895361425440) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 98961684070405) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 1008900880974118956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321377) (lf 1130507972423172152) (lf 15101321377) (lf 15101321377))) (node (node (lf 5570256915) (lf 3293509) (lf 7674701319752812838968) (lf 5570256915)) (node (lf 16174686383) (lf 126452763508814) (lf 16174686383) (lf 16174686383)) (node (lf 121509793800333) (lf 1080962874132250676) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 8191147079233580695564) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14698111115) (lf 3424633) (lf 1044957174105440350) (lf 14698111115)) (node (lf 105015642841239) (lf 112161729380396) (lf 105015642841239) (lf 105015642841239)) (node (lf 1531272257522515988) (lf 8265105227498765598796) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16175177937) (lf 8560036929110215540756) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 1089541) (lf 2089087) (lf 8560009910810986151962) (lf 1089541)) (node (lf 127005875364007) (lf 810742499852582956) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819325111) (lf 119861129461846) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 120956346195990) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 7453250302387237781643) (lf 3277089) (lf 990895283120865316) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 100064618512438) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286983) (lf 810743595673223214) (lf 5973286983) (lf 5973286983)) (node (lf 16443580581) (lf 120958896332860) (lf 16443580581) (lf 16443580581))) (node (node (lf 10182981059645284720644) (lf 3473749) (lf 8560289150480558047288) (lf 10182981059645284720644)) (node (lf 12148170899) (lf 136348368306260) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 8855446060660679245876) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 7969669057857863204878) (lf 1941675) (lf 1941675))) (node (node (lf 14832378005) (lf 3473791) (lf 14832378005) (lf 14832378005)) (node (lf 66524279119913) (lf 117659421818926) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748167) (lf 1008926169741606990) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007251) (lf 7969885233938512265236) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1368199) (lf 2040033) (lf 7969741125347505913888) (lf 1368199)) (node (lf 7046897705) (lf 1035922481221517356) (lf 7046897705) (lf 7046897705)) (node (lf 1548473) (lf 136354877866086) (lf 1548473) (lf 1548473)) (node (lf 52232909938767) (lf 1130500274231050272) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9961593105863866925062) (lf 3457327) (lf 7969840207837843128358) (lf 9961593105863866925062)) (node (lf 97318524510351) (lf 102263507501114) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638077641) (lf 1008901980485697582) (lf 15638077641) (lf 15638077641)) (node (lf 135805324288199) (lf 138003474939984) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 963870385950048390) (lf 3277151) (lf 8191237178713918963774) (lf 963870385950048390)) (node (lf 101716973740197) (lf 1008926172224684122) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461298487312) (lf 9150548930943806783542) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175177933) (lf 7674692289463813898254) (lf 16175177933) (lf 16175177933))) (node (node (lf 158336117121040) (lf 11677319175) (lf 158336117121040) (lf 158336117121040)) (node (lf 12416622745) (lf 131953475846196) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 8486484176279750525014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 990879889018322966) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 598057) (lf 3326217) (lf 7010609512704666730528) (lf 598057)) (node (lf 3959775267) (lf 95666437783598) (lf 3959775267) (lf 3959775267)) (node (lf 945866985711370435) (lf 8264979109117012951084) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1843297) (lf 138003474546720) (lf 1843297) (lf 1843297))) (node (node (lf 9731956877) (lf 3359035) (lf 7969840213335401267248) (lf 9731956877)) (node (lf 26941189365801) (lf 1008918475643289676) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827885064449117683724) (lf 8264961099116549947444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282196222757367775272) (lf 8191029985643268849676) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10805780629) (lf 3342697) (lf 8560262135479863541828) (lf 10805780629)) (node (lf 34638441930803) (lf 1144037459580928096) (lf 34638441930803) (lf 34638441930803)) (node (lf 5839167571) (lf 1080966172667134010) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 8559964871516177481748) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013854883) (lf 1105998) (lf 12013854883) (lf 12013854883)) (node (lf 11584825526706189451290) (lf 12482936890) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103971162662587912732344344) (lf 138001326563388) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16577650871) (lf 7674674279463350894614) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1597573) (lf 16712016057) (lf 8191291199919214952470) (lf 1597573)) (node (lf 30239724199971) (lf 16107044871) (lf 30239724199971) (lf 30239724199971)) (node (lf 12685107373) (lf 15033172046) (lf 12685107373) (lf 12685107373)) (node (lf 1558297154224275530) (lf 1130512368053829652) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 2885787659) (lf 3211543) (lf 8560226086891635212320) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 1008905281637974068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821735768159698950) (lf 8486466138791496826924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101305041) (lf 1130517868027969592) (lf 15101305041) (lf 15101305041))) (node (node (lf 14161191059) (lf 3227975) (lf 990899682509619256) (lf 14161191059)) (node (lf 16174686377) (lf 136348368306254) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132620) (lf 1008905279020630068) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 8191201122429109239820) (lf 893003) (lf 893003))) (node (node (lf 981886983751221386) (lf 3219847) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 135801968320663) (lf 119858310889516) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 8265123241897275113548) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 7010591491709087449108) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 565253) (lf 1720444884026638398) (lf 7010609509406131847194) (lf 565253)) (node (lf 8486322024707362447494) (lf 837764092583575557) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 17114325175) (lf 136353804124246) (lf 17114325175) (lf 17114325175)) (node (lf 123709890977997) (lf 1130491477735243802) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 81000834017446539126980612) (lf 3195173) (lf 990906278237306916) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 981884783385329718) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047028805) (lf 8486313017503677579310) (lf 7047028805) (lf 7047028805)) (node (lf 134156258181316) (lf 1044938474623098940) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 1237015) (lf 3473751) (lf 8191210156016643063868) (lf 1237015)) (node (lf 12550824099) (lf 981902372551442437) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434569) (lf 918834384776822838) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056395) (lf 7010483402019495477262) (lf 2056395) (lf 2056395))) (node (node (lf 14832607381) (lf 98965106622469) (lf 14832607381) (lf 14832607381)) (node (lf 11511308765289750364184) (lf 131953073193006) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 122610110881943) (lf 1035951066443415630) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 8560226080294565445652) (lf 2023603) (lf 2023603)))) (node (node (node (lf 204807) (lf 3195139) (lf 7010555469509138186272) (lf 204807)) (node (lf 15637749927) (lf 1116987274514333740) (lf 15637749927) (lf 15637749927)) (node (lf 1515681) (lf 139654620758136) (lf 1515681) (lf 1515681)) (node (lf 12913288357932669026390) (lf 1130506871300915232) (lf 12913288357932669026390) (lf 12913288357932669026390))) (node (node (lf 95667109314694) (lf 3260721) (lf 8191210143922015158310) (lf 95667109314694)) (node (lf 131403519221903) (lf 963872583899070522) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107537483) (lf 963865983540953134) (lf 6107537483) (lf 6107537483)) (node (lf 1108016365787996326) (lf 138003475005528) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3825410071) (lf 3440993) (lf 990906279982137406) (lf 3825410071)) (node (lf 101716973625493) (lf 1080983766396960858) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 9371927874227233570870) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906480301) (lf 7969885230639977381902) (lf 15906480301) (lf 15906480301))) (node (node (lf 15100813465) (lf 12214902838) (lf 15100813465) (lf 15100813465)) (node (lf 16711622825) (lf 112162400469046) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348821) (lf 8855446079352376918102) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798679) (lf 7674584207470803320854) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1384583) (lf 3260685) (lf 990895282852429856) (lf 1384583)) (node (lf 12550774955) (lf 1008901983103090734) (lf 12550774955) (lf 12550774955)) (node (lf 11953832472922519257092) (lf 7896125292435443646508) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332287299617) (lf 936838889090973732) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10805715085) (lf 3522875) (lf 7674737344151785357360) (lf 10805715085)) (node (lf 62125695672337) (lf 1080976068271767559) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510062301387) (lf 9371783757939645825076) (lf 121510062301387) (lf 121510062301387)) (node (lf 15638257833) (lf 6493974566855176880140) (lf 15638257833) (lf 15638257833))) (node (node (lf 14563942553) (lf 3285391) (lf 8560226107782356140102) (lf 14563942553)) (node (lf 31339772698647) (lf 1117019160351539302) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619411) (lf 1116994970223018042) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 6493974571253223391252) (lf 16040911023) (lf 16040911023))) (node (node (lf 29140078338083) (lf 1106004) (lf 29140078338083) (lf 29140078338083)) (node (lf 9224227824150620029098) (lf 126456320278586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930391) (lf 1130506869958737932) (lf 136904298930391) (lf 136904298930391)) (node (lf 66527500640313) (lf 8560117995003019984918) (lf 66527500640313) (lf 66527500640313)))))) (node (node (node (node (node (lf 155655) (lf 16712130793) (lf 7674701301061115166742) (lf 155655)) (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (node (lf 1548349) (lf 13690896460) (lf 1548349) (lf 1548349)) (node (lf 136904298930329) (lf 1130491476929937422) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 1646725) (lf 3244303) (lf 7969849211738563002400) (lf 1646725)) (node (lf 12550758563) (lf 819754097288069172) (lf 12550758563) (lf 12550758563)) (node (lf 13758963909) (lf 963864884029276204) (lf 13758963909) (lf 13758963909)) (node (lf 1585320401054597152) (lf 120957419937830) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 14027202705) (lf 3309887) (lf 990910677089189936) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 1144026464598868044) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 121510062301381) (lf 8265060178308352278580) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835915945) (lf 7969714092754625363980) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1270046982567772170) (lf 3359091) (lf 8191327260602071187536) (lf 1270046982567772170)) (node (lf 93696104703966975552176150) (lf 1144046255204073479) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 9371954898024021098554) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 7674566191972782178324) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1204363) (lf 2056411) (lf 1044956069896192022) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 16644104312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1564735) (lf 14362001492) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 1130525562193559572) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 11476770955) (lf 3162395) (lf 7674638258362913259556) (lf 11476770955)) (node (lf 130304812916909) (lf 1144013270459334708) (lf 130304812916909) (lf 130304812916909)) (node (lf 963880284776317062) (lf 8486484153190006341676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8302034753247350751392) (lf 855787289937690684) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 14161240211) (lf 3359055) (lf 990906279579484216) (lf 14161240211)) (node (lf 3959857203) (lf 117656670355540) (lf 3959857203) (lf 3959857203)) (node (lf 44535523106831) (lf 8855401024664405458996) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 990906276626694156) (lf 811083) (lf 811083))) (node (node (lf 10403094669) (lf 3473789) (lf 10403094669) (lf 10403094669)) (node (lf 9076653869361651826838) (lf 139649520484396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 9372062994310682837068) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 7010609506107596963860) (lf 974899) (lf 974899)))) (node (node (node (lf 1105927) (lf 17114587327) (lf 6493992592248802672672) (lf 1105927)) (node (lf 3825541159) (lf 918828891043889196) (lf 3825541159) (lf 3825541159)) (node (lf 140200551833775) (lf 136354072559706) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 1130517866014703642) (lf 1826911) (lf 1826911))) (node (node (lf 13758505101) (lf 3211559) (lf 7674638259462424887334) (lf 13758505101)) (node (lf 34637770743823) (lf 1080963975053443126) (lf 34637770743823) (lf 34637770743823)) (node (lf 14027399367) (lf 8486322024702932336686) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455))) (node (node (lf 10256777044238889312262) (lf 3293529) (lf 7969930291925018607676) (lf 10256777044238889312262)) (node (lf 33538930286629) (lf 1035945571099918422) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395921) (lf 1008906378532208694) (lf 53331750395921) (lf 53331750395921)) (node (lf 925805) (lf 7674593210272011567118) (lf 925805) (lf 925805))) (node (node (lf 990895282853200012) (lf 119855827861509) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 101717107974297) (lf 112162266251316) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 1144050653250650190) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040053) (lf 7674539171474529533974) (lf 2040053) (lf 2040053)))) (node (node (node (lf 335877) (lf 3514795) (lf 8560081971703559094304) (lf 335877)) (node (lf 15637815465) (lf 810743599364210734) (lf 15637815465) (lf 15637815465)) (node (lf 5033746499) (lf 810742496161595436) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612375) (lf 891800693793931296) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5435957263) (lf 3408183) (lf 8191327237512327004198) (lf 5435957263)) (node (lf 7010555477762724118670) (lf 1144016568994218042) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698504387) (lf 9150548926545760272430) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642343) (lf 6493893502061884063756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3825475609) (lf 3408231) (lf 1044956072580546622) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 1144034161180262490) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653896) (lf 9371981917422762115126) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584210991) (lf 999920073085534222) (lf 7584210991) (lf 7584210991))) (node (node (lf 2617548835) (lf 12483354682) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399003) (lf 123157516910646) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332425) (lf 9371954915616207143002) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130775) (lf 8191102048734865047574) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 548875) (lf 136905775456441) (lf 7674737329858134196246) (lf 548875)) (node (lf 12148056227) (lf 15033171975) (lf 12148056227) (lf 12148056227)) (node (lf 4094074925) (lf 126457528238156) (lf 4094074925) (lf 4094074925)) (node (lf 1117012018962432152) (lf 1130488178797658132) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1384601) (lf 3178773) (lf 990899680899006496) (lf 1384601)) (node (lf 33538393350187) (lf 918833288956182580) (lf 33538393350187) (lf 33538393350187)) (node (lf 56630151028807) (lf 1080958476085739564) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101321433) (lf 972874283179769904) (lf 15101321433) (lf 15101321433))) (node (node (lf 1812111379) (lf 3195205) (lf 7969840217733447778360) (lf 1812111379)) (node (lf 132503030849709) (lf 119855693643854) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510062301325) (lf 98961684283444) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016073) (lf 7305658327697637818380) (lf 16712016073) (lf 16712016073))) (node (node (lf 12550627475) (lf 3252619) (lf 8560289163674697580624) (lf 12550627475)) (node (lf 105015777091735) (lf 98967589650476) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369429) (lf 1035940071327039564) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192074449) (lf 8560009907512451268628) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1597587) (lf 3113020) (lf 7674566195271317061658) (lf 1597587)) (node (lf 100617059360931) (lf 17046757502) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672815) (lf 16107044948) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245066907) (lf 846759199962005526) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 13624270987) (lf 3178785) (lf 990893084097576996) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 918834388602028086) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646665) (lf 9371954890327439704108) (lf 1646665) (lf 1646665)) (node (lf 15906709701) (lf 936852083230507068) (lf 15906709701) (lf 15906709701))) (node (node (lf 46732801155093) (lf 3342673) (lf 8191327247407931654200) (lf 46732801155093)) (node (lf 12282405043) (lf 126452897726548) (lf 12282405043) (lf 12282405043)) (node (lf 100949364581849158054887438) (lf 8855419039062914973748) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1958125) (lf 6124994650483552600078) (lf 1958125) (lf 1958125))) (node (node (lf 14832328845) (lf 3383707) (lf 14832328845) (lf 14832328845)) (node (lf 66524279136309) (lf 112161863598126) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215151126) (lf 1008923970718318670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1666396739890462770) (lf 8191210134026410508308) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 581639) (lf 2089201) (lf 8560027928508030550048) (lf 581639)) (node (lf 7046766629) (lf 981879285692973100) (lf 7046766629) (lf 7046766629)) (node (lf 12819243169) (lf 136354475212896) (lf 12819243169) (lf 12819243169)) (node (lf 53332690001999) (lf 1130493677161185312) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 43433863553039) (lf 3326247) (lf 7674674288259443916838) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 1144014369970962486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564270277) (lf 8043699246124900122670) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 972891875365814352) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 963853893275631750) (lf 3440987) (lf 990910677894496316) (lf 963853893275631750)) (node (lf 11363464596172608782372) (lf 1144031962022789206) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 101553901350691461298487368) (lf 1116992771199762486) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 892973) (lf 990888684574605326) (lf 892973) (lf 892973))) (node (node (lf 158331889188880) (lf 11543830572) (lf 158331889188880) (lf 158331889188880)) (node (lf 16711622839) (lf 119858847760436) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 1144037459110920276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523817079) (lf 7010483406417541988374) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 598033) (lf 3227913) (lf 990893083829141536) (lf 598033)) (node (lf 3959791659) (lf 837765197128482862) (lf 3959791659) (lf 3959791659)) (node (lf 13624729795) (lf 8264952087519248678956) (lf 13624729795) (lf 13624729795)) (node (lf 139653010940122) (lf 972865487086747680) (lf 139653010940122) (lf 139653010940122))) (node (node (lf 3288604689) (lf 3277113) (lf 990893084902883376) (lf 3288604689)) (node (lf 8781505959783715618958) (lf 963882479369502796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388921869) (lf 8486511175887282241582) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642313) (lf 6051198665889813790732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805780631) (lf 3211625) (lf 990906280384790596) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 1080987064931844192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898621072) (lf 9371864826031473524794) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523735119) (lf 6789077440436839301140) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476967587) (lf 638981) (lf 11476967587) (lf 11476967587)) (node (lf 11584834534455804051498) (lf 139650191573046) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426865689) (lf 9371981940512506298464) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783927) (lf 8191147084731138834454) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1138821) (lf 136905641238745) (lf 8560181045397803286550) (lf 1138821)) (node (lf 6641602578041397330052) (lf 15435874311) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548475) (lf 688206) (lf 1548475) (lf 1548475)) (node (lf 52232909905947) (lf 846758100450377748) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1138699) (lf 3293461) (lf 7969930276531855818784) (lf 1138699)) (node (lf 33538124849165) (lf 98964972666932) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217785703672605851654) (lf 1080958476085788716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 882806688678707256) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10134659219) (lf 3342661) (lf 7969849224932702535736) (lf 10134659219)) (node (lf 11879686313) (lf 126452897726542) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898132676) (lf 1144013269854961716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579047833768) (lf 7231952416195958210572) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14698373275) (lf 3449251) (lf 14698373275) (lf 14698373275)) (node (lf 100617327796375) (lf 11543363628) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544182333624451366932) (lf 8486466156383682871372) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16175177905) (lf 6789194534027151147028) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 106501) (lf 1720444884563640414) (lf 6936768489915630878746) (lf 106501)) (node (lf 6715398561535624495238) (lf 810742499986800684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819325103) (lf 123159664394326) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 138003474464790) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1155085) (lf 3326241) (lf 8191201135623248773156) (lf 1155085)) (node (lf 8707709974640019669132) (lf 963870384741597238) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 810743596075876398) (lf 7047028807) (lf 7047028807)) (node (lf 15637979301) (lf 138003474776124) (lf 15637979301) (lf 15637979301))) (node (node (lf 12147925139) (lf 3490133) (lf 7674701321951836094524) (lf 12147925139)) (node (lf 12550856883) (lf 136348502523988) (lf 12550856883) (lf 12550856883)) (node (lf 44535523156041) (lf 9371954894725486215220) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056431) (lf 8191029986742780477454) (lf 2056431) (lf 2056431))) (node (node (lf 14832377997) (lf 3506559) (lf 14832377997) (lf 14832377997)) (node (lf 66524279119897) (lf 119858445107246) (lf 66524279119897) (lf 66524279119897)) (node (lf 119311441748119) (lf 1080983764853276750) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 7969930269934786052116) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1630343) (lf 1974497) (lf 8191102054232423186464) (lf 1630343)) (node (lf 11342766245) (lf 1035922479140667399) (lf 11342766245) (lf 11342766245)) (node (lf 1548465) (lf 139653412798566) (lf 1548465) (lf 1548465)) (node (lf 69825364451415) (lf 828750299010629664) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 783705509597364358) (lf 3178801) (lf 8560136018197622521894) (lf 783705509597364358)) (node (lf 105015240155303) (lf 102260219002885) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638143177) (lf 1035923578652573742) (lf 15638143177) (lf 15638143177)) (node (lf 128108608413863) (lf 1130525566220091472) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1253401) (lf 3318163) (lf 8191246185913173721150) (lf 1253401)) (node (lf 101716973740181) (lf 1008926172358901850) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298454544) (lf 8265123229802647207990) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177901) (lf 8191201123528620867598) (lf 16175177901) (lf 16175177901))) (node (node (lf 1297089471455625232) (lf 11678048302) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16711622837) (lf 136351522422836) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 8855419057754612645974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800679) (lf 8191075027137100775446) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 79791760605869320014184452) (lf 3178765) (lf 7231970441589584003104) (lf 79791760605869320014184452)) (node (lf 3959775243) (lf 963865986829303854) (lf 3959775243) (lf 3959775243)) (node (lf 1613893) (lf 9371783753541599313964) (lf 1613893) (lf 1613893)) (node (lf 53332690018385) (lf 1130525562998865952) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10805715087) (lf 3391803) (lf 7674701315354766327856) (lf 10805715087)) (node (lf 62125695688749) (lf 1008918475777507404) (lf 62125695688749) (lf 62125695688749)) (node (lf 12249124497688531386380) (lf 9371765743541136310324) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13282196226605859799080) (lf 6493947545257412608012) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 12416393365) (lf 3359083) (lf 999920076709412932) (lf 12416393365)) (node (lf 31339772796967) (lf 1144037459110920199) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107603027) (lf 1116994970222968890) (lf 6107603027) (lf 6107603027)) (node (lf 17114734831) (lf 7674539170375017906196) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013887651) (lf 688133) (lf 12013887651) (lf 12013887651)) (node (lf 11584834533905444192282) (lf 117660227125306) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103972048106303450790821912) (lf 720652912837263372) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9372063017957162926262) (lf 7969822184643240591382) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1138823) (lf 16711884985) (lf 8560226081394077073430) (lf 1138823)) (node (lf 56628540203047) (lf 16107233392) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058221) (lf 15435874382) (lf 12685058221) (lf 12685058221)) (node (lf 1558297154224275482) (lf 936830092997951508) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 5033271307) (lf 3227927) (lf 990910676015448096) (lf 5033271307)) (node (lf 97318390292645) (lf 1080962875541815348) (lf 97318390292645) (lf 97318390292645)) (node (lf 118210990497987) (lf 8855401020266358947884) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101304993) (lf 1130522266074546232) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403111059) (lf 3260743) (lf 7674737348549831868472) (lf 10403111059)) (node (lf 16174686353) (lf 136348502523982) (lf 16174686353) (lf 16174686353)) (node (lf 8707854107422429315212) (lf 1035926877187506228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 8560136003903971360780) (lf 892971) (lf 892971))) (node (node (lf 10805797013) (lf 3375485) (lf 10805797013) (lf 10805797013)) (node (lf 7010591510958326464662) (lf 123156845821996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721043) (lf 8486511192379956658252) (lf 52232775721043) (lf 52232775721043)) (node (lf 16174948529) (lf 7674674278363839266836) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 1155205) (lf 14093884494345342271550) (lf 8191210137324945391642) (lf 1155205)) (node (lf 8486322024707295297670) (lf 837764097616855084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114325167) (lf 139652339056726) (lf 17114325167) (lf 17114325167)) (node (lf 15101305051) (lf 1130504671874973722) (lf 15101305051) (lf 15101305051))) (node (node (lf 9887797121270329483268) (lf 3227941) (lf 990910676283883556) (lf 9887797121270329483268)) (node (lf 26941189349391) (lf 1008906381015384118) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973352521) (lf 8855247898978539700270) (lf 5973352521) (lf 5973352521)) (node (lf 134156258181284) (lf 936853182742134846) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 47832446984211) (lf 3490135) (lf 8191237177614407335996) (lf 47832446984211)) (node (lf 12550824083) (lf 981902372551442439) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 8265060179407863906358) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056363) (lf 7674566188674247294990) (lf 2056363) (lf 2056363))) (node (node (lf 14832607373) (lf 100064484048903) (lf 14832607373) (lf 14832607373)) (node (lf 94300641405253634983526424) (lf 136351119769646) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804250415303) (lf 1080987063388209230) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056403) (lf 990910675210141716) (lf 2056403) (lf 2056403)))) (node (node (node (lf 335879) (lf 3227907) (lf 7674638256163890004000) (lf 335879)) (node (lf 11879653541) (lf 1116987273641295879) (lf 11879653541) (lf 11879653541)) (node (lf 1450145) (lf 7895990184446622285868) (lf 1450145) (lf 1450145)) (node (lf 12913288357932668993614) (lf 855771896774901792) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 1187857) (lf 3309873) (lf 8191246172719034187814) (lf 1187857)) (node (lf 96218744414351) (lf 981886982274367546) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107553867) (lf 1008901980485746734) (lf 6107553867) (lf 6107553867)) (node (lf 1071984270166769830) (lf 1130525566756962392) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 5972893719) (lf 3473761) (lf 8191291221909447508030) (lf 5972893719)) (node (lf 134702591025317) (lf 1117012563281772634) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556881) (lf 8486511180285328752694) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 990900779202691086) (lf 1957999) (lf 1957999))) (node (node (lf 1319057) (lf 12214919222) (lf 1319057) (lf 1319057)) (node (lf 16711622809) (lf 12214452278) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882133) (lf 9371954913417183887446) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798647) (lf 8191093041535610290198) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1646727) (lf 3293453) (lf 8191201133424225517600) (lf 1646727)) (node (lf 11611234443) (lf 1080959577006932014) (lf 11611234443) (lf 11611234443)) (node (lf 11953868501719538221060) (lf 8043699245025388494892) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1585320401457315920) (lf 1130525563267301412) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11879456909) (lf 3309885) (lf 8560181059691454447664) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 1117004866700378188) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912724082829) (lf 918833285265195060) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 6936696424625011425292) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14564139161) (lf 3375473) (lf 8191327255104513048646) (lf 14564139161)) (node (lf 30239992635415) (lf 1117019160485757030) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151171) (lf 8265105217603160948794) (lf 5839151171) (lf 5839151171)) (node (lf 17114718383) (lf 6789122476433113088020) (lf 17114718383) (lf 17114718383))) (node (node (lf 88253503491431971867082756) (lf 14362386518) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224227824150620029082) (lf 131953878499386) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509721) (lf 1130517865075179532) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693419988264484952) (lf 7010609507207108591638) (lf 1693419988264484952) (lf 1693419988264484952)))))) (node (node (node (node (node (lf 286727) (lf 16712130777) (lf 990896381692985366) (lf 286727)) (node (lf 11342749859) (lf 14630838362) (lf 11342749859) (lf 11342749859)) (node (lf 33539064504365) (lf 117661435084876) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867454570696) (lf 846754801915494414) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 1253521) (lf 3260687) (lf 990896382364074016) (lf 1253521)) (node (lf 12550758539) (lf 837768490630152197) (lf 12550758539) (lf 12550758539)) (node (lf 918844288368394372) (lf 981879282807193644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212121) (lf 1130525563401519142) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 7674638256168252850316) (lf 3350935) (lf 999920075367235632) (lf 7674638256168252850316)) (node (lf 97318524526761) (lf 8926167118) (lf 97318524526761) (lf 97318524526761)) (node (lf 130306155323589) (lf 8486421107193269551156) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712081641) (lf 990879888347234316) (lf 16712081641) (lf 16712081641))) (node (node (lf 1270064574753816586) (lf 3391859) (lf 8560262142076933308496) (lf 1270064574753816586)) (node (lf 93696104730988573316399126) (lf 1144046255808168048) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569923) (lf 9372026955618059157562) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 7969714097152671875092) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 1335435) (lf 2056379) (lf 8560289131788860375062) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 17046683653) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638576148527) (lf 14630469716) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610379350171) (lf 1130531059751780372) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 13624254603) (lf 3195163) (lf 6936804524210208047140) (lf 13624254603)) (node (lf 130304007577741) (lf 837769595174993974) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035937878814244998) (lf 9371927868729675431980) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 843875) (lf 882808887701962812) (lf 843875) (lf 843875))) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 8191291218610912624696) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 117656804573268) (lf 3959873587) (lf 3959873587)) (node (lf 52232238784527) (lf 9371909858729212428340) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 990910674673270796) (lf 811051) (lf 811051))) (node (node (lf 12684845205) (lf 3506557) (lf 12684845205) (lf 12684845205)) (node (lf 9076653868811560468630) (lf 98967723868206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 123151745450062) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 7969840197942238478356) (lf 811091) (lf 811091)))) (node (node (node (lf 122887) (lf 9408965512754617893054) (lf 7010501426313609642016) (lf 122887)) (node (lf 7046766631) (lf 94566926106668) (lf 7046766631) (lf 7046766631)) (node (lf 1144019321196298414) (lf 139652607492186) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690034775) (lf 1130522264061280282) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 13758734477) (lf 3227943) (lf 990888686185218086) (lf 13758734477)) (node (lf 34637770711055) (lf 1080963975187660854) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270279) (lf 9150404811357684154414) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 1130525565414785092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 118209782161559) (lf 3342681) (lf 990906279847919676) (lf 118209782161559)) (node (lf 33538930286613) (lf 1080981567239487574) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843418129) (lf 1035927976699084854) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194637) (lf 990883187016384526) (lf 7584194637) (lf 7584194637))) (node (node (lf 990895282450497676) (lf 126452763508743) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 136901614297269) (lf 12080234548) (lf 136901614297269) (lf 136901614297269)) (node (lf 122609976533143) (lf 1080983764853276756) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 8191048005539336503318) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 598021) (lf 3383707) (lf 7010591498306157215776) (lf 598021)) (node (lf 15637881001) (lf 810743599498428462) (lf 15637881001) (lf 15637881001)) (node (lf 13356277955) (lf 810742496564248620) (lf 13356277955) (lf 13356277955)) (node (lf 1144037465621479638) (lf 1130512368859136032) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 2214731789) (lf 3424567) (lf 999920074696146982) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 112159112151116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698504331) (lf 8265123225404600696878) (lf 14698504331) (lf 14698504331)) (node (lf 62129454243913) (lf 6936615359831718608908) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5972959257) (lf 3424615) (lf 7969885260326791331908) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 1035951068523839584) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229187940496) (lf 9372026953419035902006) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523735143) (lf 1044956069359321102) (lf 8523735143) (lf 8523735143))) (node (node (lf 3422871587) (lf 13690830853) (lf 3422871587) (lf 3422871587)) (node (lf 34638576115739) (lf 126456051843126) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769429) (lf 9372026973210245202010) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 6789194535126662774806) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 286739) (lf 16712114409) (lf 7969885235038023893014) (lf 286739)) (node (lf 11611218085) (lf 15033491552) (lf 11611218085) (lf 11611218085)) (node (lf 1423171021246464044) (lf 131955086458956) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9150593986187843141784) (lf 720657310883774484) (lf 9150593986187843141784) (lf 9150593986187843141784))) (node (node (lf 1646745) (lf 3195157) (lf 7674737335355692335136) (lf 1646745)) (node (lf 33538393350181) (lf 918833285130780679) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687899719) (lf 1144008871808450604) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025179297) (lf 1130525564072607792) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 3422724115) (lf 3227973) (lf 990895284463042616) (lf 3422724115)) (node (lf 11879702697) (lf 119855827861582) (lf 11879702697) (lf 11879702697)) (node (lf 130306155323533) (lf 981883680853704756) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016041) (lf 7674638245168773726220) (lf 16712016041) (lf 16712016041))) (node (node (lf 14698111123) (lf 3375481) (lf 999920078051590232) (lf 14698111123)) (node (lf 101717107859607) (lf 100067101294636) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 1080976068271833164) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194321) (lf 7010501419716539875348) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 1597603) (lf 25502253116) (lf 7969714100451206758426) (lf 1597603)) (node (lf 127005338427555) (lf 783720902088310828) (lf 127005338427555) (lf 127005338427555)) (node (lf 1432179320012849198) (lf 16643981396) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 122610245001371) (lf 1130506870629826582) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 11476885643) (lf 3211553) (lf 7010609514903689986084) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 100064484245558) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 4899528773) (lf 9372026947921477763116) (lf 4899528773) (lf 4899528773)) (node (lf 15906709669) (lf 1130517868296405052) (lf 15906709669) (lf 15906709669))) (node (node (lf 10182836929063844724740) (lf 3375445) (lf 999920075904106552) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 131950321729620) (lf 12550840499) (lf 12550840499)) (node (lf 100949364644900102929465358) (lf 9371927873127721943092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056429) (lf 6936651389728249266190) (lf 2056429) (lf 2056429))) (node (node (lf 14832607387) (lf 3408255) (lf 14832607387) (lf 14832607387)) (node (lf 66524279136297) (lf 11677581358) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511405016791359471638) (lf 1080981565829988430) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023669) (lf 8560145015501272629268) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1171591) (lf 2089185) (lf 7010510433512864399392) (lf 1171591)) (node (lf 3825606697) (lf 981879285827190828) (lf 3825606697) (lf 3825606697)) (node (lf 1564849) (lf 139653010145376) (lf 1564849) (lf 1564849)) (node (lf 69825498701911) (lf 1130494776672829472) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 9961448974183116652550) (lf 3457325) (lf 990893084231794726) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 918836587491065914) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012101) (lf 8265060175009817395246) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 1130522267685158992) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7896026202252887867526) (lf 3490139) (lf 8191327249606954909756) (lf 7896026202252887867526)) (node (lf 11363464596172608782356) (lf 1144031961552699399) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 101553310987325458780586000) (lf 8265105215404137693238) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315497005) (lf 8191147080333092323342) (lf 7315497005) (lf 7315497005))) (node (node (lf 1297089471455625232) (lf 11677319173) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 136901614297257) (lf 123157382692916) (lf 136901614297257) (lf 136901614297257)) (node (lf 8191327264458147414166) (lf 1144046255204073556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147495) (lf 7674566193072293806102) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 335897) (lf 3260681) (lf 8191183119025716002848) (lf 335897)) (node (lf 3154468899) (lf 918829990421299246) (lf 3154468899) (lf 3154468899)) (node (lf 14161600707) (lf 9371756731943835041836) (lf 14161600707) (lf 14161600707)) (node (lf 139653010940118) (lf 1130522264463933472) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 5436088337) (lf 3309881) (lf 8191183127821809025072) (lf 5436088337)) (node (lf 8781505959233624260750) (lf 963882479503720524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 8855446057362144362542) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 990873291277369356) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12416393367) (lf 3260777) (lf 8560226106682844512324) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 1117015861816655968) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8855446076609772716176) (lf 981886979388588090) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523735087) (lf 7674521155976508391444) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013838499) (lf 1089614) (lf 12013838499) (lf 12013838499)) (node (lf 11584834534455804051482) (lf 112162668904506) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769417) (lf 9372026976508780085344) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 8560081966206000955414) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1204357) (lf 136905641238713) (lf 7969930271034297679894) (lf 1204357)) (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (node (lf 103916399665325) (lf 14362001486) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909840411) (lf 1130506870495608852) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1006739467) (lf 3326229) (lf 990906277968871456) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 981883683739484212) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 8043744281021662281772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305049) (lf 1130512370469748792) (lf 15101305049) (lf 15101305049))) (node (node (lf 10403094675) (lf 3162439) (lf 990896383974686776) (lf 10403094675)) (node (lf 11879686289) (lf 131950321729614) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 963869282075836468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 7010609501709550452748) (lf 909421) (lf 909421))) (node (node (lf 120409073868947) (lf 3473785) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 11543412780) (lf 105015642742935) (lf 105015642742935)) (node (lf 1531270608053633044) (lf 8855401037858544992332) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16175145169) (lf 7674638249566820237332) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 172037) (lf 1720444884563640382) (lf 7674638252865355120666) (lf 172037)) (node (lf 8486285992611741450374) (lf 819749699107340332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114325179) (lf 126458199326806) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 1130525562327777302) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 9887652990688889487364) (lf 3522851) (lf 8191210142822503530532) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 963870384875814966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416069) (lf 8043591159733843034158) (lf 5436416069) (lf 5436416069)) (node (lf 15906414757) (lf 999902478013808700) (lf 15906414757) (lf 15906414757))) (node (node (lf 12147957909) (lf 3408215) (lf 7969849227131725791292) (lf 12147957909)) (node (lf 12282388643) (lf 139646903238740) (lf 12282388643) (lf 12282388643)) (node (lf 53331750412365) (lf 9372026952319524274228) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958091) (lf 6493947546356924235790) (lf 1958091) (lf 1958091))) (node (node (lf 14832607393) (lf 3539327) (lf 14832607393) (lf 14832607393)) (node (lf 11511025036863824265240) (lf 123156980039726) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610110881991) (lf 1117012562409111630) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 990906277163565076) (lf 2056439) (lf 2056439)))) (node (node (node (lf 57349) (lf 139654621692128) (lf 8560036935707285307424) (lf 57349)) (node (lf 11879653543) (lf 1080958477495304236) (lf 11879653543) (lf 11879653543)) (node (lf 1548449) (lf 136355548954736) (lf 1548449) (lf 1548449)) (node (lf 69825364451407) (lf 1130504672277626912) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 79174434898054) (lf 3211569) (lf 7674701309857208188966) (lf 79174434898054)) (node (lf 97318524477583) (lf 102263507550266) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 1116988373153202222) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 1130531063778312272) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1677910037) (lf 3375457) (lf 8560181067388035842110) (lf 1677910037)) (node (lf 99517816152213) (lf 1035947770123173978) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 8486484158687564480566) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941709) (lf 990896381156114446) (lf 1941709) (lf 1941709))) (node (node (lf 1297089471455625232) (lf 12080685108) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 136901614280873) (lf 139650057355316) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076798001593970114710) (lf 9371927891819419615318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 8560009908611962896406) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1187975) (lf 3195149) (lf 7674692299359418548256) (lf 1187975)) (node (lf 11745468587) (lf 981880385204600878) (lf 11745468587) (lf 11745468587)) (node (lf 46734412128323) (lf 918828887218683948) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690018337) (lf 1130531060557086752) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11879456911) (lf 3440955) (lf 990896383437815856) (lf 11879456911)) (node (lf 62125695688721) (lf 1035940073407561804) (lf 62125695688721) (lf 62125695688721)) (node (lf 12249124496039062568972) (lf 837768491972378676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175145191) (lf 7674539165976971395084) (lf 16175145191) (lf 16175145191))) (node (node (lf 14563877013) (lf 3391851) (lf 990906280519008326) (lf 14563877013)) (node (lf 34638441930791) (lf 1144037459715145824) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933443) (lf 1144016568389845050) (lf 5704933443) (lf 5704933443)) (node (lf 16175194287) (lf 6051252713483388846100) (lf 16175194287) (lf 16175194287))) (node (node (lf 801734203301724323) (lf 1089620) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 103916399648923) (lf 119859250413626) (lf 103916399648923) (lf 103916399648923)) (node (lf 103972048137830297584074776) (lf 1130491476795719692) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2039929) (lf 990893083158052886) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1204359) (lf 136904835801273) (lf 990910675344359446) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 16643981317) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548469) (lf 16107044942) (lf 1548469) (lf 1548469)) (node (lf 1558297154224209946) (lf 1130517865612050452) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1812062219) (lf 3277079) (lf 8191327234213792120864) (lf 1812062219)) (node (lf 95119232770189) (lf 1116991672560844852) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007083520195) (lf 9150548925446248644652) (lf 127007083520195) (lf 127007083520195)) (node (lf 15101272273) (lf 120958627897400) (lf 15101272273) (lf 15101272273))) (node (node (lf 12013723795) (lf 3293511) (lf 8191246182614638837816) (lf 12013723795)) (node (lf 8855234388183685070992) (lf 139646433083397) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8707854109071898083468) (lf 1080962874132299828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 7969876222341210996748) (lf 909411) (lf 909411))) (node (node (lf 10805797005) (lf 3391869) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651925158) (lf 126455380754476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 8855446073854818779212) (lf 48934106587207) (lf 48934106587207)) (node (lf 8892402629997261095088) (lf 7969822183543728963604) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1220741) (lf 17114783967) (lf 990906277566218266) (lf 1220741)) (node (lf 1384489) (lf 918828887084204037) (lf 1384489) (lf 1384489)) (node (lf 105015911309487) (lf 123159932829786) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 846761398985261082) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758472331) (lf 3260709) (lf 999920074561929252) (lf 13758472331)) (node (lf 34637904994343) (lf 1008906381149601846) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047094345) (lf 819750794927980590) (lf 7047094345) (lf 7047094345)) (node (lf 129757942939812) (lf 972881979761164350) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 10256632912558071889926) (lf 3211609) (lf 8560172059089269456956) (lf 10256632912558071889926)) (node (lf 6863008549520194945170) (lf 981902375571374166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 8855355989767643299894) (lf 62127843434513) (lf 62127843434513)) (node (lf 1663147) (lf 8191075022739054264334) (lf 1663147) (lf 1663147))) (node (node (lf 846764701211852940) (lf 112159246352389) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11511308765289750265880) (lf 139649654702126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441649815) (lf 1144037459110920270) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 8191327227616722354196) (lf 2056371) (lf 2056371)))) (node (node (node (lf 598023) (lf 3260675) (lf 7969786161343779700768) (lf 598023)) (node (lf 12416524453) (lf 1144008872278605868) (lf 12416524453) (lf 12416524453)) (node (lf 855787295642878112) (lf 8264925065921484406828) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 123710025195735) (lf 1130507970812559392) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1140973581) (lf 3326257) (lf 990906278371524646) (lf 1140973581)) (node (lf 105015105904783) (lf 1080966174076698682) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758980291) (lf 1080959575597416494) (lf 13758980291) (lf 13758980291)) (node (lf 1108013067185733798) (lf 138003609256030) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 2214797333) (lf 3490145) (lf 990910678028714046) (lf 2214797333)) (node (lf 134702591025301) (lf 1117012563415990362) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579089) (lf 8855446061760190873654) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211047) (lf 990906276760911886) (lf 7584211047) (lf 7584211047))) (node (node (lf 15100813457) (lf 12482723845) (lf 15100813457) (lf 15100813457)) (node (lf 9150418326558640242840) (lf 12214501430) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 66526963769431) (lf 9372026971011221946454) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 7305658333195195957270) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1187973) (lf 3326221) (lf 7231979448788838760480) (lf 1187973)) (node (lf 11745452195) (lf 1116988374025961518) (lf 11745452195) (lf 11745452195)) (node (lf 11953868503918561476612) (lf 8265060173910305767468) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457315872) (lf 846767996055027750) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 14026940557) (lf 3162431) (lf 7969930285327948841008) (lf 14026940557)) (node (lf 11216124826914795126824) (lf 1117004866834595916) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121509793849541) (lf 918833285667848244) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789404873) (lf 7010483400919983849484) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269787) (lf 3408241) (lf 999920076843630662) (lf 1269787)) (node (lf 34638307581975) (lf 1144040758115811430) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586627) (lf 8265123232001670463546) (lf 6107586627) (lf 6107586627)) (node (lf 1974385) (lf 7010483405318030360596) (lf 1974385) (lf 1974385))) (node (node (lf 10773096719422698307588) (lf 14362402902) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9224227824150619963546) (lf 136351925076026) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043081) (lf 972854491970469900) (lf 136903762043081) (lf 136903762043081)) (node (lf 1693419988264484920) (lf 7305757412386998288406) (lf 1693419988264484920) (lf 1693419988264484920)))))))
set_option maxRecDepth 524288 in
private def p36577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75a97fc10b02814bee41192fb1b634bfc32386490c9636c297fd2ff1b7e194c6ee52ff8caa195c6d652fb904a208c97d8de525fb36cc32c8dd0a5f720944118dab1b73375c3268db89b57193c3288daaa5f305c40a55221839a21de9108876a5ef158c04948e7932a239a4c4c99513121eb24a0c98d12814bd6456888193322202979c1cf12824bc64c688b091f325a447c493b8fb616ac49d86c8a5df266c43b52ed82f604040494a338816102451952eb8206024a974c8771336226a973c4750b214b96497859290df21bc098897b1125489e03a922712854b86970886ca5c72504970c98d125522f64c688bca5bf05f404952dd863a0c6c04952db861a4b663bb82eaa5af49f48d052d58b0211bc25252d3874e0e7c08e816f02994b4612481fca59f18dc3a085890b0e09f4966c279006106860d081af210d4b2e19e833b24bd4b26214895e8ad715ac4a44939932a24e2963c105012523ee48488fa92d3260c4b4523d885248f24d5c9ab11e64b1641b92c38f4a0fb2960c9590cfd4afe8e9899ca57b1e1417882e6a5770c9c398872f0e5a46941f6817f084a18e43dc8846a57315ec323861aa56f26844ac52b5882a065494852b3832a472a492c99d135a2492958c41525214abe3ea876710694ab624886c8a4b3252c92c52ab81ee035a954c5c7074d4a9e41383350866100a952c4cf01254a8e413919b0802467419d833d24c54a860c288ad114b2664452529f91664a769138074a337209c39f8285050e466a94dc8b111d726344755241866a4902477c95511dd4a662bd85ac92f31d8441a472b92f21caa930c8270f820cec19e92610c714a5e413863d032a18d4319873f0f82100a431c863133d4a5629c8786a5271d2c926486790ce26744155291904e0a0421a83fea51f0a043a0528da4be1d02925c94b24964962945c8270502110c3be83fb0f76211a943c75b250d4a2613d841b250f031c159524ba4962522942c9ad1291496630f861d0e424962941c827050e0664200528192b21a0293fc76d1075257e3ec8838929726ac4d7886710c626744a5927e90cb21944af527f8c3e49f638d8828a4f704740a952798ec21f6441a49778e9a25da93bc5db0b5949d61d482f108bd49ce3a6860b905e20d2303c607011e182a2eac74b24dd173e2ea87b90b9d49c63b787d9085a20da937c829248649b63ea8767106d1b3635386cc905f490c417526b84b6095435e497590ce25d439551a38f6a0cd48d191df04b61af24a7c865129d49a63a592678cae20a44ce8867129226ac8df52659342252a931c4e724c31394018525f89c6137c018525d816211c40928030a4b7259c4d852598f4620d292bc7d70cb220d292ac9a51247260c49152538f0a49464cf89a112fd493e3ad91faa49b26ac925c867133a20a2924c761106d491e3ac91faa48b0bd43c35243a46a26aa918c3a10f82175a4b3c99512cd24ee4b48983127520f641e92310591490639c873508660fea91fc0c7056948f619383eca4771c743948787057a14ba91cc271064e0fd291bc949246b26b44ce48d39306234a919c27108560b3441e923191a6260c4d9522f846a1dec11c522d822a04e2915c053046a1dec8ef5229877e01d4476922792f621ba368c3390f8604841d0436f88ce129a16cc0530da20b6411b436586ca1ed41b7522582be043409781d12447223c910c99b115d062e2c086328313062c0048188a43f039c0e64119823604643e1521d865e0fea90dc14b0fe6053290cc32d0741465e3f89196a42f13142b452158f761f042e652118b6216e43e15095a42242442589094a427484c82c825320c9484e127825120e1484625984bd211d483e01f8175012547b636a84c923d9483636b8740a41707ac10a92098f920da28ffc05523fd481e20583f0a40b420425a908aa40747ec3a088250335480612b8255055d47fe23684a4a3fb07c414451fb904e09ec3a051f982fa13548fb51ed80a647b28fbc05304b2024a8fac24f076d47ce3178740a3e309dc3ad91ef89c21d028f6c239005e12a28f5c4c50ad947a634687970add479e02a84c9012547964228f8aa3c7208c3f487c2a3c306740d0836c9177266c45d51dd80a647728efc25500a607ac11c42d585aa00328eec2390032024a006c05304ae08ea000c00d0006000403a849310d2245e4cc89168aaf155c04951db87b60f7404951d989a6024a418d1d91062267443388f3130a0fb439387aca3b31c6438e87ad07da475e4c4899511ed47562c088250c72139425351d3935a23ca8e8c3270fb20fd48e7d1b7106d15ae4d689568acb1594045856aa39b14dc26c84f4a333466431c51cb904e09ec20983fea3930cbc1b651c78bb619f28e2c89d131a22128e1c7f30f85470641284e10c6d46fe3b684dd106a1e8c30d51bd87aa0da28ddd19f12ad46ce241803091eb1d34206882a87e346cc433899d07e223d443189af237320ec38b882aa36f26bc8dac9a111e946ce47989ab07de1e9441c51b1864a0fb28d7c5370cf90fc61f8871d105546b6413841507f546ae2678714a35325244a5886710c626744d791a790521c5c41a49778ede09ac41b872b135e26844bb51a5864e0fca8d1c335067608e28d0c5750c35467e4d689aaa33b18dc3e08400a33718dc8ccc5870b1200c28cbc77b04661b828cac7ed108d) (ReplayFast.packedGroup 6 0x65420a92a2926b24d44d3539183d61af29bbc46709494d6e9af853726b6269a1f7c82b257e0fba8d0c7d126ee17748d08489129a4e4436c539f8296174a9cec25b04694e6e08e921aa733499430d5397a3464e563fe939392c2263a9c8c9310dc61ff2242c757090a1aea9c7c987135d4e3605480d4a717218c4c85389823a4e1e0b7814aa70b05f4308538384f610029c0c2670e294b0696b92c0a6ff1064200537d8e720ffa9bdc5e725ae2644400537990d6232c10f53778af617748d085ab127225329bac8dd10d54dce14083faa6e302a406d430390d62374181536fa66248e29b6c21306cd4dae91b882aa6d31d34415536784a609144c652d7a4ca218c96b536590b6220a9b1c0a901ad4d86188830f01254d7e3a58828a6bb179c33e535b90ca19f29acc4db0c354d5e31d8630a68f137430d5335862e0c5404953318b224ca648a894ca64b04740a553158bce1ff2989c86b11ba0c12983c5cf0b9a16140a552ff8cbe160431852d38bbe1ff2968c2650e294b3e07b80d8a55b119c254523f90b2217a91dc5dd0ff948e626d91a091f34cc447c5233806a4c52905c825259d47a63b8923aa3ab013c9ab493b8d4e24ea8e8d33525a546664129198a37f010490551a38fb64ab28cec76f246526b626891e8933701548ea4999904e46724cac657237d264e21491d0931b1a9c9a3498b80924bfa4c2c6a7260d260e3aa932893031d54992497b866a4c4a4b9c03925a125c602991a292df1d6c91f4963884e48e2097c037025d1b2635386c883ff00e40ff4201807208020fec03903f911fe01d847e88f700ec23d447d807611f205dc035017502de01a80b6817300d405c40bd806a02f20a1c049028505060248140828b01240a2413f809204fa067c047019d034602380d081a7011c069422180960882111c04b0445087e025821e844f012c1134133806e04ca101c039040508960258224826300dc0984495809a125224bc04d092d124e02684928937013424d4499809a1262365c6a70d9521c64d6887092c326b44b1401392f6004a488c97b122123264bd88c8917f25ec45f487b92f621ea48ec97b12dd236e4bd88da910f25ec443491b92f6247242ec98d10b9243e4c6890e918f2634463489d931a2272448c98d112124264c6891a83d324240f448e39212238a468c90911a124f64b0893c926b258449a472b93061caa4aac983130124c64ca899291c326544704915932a24c2483c907122925464838972928f241c4a3492d920e24b2490c907124124364aa8970920b255448248fd92aa23f246ec95511b9232e4aa88ca91832554460485b9336216a47fc99b1219229e4cd88a690b3266442c48c39332254245bc99911fd21ce4cc88c28f5b262c3d64871930a1eb20f4c8b703d101d6439807490d721c403a486990d601d242fc86900e9004e42f801290c32184009485d90ba004a42dc85b00254d0e02a9342a683013c9a052f980a24be2955c04f25554a263ad9288a5ab015496a52db84ee4b6a90dc05124350b6612b82d8a4570954915522f80a648ba916c03f24590dbe02a836ea4f7014493d52578eda495a0c5c82503154876413921ca3db096c8f6423580a608d211bc053046d08e60298238847b014c11e44a980aa12a2253c055094d129602a84a48957015425548479046211a8cac823232908ee029823a8c6b209431a4633904a18ca201c827080518e641286388c6320943184637904a18da06dc04f01b50536028814c829f01440a7415380a2054a0a8c05102a1036602780d881ab013c06a40d7809e035a064c03d019104e601f8138829701440a5421580820852243c043090d0fee41383fa87fb209c1fe43ff904e0ffa200c82708014d160279344a61b1d4498653198eaa4c6242cc85900254d5e06a80ab26ab02b43a0535380ea04bc447886aa6a312a423787c2a69f0a1c14287c3269b160c2c28030a69711c427480250b154d260e481c3014603229a3c7670d954d1607c9340a68711b42535341815a035a168c2d1059e0e7a99fc04f00a60ba299bd337267b01542e7533b89b214dc297533984f6106c0cf82b2a66f1f942e785d108de129a302c4c7099a11ca301c6030c0945567ac915d0a4a455299ac05100a60e9a999c3d506c94cc651b8a2f084e28f2996c6a70ed61f7499648f994a628dc5178a3d0d4e1dac3ee821d04e223e2997c271256f10ac993499fa56e267a996c21d0d954cae01e8041080a4ca45198a89081a28f2994c319056d4c9e3b789aaa45305849145325863209ec15848cf9306233a91ac4dd234146c613891b0935720ac91a89aa924f260c49353238caa20d2479c03f007a005c00a81c9037e189c0cd486790ce23ca990c21705cd4c7e19f87c2a63b09c421383eca62f00fc0209316a63700fc020832f08320db298cc03d00820c3413b82b0a62f0f5420f836491f31b2c47c83eca3af475c3d65303a60601d298ac075260602f2989c3cd08660e7a988c7730db525264a489ad12ae19f2987c335073d4c363e287070d754c2e3259272a61322cc0ea53078ece1b22436c98d10da01d2970d2e100e926860b780929133266444c46058c0a024a4c3c9a1130e1eb251ac409081628d2437c86f00e94c160e792f1a5e22272447c99b111d31ce2048c7298eb31bc2048c74a6074bbc43553019162)) (q (ReplayFast.packedGroup 6 0x7faa67c5c70949533644d888f0261532e25386f70ad11b4e3699085097241fc259908108ce12b424386d3210a12e483f84bd2106141484354c98402531e11194c590e622e2a61c8c1112953061bd81e5044552fe038806700be226442c814303ca0dc411c904ea55b1be495654af812e52baa5ed2ef11051b4e36984ad297a420ca5f907f097612bc84590810956530404394c30d3e15b2a61c55b0dfa181aa60c087298152fe36994bd2106021c25694bf29831a7c2b354bf890652faa3ac12f28ea0502a5fc4ad0da64ddc90294bd210605c47e681771efe042c0be906700e201b4039848709d6142477f86b5208e0d24097889310f622fc05c800b040152f625684b1096e42049bb907e8da7021c25685fd0da6159c84184b1096e420483f94bb88ce121a369d4bb20fe166c0b88fcd02ee3dfc085817d20ce01c403984ad0da6420c25884bf2102422c1b786d50d6a413c823837b03ca0d240a1820111822282369d4bb20fe17f40bb8f7f02fa05c4043808d095a13e428385090ada3bfc3cb92050b6616f4233836f0da61dcc36d81f1297e0e84a5e8235059e416aa5fc1f100f2020404687b50d7a52fc11a8339065a00c413e8214a97f01e4040808d04ee0a0c10a8333006152f60f890671cbe0e843e182350d721f2413b904706920a445c654bb8bfa021c25684bb096e422c84194b98f2e15b2a5bc06d00e60a4c17e54b3812e01b4a57c0d1295e220aa58c8190e2952b65db8baf0ca22efa454c111030e050444e88a88da712b472f856d0ace1d4c3a0878d0ee6129c902453580e201b42568e5f096214d425e84bf21024214845805506de119c25286d30b3616cc2df85b71f9a42242938f3b0d621f0ca5694b3296240aaa5ad4af113552ce021807100da02a409180d50062021c07b80f3066207bc82d8eff208e0a4405d8879113a262c09c8f7ea95b397c2589081097a42142568467094a16cc25f908b06de1b4c35887c30b7e3f342cd86cf0daa0154021807100e60ae4a59902b0152048c01881e304fe52b417388cb01ee09944508093131605dc7bf54b38962420425e9085095a119c25285bf1f9a166c038806d296304440a094ab11363bfca57d2ef017152b625684b1097e4204845836f0d8a1b54110904ea957028407980d6a58b467c8e992c4a9531e843d494a7906e46dc1f654a5a4a620a2a51c7e7073d252e325894aa9430564a468111110a22740a04e0581de039470252a580864a92a4fc0a10191527632093b0a93716042e853c78caa4f1a83cd14f228a19e483c54998e2e20daa4bc871131d52561938830a9273ae433a8eaea923044409f50a584860904852548f81c6038482e548d813e03422a9c0ef01ca3ce2112c243044915362a6806d0aa5522e9c5882ca9134d342e854878faa49b492d8984a90b1eec3e085d0a55b130c9565483926226c2a40c043007a1462a3fc7d9284d519e19a9466a8fb1224298547b8ae6164aa3cc16d02a151de0979475911e226aa39c8e1069d51c619187dca8df0cd41d0546d849a4a72a35c33508660ff2a34c33508820ff2a33c43f0502100a27bc4db09ed17d694e85f4a8cb1f3441c45f5928617d2a31d34f07f550a619a843f2851518611983a6a8bf04740a6545d8f461c8430d545b86460e0aa14c28128524dcaa2cc9b5134e515e41d8717105151563e69426907b1dbc41e5453866a10cc1fd545186462622a27c5750f9a4ea2a26c3c328970cb49045449881246c2a23c76f1075511620993d0a8871f3c4c45441866e08daa1fc71d07e550f613b82b2a87709dc17554398f921f0aa1bc2770e8150d607380bca867082411b540d8e965032a18c5750c3950be109836c9a27342429b8d12a85b1064a04542b865e4d3c90e5429835e100a1fbc3f70f854db63e4936ca84f20a49218838a84b4d3c20054238fde1f0aa10c7c90d754e963e293a4a83f1c9430d541d8dc64cb29f2c77d27c9506e3a68828a83310d4a0254178fde1b826f8c7d90fa637c2a0ac5dd0b59504e2ee8590a35346a492c541182d6052aa07c2130d7950363a68c80a817496c99647dd8d4e1f744c45409865e0ff24a5c94b1071501e14383fe8a2314443a0540585024edaa01c93110015006063875b04ee0c2415953ff8e3220a29fec15324f6047c1fe53fb90e2267294fd29f03994fe62048bd2a7ef02440468610a7eb1f4c9bd52778ae649da8dec7c723794fce39f82b2a7e305c40a853ef84b208ea9f6c3f90e814fae38f8834a7d30cbc1b4537da6fa211a9c1c41b27054f9e0b6814aa7cb10f442353e384264f863ac86c2a7bf021c30853dd886e4f029edd35f246e48e29ecc19525454f5e27093b0a7ab06549e753d384da0c941f953d184f60fea9e7c4e10c7e18da9e6c32f0f854f2e2ed882d133e19fa1a1c915126226242c9834310014f2625f825325c34b842a853c78f9a1c6a9e2c86310514f0e05580daa78309ec9db53bf84120aba9dec57527514d5e2709356a74b1f8c9d253bb8fae176c9dcd3ad0cfd4ede208921ca76b11ac24353b3886a4dca9d8c75b018e146a38dd1a90c361c6c3908829248620d29d4d2d72352186c4d793a8a75f1d0c41453ad92b2255c431919f234d4eae8cf861b27531c8441a53a78dc6122436c53a58df24e4636c86df0e5a1dec935939104694e8e0f78214a743) (q (ReplayFast.packedGroup 6 0x20d2a71c19529c316049e7540f8eb2503aa15c8272855205608f81211017205440587c2a9bb03840e654db869207f2a6bc121023e1f0a445c9211115535613f822f29971dec173420382e2080a28fc72d0e6e146228bc51f0e62145aa5fc33b050a1002a5bc12f076e52d64778894a96705bc12c838f07bd52c644c813ea82f181c308808d282e1c52a52c03501d6217a367c6cf094d527e399873f0a3550de1ad8138a55b1f2436152059242228a840c04d0092404a45cc779108d16f62de88b8a0ff0234307504f820a15ba823c0870c1d40ae286856e9f9b03fc2b6400f827e003c10f49ad935a04c27bfc63f27ad3cee39687370a353bfe3ad9436935b241c44b497382f6183a37dc091011215b2369c81f0e29180e3a294a48a6b12d44364507865a528a1d2c7f10ef608cc36d439d8e621cfc15741e387a2117a065c3a50f760e72008c4ad0022416c0658105210612c425b908120fe119c24384eb0022416c0658105210612dc83f80fd1dfe03dc79d80970a6a52ca065c01120b612b4065907f097612dc84590830f3615b406594b120fd032e008905b0da6010c0659083096212fc840908b04ca479a065c0430022416c36984ad019609948f38093210212b4a6590850da653440278f3b0d16422429489f28197010c008905b2996421436984ad240a0154049825d03c6141c06541e3895a52ea008c6fb210212c484180111dfe12bc83f850901fe078ca659085135a25cc37d90810962420c0088eff095e41fc28480ff03c600f4a6590850da612b424386090c1a008c387860292e71bec84084b12106004477f84af20fe03fc0f194cb210a1b4c256897300a24a9438780bc92e712b4a65908500223bfc0f186fb210212bc83f84b1210614244b986d3017925ce40593b50bad1bee37d84ad12e6420c25b836f20fd25ce36994cb210a12b405e80111dfe078ca65881921091bee0088eff03c600f4a6590850da612b437d860d255a1c1483f91e7096e03fc84146fb80223bfc0f186d50d9e1b4ca659085007a16dc4b986fb23cd25ce844904f05e203fc07990831e760bb41608527175d16f64398220845303cca4f41e3895a422c90284bf0976420c83f850929750046a6590850da612b472f80b50022411c02081e31efe25cc8459205097e12ec02a908320fe119c24386b909d6141425285bd0b661f0c0f78fcd1e7608a401880a903813f360368097296a532c84280710b3616fc4c58fcc92e7004482389730d6a41fa4b9d4cb210a2064a6590850da612b4a5886108ac7048c3e14229804a007c07c80d501264ddc1b7877b045216f436d4363821604c20f1c5630022411c05a94cb210a1b4c2568e5f03c641fc25d84af096e422c840908312e640ac09c836306ae0d843e181c50b66419e34a8608a0571acc08c4973901616f430641e38022411ca6590850da612b472f81e320e60d8409c86b50d72481408c85bd26ed078e2b18011208e02d436984ad080a078c833835b0272071401684870d6a141484584bf2105078e2b1902b013201b414980b710fa237443c88eb0022411c369807100e652dc18282b903c60f041df834106e248b409c8fcd00560dec82782550469158e008904705e21b4c08b8139034e0d6c22f41e38dda1ad4845401192e63dfc148806d297e078c148801112e63dfc2b1825b209e07940398879117a07faa5fc0b7013240ac0d490868ac700fc36984ad0126014c82781e50ac525ce0f180110522532c84286d300e201b425689730016003c0f280b7209e21e4029825b11224a94097907f069252c4833881f0c2125ce0f180110522532c84286d3095a25cc1a4906704ce207c30894b120fe158c95254b1a996421425b94d7210525ce038806d00e607f4460889510fa04bc00480b68ac701b4039804f1e76025ca6d42038b7e05320f1d205211612ec83f8467097e420c0fc94cb210a1b4c25684870eae032e35e87c5017b1a7c308401183f2532c84286d3095a00448459205097e12ec841907f08ce121c3ab855d0d7a1f143084011817a41fc25b908301f23cec04b94dd00223dfc05e907f096e420c07c8f3b095e42040448291299642143698073095a079482786d50196080c1a49067103e18442b187148197025c03694d8802302f483f84b7210603e479d8097052201b4a6c8089017a41fc25b908301f23cec008800f02120a443698973068204e2008c097095e4204148806d00e602dc43c8875117a07fc10181e3002207941a0904f0daa1b4c2568139245a00b47e684a90b3652fa05ec29100da01cc25680cb0016025c79d80f9210612c48408467090e13ac0ff88bd10f202f22a6c39107121f0a065c0890522532c842806d00e612b406584eb017621e443f88bd125a07fc0f2904f29aa19cc2ae9083096214d42a690810efe1b54a5840cb895a121c2339081019612c479d80f92105537e1ca87c2a9bb0a44036807329b707fca6cc8bd10f202da065c2f1016a032c08394cb210a5354a6bc695210d5356a6590850da612b4a68c8190c21532e25c907f0966420423384bd2106130484584ad210e1414a688f3b01f2532aa68c4b920fe12f484190870a0a130484584b920fe12cc8408467095a1ad482384bd210601cc25394cb0d8a1b5407f8105209e3bfc82d81e505825342a69c10d026153461488221298a) (ReplayFast.packedGroup 6 0x124ab39c7ef0dbd5086a108214ace307940ff566f8f8a1af29aac28305c64d52b36c053006208c40a5566b81f24d8ab34c25302d221b2b33c7550f3d599607b938c90ef21dc90f56638e5a1ce415748db91b622cab30c7e50bad582e07f960aa3b309948ec565f816202bc3a0565d89d6577ab2dc10504ca1e6c18f5659820615bab2bc5092bbd59561988030ab23119cac8565381f2159ab28c7530e81593e8cc8197006159363a584db09e14bae0b692eaa79b209c9e6564b85a6592607b91d4ac8f136427856458bce20043d18590ac8749443c35641898a129a823cc3d1846194c62342ed8116411a172c2ed0e720b92b1fc77d0ef23352b1ec6a70ebe25d2b1dc6f9074958e660d8663182d58763f3961cac6f26dc41d56358c6a18dc2c0866eac671df421e828108ba0baab18c32f082246f2b17c33508665112b16c20b03ed58ae19a9372ac5303d49b156278b021994318562586264b62b11c3c3243158863da83a0ac3f1f6c2ee9396ac3b0f341d040c18e8a5392059c0c104fa02ca8c2c27113253d8e7b191850a4a45f2b0dc7730f3d533608594ccac3312dc23185232b890d8e0ab8362ac2f486cacf87c2ac2b171c0a6561382de0e340a55611928617dab07d2ef2bad58363a886bcac1714240645571aae21bca2b1c1250ac5582604b80df0171581e3ab86bc853f0a7c3a055d588c65752b02c5232ba9580e01d84b72539528604f80e102b252844548649260958062638092ab67027cad955bb82b256eaaffc4eb2bad57f64908074abf704740df55f98efe1592afbc0f901ad201e408880729ad57d604c80eb2606576215bc89511de0f02156c2ad0e660adaaf9c09700da4bbc44780b908f204c2af8d205092d53de0158235046e0ce4a7b55ef8daa08e2af6c6d50992129aaf5c4c5094957a6aab8214abcf05f440f84d50c19579626484a4a96352c40e655e3ab8e04baaf0c0f501ad50e61969438abbf119c2618486abbb14242b355db899a1822aecc0eb09de02e2aebc099017157562588492a60b05649828140aba7099c04955d182b6094cae7c13f077e562647788a0a99b055ca669588ab9b025c06f80d0ab97535c0a655c9839a4a6c1df55c7911e22bc0e655c58b52124aae1c1150299479e13091e6ab8328b45148092ab7f1344350860e8a6b013429a48e981d223a2adec1ef067d0d7600a801d01250d4e1ae83530f8523a60b0824f05260d1c1df94b711d20024ab754b5a96a04caaddc049253d0d7e289848686ab04e41aa835f0f85029e0af94d2814b02940538740ab7316ec45555b78a4e0342aa7c2552a9d56d645881ccab67149406855b1811202440648029090d21be01b886eab5f025c27780ba915705c4a2f487b807a03ec04942db915621ec05c42d385a60b6c3a055ad8b4e050227ec0ff09fa029c06455ab821a0d2409755a989921b549a155a782e216ec0a655a590d6568e47783b6ab4305640889305027d567e2e181210299567608e92f8ab3709040f28200ab3303b4a8955978ada159c3a9851ca6ef130c9bb51d9820a4762acac2d7046e009c06a5593807612e494e559189961414243558f813e033a1ddc165077525262ba8948ab1b0d1c0b0812eab17055cac4c10b027d561e079957cab0b010401e82b4ab07039c04c80b6ab0305dc308557f8d3640aaabec0a101a955ee0be84c70c2155e6ab788aeaaef037c94e54b1a96222b2abac159028155ce07693128c3b191c2bd861caae32434435556fa5de02da815c0ff205555b60b39375a6ea0bf2ab5c0ff0acd55a632c8c1aaacf26c493652fd906636c497e543f934a26744aa91d3287e1e0aab2c4d30f36558e082856caac3064c0c78030aabf1d843e68836a81f1f24a075227a44e17caaaec86b11de47d2aadc91b128555660f9833eaaaf1d6435d555582e216fc263860c8b9717142e587c2aaa707544579551911e04baa6fd21b29be052a916c16b2459553e0f58214aa9b0cec14283faa73b1b849ce86d8aa971b0c13086baaa931d5c24186c2aa8f1d6c15a41998332501aaa2c80910261f0aaa1c79d08bd55060ca863f254546ee2f387cd237619faa9fcbaf0ca22edaa9ec90d112954ee270863b0c6949863e09260aa731cfc142828723314ea62ba8657275154de3ec8836a9cf539c4c7553589c218c2a99c88711554b062f392c0aa63263c400552f8fce0e82a96c7d70af61c6a8d1c6a72345466e0b6814c8c5b1f04311862d2336100aa95d2370c4154a64149237268d25264a493468ad715ac9ae5527905254969c587fcaa470c8c3ef8870aa431b243fe84890bb21732a8fc665108d4e5e3b186a70dca4e5aa8ec16f02a1546e4b0899caa3326944aa8782a4c318e42739260aa2f16042e653238fae4c8aa8ac62d2545544e4369300aa231f24109841d06cd4d5e32f818a91af197c9ab4301816e235c180550f81d20bf405b88d7a5de235aa86c8370e460fb22c6c8e1126226241a7858d1001542e3f786d8aa130cd41fd5507a76a121c23385ccaa0b0c8c43855038df22082a80c49124ae19644d989270a5553fe9b59346a9fb256c33e54fb84da0fb2a7cc6e305e21e12a7bc7f10f8553d60f58234a9e7084c3ac82aea9e3467c41b54ef866604d41b454ed826e4cd2a75c7b9104153a63f383c72431539e8cf8834a9cb102441551bba376)))) (q (q (ReplayFast.packedGroup 6 0x5e563e296c6a9d71ecca75537f865e4dfabc9c4bf10d95e4637184750d755e3e3f186d8af1b05842c9578b8f6a1eec41057898d4a070c2ec9754af0f136439557858ee21caabc1d2850e8a5c8c26e83e92c795e0629c915aaeff148c364577d8dc60e92bbdc05300aa1b82464c21f1192227aba0c1e72e8259d2b81c75f2e0552563e99494aef3024411b5777aee6268c41657238aea5c8abb9c7d32ee55dd63a584db09e95dce191858caee307ac11b46cb8ebe1b943e786caaedf1faca8b576d866a1104a22576b8c7a06549ab4e9f86463a7a97ad2f5039d5da63ab86baa8ef51dc09f5767821a04baaa9c10d02be554abb2c0370076165a495c92b121e11eabb1c6e50f9e1ffabb0c7570d7d5d7e3e486c0aebb1104a84575b8ec61e12b99c6a72e654c7e016802f263d5d6629c9646aeaf139c2729655006208241b357558252164aba9c0c7293e4a1aba8c013113d3a7e74f858cae9f1a9c3b4872aae9b46fc1b2574b8b021f0aba4c76912e95d1e01784832d8d5d1619c8030ae871fc436f54138ae6504ab9cc7632e715d06439821eae7f08cc1cf573d89de3edab9dd18309de3c9a91dc7d12475241648288a0ae7314e43c15737891214b2b9ac0e7247d5cce3ed8988ae4b4f8cb92954904f2577c9ce5731842e0ea41cf572f8d4e1f3cb66572d8dc6503ab95c5dd0b255ca608b8138ae4f52ac91681c0ae4b5524b7b572389ba1882b90c7310e7e0ad2280c2772dee1d6c13b93e304261402b7bc75927c65bdcb8b5691ad22158c3a0828303355c7e020803d05595c763be844523295c6e10b86da89db13b43c35715a55a5c5435e571988d65c52a0ac7d128295c5e9f1940f2e2b133c2435713805a066ab88c563033550be3e4942eae1f0ab40d28364a3df1d4c8f754518fa65142b86d5df0d7d5c2e3f79310ae1303f40645707834a0ad2274c74f0e5511a623484e8ae0b190406381c8a52b1d8c94a57038dca1e12b80c28107fd5bfea9c926108015bf631986350f821cfc20056fb8dc646ce3e491b2adf315d426d8620adef11a43a056f58e5a1cdc28a56f38eca1e12b78c6f92ddf1f8c36d5349839203f49a456ed8eae47ba8d9c7570d7646cc35e56eb841a00c2b15c43f2c555ba62348486adcf01d4496854eadcb18f49ab53a58f8a1be49d296e38d7a1b0426184670eae121ab70c7d10bba2002ab8c4bf2ae15b7e0bb8138adbb0154251803092fb096411b496192c225f2b6dd36305c95b660b8814ca99708cca6554618fe2518288dd12b1f42163c88d56d78aea1882b6ad5df0d761324aa5447188e2162a955c2e725560bba90ad21525f2175ab69c7150d79552eaa587150d755b46b638091099e5b3a935d26b046d5b3e10a86bcaa13542439c9194ad9b15d44c356cb8d7a46ac36156c9aa72498420151b3841a46cab63c6c32a9608529ccd3230af619549cc89aea77f09e49df56c584665a941d3839f005a05bc0a656c384661fc41d2839f0dc60ea43ff54f98ef60b9ca7c86daad831b8c3c256bf84fe08b40fb52d5874a465c26492d523fe18dab5ec723106d498e3e0833324c618e2b5dc63d2d735accab086330c6a1624b5bc4e700615ad611881f6ad67161c2728630ad631384063875b0a3911be017846f2d25157619793828aaf15742ab56af89ca139cab08031026a070ab55d6ab0f8218c2b56c365073a0ab40d28636ad5718d431887b30b0e0d9c1049560ad531d5413d82aea57b1dec1d282330dc64af2b53c2770eaa1d02b52d1972bca0e92b51c63d27b1235e2c088d691a323444d452f7905e20da2b0c56125ed5a86a7292bf289153ee192840729f55a7e184831919bd5a761d687d30ffd505e26a9416a84b209ca125463904e518a9f6c82727d95a4639d9690ad1f1d14b4755f382be57ca1aac17506a953fe32494fea96f0584a5b53978fb64e5a9a7c827269d4d4602a9350a39f1f648e7554988465522b34c4c12cd1528608894a0a60b0444982569b8f9a182aa6ec16529b954063b69500aa2b188ca8a54a98e3e52a29b7c57526dd489601b9224a37f09548df56938ef25a4aa9bc7612a6d59fe3f5967ea5d7014497555ab82c256aaad9c0e52b6556de07295b6ab5b0574ad655af81ca56baacac0f72b295a660af8130a95f037ca5754db8496536a369c2670da507a635581e8acf305c4b3c55bf82f656fa059c4e301655a5e0b595c2abdf096caf7435f899a0d7aa1bc175286d1b3e26486ce8a0f0f1c28351a38ed2468aa67c4c5299d523e072948e8aa703c42a953678faa4d9aa06c745281950062109400931b1f544c6498b82ae262a4c2c7d5130925ee3f3897aa9eb0954a7a48b98fd222e29f1c7c927c55a562629342a45707ac915436f89860dba8e7c429239e48f2b49c7e927395a462b180b103355a3e9269536acab0cccb2a4effa4be4b2c0c684008a033bfc28082b0a59b031c270920b0a3a1d040c7819309064b32b46c30d28795a2e47d89a9105955263e4821312de552413e827900620ccc09a836cad13138431f8634ad0f577c36c56858e2e1c74a535511865a0f0ca8856838fe21b82b40c4d50c2159fe3bc88b90b8e1b82954d19704664aa26e4d32d1b914b7e13192deacfb1dec36e567b84ba0852b3cc5c1029d59deb038486aceb12f4078885eaab7168433a96752ab617cab3ac5a10a46) (ReplayFast.packedGroup 6 0x1d8c13687cf0dca58f43c185210d9149d62b985dd0fa23ac44c452378b021994a8f88b9109a1cdc3ae9627305260b491ac1a318961d144148c4b0e8a26944d1895512623124900c6e52ec649d43c24de186221fb46f0841f2c465eaca2651b18c7e5ac28d0c40b26d1378619687ed0cca60f4a8f88b9083e0f0c39687390e6e0e7cb13982903525d341b2920128650c4621d83109b7710248d843119b760c4433488b89b7b0c949fd94e49b7721341888dbb117124de13b830929950c464268311084230fc49b8c4b0e8a20a44ce8bb717f209c460d97f3189136ee322859b187e312c3a28829133a4a14b1c493784ee1df418498472876253ca5589a7275e0aca479d23728610c463f6884d2b8610ec18891a111e622e432287791b7a1d1449b85751052268c4ce92852fbe48d430d85dd0fa234443928342926f1d143fb86071afe328c6738dd11a52539420582f50ae617743e883251346262475884551d1923ce21d884d0fda23ccbcf87452fce085c49b8dbb064a34a468886531a4536ee6f085751052268c4ce9443250a36ea49bc8f30e8a24dabcfc8f330921d1441489a5133a25a494286cb1b7736ec6ec51a188760c44334971c9b7b378c6de8ddb09ba468249bc93707525b3c4c8886325ae53946944dbbaf3e36eab67d6e12ec63762479cd831a660c944794937873e032c190813b11e61d146f0857525ae20a449b89a3288650546ec4de19afe328c6e88de108164da4af0d7a9134523ce6f185751956360c6f5840b26d2510c4d14311862223cc42687ed2bc2312c3a28c3f0aea20a4b6989a3133a0ea41cf8bb70642510c6548d8108165b3ab69c7451052268c498976318915b460e181c90146066ab67d1d304e20fb461f8c1b2f063122b48c2152da25b4a479c217109a23ccaf0c8b918961d14af0559584ae5652af0c829133a4a14c2248f398961d1441489a512d2613a188d5c30fda208c3be971d30960c4422d845908a623cc17382e50e660a0c13f804f29564d34af083a70f6a0ce4b488355037d57869168149033606fa188d5c330961fdc426971d0efa1fb41cf80cb0f6a0cdc028922d2cfe051c188845505ce0b94399828301ae022c04487152d9d0c46af0845d061e0c4447980932da21ccc95582ef015252ac0df55e185ce0b9422f82832bc1612e4268233042e6124c23894f134e20a43a687451955612665198491a52546c47a55c3b0960f0c196841f0fda10ec1cf974d026e570cb11584b87860cb420f87ed08760e7cba68135026e588c411984b0f926134b0b872d2329613e62586cb189161163229845187d613641187c906ce585c10688b924d5612e21d87ed2c46208c9f285c3287161266f186cb1bc1611eb8e8645308b48d460d5839b072341254dca9b1a0a34d493098438e9660aac20c195270560fe6c98d9f1b12587c6ce583d8cca5c72ba2c3372e8960eea5582b2ab0b1cfc27284e72b0a00c2c1ccd330a723442c1bc7eb0f8560d663f8cad0e965152c19cb7716e600c2c18c043007e446ab75d7152dd560bebf38d82b05b18c40d78638b0571914a1358298b02199431c58278e7e18dac12c041007e0db2c11c7f70c0e32646448cab0bba14e48ac58218fee181c89b91350bba376c29c8dacb03f1df4a8fc7eb2a3d60763b792f6b037269c9af5819aee6268ab43c7732d0d605e3f79424b02b05fcb7c56878dee5a1c35d581399464ea464458118cae48d2c07c98924ca507ac06c6552779602e3b78836b01326748cf955eb00f1fc4988580584aa08daab4d5691869334e3b78cd2b0071d843a292f6a9e353c44ce580191ee60023d6d4a90f5a262447d980193625432b97d26d2e5e26baa54c72729515ffeb618c4899a71db466951b1ad1646c2a27cc4f289e30fabfecc4f187e195c60d528f8eee4a3a6c2cd7f1b0a5ff432b8d70affb35fca278d848177025c06f80baad4f1ddcb5357fb899a1842bfcc7b30bad5fde2e885cf0b06129abfac0c703895fce35384dd2e915fc65b98b5316225fbe3e693a8afdb1b9469857eb89125f52bf4c19528595f9e6be8d712c3e36028f8c8230efa47c2bf2c58d13455f8e37b879eafc318fc6388abf157a4b32bb6cca32eda35fabefc6451ba258e691a9638a9030214021803d00fe565ca4057dd842e1b2abedd61f1a6151de085815728ed0df61be8988afb35b749ce57d792d21b2a2b5c53d0c9215acbe7537388864dcaa82c7d32a090f161968137078a0da2beac7790db1525e3e8949724755d46ba88140afa7191445c57158086010436156ebadd65c52be8c7eb0b995f3e3249234af9b2454498880310021b8c3d192e70d755f2e15681b906c95cae2c493cea93b156ca4e50758ae65caa77ecefd20ee13bc83a57c98c765f1e270851aaf8b268c48a8590af8705d409c57c1832a0a049bf549d89c25272bdfc6a70ed2137439557bd8dee0e92a21c6a728855eee2ee97b9a4765edebc8859091c720b447189a8af6b1fcc9a7412780aa4d342e58126af67564c45957b1abbe1aeabd7c7c324c70cc493157adacaa1f0abd5c1372b855ea62b99732af4f1c9c3d483ecaf4b1b8c3e357a38a661a92bd0c5fb0fca526ab5fc3372d7e08b40f687372555168e2d18988af3f194c91a579d845e53e23e3c7e70f8e0f1c410579b807a00fc0e05799897e544abcbc14d0741)) (q (ReplayFast.packedGroup 6 0x24c45b38d5d11721de43f4866524ea353a5b3c2ff0dca1d7c91d86c90ffa353c24485d90cca5dba418c7f70c0e1a9c75f85dd1bb10fae3fb83eb16ce215c5b48b6b1b0a1f4c65585751062102469a93a91a2132ae3fb88570fa632aa699d2c9301e26c438f89889957107c2ba986719560c64b8f8d331d82190c69cc0c70426260a699d85713122ddc4d1935f2a923682655d81319592dae5b487d31afe3794c338ca308422dac69483ad08126004752977296d70c642108b6b105226748cf88370ede339c5b6c27729e52dae5a98b550e9655246cd4b69864e36125b3c3eb0fa6213469c8db316d22d9c2ba8831081234cc3a2882913462674a21928530c634c25b4c5751b061d1441489a3133a2624a2192850e4a3604be9861a96cf1f4c2ba986716d61d1441489a3133a2624a2192851d82618c3218ca916ce2da4aa44b6b8aea32ac5b589a3133a510c94298631bd52dae5b58b6d26be55246cf58198bba3afa6d9cd391afe378c3a29867194636cc2108d29075a1024a728ea5303136cec338ca31bc62d4c5aa8db32a92366c32185652f01619e136840b23424afc1f64d39864e2fe21f5c2ff1aaa34e41f598659ac21f349d48d4487d715d417f884d1abe1d1441489a3133a4a14c318d5d07d6510ac31c575117219149a38c1a87d70bfc6a287a9250a13743b1972307d625d2c30c26d09d31364274585f8ae6177475f8988a36f46dc1fa585dab3a175ac2dc72307e9616610e86cab0af261c4c489af13465262c2ac9312f520dccb70585391ea5416a82899cb0a31db441a584f8f9a25e2991c7612645603e41a89b1301e26baa4bc573292d5eee2b997bab09b0c941a85791926224542cc97910ff95ee6438892f131e5ee2c24c17f0c7116562ee8573122a24c4c248594b0970c943e694a788561dbc13894a6b0935e4491d52e58ae6177443892e4b08f26244a6861aa653164c994861ab08b0cb41e1839eac4f547c39b9626ae635cc4bb1583b8ee213644ba574988425d22bc2c4dd2f0960be18982e4afcf0cd4bd5c41527650c46978814485ff0bfc21982ff06225f9c2128c4f0f9a10e4bd557ff8e720acabf3c2ff084a0c4462787cd08722edc5fc876f106e26bc43191a12a222e726e8c63f2a690bfe6e8946905fd5f6e3b7969aaf3f1d4435d544f8eaa0ac288ac22d073d0bfe188944f0f9a1fdc17f91152f3e30d42b985dd17f25f9c21584eb176e5f6c3538c492f7a215abf9c7c12e8a139431c57eb8eda36b2bf3c57317f22f3c605842b064a2edca008b9d2342268c498944324765df462457df934624542c9579f86223744a2787f705fe181c88a8c350ae617741e1841f17f210ac5db979f0c7e302c9af89a3122a164c094944caf3f4534bcf8856a22b1fdc17f8607289e1f346e89115186a15cc2ee8ebf22be18fcbed5499a93220a2bedcc0b179e4d7c1a189a2af572fe45db8bcf2d4210241929684a22b0c4417f87f70c0e513c3e68dd106e20d0420f83c3186a15cc2ee8ebf226e445442b979f176e1dbc41b89b1122a24c44c4923b04a6164c08794b6af3f2094189845f03ba2fe42058b9d2d4e4d0496d574dadba5ade2418472ac7317b41da8800a06b5accb5b863085ff3744a348dd10fe61604a27882517f250e45e78409105a26944d1899d12d21fdc3e68409064a467c8e9950d08562edc4988a0f14161fcc2c08c1b0eda20d4322979f0c7e302c3a584d914120bfc1d492370b1a0e2435397fe85ff306c3e68325233e474ca86842b176e24c450587f306e25d3417f833706723124b6e91969413064c273863885ff2edc1928a0d14121a9ca2196390b1a15dc2bc827304ea09b41f483b310b221845ce88d511961084184821f08be1b2c0d182ff20695d3660d87cd2d860e7c62482170d9658e4625826904da1ddc5ce875908425d32bcfc581031618c4b5c81932d7d5e5e11692aaaedb1d54159574d86120acca55943aae930c643aa92db04ee60eab1cc6a72e91570e96683192af71ce494346cd8ece1b3295bc40b04da1d3495b544f8622313a93ed26510c649f4b6b4dd186225ff4a278311862251a46e85509ac56553411b5469832a474620a946a9ba30c4422087ed109a55ec19a84152c5651a4aa69509248205fc0c691d10c8a570c11b96390e8a20a44d1899d29964a14a188dd0ac73378c6ed943129962532ae1c08d07925e5aabdc31108820cd41f087ed288a213420a924128a651ac9d9954d2a121ccc143817f031a1914abd8c4b0e8a20a44d2899d12aa4a14a188bb72b862d4c6d9976d0ee20bd4b6e96c10db1570eb6983a9073e085cc24557b8fda0f0cb11839f028e6132aaec779117249d632294caa46f1744abd85d69bc30c9413883f28a43093caae431188760c446f092370a421fb4210884d24ea1de445c86452b86360c6be87452996268c41455c398961d1461a94cb134653945e754cb8fa217742b98939126216ac9d3923aa4eb2134c17884d18961d1461a927513465394bed8d10a4eb1fdc3038bcf08120c9493a543384ee4ebe3be830905d652ac3ac82b28a430c446f092370fda213429088b90c8a312c3a28bf9275e268c49c8931186a15cc2ee87d1247616ac37197ea8a43213462587452fce4ebc4d289a3133a25a44aa8bcf064a14842b9973318914ebea7291a118d914866d68c991bb2) (q (ReplayFast.packedGroup 6 0x25c641886130fee25c442b4dadadf2302a6c2d4010eae5d1c6ae97150ef63606bbd803092e3074c20a93b30f761ed4140875106261ddc6c082e72d0e25c26c0c1d3082a553414083130eee4cfc14088270ea65fc477f928e9aff20c40e98411065e0ff40bf94190fa6358693e8bb7135e357a0cbc33d032e0ff26aec7572e2a5a44ba3807b0061334e2168bb6906330fc0e984152a9a0bfcbf4819523960ffc1fe92910e661ce439f87b50f761f04b6393d52bbe4e7419081d323961f4c4188d35195a37b41d688f5081a1a9cbf248318f8218e432281d3067a1eec3da91cb0fa620c46ae8cd299db0de48974ce38dee1dcc3a8939d19c64c425b3c7510dee2d9a671d4f52e1932a6a3989a2953718442e94a5194a232a4a0e91b290631ed4b8a832103a6472c3e98a9b075a338c2168d5f10623582671cce319da15cc3538d4e953732e42168a9a9ac360d44d8840d2ee5357e216980a99a7334c41a4d5dad8e577c2c082ff136226bc49888631a0a0eb4b4e97cd0dc6176435e85d3042a02340a54d05a6be34126aac195304e0ffa6a7c5dd2f7135161848b6c9a7b135cc244d118d76577c9c84cab816a13d264cc581284532261d68429064e1f34c0094a92ee52dd621483270c6218dc322817f236e20e25b3d7b10db916b637287d312ce24c436583770ffd0c0e2b9984f136224e449885ac84fb13643c193a70a55074e17f827d17f20c0c0e98b671aaa21346af87451052267494298631aba5e0c6a241d1802607425b3c27d17f22d9c0e98303064e30fc62585750e8a20a44d1899d0fba4a14c318c4896cf21340e94b41934626744c49285283d16b63e985dd2dc20de42d641d386060bfc5b398651aa90746459806983a201a40e9430385fe2f941818b4116e931c64d18931134a25a46ec8ddb0d960ddcb674b75909a30d42b98b75134624e449898552dc231241bc88b90c8a50525bacc4b16d71d14414430396820bfc1818d4f1ac210ac6618b6b133a467c92b8d4496e30844a104b6ba3424d7c63894011a790c0e3fb8b410c0e10a46ee88570852109c678831306062da68d0935f195a50046d043038efe17742b9842916ea2dc421383270fa626944d188cf127224c44c496e124761c9c38c8e8d06f20ec41d783ad0dc616bc69a940f0ea212d43e48cad06061af420580e903f20a6a5a0c2ff16d2607ca8f884d0eba1de45a08d5f198635743a286e51052180c4d282bf2fad2d062138cef19da1d1441489a5134625a44988b4096d30bfc5f28b678852313a5a0d76306ee1b2a55fc27f2f3926de33288b884fb09f45fc43eb8ec25a3a13ec7f707d62d0442b8b670fa62afcc33827d136e181c5b58b6926be268c4ce919f30be3774bf5883696d31fdc3038c8916d218fc6c985730bba3afcc2b4b698fee181c8af8b690bba364a5b5c7f70c0e3264c0c8caa936f1fdc5a08857157e2d9c13e877330ce1f4c41289b706322dac9af899d233e474c6bf88372a1a1db466984090a0234426bfcb670fa62d043fb8857157e619c13e8773136e0bfc21083192e3e1fbcbbd88252e9233c46dd97251a6933ce138983a96d732245b5863f19e626748cf88370eda3622679c82d08121bdca078d0496d71dcc3f7977b16d532266d0863f19e526de65689b726be26748cf88370eda32224dbc581136d2da63b996b127ae2da49bb879700a61b72679cb7716d236825b5cc0b16d3108418c971f0eaa1dcc41292cc936f20946568c7f19124f3c8f7876d02fe09a44c9427d8fa626dc418827d1bda2da46ec427d8fa6619c4db883119560c64210827d0c7e2dac3a5935f24de268cbd48ddc84fb1f4cc3389b7106232ac3fb860722be09f42ee874b24de3772655ccad19322da62b99856936f3124c338581136e0c6421087d3104a0bfc5b4863f16d61d2c9af926f134a25a46558cf11b764cb4b968d3499571ddcb538277073a477c1734b6b9b4249b493789b32d0a25a42048d0529e6503c13b86e3265a333a5b4cb6b0e9649bc62749b7995a32a42ea8b6884fb09f46d08d9324da15cc655427d8632108494389b704fa09e42b885890b0e510cab3983299575ccc4d84b6b8b022da42108319181626deb8f8755104a4f5c6e893cf250e1e3c322817f04d20fd447d89b725922ddc9664b69904a32b46548c7f0ece49b49e789af02fe46d44c9896304d2317c3bb91ee96832d9c55f884d104a0bfcc338b9d08422dac45c87790fd21914332977b16d218fc2b28c4b0e8a20a44d289a312aa532c5a08d931b5a608494a840905e2348c280972496d31fdc45c86650c0e457c5b485dd0aca376c6c997811b592daec338b9d08421f4c5b58831195618fc6798d9d1bb24d7c2b993fa99e733cc3a286e50ebe20a4a4b8603134a268c178896912624cb4b4e8ce316da348a679cd9f1bb657849af4cab8fee181c89c915f081217746ed8dd91a461d14372875f1052180c4d282f112d253cc996827719c52dae21085812a3e1994b1387370eba48d431c4b698fd21de4bbd882509c21d6ca4092cc96cf0bfc5f24abf85fe0c9c1928cf30f4a1fdc5b38d6110ae2afc6ae877316d220a44ce919f106e1db46a24b69904a1d0c3a5874d2fc234f255fc2ff24de2afc3a58d3c957f0bfc55f8abd24da26bc43191a12a9231c25b3c2ff064e1e944268d5f0e8a20a44d289a312d2) (ReplayFast.packedGroup 6 0xbfe17f81d317c931fe1d6945a96d31d445b3c7c92dd529eeaef969294f35a1497b49778aea367a4b8c99d0e46474c91e48438c5e4fb23d4c27112c91dae3bd950a8c2f1dcc3f786f70db1074e42181d3086e313c3b5884303a610d43e984251b6615d46cf861706424e0a30bc5751ac24ef46cf8617173a1ea44bb8bb68ed71dac4b881d3108610dc627884303a610d421b87d3084a0fac6774971987e1dac421841503a610d421b87d3032a4f54270863f29c65a24a5f87c10f7216242c389991aba191494198330e72357c4d88c351262532c91d8c4b0dca31223b5c843082a074c21a84370fa6112c227845119461dac6cd8de516d2339a3b5c7d303a6109417f8195297e29e46d08cf126be26944d188e712621dac69a83ad06460e04b70821d1bba25c46f6476b99e236840ca82ff065e15749bf87c9195a09a439c836729ea2d9c6f686a70ed613a46df4a79803a0654a5f87d303a6109417f8a7b14f20eb46cf857318fe357c4d889af11ce218c1c0935f043a364c4b88d9c98ff333c3a5953f284d29e63e981d3084a29e46af89af10c63414a0d935f1e7631fa53cc195197229e49bf401d832a5e6c9518c71038a007403b855d019129ee0ca87d303a610941909841080229e46af89af10c6506c9af8c7e94f329ec53c8ccf308654e2651cce3244a37946738ca31abe1d349265225832a44e6270863f2c6931c60ca979b03864a8c00f8c709abb29ec53c93a119cd074635486ab03a239c2528c0bf2365259643383ec90871fdc4218607244a15d489c8bf9064e074c52887d3084a2594a4a84091aba190c62587451052268c4c48ed90bba30d26aec4212469210e6ae87eb244a15d489c8bf9064e074c21e8823084a0bfca4a840912ca312c3a2882913461f744218a0b141e2f3cb928c48a46b113c06382ad04262f3a912ca51187d44e64268d5c9e77084cbe54e9f875e59d26cfd8570e321c7ca7888289abb294462787d3187e5ff49de4cef9bde33bc5b48d9e94a329440e9842505fe1fdc6ae84211d3e10f45fc8f3b18961d1489c91e3a81e084cb8b93e3099e00bc2c384672d264e0496891b7af965ab289ccbb72d422f3a6bfc581281e5c5c9f184cf0036008c01784e51afe466279dc1d3087a109431f96b10086312c3a28a0f176e5a84aa48bce9d8355ec9664e9f94a23a363fb88569bb31de43f4971a9b0b054c93d972a94a329442108d5c96d34d7c9218d5e94a321346ae83190eaa29440e982ff088e09dc15781f917f20c9c6c28b691a6a268c1d684091b5b23841a64d85979e32262048c889abb074c212896597f225945ce4d319cda489483a4cd38f92353a62fc63f2fe929460e9842505fe2fe41939867173a20944268319088e1ddc2804965864e619a1bed6dd0dc1074e17f8be503a610541be48318fa60eb474f44698e5a34c21bec83103a60df4a2287bb109a4f048e584691172211c396875d12ca4ce46c2845e92cb0bc462596d30c060eb4bf6446983a60df49e08831288a1eec426896514a2553419e91cb0322317c17f87c10f6a1fdc3348cd30eb25b546ae84691b593576aa586bb011e13549cf4cd383a6511442687b504f655343fb896f0eb601046698d5d1b5b21049234d8587525b4c6254d5d9dfe13fc03e954a99a74a2418b875b018e213466987371a633cec28e84cb0ad9334e13d896f0082031c9449445067a4f04aa6924f08ba3bfc0e48c7180f204e262fc27b05fe1de4b49866905fe1fdcbec85b7010601040408a9912de0f7c1d68643306129460e9837d106209ec9d7496583a64acc1bec1d306fa25941ff873910620ff43dd88470c8a0c8462f8dd90fa650344148d850aea2d021bec1d31062294462f86431bb20df494592910c8a05fca0688291346267494294311a52328c1d68cd3081a1e9cbb94c5f9bb20df40e987f718e225943ab954d07fe0ff439c82870f6a1eec19e8d5c92cb05fc6ec837d106236142ba927d12ca317c62587451052268c4ce928528625b5c322872511725144c2c8d3098bf15d465c8c5f11ea614c4ce8725250a5b5a6c2ca51187d31c66ec837d03a6553441887f726e64a443da87bb067a06446c24a519bb20df40e9954d10620bfc0ca929107fe0ff439987390f6a1f04a8f93d50aca5b1c9bb9693307e4d7c6389823304210345e7437d83a650b40bf8dd906fa2944a068829133a4a146d64a5183a65fa461f437d83a65fa4a16817f0f9237641979825031a4874143873f0e6620c4a0c954d0fa60bfc74685751d8249f44b28991227249ec1be81a927d20ea4b7087ff16865bea1bec1d3065e506441887d305fe1fdc8db91e3047a2944a0d89a318e20df28dbc58b0046120c23791b30a2a134caa55139865e60943f58a0f28553b060e99419176d3a36c128b551946378c67391b305ea1d946f5c6e30c05376e131920e98e3268c638985518913766426883086fb3b04803837d21b13606043831e9abb5c54ba38d5c9aff577cc2e95068c4349942ba86210e4a5b32671c3192511334e20688f51d6654124b8c7ef19c520c6627883112e235fc3fb88570ea21f4c0e98dd90f6a0c843dd968719a65cbc6244d7f8fee35fc42b4d5d9b0235726bfc7531062184cbf889711afe1f4c0e984152a9a37646d987b5067a472c1ff9747050e283c0184dd9882a0ff46d9c17f1ac1))))) (q (q (q (ReplayFast.packedGroup 6 0x293c64885e72f9a5e443fe83a902521b8ca778a51038d2a3e00e80cd262236b45cb45d588521752545ca7908124c44533cc6b1b5a319a2eacda7249a10a441b876d190d0b266cf8571284e20a4322899d0c72467c8e982c884371fec33f867d01de12fc94741739b3e15c45ba86310e3a60aa066ccb914f2102400e8ddd08521f4c0b983f5043603343a594270ca22f1a10dc759281e1f2437197150ffa1ffc95185e707523cec18c8b30819b1f4c214817307ea1d6465c8a7908124c4400e821b0c7e33fc6848a8b151e179c18c87fd10021b8c1d883af0baa32c43b782711abe26d44328cfd0ca219f406685332c36341a2eac7772cce14cc67e86510aff4eb433e43f59322263c431919f2931086e19384290fa605cc6cf8cb914f2102400e86731bba0dc43219401018e0fd43b782711abe32ac4d989b1136a234c473893110ca086c6968d190632260c2f38573250e53d43fe87390dc6366cb33821d0a660b341c3867d29421a1210dc3270fa610a46af89b111ce346c49889b312d2367c6558113018e500465c8a79081200746ee83710306192c6d6952d0afe347c5498d170436260c1d883af29ea175437186f7265a34722eaca7908122a4c68f83270fa610a46af89b111ce346c138876f26225c2c68e80cd1a190fd665a8d33196d05ce65c8a79081200746ee84290fa60c9c0b9874b1a0a4d7c2ea8d9f284e26742b886450ca2467c8e988371abe1c8c1fa817f0c66343c644940f1a8a1bdc6744173997237743e98b4702e6299c9f18d452e2e11ac2728b7504d209c4a79831919a1299e0b98a7908122f120b9cb47197229e4204801d0ce6377441987d30fee031c0b982131306215a0b9c4e1018e299c1388cab16ea05fc2c481c718be05cc09c4a67ad62010ca0088250eb232f453395c2968f32e453c8409003a37743e98ccb16b6362c68185e7281e35143718b470ff92d6e3ac80c71b1e1f24109971513062d6caa44d8f818e50043e98d191a5a32dc2f383191abe4a1c68789b5293e19444328d8d8a6619f2665ccb914f2102400e8ddd08521f4c4a5864b1b5a05fc96489b312d2372467f8d8f281e351437b86e319964cb46c64dc9818e071c01f89fb2a922f2246dc8db039936a61e99184859320dc0bf985a819b4b244d9896911a610a43e9821d265a1bac8ce82c9019a4c4a6d3c64b284d007621483eb0039346e0258049070d034e35586a910b6217448c88af110621e424d806901a63994701869b2bbe08a47348e612bb237d266ec2f125292db63a59786803b10a43e98327003a2db468d8b2f166229e49888cdd081232546d48d8e9a372db442a8c2899bb1d2c6824b6d803a10a43e9832712ed18de42a82fe803b377421487d307c2007431b8e8514f24c442048c931a360c646d3940f16da26cc37186f719ba25a46e446378c6e21545978b311b1e29e49888409192a36a6aa48d1e8c6f37743e984eb10aa371c53c93110c7a102464a8d1f1b52503c10993e32e2e26c437184cf276a139449887ff0c6e2dd41d482712d3e5c3a682d42726be367c30a899d233e474c6824da7906e1db46d34da9885220dc3b68da8a623102c53c52a3a81e084c9f186e3099e1ffc1d4836529da3cea28ec7370a3936b63e98d3291ef02d48e643839b5a23da10dc7d307020e0c400821b02ba5d42644c42919114a3e1d883af253d18663d38619247b09b43a4872a9a670c9c32585751a6548d6328867ca44b150c67e52018ca249fa8d7c0ed253d468e2a1867ca30b024c1ef80c304260ab2742c1d31b9537b613b82ae9bbb101453c4dbf898221b26d9c2770eee0c341734da18c964d626cec6e5234516f60f285bd0401366e690970b1a55364e32891ae9ac3194429e867c94f31f4c4b8c32708525a14415897114f13576044808707bd34c614e82a30e813416b5e83f4999b045cb6f46dd8ee61b725a3c991131e218c8cf935f1abe333237fc6ff0fde1dcc25086d8803b20cc17f8855003a2d1c65c8c4299e3177417f86971a61322641b876d1b692d1e419801d05fe21545a38c88997310a41f54b4785fe20cc00e8cb908520bfc1f58327085221543e98b470ae6367a5a3c63d064e10a4c338b471692327467896b32d76082413c896f2e2d33c6193842930ce327431e86450d224b249eb89af1b2e33be431935e991310a464483eb17a532e642a863d26ae32e4673c7610eda307a65cc17f08521f4c41b8993135e1c749e24cab8ede461200ec01d18021f4c651cbf727522fc2638d789038a14cc65543298d560ca44384b818ffa1e0c2ec97a294eb4d3492f974d0061138e05f84e30a350c0e3ab925f194600c200ec2ff003a0c0a4afc7ef0ba1007642a81950c7a0784bcd81c325224e84638801d2dfa4d5c094805300aa5fa49bf93d50c8a109439987390f661ee43708a1d14ea257c5a88b232c3e2e0253ac9b3136225a42ca8a7530b22d12656c75f24010dce372898486070bfc42a8cad19ce30045fe842d19de18f43e98cb913ca27845d58bf5134626742b985dd060624c42d688010c8a2fec1bb83732d7608bc742887099df109431e93570cbe4bfc0c98cb913ca27845d596bb0e7e1cdc4d192ab0b5a08bc5fd4ce790aa300446b8bfd17ea0c0c32c8bf0999f05ac0a74cad85fe32b46004cb9a6be2fba656c85507d62ff2651c4830a29) (ReplayFast.packedGroup 6 0x29e21c3c829105a506c3a2840914cd008e2ba85731bad004e011884d0046004c33287eb27ca160441287d30fee0c9c1b8870b03a6179c46185450ef222e4224844b084a619c55187451052268c4738931262a1b8c36d97d5042e53d4250838702761744308808d02ee08d41b281f12dda577c35f87591719151638581d30bce230c01180130fa62a8c3a28829134624c498a88010dde1bb437283b10cca1fac9f28581141237442a28427177115163a28829133a474c4d188e7122a19943f5832706e2619c68d8c6104e21d944b1817f3052036c2b284d712ea1e9c35486ab0b261644bb2810d025e2234449885912224a7404f847b0a8a3822630cc611afe32ea551c70b03a6008c00986650fd64f94551842717752a8e2f388c317a60c9cc338013004619942c08dd10fd64f943fb8371083e478c5d0470b909e008e551885503a6179c011801d18f91206b8f88250c7e3b02011caa30ea21f24b8a885503a6179c0098581003a1f4c3fb8371083e1c2c011848104da102c8d089a3133a269c5158a2d144e24c4bc897cd23a6219409483a9234a086c1b4817f0c8a498a240caa30ea21f2400e87d319064d7c3a589a51346248c49893150dc61aec23a8c5f191d008eb8b802309011c2e55180130b024f3c0bf870b18f200745d2470b883e34e2240c41f0ea21f24b8a83192e2e4f8ca07821309021c2c6d491b698fb230c5eb4c7984da102c8d092bf234931de37b86be98df00744618d0a98d7021c2b34c6781164f7a62fc5372c8d2a8e746801311ae197c2c0801d141218f497f818b2d661cfc39b8b75154610942138a29145a304c5df956126be4aac4d1822f0b5a3152551c01311ae18f497f865f031605fc5ba818f2d661604504801d064e317c3a2986707de102468a8d0b154a2a84637935f2ac22694551839c98c7021c2b4439d8842082c1ce4c5f8e6e1cfc3988013104a007419398672dee298c5b34b75803a3162551c95519b90b363b1853d0f05004e009884d00262a8c3f5859b0fa60c9c5ba81d30bce230c62f8745105226944d1899d11a6239c49891d3262a200437186e50762318c63387790db6085c5da842704e21d944b182cd070e027c4544c67864e33a46958427281e619c6524c638e8a20a44d388650fd64f94322867d0a7a306262fc0131546310a5c2c7d30dca61649c9931496eb213c0094aa3909a15d43f587d3064e213c0e985e711862a2c38c87250d521aac41489a3133a2d0448a88e712624a1432286492eca164c40096d727ca0ec40c18181175e04bc213888d1a362162545c98910e2268c4978829283616443a2847517a64f8c5d04a4f909e0bfa461c7d3075a1024a4588008027004c461877f0fa615d442a81d30bce293c35387190e4a20a44d1899d122a24c494285930b224c5440096d709760ec41d783ad03021bc4a9e812e949f1f4c2ba83270bce0074b66898910e226444a689a3125e4c5440097cf1052164437183ad0e8611d435d87c91a29230e00e8c468027007462387f710ae15d42cd801d0fa60c9c5458641152626944d1899d1682248c48a88e111ce24c44c487dd250a474c19497650e4a1aa4b6b818303022d6c5a3865d037606dc20f84211186004c430885901a622344008a4f0b2521863e9804b00922a8c1d6838481a71aa4339885d01a622c429c80692c9a163c70740138fa62c0c685886100260eb4b4e834f1196227c377898b04420e12461c7d3170a34dc43083ad2d3a0d344868801049a17ac378465d8d5219cc34e869b1cb23ab403488ad1186216432e8b030a722e125adc6a9003a190454989a311ce19cc3e9832707ca346c42e8859116201a40f08e5d0d2e1a6c227844b1cda39a47288e550bda3a7a5a3c32726392a2e5458831880a19cc2ba801d0fa60c9c41689a3133a24544c492852eca1c94b6b84530306060420f81e110622a8c0e84a8b95160c9c2ba87d31d662a3e438899d10592a2e3398575003a1f4c1938a8f15162a4e414935f0e8a368a547c6730aea00743e983270812102c533874510522a2e4d1899d122a239c4c492852eca1c94b6b83e5030606040f08a799a360742533cb87170634dcaa48cae94a35edc98a4a4f87620eb40974a49821651d251fc27107d9264e3a392948bab173c26297f689d3371c3258dca859314f492241738a7a1e1a066c7610f0502563b684e8803b033453c84092622007421487d3064e05cc1fa80950c7e2a3c16487170e9620dc5218a3f18f226d42f3886518ee194410d42c98f920b2439884e709ca5c54524409582e6007433980950c85044e3b997e2812b1f4c21483f5064e367c0668a7908124c4400e8ddd0baa1c743a18717106e264c4d8811314ce1f24b8a8a510bce34ccbe697910ffa293c1d483b1025e1b8ca77888d2366229404a818694a34c440668b9684371f4c3fe821b100105ce0668a7908124c4400e8ddd08521f4c5288a8b151e1f240b9873109ce1394b8a8a490e2e1d2c41b8a45136231e4b7585e72f9a0ea4a774a49904a509c93786510c9e2924645965519323212547cc630e96509c3288c64951729440669311003a10a43e98a8b0e9631f46d68c789517369ca138651190d29463e98a5109c205ce214832702e529460669311003a377421487d30eae2a2c3e4971507ea175438e8717132620dc0bf89b1151e)) (q (ReplayFast.packedGroup 6 0x3436921883a9a17176ca3d4d09881625c2683c42b1075341641d88390e464b0a681c2712f0934062b985db0b2133fe45f88ec99fb0c241564cf188960e8a674c7d91a6533763eb980c99a71d8441d4cd18aea54a2665c53d1052267c8e34cbd883a0ab2479c8f3105132eebbf8782996f057caf14cb58fb225c22a2c7770a8932c6299857e995705fc6484ca5933e20b2648c6d32df1323e3da87af2e7d322e026804b076132263e68910990f10dcbf44c85886e4edc39c884699074e2c9af4c7d8f9e4e544c64c7b8eee0c4c3cf4c798f9e1d14372952698e31d14365951b105131be0e5841f08bd318e3b6865710692a4e26e8a9298c30f0c1788b6296e31d8c3b28cd896c7107c0f0845e96b7179c3e693b8969f10f4c0f4b3d8fca208259dc3192ed92c0e94994591072253c3d18da095df597cb884aa389a6574a549c76d27312a2e29b864d238d29e63278a678fae25e24adc53d0e8a19f44cf8828926f1f3441a49118c964ef2472c64b10764b5c4d748c38fc2211a007c89d118e003a437c097019d21860a8814b0fca535a422c33d080520c6259955a8fbb04e40df470b934a4d7a369c94f30351b362bd8653268d1976085886e8b7b09042de4637b07a5a922d7c7572e8d151641291ee82271d440894501883a3512250c8251931125621c893687631f5436643af8cbe5e821c3c3372d690da626a86d286cb0c246f6430d82be21ba10dc777061a14020e9c4d10acd07463f497d4827b1c64a7240d388960d9a011c08f18c5004e09e80d30ae6004c0118bca827b034c3d383ad08125dda011c023109e074c2f387f70026181c42680d30ae6074410d863f027a1914603935f26b6269c6d78865234504f60e8841f0bce034c2b9802300261f4c1b887c906ca4d7c4d1899d1262474c98a88010dc6503c09e8c9d0dca326c3bc87e90db64e449f294f52dc504f6193837104da102cc3392bb06ee04f435e91df21a50d963e481d10c7e107c06985730046004c3e98d9715de2bb43a288291346267449891d3262a4a8c37186e518f63654136840b257604f210dc023109a213c0e981d1083e179c3fb80130c0e034c2b9857110464534205821b108221148af842717322ecc8f882772ded086e1b88dd10c66463c93d8565203e460c33c909d08a2116c8af8379225507462f380d30ae615d401180130fa60c9c59e8b3b1baa1d1441489a3134e24c443293150dc61b94a078dd3192e619c10d84252fa504f63f497d526ee1aea069c7d301a6074438c8829134624e448a97650b2616441b4832912621ff43718801076212ec09489a710ca26944aa871f0d521a9c461802300261fdc427884d03a6181c76c821b0c9a04f41b2847b17a6150c342878701da4a3a1b2c90b120e245c44b8495025e042c2d7413d87521a9c1b8841f06ca3ac409e91df08163a0c1bb8ebf089e3cec5cf43698fa61c6441489a312621ff440083b1097611d409489a710ca267494286a90e4a230c01180130fee213c42681d30c0e3b641b48d25070e13ac2a185651d990e1e23d8d01120e18fc44b8d21025e0604b6b43698dc60ea43538371083e0d94758840b0f92503c35d8369193a326c39687570f761b6c63d94f50a864f94322867c83a3034c46187d3064e008c4268a8a827b1de43f497d50db61224a7a85ab0c8a4f92069c0230bce293a011c01d002604f406980230efe004c00e87d303a2230c1c384a10d4e1c6435488291346245449c89310b26164440087fd09760ebc378890d0762247c44a812f021650542d784950c9a18da250c7d3003a004c01180d3064e074446183871312268c9af882918de1d0c66943879b32349c9af8751083e1f244d197cd2f22245449883a9025216443fe836508ea1b8c106821316e107462ee81d081a7008c3a98013003a1f4c3fb832701a6074431b86730c0e230c1c3863f1db2353c3e48bd6870f230c00e83870e321c9441489a3133a245449892852f764ae42a24387803a1f4c1938989130e4b946a7895b11ca264401b87c910c234bc323821a81a7179c31b40239d1a008c009801d01a62a4c4d1813d126224e448a81e10c7a19cc3e9832713125d9473881d10bba41d4b70923b0b223b640af83af09761a7c76880ef2a260ca602680490b5d0746009801d1879034e0f080230c7a19cc009801d06e23614069813d8ae630f2069c013003a1f4c1938387134624544c48e711c66056461e80690bba41d409e88af11865542011c01d0026008c33987d3064e07842508a93134a268c467891512622624bb287270e32034c5b18dd71bce177483a96e124761bb4461812907520ec41d786e31a5e503c20f8365194e07e420582972b323962069c3270fa6007454989a313121c9448a9765133a0ca494287dd03c219cc5a096d7030606040e88b5b0cba0074549899d23a62d1c00980d31bbd19762ee88c319e1034e00e8a93133a4a1439296d70302060c4d2892303c2004c5a78d990cba107c0dd84211a4e034c46141d1803a2a4c4ce9285064e1f4c4d189890e4a5b5c0c0818302fe2d043228719122a5d944d2892303c219cc41881d118e22c0a250c01d0026008c1c389a3122a24c42508dd70bba1d5c46197bb0a8b1f2469744a1864e1f4c00e83871346262439289152eca267494288e70c82078433988312dae3acc0c1818107ca) (q (ReplayFast.packedGroup 6 0x15e11d8fd500963f940238f3505ae3fb414782b903fa015c02c805b00be0a9411482a903623f747b8834b11790a960258fe5030a08ccb8e81fd009a1d6c530925b14a908ee0258fe5008e3cd416b8fed04760a3e0fe80471e6a0a2c1498ef30eae08a211dc0471e6a012c7f282d71fda0ae402c805b00ba236a0c2c0471e6a012c7f282e120120b5c7f682b900ae0014001805900b6017c02e823b23be3f74147828b054a400c15682fd117a23541a588a51ee206947e383e503090a96210828f80963f9411d91df1fba011c79a82d71fda0a94148828f1de6400c171c1bd20450a96152823b008e3cd40258fe505c207f4396908114aa29641718a61108e230c3f58a5d23da1b9481342e38096013492d42a580963f9411d91df1fba011c79a82d71fda0ae40fe87310006016402e8e370efe5a9c3a982291de60a44180423b83fa1d44840804b1fca1b5481380471e6a0b5c7f681fd14361e0480d80f9098a1d5c2b441fd808e3cd40258fe5210238dc0fe80f701f2406c11d82dd05c61d04ad490270f3e001c50d423b808e3cd40fe80f9203603cc77980f71fda02240258fe521020a9411a823b29ea07c436b86d51fba0ac4813879f0522001c52c42a5808e3cd40fe80890116012c7f290811c6e0a9402393c31e690a961188237241a02b605680da83fb011c79a804b1fca420471b81fd0549001e00387811fd90a9606a8029004e02ac056920d2ef2129a0fec0471e6a012c7f28e3726aa035a003c04b1fca011c79a8e37210253b43bf804b1fca011c79a82d704ae03dc18f800708b23fe2003c2a71de6011c79a828b0006016402e94d900963f9484080071c6e53b414582a50546400c7ee834503f953b616b95950dae5922a71c035008e55daa61d4c32b554fd61d693f4a997005406b54bd91320502a58c4c7094d52a6af8898a83cb0794036806b1196230448682232b360eb437954a188c6124a464c8c9027d075e07681d6a93f12c494e5499ac1e21a2a4bc26725494b8e25e854f25c617caa4ad37f1851522e1a0922ca41f099c9074a4982ae2922a40c6512ff919760ab865ca8f7232c4444cf78696319667b840b18c94bf61bc95d09b5736ac97e545f82da517a05bd4bd016d51d60ac8111296148ce44c9232a8e71e74827545b89a25602a2cc4d10c1d17de2f98d250bed514604c80e9016d50ae04b80b6a8472074308541d821a5072a0fc0df10dd4d4e0859352a83b057c09748db91b60bf2a0ac037253d504662d885118b1501e7018aa092cb0c9c1368964a7bf03849ebc0cf110248ce45681cc9adb0a449194cfb9a8236446d280131ad931d663a840d081633ea9e7d31914bd4f1e12d8236a7731d2c41553b58c4e19b29d7c349296d4eb61928409069942ce1a3834921654eae63393a789a215b26e6cdcd18994e7e3e4982528554e663728c54a72b039c9c9c15f0399373617f8dcca72313442b08610a7031d14933525ba55e496c1d8537f85fe3132118c02f0462129a9b2c2ff16514d663ac86f92cdd4ce63e6864b1a4a34b4a98531d9a4a20028e1d74523854c4e2bd93c68e271d2c372951926bd1c46388871301254c468c48f650a4a45fa972c5812a694b4e3f5858125854b2603c807d1092184295cc4d92a0124de3b68936a52f1de43f4977a8dfb1bf4bc751e78082479a8f1cbfd252e4ae4bb591e2a587014402a85d696332c6458b8030a5770c8c1d6858ca3c7478c6258651183d4ae694b8bfd23c630e432c8c1ea3c719145c38b8323c548563dd921481a34d9406852a38fe60cdc3e1529797fa10dc5fe9297032a469294dc67521054a5e60f929b0c8a4a5c625529b8c9a30e294ac37b04454a3e08a9410a5170154b00526382962a6a922cbeb085a2ef28f7c4152a81478e0ca84152dfd46de1279572a34b60a439b951ea33b05bca2f5185a9fe45663d39784a1a71d349254f3b881a182a1c3c3870d661b6a768c45525153b3606a938d280d3b063e4882509ce5eb275fc7c9104a160433287eb2f5d3a7e2b987d70f5937d62c385890e6237d2746c57513113a1617a89929d07219c1f94d5f9abe26726d7c3191b5e10e40d8845e9cd310a4a9b4e658e8a20aa236c6e10db611b4af24e618e8a5a821c1c325289210241c14e5d84ce0f7a72ad4bf07fa0ffc3da87bb067a1ccc39c82872d8e4e74233803081a71f240694e5183a21ac42394e33904a5d2a707c43905ce4d840a383cb0195380e3e48041007e0daa6dccdb11b7137d627384e116cd37b695f83f29bbf19e48ac4ddd8876588a6ebc77917f537565fa801317c123665fb801317c522f612482fd11b222f4436800703f9374e07f91ea9b971094b114dc98fa24b4a6e3c773273936be3aa968c9b5b17b4bc688029b4307b414445159b4214526d4c7cf2a4118ee3a9855b09c218ec28a4da1837a14626cfc73f0a29366ebe78dc29acf359c0098d869b3314cc9ae4d978c7a4bfa6cac43b117135be118970a9a87350c00e8d6e9b1f215460f4d8b8c9635ba6bfc42d07d5357e8cf92709a9335e400e8d489a9f49a460a4d45853603a414b4d399a721a0407680e7053134e607880eb053134cead188a09a5b4a149d54d2b803a351a692c5e705fd34760ca982726fd346e0b281d725360eda68cc2fb05f2569268bcbaf28322fc268ac6511841343e5de927117d5) (ReplayFast.packedGroup 6 0x315c3b08979257a1e0c3d082690e661cfc29989750a322c6c26c8afc8e471014206823b153d1b5e01f803d00863bbcb9e8fb08d9723d4415840b15110d361d683230699198694986208c6f2c5c98c8a468c43194449b44a98ca21db430544458bbe1f44400401b88260b8200bc0171096006a203c74519a10b9e3a284448037006c00b8aa105ce1d34206828b00320104021930d0f8a5e543608b830eae1b8c37c8b0116fe1d7c41589a512aa1d343c1853916410b9e0fe8a5e854b1d6c15841fd88420b8200dd317002f020c040807f010a0b9c00b86d700b22cdc5c48ae3007e00f400d81fd04762a842048407134e219425482a5038d12a601f803d037d0a960e5869d16e6349433f41fd880a006c041808100fe021417380170dae01641b88b3717122b8c15c803f08a607f41528407134a269c467886509524f3c42a826d30ce1d345b986111a4a19fc69c8431116e22b40e6815f02ca3e7a254c40508a60a94203899d250a115c041808100fe021402c88572f36190431e8b0124722d82203c8f51cca4f3c5c142a595420cb4a03401b802e2e241738ae30dae05fc1528439003621545c187451cca26944ce896912aa474c203845308aa12a41f981fd864207f2254c03d008209a4391826d257a297c5bf82b10d961cb49904407803608ec1708aa127a6297a152c01717122cdc6928081010a18441738ae30dae00fc021801b0952114c0d7911b080e229415244a9807e00f4020823b21623c647d382e11542297c1a48291221a11648794407807e3ef2152caa100820d2485e401b880a08ec1708aa1080e297a00bc2e7054a05fc00d8b3315ae2c1c00b971d15620c9c4278b29087a213445c8b2f1656230c3b1853d0dca50fc7324017960e2ccc040807f007a010c04280170cc21994313862f0c222ca459295970bbe145c57585372305005e00b80150335006e51082a505ce020403f8017002a006c04180850c42066c4ed983d0c6e0164306814d13fa12a450988bd0bba27bc3b4803f007a0104021857309223c8c85c8fb322ce403c49d8f5b02ae562c25d824d29c6227a310ca2105ce0dc44f0801313b50a961528a20888b193466542a5909a0b9c4fb808100fe00f40218083010a188456f8013158a5c7422280590fda213c9b28d250ff22be41528757232e5c548f587b50a324aa48ff47f9802e005400c801b26b62c62310c9f7149e0b9c31089a316d5188604080850ce618444fb85e7122a24c446d88d514161b8c3fc88011262236c3be843d1436290c56086211569290e020804300260eb4baf8a889437179c3f593e50c8a256c557801315a51fe637185e70ce601fc01e8041008602143fc87d30fa22ad435f87310eae15b4b2298290c865cec5554a0b8bce4c543e587d327ca2abc322895a91b71f3c372931491ab020c040807f010a0164222971d0bce1d14414895b134e219433e854311aa372440183a91626465c1198c8f01965c542e3875715d9235604180850dc60e941528af6918700f40208405081633f452548a5865a380a310c8b90fd249d2173c6212fce0204042941905ce19149588415032a05fc9d987b5109e18444618643280227dc041808107be23544798a9716ba29344528d25081a443246ac04100861d0c36148c3882a4ac403f803f007a07249b19632917b01fca6548a595722a5c1d68b5c85cf1df42218281010201fc041808511723b448ee82e68c435f9c5c48b37010200fc0208083010a2b2ca0c83df15420eb43108b4d0c1a17748558f9f06961054886462195962e2459b941915420eb4041808107be00fc01e8043010a1054310911b039207843084621966e4ac40ca8b6102fe2e24a0c8acb15420eb445e83230fa6229431089910d124c7245ec081002e052a452c081010a10549d987bb0f821744437c6970c211b5e5658b371712004c57140b7812e037c05b886e85c70b8c5a9865116190d865488657152d0a9602080430eae0a92171c64b0cae2c42152d7150d7e1f1438a405980b2024c322971d06ba0a9417195c086b3320c91d43019a4a31e2171c0d713de1944505865913fa5dac3288a0b0cb227f446b89e90e962784b72817f1b2e1cfc39b82fd13ae1024171882b084a2694175895505e20c4c4c98a1885c70c943a582e285fb1fcc3e4832d1c650b8e20483ee85c30c24b8f42ab8e8a49ba152c6452e3a01640498a032b82195c4f7428f865a0f0c701423b8f920cb4c1241fd864a501a02cc6452e3a0164ae0418580a601443e087b9074d017e029804f0e7e1cdc177405980b201764ff865913e5016602a80510c8a1fcc2eb858100af27cc32b8a06800f07f43ab81fd0ea2011c79a9081000e406c07c9216800f0174779908100ae409c0038afb00b2061202bc05f00ba3bcc02b81fd008e3cd40258fe504b61ab4357900b1fba13bc52182911fda03dc18f418580ba3bcc8408afb09de52ec805405f8eb207f202ec057008e561c79a405780ae08ec779405780be0a2c02b818506e2011c79a804b1fca0b5c7f6800500ba0a447ee954f06820d641b08ff9296e3dc211dc2e300ad017e02b81fd008e3cd402f8ef301e6028415582a50191017e0238f3500963f9416b8fed0572000c02e950e80b31314261901b09de402a02bc04b1fca011c79a82d71fda0ae4001805d20060a3c02b950f1de5)))) (q (q (ReplayFast.packedGroup 6 0x1040218753105a1014995945313061cfc28c85330ab6506c9bf8a5b0bce48d452342e193b6010c31d87230ede20d44f489ef275219441708a028e47005c0218a7f14de29c49d4862105c229da31dc0170c76602c41b876d14e118ee00b89d126be2674942842b13c21076a34841528d6605450142e18c764dfa019c42b2891006e00b80430066006c53e82e118ae00749388adf135e01644318a9d26be23d457c91b114ad0d8601f803d03c218f40e442e1802e006c53e9271135e218c9af82e0869f00fc0208405266628ca00dc0170fb2006c4288a7f003a29b400b8a7f06e2020401e80410086020c4c08a2f00b20f7c53288f5081a0eb44d1834f280507f6020804318ed006e428803303fa49c44d7886326be26d4432803d0086006c5468a9f09c21d4c31d851926fe349454885332469006ea0d801a83fb49c44d7886326be1f641b880810086020c1a088f510a20f7c0fe8afd2362296a0fec9b1126200fc02183ad10021764692863d223500ce00b803d008200cc0fe885106c229dc54b8b5d24e200744d78add10c6260447a8a4c86c31f6400b93a914e21f649de842d12ee0c8c1b041fd80661f6400b8a7d16b22a74216832312ed01663e4931a80674c5c00d874d05621f6400b8033080a1044536842d303900ce3e487d9002e00fc020982523920c845368add085a25da00dc7c9007e00f4020801b003a00cc8e48a3d13062b7a019c41d082228f200dc03d0082315c52d841d1305005e00d931700b227dc00b803303fa1c8c52693a9148d1c8e0fe8033002e1f643ea8a3714a658ec00d40338066016400d874d114a1c8c47a899d250a27dc00b9811006622dc58848a580b2005c54b926715211c8e4298b528daf25e4171d24316d500ce00b82e30c9600cc02c801b10a22d62171c03313ee19cc02c801b00fe00fc021808505c6190c39185670dae3edc8b688510b1e4d6c57c472385c601644fb8b0d27b62b9a36bc0330a6e2292171c03309d62292019c0170ce6016403f803d008602143bf87610e8a2dac4d2899d12aa4a148cf82e30ada25e4957883b24f21e8c21286d70a2e07f446180330a7a2c343918b130c364af426b88d58e661462019c0170ce6016417180328daf01fc042877f0ce615b402c801705c627dc5b589a710ca1d14021864311aa1b5c2a1916d0b1e19f246ac05913ee2bc46688ae68067005c3a289f716d626944aa80cd0dc61d843c38251134e21944ce919f00664abc93c867d0d0213042f480ed253e26f41d289c6918701644fb92b1285205fca188ab880b307f44e592b500b122f655e8543155522de429801a914b006c42882e195f21f14170405980364c5c3a686cb133a27848cf80170036020403f8083010a16344ed8059255e58ec5094723802e291c56982b1155d19767c58fb90cf63efa31bc5bf0c1116363ec8d0885c3010402187570d850ac6214840b12c90a96024865c80370a9400b8723003600744ed401b8c6e0b844ce919f134624c447382b1054a005c39180410086229436086bf0f5e1ecc3da872d0ea222dc4eb82e1134624c415280170e461f3400d8801075a163200dc01b081a0a9404180810c6e0f7c17089a3002e1c8c3e68043069e1636bd58aa6869f23841d683230b1a0d3c2c78e94916f1f345588b2b152a2cbc36d83ad0646613c10b88010c8a0e142ec813b0b4a174459248a58c6e0b844d18931054a005c39187cd0dc61ff445285dd15625a7454a48a585c2268c4988723002e1f3437187fd0bb21ffc4ce919f134a255415882a500361d340408019114a0eb45538ac1156a0a0421a86f70fde2b143b0984f29f21914af79306914b275c31bc2e1134624c44d28955054a006c3a680170e461f34020804306821f24a0c92ad0d821d443ab86e30ffe1ff431b8adf159e1d843c1853915a518de0b48033003a2ac44de8ac50bd61d8468c878485c3506c00d42b180361d34926801b0e9a20a400b8723054a006c3e689a30562268c49889a512d2005c391926d054a1f343ff898d06ee276a158c6a70082010c37186e50d7e1b043a887c9158a2cbc54e840d25750a9600b808100fe020c0428059056226748cf92af0106020403f808500b21c8c00b82b1133a467c49b82a52f7a2c4a158c01b0e9a20ac202962b04761b2a152c083010201fc0428059002e1c8cc278937162d006e3918017010201fc0418085054a292c98c82e100362cbc2028ad70ec21d1400e969b00b22ac2152c2a50036272a152c723002e0a9420282e1147a0074519823b146d0a9601e8041054a0ac451e42a5802e1c8c01e8041003a0a941588a36854b005c39187cd010201fc041808500b218dc15287f98ec21d1430542a5807a01043fc827726320c241528af88ff3005c39187cd277a00f40218a41149a295c270875310aa14649b28d25196118de041808100fe021402c80170e461d2cb4d87610eda18da391c03d00821c8c52d82b184ee0c243ac82b08e47005c040807f010602143fc872300b22b243ec897115c2229495a8b5c914b020c040807f010a1c8c02c8ac91666005c3ec93a916351fe6206840b153e506457047238e9a2ccc00b872315921f649de8b5d0ff210342058a9f2f822b823fcc0170fb2182c3b68b1a8e471d3400b803d008610e4391882b134a26744aa919f255e2dec1d286e32f7a) (q (ReplayFast.packedGroup 6 0x19bc9ad935f0bb22674519919f0c422892158ca0f00ae014c0288a37056227cc4f286510a6e286480c90df0cde0bf44ee801d06f62894892881d14650ac64f98a37141e015c32889e513d63dfc50c89cd0cde1d3415882fd13b928de4f98a0f00ae194450c866f0b023472519c05500a216043f285d2945f059c0b288009453169c7b14a1b80aa01442c0966080af19b402b8a1a9443404c292901a80af015c50c89f2943719b45bb8b651646192450cc055009e4c42509cb6b248629e2505c3930f85280e15f8243001d0dae3e4836a93fb16ec9f849f7a5e617da4f7c9ef1a4a31342ed8c3a93df30a461285df185d27a63e4922c8a9b05bcacf854d029605442e494d68da30054368928c93c30a4ca2849db802a476a4ebd34501b2035c2b6856701561ddcb2849d1a9025ff43248c46939700545514083896a020a4e3c035293126f60b08349076d26ae23184af08f9268635987c2930300d4075886a920b00d406f885e879f0f3ca51442f827e241421749778116022438a48f9819651041d048b78cb230ca433c4d128e51c8e07395d68c7700dc01a8eea84fb1d8c4aa89270a7209f220ec93111ce1f4c1d6969d07021b8c6ec438b89b21d8c2954361848a0dec1df958902890d3e16182c121b10cce7a68f47057e3d5a15ec30928760b949159662856b1d2413582f5052d0a3e0ae815b225502166278be508522fe2041c03928d902063e4833306d901fe0ae814080b3112ca224043802a155c9d840418ef658ecb78954f274900fe00a80511341006e1bc958a80334dacb6b40178e5a1ce415a40158032005c00d8a6d008600549f18a3d00824ab43a88adf05ea1d943e48deb0d81006e00a804327c600540208043255a005400d828f146e00fc52d8013149500fe00a828f146e0c9c02080430f921b043718019002e0d3c37c88f88037006c2058361002a0a3c01f897f00b201fc4338b4680ff1d445624059802a1f243b282f50c7500fe431882a8037005402080430e864ab200cc059002b22dc50c89ef0036213c4258015007e2bf43a2841d003100fe4f7807f010a22dc00d884f0ada212c00a80170102010402180830e8a00fc37182bd14de2bcc29e86bf0c222bac3ac8d25063e290417a90fe857b1d1420e803f93de006c427884b003320a44d28955059a1c8a00ac9ef002e274400a88b7143100563a388290a721d1c3b884d900fe021445b84eb0ad2006c00a801701aa275c00c8083134a267449389550f0e1e0c371803f0a5a3824244983b03a20aec11b8f44807f14e43a38017007e0064020808305860af4160983b1d023af470e8e7b046a0e2c1a48e9892e3109cb5049658692411249dd38b2d3922f63f68441261d22de426801b803628a2391d36516dd1b2e19a83a68c77010402197150d821d0cb60423b8f92472201ec325294d006e00b89d10476006c3b0803d05ea1c8a20ec6e30082010cbb0403d847600f420e89ca807b18ec00d87450d9622f4147803d116e28f201ec01b04761d84210875b0e8a00f40208043055a5c8417885190a66590c5b548c388124cba45ec0170c7622f41478a64917b005c00d8a6d018226944aa823b0d9628bc3ad87450ec200f40208043117a0bc43c385330a321084b9048bd88425c7a365c01713a218ec11d801b0e8a1d84020804305ea0a3c36589a512aa1d5cb6086be8c7718ec461893b256e22f4553493b918618ec00b8a6d0b1a29a2461c63b0476005c02188c314e629b45348a2f064e1f642148977236229da461c63b0476006c3a28041008622f45538a3708565a843ad92ad150522f66bf801a8c77005c4e8801b0476107431d82f50ec21c8e02080430eae37ac35f463b80361d8400b8a2f146e10b4b47441d807a010413d84132a8d08ee1b0863b085a276c4f4823b083a27da31dc63b0e46230a31dc8bd0e46006c57e955f0c7626ba461c01b26be26748cf955f144122f6391801b117a2aac564980926bd22f61f5801a8e471c8c00d8745008249bc1f593a515811c8e39189e88c7746d4431863a8e474a4c00d924924da1f5c4fe823b066a284c3918a0324d227ba391c8270f8a32621b0c01713a108ee00b89d1003608ec1b08d7f154d0d8600d874508565a841b08aab151a007498b8afc86c30d8400d876126be2674b47919f2abe4c5c564436180360fac541423b917a006c3a2803f007a08ec14789e108564cbcb508405152a2a640f08361037e32ac54b423b80361d14567842b04761c8a45ec01b0e8a005c17188bd118629bc567927108561c8c555823bad42101411d8a8c9187005c4e8801b0e8a1d842a182e326be26944aa878705e200f4020927105ea230c1478cbd146d230e00d87450ec2150c17188bd26be26944aa878705ea0bc401e8041118628f421082ac9187006c3a2803d008210ac39188b7080a0ab245ec01713a2006c3b0867324e222f44fb89e9083b4d7c4ce9285083922f63a2803d00822aac45e935f134a25543c382f105ea28dc20982ac83fb1f5c0fe48b794664cba452c7d70c9e182a37ec7730df91c8e13893268ab7102c4d5401b803627da0fec64f1069006e00d8a1910a207f2170c41528a507f64ed855b05c21f343ea8b7b0ea207f22adc9af236a218c9af855b0c770a3c00b8a6f151a00cc47a8acf2c5e29022adc9b510ca26bc431828f007a) (ReplayFast.packedGroup 6 0x603a3b8c74d04d613743b88fb10e562694a0d4fb18f4e54a2492c53d0ec61374295892516d515be265856e812b19443b6874b081609b4939882b0f4202544d24aab9556493a0bcc1790206272a7d5c2770eb21d022adc26d0ab50536a6b814b029a0e4c2e54fa784da102c8e74fa5a81649c27cfc4b12b8907b60f682149ee3094c01b81610a6924ae07f84cb2bb91e6e26994b88a9f12dc495854e8aa312fc2a84569820a1e6c26985689eb70b5cb244f57821655d27a3d4d72335383e0bd86089b0353d412d8e0e9a5302346c04ca7805600941444ca1804e34a211cc1f30471325e650864b0c9e325a650cca70c8e32827a2c0f7012534d62158bb09a5f014402980ca9a53009419f4d2380a6096c0494a778ce629da690cd230c96193c6904d239a5219546914d279a6a34bc3238d269e4744f47d5858f229d3c8608592fc9e3f022c048831e94ff29fc327864b18653c665fc8bef0a862ff278acbc1085a2e9a785c03b007200d47854eff88522efa779c42b084e2fb2777c7d9070137966d88c23189e193461e4db1aad219443278c1683a71a540e94dab9b6236aa53bca770c9630626d5cdab14fe379216fc2df268a1d02775c40919693b46857910b06923e92760c42b1b752dee2c08a9e92cf093ca8946c989ca2dea2cfc7d112ce24c4a2186c90b3e1ff275fcfab069242d275ec3ad0fa6200274fc76512e910fe2ba8c3085df0c9474f40a98ef60a0421f823328ce4aac05482ee9d331bdcbcf4e9582b20732740c2792c5939ee088815907ca4a840e64e558522560a70ec10d275d383e0078367066208d2501ca032b69380e28484869bd700d4074929c9bbb0de40ea92f1027d13b63a3895509da1caa6ecc0eb2bad28662048a18945f03bc40087fd145e4f22390c7210e3e611a0c3c111030d36e60ca8b609b2b014c0f58b1295131f143e149b58faa26d43e68c530f9610cc50b8335082a1f1456749b58fae1f5461b48c988222a22442c64b136a20e441d894f28b9033e3ac966e801f0cb41b3400b806e057c076885e8013090c0078885019e002400588c89a9305dcaed4d3986f2051268ec0df25ea507a68cc281086a0baa686c283166d26d64da89a70c96515a684c4c52ca533f65438cfd109e312267ec6451b29332e0b495a4997b136ca95935e950f19145438d950c923072658c12907524822528c5e714a132ae106926a99330954bb84ad5814a0322380c22b0e02601a543c6490c96308a20bc4170aba09ec197942f0eb2084cb834a7985ea5bca51dc1052aca12142b64a3186f651d2471c03500763c8478a87fb1e3d0a6e2028415083e108414d8a3111c628ea14dc03500721d3453c829b150d29e647a89a311c20d444998ad491c7238c499482f8e8a20bc53c429b84da0a6c41547078e0e503a011c0230d490d4601c803706a10a6e468829a991f495441544f3806a00ec26c87470a7213ca641c0fd063d237e08c96de8deb1bd44a888de926700e401b840930990d4648a88e12eca1eac1a844f78aea5d944998923006a00ec3a584f694d30b0c5344c7786f651da5c4c0e904864c0ca284015802a4e425c1c0151ca91c4600a871096ff005475f4b7b802a3b025b9c01525152dc600a91ee96df00548e14b61802a5b225aec0151c1d2d6600a93d894eb005453a4b53802a5f621bec01506f90c0e00a8302969b0054b7f4b37802a5d12599c01520692cbe00a981696570054bf94b29802a5ed2093c015024d2c9600a96ba96430054bab4b1b802a5b7258cc01523652c5e00a93488aaf00542ab4b13802a5ae2588c0152d452c3600a96ae8ac300542b04b07802a5aaa581c01525d52c0600a8efe95fb0054aa44afb802a59b257cc0152ca92bde00a964e95e7005496f4af1802a4b32576c01527412bae00a954095cf0054a9c4ae3802a5582570c01523b12b7e00a926095bb0054a8a4ad7802a5092569c01529112b3e00a9462959700549a64ac9802a4d82562c015269d2b0600a9334957b005492e4ab9802a4bb255ac01525952ac600a920a955f005496e4aab802a497a553c01523312a8e00a91f6954300548fc4031802a00c2049c01501252a7e4119836953b34347324a998efa1de411b4a9785420f0caa74a95802a1344963413f82b604fa548c509041e56c2546c673267128d60268a3494070dfc5014a89865e4e7a541c7c1242929fe3398db885ff0bfc6a44a7d8c962c0a041c04d01050e2e29c838a94ef20cca40446d8e6e11b2539c64f277529c63e491e0825f055c0974a6f821a5632536c4af294129a6070958e94cb1fb46ee4a618ec22dc21e2c7c90789297e3e493e894bb1f249e64a5b8f9253ba1b3c7c906cd0db63e4836c800f01240034a598cca4b4a52bc31914ab104cb544a53887a50ca240c757090111a639b8468949f1fc4b624a4d8e625612525c4672bd5291e3a397589487005426a826525d904be085812e94831acc51ec6d526a128de00a82a101465c240d68302946b03bca4f4a3389de1c8a50cc863236a0c94a72871d07d927ae6af935e8c5b00540ca862d2d9126660ca89988c2f1fbcbbd42b1a61a2e1a02bca2d13e628cc50786510562015c02a89eb09c21d5cbe39635143219bc51a853d143a185c50b92af135e218ca0d8f7f139928d60ca8f7f0356279451a91469467283c32880571432))) (q (ReplayFast.packedGroup 6 0x1bd4a118e9a8deb208c12782531d160ee476b430f81ba03b407380e101263a2c6fe8e0b061e561a35bc15f02ca387c74d85c1903a560224cc04d253d0c1e01b80351c3e06e46fe4061896a534476b4001860a1edc3de88250ce6208c1c98dab0bae05c4961859b06ae0adc41386791cce148c24c83070b820004a118e5702c2384403081bb0352397c72d8e3b07ca362c6bb45c182e21844230c819103a39dc1298e568003148c258804d0cf219cc000886910be170497789170a8602e4b0295d51bee11841af8e62860f1efc41380dd1c0a03ac07880931bee394c131825d037206f4ac38e4d06ce384472d830719ed1706258804d104a4b842a8c4eb0c85126641288231616192c58f439386ae0c1415b88230ce639d476a8ecb01de01342588edf07261164751816507723b84129929f081f00dc01a8e25037238021dcc7991032215a1c9ced51d1e0e4c7518399903a4e121c9cecb096201340778825049e059432184eb072638940d481b91c96271c700439382ca093c077941486af0c143d8872f09aa133435d4305856e1ef43db86730b9a4bec73a8ed50cf63b7215bc2b7104a208c3398dab056e0d5c3398399060a0e4c76e84eb1dbe068c0d981b5036e392c7128e01292604340758099017221e4448958d08b63a8a1cccedf104a1cec3978643036a1462182c17b2bb50ade15b8457060a3ae21c9c8250ce6190c35b42b7856e068c0ce819f080a1efc22d845d2412170215bc40507720e643de87b725860d5c41288230f7e1cf441386730aa2117424c845108b648241c988570fee0adc33a840f1c8e392471e8e0d0b7e190c1a38e43250e148c632440f8fee209c43e840f1c3238841f285bf0dea386a43ec8271d263a741f285bf1d2e1bd62918bf0881f0d1c5378161112a23bc1e0823f03ba024a15bce8f1d46392c7128347049e29bc0b082b687271efc2a884050ce61ef43db92c30732117424c845b24121144411873d0e6a1cbc41388510f3e103c07d887b1a4608fc130839f055e31d437a8ea31c9638947628e7d0726387237ac825104e192c32886f4881f1efc2029209104a208c39e872f104e0acc63a8a77081d1bd66a18db6881f38047478ea31c9638947628293068e0584207455187720d5c0e5867300c211742a846b79dbe19d476d455187321ef43db92c309324a3c22d84050f7e1edc1cf8115027207741b382550125126641187b70e6a1cbc3d884990f3e215c22d85ff104112663de87b709aa13242e643b988ba154433983b9080a06d40d987bd0f6e17442eb8399104a208c3df873d0e5e209c159845108b6482424c8c7510ae29dc3fb8ec51c6e38047478ea31c4a0de447445518aa20ee43de87b70ba2175c1cc845108b607745b9823f1c6a388c7508ec30b930d1c7df45c1880a2094411873d0e5e209c1598c7514ee3b7a2a8c3b90f7a1edc2e885d707320d5c39d872f104e19cc0ce81b10a36114424c8f191c920f947614499898e19cc428861087730d5c1dc84571d690ee63de87b70bae166c0d981b5036e068c70b8e2f1bf639040ab810b0132050444d92ef2bb23764b2e8ea887331ef43db816d02f617421c9c37906ee38dc743816d1a450d5e76a8305904a208c16ac67314ee27446114065896e57d2030c06100ca0454030830508a205ac33985330e5e1cd439d88251cea39cc0d48643037238ec2758df70a32026407584cd1a9202e4308859b0b7e21e443f88191cce24244968e770db212c429184990aa21b1c3c08e4f1ca60e5c16a4305873259e2032d28f07320194b4b40679cea19d4737406188a2019c0dc8060829b1494ad9888b14d90186227806108a2019c0d48115251e584c1cb814d213e3c2482a9063206241bc25e804b02d206ec5c4829320f90536947839706e20454b09816b24365a5c2cd853308a2019c0d489e90cea39bc82f8f0520a640bc835814d01d2090c0dd9091212a41e4291922d13c20a4c1a0887910fa23ac48488dd0772126463c830480cf427433a90a080c311440304065a45a1f24505406180c200d401d867300ca0d5c0338f0503724272033c115007235242e085b52dbe1f241c981b91ce6019c82543938f9200d401c8df700ce3be21abd08d03723c02033c3570f85019603080370ce63e1c7c4803b006e3e04266817100723ddc708863b0a26577c35a86090d723e0c7c686b70b82282c68891df14221b1c7bc4061806e19cc33a85c908a240d47c48f8b2c263df41c9808f010e18ec01d80371f02144c01c8f7700c2019c03286b5090e3e3401487fb202603247bd828b0f021bd41824393807600dc7c080391eee3844acf921b02960e4c35c87c2a06b00d40b590351bee3c244f4928f0726585a81ac16b251e0e4c0dc90a11ce627a4b0b45c988a2045401d8039006e47947088f811f163ddc2e486b929ad17262e4866ea0270a84b84500b809a012c8284ff99ff2402c128824321a1402e7fc90c3048e43c27fcc24504a6093c8654fe5868e0d2c8544fdd84a65e4a7e3c2d711fb095c11a440faece0f9444a88fd081d3efe0ab83791a66006a594c33516513ef687791270f0244ca546c57515193ee619e8a829f672f6c2168bac9f631fbc2e94eef875a08747774b8387fa0ffc5c187bb0e725dea5c1d29123962e0a004c2c10011282e2da8a0a9d3f09c474f47218e42) (q (ReplayFast.packedGroup 6 0x3eda1a7c70501250cce1a783331cce43da004c15b00112ad605180c88c77189c32140118f7a1e2415292130c7634445058e631f7e00424b2cc6512c923561fe8ab511aa0ffa733c2c7218d3836425884f0c0d333e08a8cce983721fc7068539183500261bd80089cc70a94688804926a5118602484609cbf1334b744e5b86620daa72bc4cd08d659da72ac171056d2a660f58a989c9f4e9c28c4e4da426282c6888049245133de67b90969c9705f41ef4e49812241fa723c7592a9539161328890869f0d3c1994e438e624fca44ec72d2ffd1e263c4889c8957131c2554e3b9c76074271ec44128dd38ee2db88b88f171e2c7f442a9ab7a2a2214fc2a9053d38de2048b909c6b00dc717c15f253d28ce0af8a329c3b0a94824902d1c3a41a2519c165146538a60af81651f3938969c99223014d388e1a4912492cb3dec4b290589c431d14a8c8e649c370594ae44e19809a012c0238f42963f108420a954f01962c7a6bbc0271aed37ee210845e8f7b1ef46fd4461809a11825c4cf85210641a48248fcf205a093c5c4489d913a3dac0ad8f7c9c2f073418888af25de1542708c3712ab23762706c87f1815382e0268049201938063bf98390a7a48926fec15902ca3f9c3c08ffa8f7b03b43de4dfb8f7a03c40748f029bef00dc01c80351dd93776014971293a327441258253218137666ec9113200a0dec86b4dd99bb23fcc1bb8fe09bb30de41bf90cc9b6f0de41bf90ce9b3f0de4a3a4d8bae12404c9f04d89851235de015819a9a4f1ccc6cf49e78fda23e2279c9e709e627b2690c0ef00920564b0193089a233f243c08fd699ef41843c090a293c301244f04a6d81de5e624f4c04913d1154e0768552854b29b47c2406580ca0a947bd4cc98c6e154a63bc7eb117231da3c4c15f0f110c460ac8311039931de1b785d68773152429d8d8880cb01948478fcf1f0a0ee484d4c6585e21e045368a0b1fae4134819908b17130de470e40658f02019258fd5bd0f8518de07886368b9309942e44b0b812e487c9eb88af05ea55ba032c06514ef12c48494a6facbe00c2536cf7b0f023e32519cf950f023e8a505d0590f0241c2501c19100610c3e25a830e93d301340258fde93c3012c0238f2c93a342b41269130938f22ec100492d80a6095c04949098b364dda474d5cd291a3bd2099c0e1026523760888ddc9153025cadb489d82c2057c0ab8fca912b12dc23e4891809e3d121aec35d019122360ee856c90fb3bfc66447bd8f7a039c0778f0e8f7b3bec075905c8e6b1cd479c80df1df51ec63d8887d0f7921fe2a1853d180521f607580e51dc51ef678180df1e791ec607380ef01c23ba23c5d0eb06f243d2152d05d20ca3f2425f82a48f1305940ac8f6c8e7b013c07980928aa7523c2a98f4a860b132c182473581ce038477246f58f161c5c3c4430581fe0c1235bc24f02c252d41e0463781c63cf22e4c715252e024a2e0c8af272515467788fdb1caa3f1224ccfbb1f1a3dcc7c98faf01e2280a230c0471e61103e07180e91dc50ee625a82a486af0a4ca15430787aa215a182c35d2c150ade08e814e8267057cae38132826322bc9ca40678b8e054a032cf8d054a3f5a030c759000b1f1435d4001904a19cc0008065000a019c33b867900c23b3c70f81b90352131c0bb86430c1237f472284eb0b3616fc3918e3110f2044444e957480cf00140328001104a19cc76a8e2501de19ec76e8edf098e05dc0d4840f0372560472586430c12380440c881d09d616fc7708ea30e46001c0b28fdd10f1001603280010ce600140988ed50cf6019c76e41318ce619dc33c8ecf00cf131c1cc400580ca001475186791d350016032867300ce001433c8061056e06f40d78130856f04a441288230f7e3abc904834706ad04c633c8dfd01ce209433980611c8a04c42a895d68263057c910400580ce01940af8037000219cc76a80ef0cf63b7476f84c7000a06f40d78e011c9604c443c86070c1220640b88ee1000e3f72098ca331bb25974763400581de057c01b8eb9068e0734af188b1000a042c7ee8e371dc22064182406780ca057c000859b00ce3b54077867b1dba3b7c2df8e37021604c475c83472bc504c6085815f037a06bc7008e4b01320504454889b25de223c5198dd926de04c2033c59b104a19cc33b867900c23b3c2df8e311eae292444d834725de3abc0de81af1bfa391432180e72bfd019600082b7104a208c3df86731cd639d40338e73060e019407580f11bee394c0d681b9037a116471d8e111cb6482472b8a6f068e223444c83570b3616fc4c58e2886af34846934307898e055418386371c510c1e0ad81571cae170470840659cea019471485bf25f5019618384c71cd601941ab84bf1cee0e4e40c968086af01241878e11037206a43048df71c76166ca52811129790c3e024803710be2264304859b13150196183817d02ee395c70880650c024bea032c0491cd6208c39a872f10ae0c3c3cf8065149251dc63b859b06e247b47274065806e0d241a38e4d1cb606f40d78df71c761ad40328e62861f113c22a8e5f0b92396a183c4c710461184308817d1cae093c1298e53077239da182c4c70b7e05c43074001856e0e4c0008e7300c319e4769400187260c143db87bd104a19cc4118dab0bae05c49618357056e00047358ec900c20c1c35b830f0932) (ReplayFast.packedGroup 6 0x22c489485352239000e008801b082a1084224841f0a1606f43de81af0376204440e87e50fee166c3c480030b665b8c20a8421080a553c58f80cb02120d843a2882b039a2674456919f1132050475480650cf2313c5fc8e6917c901965188dd91d723fca001c6010fca17fc00d859b0bae160432184eb0f820e8420287451056268c47080031cae5da2001c7890f7a1fdc0fc954f1ff20a6c05c830f0006398c03282a502560d82187c4bf0a9212c40429156817327a47fc8789061e376474d8bd917823ae49d640118036142c0de87bd0376166c2dd80111c26394c44f80b88023207400d81bb0b7616dc2d884150892107c28581bd0f7a06bc40887e50fee166c90884990cda18fc0088c1b010502e671c8e310f0238aa001ca33039a4a7c457804d0096000c97780b91e19020e3de8e110f1604242a840118f121ef404192131c3a259400844998f1210843fb954f163e3fe44f4810905360d840e6929f115a22c4459889902823b8425f84b1093243f2285c50b0035162e5158c8b1429142e3bf88111cea142c28286ba87ef2f743288bec834f2ebc4ad8bb68037006c3bf81a710ae1124b1341a788ae006c3bf88570892319c3f58823083e0fdc2cd949511be069c0d5936308a6108420a8d7715e21354b40808d02e21c5410a87790e0a162c60d4af18f7a176471d8cf71d163b2c29e88ad22b644047af8f2511020b0ca0f48df803652543bf885708921fac20f83f70b36237c26a9681011a01e40bb817d02e21c540e08779117219142d885b7282e1084aa787051836237405f84df14d32cdc1d048df803652543bf8857083e17642cd8e3b08a633dc7458e771dba14f4892915b220205940e688ad110222645348af11ebe5c9c80c48dd8a7a30546108c19178e4fd45ee43f780360ee63bf93aa8037006c42580570892115c4088819103a1f941fb88251c66237c00d8cf71dba16043fb8ecb115a22c444c83b9035618cc2dd88dc8773107c57685ff0b02209400d87e50382063c1dc43f7803618041fb48dd9cee3b742cd8ed711ba3ad4761898b0b6e40947fb8f7120212c8607081ce953b1d8454e4b0ba7de3a72583c3351f712c062138efe95e3056469c4a798e9229e254cc745059924160238904916f195c45b49bd849626f216ec241298102ae05582dc95071fb471e463781da18da53bc4cb1c05282e120967089bf137cb5b48678d3e219a387ca5916fd033e38780ce93a3095454c46d19a5e1b42093c02b024d108e2118b06911b1d645784713884236ba318c75f0e2515063f78b52894f1f24590437d8fde0df2230c73f16010ee623085b70b762c7c1dc440f897e29da1dcc7890f7a1fdc2cd840f1836382c7088083077111862c088250c622c4cb598737254607cc2538a82881f1d5cbe340839d92020a1fbc84b072619b416a8dcc834322644c5401b8bfe1dfc2b28ed51f9a223450585410b6e16ec41287e50b0247040d384eb0c0217fc2cd881d07261124408856307ee107c58f89d11bee1e24230840f0fee3b1c0d0801b1d924a7c1b884bb096a0aa48b44a0b8efe22342ff8fcd1daa212c336881d16160b5616a97fc8a834b942b2436194163b1468883610a821e0482b44998f02126480a803714693b867b7900d1fe63dc480e4edd81da03bc88042a9a63e0aa2187cfe91f2e43ec187910294935f7c41547058e0a292276bd01922b6462c892811125f92236268888c9b9b46248838781232529267db8a49203115463c48b89039a22b4457889925de55d42a842ff8f5e5fe205dcc4d05fe373200dcf2b204a3d9c7e1913122ca02ec00d4ed581f24e9a253c6db094d3b3ea5885d687ef209c1fb4ecba72607340b28fa081070c440418fef04a6386a764ceb90107073418888b31fe23fec0418fd89d8f3c447f58f4d1f325824974898a913f262c44c88ad272502ee44d889f25de221c05d82f5283d3b1684d8fcf25fa420a0c3c09f030d0dde1bc83771fc53b0e7618679224a3edc80c801b22b53b0e7e0912f2046006c8b141a1834e3e247e981a121463c848364eb9849e386a714ca331c510b7616e91fc9cef39dc81f4e27aa9e4e8c1cf4e1fa05240cc3c0902c9417282c8344e139c26387c3c08e269d6b3e643c08fc29d5f03bc0708f609d533fb480d8781204d3a8e07680e11e9d37f60b281591fed23767518781204a45946fe913111ba39da751d0f721da40e47f5816511b92c2e2078f65220e3ca489790a102ca2c2a750c0e101ce3b9a74ed4f5047a0cc41b34e77a0721e048214e6b9f523e841a28f909c9b0a949148a0a80cb484c0324541a0b64bf483243b9a4260a9474d80371c9a15041dc4e539cd6394c3c08e76819f083c0674e9ba11e41a4152909b096a00dc9144e9797ae2e345e192b7174d3a4e07c938c95df2bbc8bb48df883e237a747c4d525a10b7e16f91d49d17308463c8c1c9d0f44fc2778f1c9cfb148c7cf47358a0a0722207c40f0e6939d634a856495df14a47af46b183da1d022c5c5170eae1ac4be38aee88df11bc2c5446b88d6162a154c2a92ced23a64748efb295e3ce2474c1cd115a22bc44092ef11d23cdc3918ee4946340dc862905d21d628c47f4440f81da103a664c10713b51476396851c8aa7154c6644e6f87aa0d9a733c24521a9172607e85c89c47097c9d14c65849e4a7a382d0bb1c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28cc4eb8a0d191a02c40c88a7f2bee42848c7816701ce275c7b28c95012e0a4c9eb811705721e742bf4117a20e441433b90608163199c1ec89d7141a072408b811b0161325664b90a1231e3d940738167012e55e40e64c8d9e523c9c33b8f068163275c53f819b1dbe02c405787bd0ac90f6608d8c8d02360f6406381c90cce045c06384eb051629fc57e813902aa4284794887790ee50d21ecc3d90ac90c3688390a1231e464c7e09175204603b42c7825102160c3235bd107231e44bc7e09175068e163c35b46678236199a1ecc11b0cd621446d583d8991b199c4eb4c8ba25e464c3fd918e97132e248b148e991d2315a635c48518b10f3e082965b063e5e2c12b83ce965713842b24a3b94761592402c80f100a1f0a08dc11b165512165f4842917f90c1e19b87e715110ba63728bfa82eb102c600409d83da0ba204dc09d01361caa08dcc6b023619bcb44411b831e31ac08d8485039219bc5898dd110ae322c0ba83070271322e3e094eb0f36021c09c8c81841a0d9a242cc6b023603143378dd10f663f343cd848498d7046c2b24b89a2be19dc8434b0da0460dfc873487d90fa2eaa558cc251baa30ea506c0ff156925960ad8fd0929325242f385db19c9252667085df19b515fe78f904e82372bb408d451b850210d4b1243d993de463a13cc7cd0bce15fa08dcb2b023609e4270963484f3046c2708825032619bc5898dd10f2e146c3de83d90f663684b06411b82362caa052c741014a368208dc279038a20944a48a0d0eaa0c643c78ab102364efc586411b838604e408d896484f309e45954b69845e0ba213cc2790326063c412866f141a5acc4a481c916d204e2083c0c3020d2dfe41a92af0eda1dbc66a439d87960f24049427996560c643aa8193031e1e3c3378b1304f20e749014b53af2253f2595c66f13ad2c7e5808bc3081a2e42580c40908162e32578d15f22b619ec84345458f9a539c3ff43d984fe1512147cdfd051e3f4a0d7c3d9035d29bebc583669467453483d867722a128c68a6907b0cf6451a4ebca3113ae19dc33c9182946342748508675212d157e2af8559012528360478c6a92931e3c4a449e984ba50824ebd1890cf6463a4b2c66f0c65146e2708755104a2c4c06382790a352576440890492931e4c07f8ad491f7176c7b147bd8f1e1ef2474cd671b9d237e62d8c0117da004c61848dd97622ea40098baa913f19e48b1483d8f9a20f228dc51b0f1e1d02390c64b0aea1c82408c0f913ad1ef63c987408f1735dc6ee811d14dd1e263a6826d1d051b0e07680e71e2516ce128824f226516360bb97fa8aa31344b29453591f658da28ac57526510fb651f83ed04da2e2a274cc430c92307a1ebd7cf18850c3e3ea938f255d06be1eb8092835715d499897ce812b20b44ce9285233e2652001c84b0006107c2108415103221440d581af189606ac00185d90aa2101441689a710ca1b0c6078095183d06be210841f000617646f78d371b9e32bc6d188f5281a26944ce8923250a370c62f97cf26b611d46f38645000a1cc428a41ab8006312c20280030b662ff40d58d1f192a0c9447a874d04da4adc2c6899d1d06337c6a5919f02fe0e94a708c5109d24aba0d5c0031742101441689a710ca26748cf92851346245465a80030bb21d3413692b7061e14cc29a840502fe06ac0d78e830a2e1eac9734535a9c2307c32897cf255e33ac6ac83a518a10c3e202867d0c8a0c3c29a47238c96310a382cc0f0a6e307a361cc8d1b2632022a8c405105a269c4328d6b1b2635ca29ac67d0aa214d22d9cdef1b9e32bc2d9936902fe267494294e11b36379a2d9cd371b0e32bc13683251bda4da22a8cca50c9619f229ac6511b6914562c0982c80071154001450b8e8a494c73244998e8a492a187c58109c260b2152c7452c86399200dcb01085a2eaa001c01b036e000a14dd1c5283d069e25894a88007006c0d78002815708ac06540838e5e1cec28c4003803606f43bf830f0036215c22491a500061fac411845309aa560437184050bb25a04152808d02aa05c420f8421082a1c543bc88b90c8a16dc370949501061ed41d088dd0535020eaa794950b6e19143bf93ab0f7a1d5c27585d90b36484436184ff0a2202ac041853d11ba2e54474919705ea069a041c7bd010619f44ae89550dea385c5c4440f88c612bc24b43b98cf2073a1b0c917092d0c3e40c800280cb19244a4400380060ee43bf801b00060194152c8570c8611240d791a480cb000c3bf885708921fac03285bb02e2211c39687372ff61452032c77f0006215c0328645089238ec20285d91d16525429e829b8cfa25644318e6480cb000c00d81bd0efe006c42b87eb0892211c71d845708a613ac2ec859b0a3e1334ac081af292a3a2c29e80648007006c0db884b000501963de8065054a387c7e78f030536262a032c7890f7a01940e6429ba5d2575a032c8ad115e226497780650e463f144c58f7480cb3bdc7788011822255d2001c01b037a142c20285d90022000c397873b104a00043218c29187e14643a2882b0aea11d4be240038022006c28581bd0f7a06ec408881d0c021fdc00185b50b7e218440394df06e20a6c03240b994122caa032cff900ca02e4805840f1c9902e651981cd1c3622cc7de8a350cf244845068a6c80cb3fe4032900b1d35019671481cd1c36) (ReplayFast.packedGroup 6 0x370603b807d0ad936de08284d115e536d6428856c800717ec0014daf80fa01dc2b345c78b8e054214fd269180d029614f80a49b2730846c98bdc9b4b181c0034da3a432003c06587f1300932ae1e187510f92003cb1180cb0fe232aa6cdc3c3001d306e3f994390b8648621e0c3c11835364e5f8801d184536466d08e5b051105a60b281689b1320948f940ad815a1d020b4c15b02d23f426c3cd870fa61f6462d4d8797d61f345f643a79e2a2f5a1d0c3a7074135e6262811a9acf2fbc2158bac92cb14342b2411b8a1a55aa058c11b0162259483548e391c6287a60dcc1b189535967248e4a9ac71dd43364d5b8fe60e8a6accb91174a2e3c00e8ba29aa73eacaa74d4b982630445f7801d17b535061dd88df085a10ac5ec4cdb8fa6336a29bc5371bb134e61298e669a6f094c12690a69a571b549e343779b6e0ddc7fb4d118ba234443e08ad69a3f19448aa45af8f9a1f642d7499b8b02173c2e887ef1335344e33d907299b71f3c6b248f98fe623e2652d07919b63292569c5cf00aa2b4a688c7af0f6617422d7c7d51ac5081e2d78031040e581a577caef0a46149c7ae4cf981f247aa675cfd520c641bc82a80091e7d18066758601230e12ec8b54cf7852207fa675c4bd19d5046e0b3811a99db3ce43c08f4099d712dc25f9172869f0d3cb774601897213048b745ff8c0217fc04940058df20012672c049008e3cba1a7c703069d3326664845e868b3f947c783451f35338688790b31f512496324892499bf12f49134cdb8cee19d483b4cd599aa60e266cc5cf266e174426494ea99af453c2d3900299ab19cc7008d1299770984358c7570d61168e0be86088b3b16742d14caf8dca2dac9288a98994b452433d907c947f1b8c24481d117f514d62158535147d0a9617a82a485931d8c1644c978af6191c5a04c958f9a1b5a2d0c5a10b524002030c7c50e1a01842668820902f1b9440b4c738fae31ca649c17f197932363b186e51975322e8f1942699031decbc74c738fb231ca5b4cde90026356a14cc74905ea09ac14c430f8d4e0c3a13fc27f16d10dae196836a98e71f346a94c6d8486087a589c2170a0d29fe6d28d9100263502537d243105929a63e6980a926b24d4a094a3399b2335c00e8cbe8b4b450c8a085a51ffd28366958dc0930b084c9ac497d926a41d24b0c91d0de5237632c860a90ff2584b81441d8646107240bd85912c229e2406c6e52d3915f6354857d13111f8e23a8004874f25f41d3405f89ce139402f803084fb1d1c13e47bf8a724ae23dbc7450ec2399430589a5134625a449886e5130a16843fe47058dc63e9235bc7e30f8a540a333d525105916ce3ef832713110cee75f911083ef0a1419d81f68aff4464804837b21b5002607180088ab30b0c16390c88a1f3a1c8a542db84a63efa0c3cd2f14d104fe04f80e5027e061c29b82da894f2fdc2048bcc842b097c10a4087811e021a211c79d0add02be0578d88878321fc38243bb91ba2ef2116c4cb2dd102860509587045a00c204ed54f01390b3e2678d2283e307c4167828886ff0c4cb32430d902e20343e142098e661ce43cf4027a0260a84013967a827f037c0c39533291903161bc813e80d3103471b400780d22bb4003850e817709ec59d4069800e10bc33791510176108c0e1866f000e0e741a0837f0fee0f54850918f225e059c03488ad1162226447583bb07820dc41228253199e439c8c991ed018902ee003866f0846143c31a86331626162418684a7041202ea211c0070846143e6148c4f186a337461f44238846001c337949507aa5acc0c98b1315f23202211c007084619bc217839d22a1108e3378007292a143c1ea818f094e108a287c007085e001c337830d861a454227ec851292910be6d88c4e84130f0c104800e87cb1e5422f43d988be0f3442b43cf97f2313c5ce92b7176d0e761ce840d18e50e7667c840b18d902ee1ea80ba86ff4dfc6bc840b19250c365fc8409179d0b4e1928e82852b15944eb4087810e15b208dc15d02350a3e1a59476823705a47e540b182ca05647fa4007800e02c4b4b81c2822f39cc14a8ed2800f02c408d81c50cce28cc003844f08b22e2453f828f20824284811912f07ca04441bc842f28ea0ae407095871ec9001e05881c52956001a062d041231e408c062917e800f02c43338a33023629fc0038b89208242847b29023013e3a8c73d4007800e07144eb80ff089624ac3cd90a1231e3d9408b828f225e45d4a6e8ea30b665eca15bc0ef28e90a5633d8eda85271edc3df83a08267407c1bf90e2818b0444ad640b182360f6405886671466275c1498a7f2d2e072450680c509fa1424287839d10ae0a5422f83cf1f8242848c78edf225e45d416983470b1e04cc7b2429582de0f3415b429393ae28cc275830d034a32342ac8b8905261e7422c88571b561fdc14781052142408c89780e706f221dc70d829504a6091485f919321ce134c2bf954e852728cc2758117052636ac850918f02ce21da2accc8d0896113c14781170526325c43b90a0861b275c0e480c50a1215645c48dab0f363f048ba8007231e408c25c858f061a533422c8cec8ab3275c0e48509018a28cc225844f1b561e6c64586b6873b550c2ac816f073a0ada1e7cd29079e0ada506d27b023a10ccb68457f826e2b84049825d14dd02c61ec811b0cce)) (q (ReplayFast.packedGroup 6 0x22744128d529a1b38040ce94089a0704749f34355822a053cb3c835499af0d6caa74ccb9a5e2772656c1772d2e4a3c08a922d243616d4a1c451d8a1a14748154aab86f628ee0ac94909443059c6df496f913a390c7d543558b6a0d523adc4d31a451476ac393452d4e08a2226ca211e6907a633d912c83b719e433b9122816744943fd918a8087106c0219289089e5532021d2890836031c3ad81db08c2010c0598ce3062e064401884830a3207a43d991eb09bd07a6241875b14761462059d28903b60c2467180c70836010c55591cb089a06fc09c80870a3e120c01892cf0165076e19e818d2705010e20d8461248e09ec4b7928904ba031c021864103b614740e2848303d1000e0018b3c995301b40e74c7fa3be07ac917978e98f330840098c149867314c0098c2a95f7132c8d88564945b102c5c7487f90fe6162375c48d0dd6521a05ec4d10179234621386a4852f1d349b488d1052d280e3e48b2912f9280651689d5139a4adc4f249a980a24cf21a9ca890f8a1b04aab978b06a6388a28ac4dd0a2925f6208945292eb5a5c2a3493d8fca38ca49ac0e101de14ba463c7cd300511e60a9811f08f122de21687d9303902b69e180ac910f1f34a32948326290ade4a78865127a187433f867d056e4a6243ec6e51c4121761e18da28f6f221cac746f591ea10346544655a8f6507a318c76312e917b631b96e68b4b1f3c3db459f91b2309a2c5c02501ad151e20f944c8a8321f47798c008a4f1ed41cf44f7a08e332c82388b70caa305a26dc27b08364e0c0d6976c88f34a3ca8e920888ef1d548fd442790aa01621f4d16122a6163c7d64385ad4e4d1496d43598136543a02cc84f00b10a7e3298cd0844b30b40098bfc83cf004c5e0413b884e2ec202cc0590c7a310c0f38059027507a60c68a0282771d143b086890c7a19044298b6b134a268c4ce89551262467c6138a051812280462287cd2abe10940f488d917ee0dc42158bb5044a30cc3f9813b0a4e3102112cbb506e2280450283590b3e1b8c1d28c4083d3109420a8cad188207a41b8962f1bee2e6c7428c1883d31054212876117c635aca0c93b325622f3419e8191075a5a74b7086e3047630ca0f3c0590c7a311a09dd35f134624c44d289690e961a9c3af87cf0dca31c463c86312ec636a412285eb0bda151c2b88dbd2b490166320805903d208940f3926910a6307c9af899d233e268c49889a512aa49a43a58cdd0ec2364c09d829f17e230843e6955f084a10ac2938bae82770dc49af899d233e26944b48c9109ee49a426d85750b162bec60e935f133a1d2c09d963d07d22ffa0f4c0590c82214c0f3822519ba10543a5926919224d7c0bf89a513462674958946b12aa24c48cf8d8703d20aee5f49271177507a6a5f946b2492109492283ff07fa32b439c8287067a34fc5d78541085a351a0f3cd4f1809016602c869b0c8219cc4298c31182615d426d874b26be13dc64889a5134626744d48923119e255448a91d31802316451588df18b606040c18371027631540f38bd70812308c7098993148e5ce4bba84770dde07a45d2950f08423ab468141e794561d2c20f8d9b2a2251340fc8ba5025206e4136840b0b2e164c14b847508f217b417c95991df904ee9af89a3126224544d28955133a1d2c3728c7118f2510cbb186312c7a5c0c6d681e7048a17ac2a382bb26f10166344864110a6304c20a935f134a268c4b4895511ce24c46188c9102fe4ac4a358c5917da316c5df8d8730b2315402c87ef0b4a34445eb8c231baa04ec63f832313260afc1c2405998b625f461e89351b9a04a4b7084750dc601646ea4225981e4e0460141e988120c94515837104da53ec1528bbf08620e9448086e3118e217437a822503f607a2152c7650549324e3f28acb14b916963e4832f14ba2b5c2b88c928b4316942d08cd695cf2b9c9534ccb916e306214fc29f182d32363e78c8c91b3236462249b592621d143af970318e231e4bb186e52886090c02585eb0f060dd44da4ad382922b4a293d197257a5b0c2518d0c8597149c4398223059526d60788cca8b5f26d42d74b13933a467c4d289692f4a49b44c684251625387e9218cd28a171d84285446388c6125a70ed73118e124d66098c5b186230f449a935e9c2f2fd400e8be09c2714d462c4e11923a5842705c029005e13945534e03a736572a67fccff137938062088a5e9bfb316c61885dd187937de6208be301522ed26b5cbe3085a2ed269fcbe1085a2eca2f1cd3f003a35aa2cfcb6b134624c44d289550e8a1d7c3728c7918e218c4b8197630b3e178c12297409bdf2ee42158bfa92fb304c62d8c3d186225f49af4de99876495c6104c8b8e96322a3b5d39918b508ee3f78abf16361daa02cc411065e08ec904825f089601649db954d0e66508257dc2ab2abe314a36dc73709ce2bec36d4de7969a11245b04dd9a4a25ce26eacbd718b60eb45f64dcf97fe10a45f54dcd98b6304c61e83591861370e3e687d7187514d6609853918450b4e20482d28a231dbc29a40a1809e028205cc7c1017113fe27f851099b70c8c6e1488d904a2232211c10508451e8e34a945a89f31f3466d427f8ef609fa05dc413017508b627c822c8da74a4c4bc84db0f461b4c30d4dc3885a3bba520c4c91481010e3208042911b18fc446455b8e9a156a1b0c36110bd) (q (ReplayFast.packedGroup 6 0x1ce40ae8b8715020b845728745030a25fc43180c11cca2a94205951114c5061653c975b2e72298c1788b0508424a1a0aec85500a60154b41875d0e725d0c37187f100a20b840ae8fb10f8233c40c2415d926e26c4498815d061e2b6a0aec937136224c40ae8b4924762cc20aec937135e218c4d88931136625543e6837100a6011402887450ffa53942a280cd02ba0ea41e7853f0a760e8cad2832d137506ae42a92970d261a2402a805306ba1b8cb39967d0dbe101c5668ac714d606ac554874511864adc542940f1471101e203801d0d261a240d589e4880f1a4c34481ab089a2b921aec64510aa4a5c349868906ba197c20387cd09222aec9de8ab2880f101c5c344918fa627ec9d48a0686bb4a5c322805500a61244370846d0e721d742bd87d306ba10544cc86708af71fdc5668ab718e615ea248c6450f9606ac2488acd156e1db42bdc835136224c491d8ab289231f2c1aec44d06b906ae3dc87bb00f201dc03d807d082a19c4c2081aa889b00740098b3886bb2b9456d876d106a26c4498830fa4762b62158c85510a60ac44ff806505620c3c50e86450cbe0d74203cb65080e2ce21aec0650cbe19144fd835d0f9a4ef4503435da7022d7a187d2970cc62d12158ca2500ca1a3415885dd13f50ac602a804f00a2405c7998525201d06ae0ca93d506ba0712032c2b1109e27cc158806500324a5c02a804f140e285c52c89ff0c9a12448bc853d143a212496489ef1ec50196158807900fa01943248653168626a4425861080cb0ac494b807900aa013c00c830f1ec606ac29e917900ca0e4c5968c49187d06ae964807900fa18441c98b3119a206ac3a187e2861f0ac4187801900aa01442ec85cf089a2d244248be5164d113602a80510bb2173c1589297168a32bc4258b4a861f0064027805500a211342cd830f0a7a38345149178861f00642bd859b252e1b344a68939061e2de424887db179e16aa187c055009e21249648f630bb6177c59a42b193e60c3c57782b11526194c5bb859b00f20154027807d0c1223ec59c42b195de0c3c4f9807900fa1bf45bb8b510c9226a42ec8611167206ac4ad847505611bf6577830f13e61c6c02a8b4327022d245938c0b0dfa4ea43ea8b448e370c3c4f9865715de01e402a805300a201f44d4861107261f9440e9673258615c43e0871b07461f643ea8ac295df0c3c4f98055009e2bd459f89a90d2e2bba59fc055009e2d449348c070c822bba57ac30f13e6194c57a8b3910aa33443a28b8695eb33744fd430f861e27ea1bac2531a350c3e4f9807900aa013c03e8af50ce62d545b28c0b0ca20c3c59f860911f50c3e03c805500a601444d487e5072620749619673187e15c43e08b571ab60c3c6248abb21ba0dd488f4b558ce601e403e8b551352286e50d861096ab2d54328864d16a12d5603e80790ce6182402a804f1ec6176c4ff4af593e6312c9bf8b7716aa286c5a19257135e218c9af8af5189f18fc02b4c4b93e6281c02a804f0c7a2bba624c053009e1b1c7a4852521c130fe02a804f23023da4292918c986b01e403b807b00fa5702605c05500a201e403e86110b9e013c3288f6317f32f9459a85df164d2f9669285db16952f3e5a485db16610c361868e5c82e71d8c0b94bb78c924d1a577caef26212e760e28ccd03912cf620f8d9a962703fc0644af994be3642507c2b7134d1e163e48af90f850b16a72938b1d7902de3a5876d0ca24d7c4d2899d1246249c8cf91cd267649fc41a80b7058a1e84c1d47299efe46c4265956309011856138918489fb213462b43e780b21a921f1c0e701c23c6cac38f54879f093c129878485571994706408588220cbc7374019a92a212c27e8019010a2f9462783eb16790066a4a83cd055610e44258c4f185213f45fc83cf173a50041848421092a302c22f8c490e964d7c937801910a21a9c3ea89a3133a312c8cf89790c8a18544c483e307cd18562b88575187e18cc31c81b51c850f9e1558439292a0f3c5ce8421079a0c2422f80191096313ca008c0b0e961254624926f26be13f45fc8321064a0f9ca978bcf1c82151c6568b12879f52541e682ab0872212c6278c2909fa2fe4205874d26d20f3c3d58321064a528c5e782330a8e31240948b130bb229221e7c4fd17f2102c9b4899d233e268c3a6826d292a1f9c15584391096313c74183cf179e6114b11854704665a5c62482fd0d4e1f549578c3f0c2a26221e7c4fd17f209b4205874d1d0605fc9b4899d233e268ca4a82ab1096313c6148a0f0f8a58ec4288c4918964abcbd487290c8a30d405c893c8557338427e8bf9176e313c21582ab1b762f3a155cc4f176e13f415583ce967b214462542ab89fa2fe421582aa930b1b8c2ec8b3c855752544c2870718920aac6254abf90963132394cc3f09fa2fe43a28a0f189e1d84a7288c3134a26745db8955233e10e49918c3506fa3124bfe92ae86fb1fcc95e8233232e1dec55f828309460df459b814928c113f66708c4f09fa1ca46254ce190965252394c8330e522f948e8946902fe30fcbfe84988e53313c3ec83eb16d610b44ce8bb7233e4ad4bfe89788033068c0ce83cd289a2f3c00c8bf912f658bc5ce954f081a338200cc19d289a30a40cf81dd179e1024192817f08ba21444258c4b189e1d144618e83176e1ca413696db00322e7461f8e43055a) (ReplayFast.packedGroup 6 0x35ec1738d74932b21343fb884f087a52542758f190fa21d2c2ef935f05d2549c4d38d730dca21945fd97d30cf90ba62ef899484fb1d1c4aa827d05d25ce2236c22f08d92656326935a92eb4e2c414494d924a32bc51f8a98926f021c4eb48fb8f5e58822e9c54d0ba5084e3e4940f04265b2c13282ac823304642b181be87230cb43e496972b960e449044045808a41ac834867520dd236e3f9943891ab046409c42df81f20b7a468c97514c921761e1984501961fccb4b437388222172158c1d9056105a694185870b5605a41b94297881609b414b48c990aa0f9a42ec7c9104e0b848e884330f7e0f141428e0310b9227e22d84511a1922363278dc929064aba443c7ed3089203e08e80308d871b0c83180e91e11201640284c9101e1b542e2935090f712f4260917a8d3705c434946898ede341a1f3c6890d361a7434b83e69093566453687869073181c4eb47e384e20b4a3c2c1192f8517d60b385f4803b00743c24729803a1ca21f3c01d07cd0df600e837c8fb700744684043803a010a3dfc01d14051e2e00e8c92884f00742134059803a01623a1c01d15cd1c6e00e8e0a8e2b00746f34711803a36da0bcc01d02f11bf600e8da4869f00741a74207803a081a2ffc01d0bfd1b8600e8cc88dbf00746ed41af803a06ba003c01d000d157e00e855e8dbb00743c540b9803a02e2369c01d11a91b2600e8db88d8f0074a4b462d803a18b2349c01d15291a4600e8a368cc700745214653803a272a31bc01d241d005600e80148c2f00743884609803a1b222f6c01d16e116ae00e8df48af700745b7456d803a2d822b0c01d16b9155e00e8b58890300742404545803a29d2181c01d060514fe00e8b4c8a77007459b451b803a2d9a27cc01d1499136e00e8b3289230074597448f803a2ca2246c01d1649118600e8b18889b00742ab4407803a2c421f8c01d0ac10f3e00e84608747007457e4373803a2bda1aec01d15e50c3e00e888c8563007443d428d803a2bb20f4c01d15d5076e00e8ae2835700745704185803a2b7a0b4c01d15b9057600e92a4819b007456b4093803a2b3a03ec01d159501ee00e8ac880f300745624077803a2b02032c01d1579017600e8ab880af00745574055803a2a9a018c01d0061014e00e809280a300744ed404f803a2322022c1db03d2449a010c02122c219ec8ae40218cee377a00fd15b113e421a00ec01d10aa28740108745003e013c3eb924d12f1007e00f8056803b01dc00e807d1b6a01140108833003e19ba022d4950042013c3278044809f007c4ff4045804220cc00f949517f201e400e94590a66015402990e522fa215c3cb804f23221b1c596827916f9007e00e805d00aa014400f85cf00f201f450d8019003a01dc03e856d00420114032895912ae49948cf92af00f61dcc30b407b96ae265458a4065803a0084022805500a2007c2e785d91b1901163258a06803f007403b807d00ca15b4032804500f60084419866d02fe1914010819513ca007c90383f1139a10142048319018e0ab410989d8803f0084212842b003d0116032804480f701940108833008a53843364065803a017634f86911351015e02e8021804230d2027c05500a61e5c36e4021909e213401040459b5e0072010cdc10039007e02789d4803b007400f884b1449007e61a8045003e215c0328a1d0ec219141718cd3106a10943ec89dd079a332a00fc01d10a2289200ec04500ca00743fb8857252e1914a4a8a1d16d6268c49889fb0bce236c4ad8b14803b0114032884d004201ec027884d0fee007c00e8a00803f01e402a801f00fa105402b91d102d20ff202bd3b500ad013e029804f305d007642687f70c8a014c6d98057292a057400e8185019900763fb8d4100390086022802100c900763e68839135e218c0d5801d26be2ab20d5d35f15a106166928b38819b2c8c9ad8b048043113c42687f700ae0084066815d80f20154028807d0cda19bc31187f31535033621287f70c8a111c3bb933f04121b8ca4a80cd13f5008602a8021009e146c219815d0f96371c27c415d884a1fdc322807900aa007c03e8c35284e1d343a5815d02d31eec3e092630cdd057602b84db148a18fc33640cd910e2b940098acc80f7313c336404580ca0574158885306ba01ec02280cd0f7e2c72066c645255e26cc4b48d9d13e501163228745255e26c449889b312aa25a4349868d0ce601140278051035636741b997630dca5c0c4e0848f02d24d9c2f680cc80f701940ae82b110a60d74349868d0d12191403d86d3030901ee03d815d0d8a0194158885300fa0d743bf87150e8a191495789b1126226cc4aa89690faa1a4c3468673008a013c028830f06e65d8c372970302d21ff406682f10c6e0a34259865f1612270c292896719d90a36022804f138a2c3c24689670a4a3d020c2c745255e26c449889b312aa25a44d787d50ce60114027805125ae061457f8ae9137e0dccbb186e52e0612340b493670ffa18dc9134185a55e26bc96b8673166a4abc4d792d70e8a26c449889b312aa25a43b387d5008a013c02897630dca5c0cb4d816926ce1ff406682f10c6e4b8c0c28cdf2f7e0a344dc435d90aa2872187cb5f0cbe2d2a158c84f186905764f982b1142e01940ae81ab90a628920c2c4212ea5057694b868d0c8a015402988550356465cba196830dc6)))) (q (q (ReplayFast.packedGroup 6 0x217c75981b3037239640738df881431a9c3fd825309821bca032c38f1d220014758837100b61a9c0328ebb0ff6094c26086f312a223c41df406f8d52163c23e4065871e3a441cd839506e237cc3558065053a0e6c1ca8df30f6603840a680a11d12019412d838f1d220014758837100b6013425981211d5a03c40378ea70d6a003c73c922d007238541a485208243001475884b3009a016c2698b031cb203b40378ea72e321ad427585091cf235b46fc40e181423a24032825b071e3a440028eb106e2016c35486a70b361714755804d0966125c48f891711de47d41a0922d1c2a00dc00596751cb23ab42698b02814303840a4814703563ab40aa85c50b063aac09080e501d6381c0508df882ab0384032838f1d220e6c1ca83711be61aac46d81550f850386032838f1d220e6c1ca83711be61aac070829d8f8650e40aac6b3245a39e470a834919fe0802070c39b072a37cc3d980e10242053675584c9147903861cd8df301c23ab40778f471cb1038612d84d31606396407380e11bf2381c16b95868243001475884b3009a01941c78e9100b61aac0378ea70d6a003c73c922d007238544348349138d01be0028eb1096601341b8805b0d521a9c01d959300ea23b44908907092e11f42ee858f077a522c70a406584b60e3c748839b072e0e540028eb11be601ac03983550496093c3d981211cf23a240f586b505b23a9c032814d1482055475591bf1c4e05ac357806f01161c2418f82d10da21d042d5934a829b1ecc0028eb100b637cc35486a70b36170c2e581471d6e3aac0d584971d5a245c41885230cea24a42c78eb30aaa525470a81b300b31dfc02c4065871e3a441258e7906aa04846f9824f1d121ad475381eb05b21ecc035839707360e540028eb1100a3aac18582a3053a34c40aa86d100ca166c71f85691eb63ab40a68e068617096c8df816b0e1a01ba0aacd3109f211c2037c6a9035639140298ead1c0e040407e85251cb237e433d84ef0a9d00160b8806f02aa0e2473f838f1d22512c1aa82530496093c3d985b51d7639e474484d51a46553c0f586b50c1a0c2c357800524d50e260aa8df3048a0904123849b1d2239e475d87f30b6a0e244d0449b848a091c1afce912bce3aea0aac49b095a0dc435586a702aa39fc1118873118a012c0378e15006e1aa44558e3f021a216c04c835f1bf10ee607783b886bf22ac72c8e15006e05c402d96d9005a070c1af8ea710163ab407784b710bd202e2689066893712b41b886ab0d4e055473f8223119a248403786a90b3616ec2df8eb71d56581424d8ead0a52381ca558699acd606fa256c3710d561a9c0aa8e7f044623344908df30d5212b42cd85bb0b7e056475b8eab1d76581424d84d51d5a14a435088111c0d12b61b886ab0d4e055473f8223118a012c0378e15006e1aa4a2f8e3f021a11fe42d80991bf20ede0da8eb282ab0dc41c7839507363a4423f8e5902aa37cc1db87b31e8d0ede1db86991d650ede02d8df30d4e181c70787f7101612b41df8ebb12c223b20aac47f1cb20e3c748839500de385401b837100b61aac35486a70b3616fc755804d112a3a9c25784971232247c47f88ef02aa3acc0d181b5076e38fc6fc812b0132216a44ac5b502e237cc26688951d76202c351968091d7095c02e4895806e05c40ac851d123e03744778053137a095473c451d8b7e3aac026805b02b212d4afe447f80de0e3c7488e1502e20dc44b9851d1d4e133423f9393115a22c448b88eb137a39e40ac835a88ff05c423f860c8a3b05c44b9838f1d2201bc70a803706e23acc28e8e1b112a1fdc02695551d5522564b9805b112a4a7c25d8eba92e703bc0768ead1d12095c349451d80de385401b805b1be616fc755804d095e4a7c07780e701c23ab46fc8e070d2a134428e489589aa348c30680dd08ff1fdc70d435b8d6a3aea1aacdf3048a094c1258e7f1d7639e41ca839b1341058e22c8e8882c3534c71f41598d521a9c2cd85bf1d5612d424b41578486091c74486631d7505560b886a908fa11fc44a89ab095a12ec2758ead1d563aec35081032cb216fc30b897280df37cc656405b8d561a9c037805b1cb2057c0b281591c2a3a44716815506e20e3c9168e7f298e018a0aac05b1cb20564716815f1c2a059474881671d6205546f9835480b7016c22d8e9102c2056c70a928f1c59018e355806280b7016c7588163137d018e1a0835b00c5016e02d8e2d02ae26fe70a89bb83663aca4dcc0990b1706c46fc4071833a38fa031c2011cf1016e1b8806300b601bc35586a90d4e162c70380710212047408a8e3f1c2a027c0b0885b1d2223141c782231cfd01c61b8807100de05546f986ab0d521a9c8cd82032436166c2da8eab2872125c48f88cb044626ea2c5c07100de05546f986a90d4e03d42c5919b0406486c2cd85b51d5650e424b891f119626e44ddce7f071e3a4491681611c2926e635586a70442088c15c837101aa009497c4373a8320dca4d4c9a516d51d1e3a38dd926bd174e2c085d32a2d266609685e90b2526560a480308c63137431847238e161c8c6f1494d850e06441ff470b8c96006213ec84f132a25346be87eb0efa212c42693e5189a35c46c1864504fa1c2a4a6c84d17fa25345a7899517e925365fb884b17fe2fc4677897f129926564278995157e2654426884b18ae) (ReplayFast.packedGroup 6 0xfc71f928f1c2a37cc449805d1d76019474886b5010356ac73c40658b0a0c3435a808080bb250c002804728f2166c9478e15006e00e4744800b1d5a03c402d8251097e147475885f70d3a3aca023c0391d12016c72c80471166075a023c00b1d5a0014354891b008e4fc44fe859b0b7e3adcb028eaa808f246c002928f1c2a396401b800b1d5a00e4744805b0d521a9c75884bd008e3aac04684971d22166ca8e4047807e00149478eb32bbe144c0df403f800a4a3c70a803700723a240058ead01e2016c68193892b3a49ec72c8e911d62166c33d824f097a05844a289431182243451a929d029a0284755804b1cf23aec73f81eb2bdd002e002800b1d6200fc72c8d0309964be4947802d14ee121c28281c6807f002c75880050396567497c928f005a29dc0df400b899600e4744800500b6017472c800b007e4a3c70a806502de3a44023808d2cae3aaa046c24f01da0134259808d253a259c2cd88930bb6054c0849698808f011c703805d000a4a3c34c40479bf200e474484cb0bb20174005803f00ca05bc748824f1cb2001494780ed00b6011c07b81530b3602347558467299e3adc33b8019084e0722046c6a90d4e12cc1b04065800a4a3c029932501fe06fa01fc037006a38546fc816b01fe014a005c23f011a022402e8e59099600e474480050d561aa4992814b02a24a3c71f80250212047c70a803f006e3a443638aa31d7639fc260804b01ae002c703809f10b1017626580391d12001402d86ab0d5205b45818d03020608fc71f947927ce4a3c0128109023e385401b803f1d221b1c5518ebb1cfe130402580d71c0e038c04f923e807f3854012823f0d4e00fc75d82610eb639e473f83490b7a0ae416080d51c0d00fe70a80250b3637cc35486a7098202844b5896d122e22ec24b814d1d5639e435c81268073001401c84cb007e3a4402e8e5902da2c0c0d5823f04ba3aec73c80651d6202844b688bb029a03869478e1480cb05b40028df301c2053c40395be80bb00e401f8e91000a01746678e1502b23ac434d8e55047e097471f80651cf1056601c81cb1d66176428284270845017601c803f1d22132c0708eb100ba19cc75985050845038608281710d3606ac496823f04ba3aec73f80e11cf100fe131803e80bb00e4265805d0b36072c0ac81610982057475d41618bb2016c2fb84271d65057670a803900b637cc03984b31d56119c36786ad0d6a39e40a688bb115e2c84116964b1c0d05662ec8039099601742cd805b128a2504460890d1162028475d8ca91c2a072c0ac806b024305340aa405d8b36041402d816b0dbe06ac029892d1d223aec11f825d1cfe39e40708eb10ff6130470880a08073017401c81210b3639647568eb10cf612f407781599d62396402d8eb3084e27da090c1211c0e011c0028ccf1c2a00dc02e8e591d5a00e4758867b097a03bc22c8e9100b64c0402d966910da3aec12581558d6a39e2090c005199e385402e8e591d5a00e475884bd01de11647488153006e00140158fc71cfe012c1228e2e822b4ddc75540f7816a57ea01cc05d1cb211647488ead000a37cc0b884cd00723aec1328e4502ba381c07e8df901ee053c40a860c81ef1aa42cd85bb0b7e3adc75588a91116581201cc17101de001402d86ab0d52094c25f80391cf20974029889101fa381c6fc8047006a529404b851d10b204240a7403984a6001401c851d1caa333c71f8e1500cb530c0a6405d88b23a4400280651d621334331805d11d63aec69c825d1cfe39e49f880e180721a9c0ac851d03ca247a032c10102da11647488ead00b61aac35384bd00ca24b40298e7f047e099412e804b1d7639e4050803912d62544486807510e6260407282211bf2381c15c957c80cb12f40b680050d521a9c26784c31d763aac050896b122e125c2cd8150800b016c0028eb100ca39fc090816f071a3a940708ea7022a08fc12382431d763a240ae81ab020203dc07e8ead1cb2381c6fc867b058e347208ac1151c2a00dc0708ea70242019473f804b000a3ac41b8805b0d561a9c11188731196055412f81611d1200fc75684bd294a21ac6fc80e52956381a01fc4cb020a00fa0b0c12102aa097c1b886ab0d4e019473f822310e622b408a8e15006e0384753804b000a3ac402d96751d5a132c581803f1cb203fc9ca8df882ab0dc435586a700ca39fc11188c511760384753812102de00147588e7914160a2c0aa84bd09823ab475d81ab04ce3a2418282911bf105561b886ab0d4e019473f8223118a22ec73c8a0b0242045446689511196385401b80e11d4e05bc025805b10d603743638ebb0de20bec0b141158242019473f83710d561a9c08a922d286e0d0473c82412991038609080651cfe055470a811501c20904a1b8e7882ab001475884b902420e3475280651cfe0dc402d86ab0d4e163c0378913120e232c44b8223044e090c15c82c71d12381c07b938d02c104860328e7f000a3ac41b886ab0d4e3a441228223118a23fc0908e1502aa3a9c100c4b900dd055674880651cfe09141b886ab0d4e088c46288bb024238540a68e79000a3ac4466895101420d6a0a6c6ab06920802090c0051d623a441b886ab0d4e019473f8245044623344a880a11d760384753922d001f1ad400740e186e21aac35380651cfe088c439804b000a3ac402d803b0972)) (q (ReplayFast.packedGroup 6 0x452005c6a90016017475884b9040211ec70a808d00ba3ac40058eb3040238540028e2d0d4e06a471f811103660194755842700750196ad6920500cd00ee005805d1d62080470a86a9097211ec2758eb3036639640028e2d035238fc088803b0092016c3558d09098a35e470385671bf23a8404f810510b62164744888310d221d4a2882f3283d017600586a900d63ab40708e590206017423d84eb03a63aca02ec06b1d5a13440708e5902f6040c029823f00ca385425d84af00ba3aec75588c502f2479c45d8e91029a39e2070c06b1d5a038434a8eb281c301ac75684d101c20e6474840e19d661aa400580f71bf20384275847b095e3aac25d8ebb00d63ab427d80e700ca38540028e2d0216016c6f99395196e21dc457834106920a2caf98e791976381c3c68cf881c3039c0358ead000a38b40328e15021600ec07084af1d56342470395f3026103de0358ead09a2046a070c0051c5a012402d8c6510ce3a22035c00b00760014716804900b61aa435384b708f613bc7598df900d63a440da8e5901de03843fb88191d76094cab840e180161aa425b847b1d6613bc6fc80e1035a38fa070c00b0d5212dc23d80651c2a3acc2778df9036a3964077806b1d22001471680a10c0e19ccaa995a107563482050c0051c5a03bc35486a70b3652a49828eab0cf216dc75b406b8d52002c25b847b09de37e4759806b036a3962035c17d1d6601ac75d84d5103e21ba035c0ef02fa1aa400584b708f613bc6fc80651c2a3acc01d80051c5a012402d86a70dc601ac3fb9571047e091c128824d1cfe3a2473c80fd152e2dcc63f406b81de05f40028e2d0092016c0d68e3f0b82223ca0e8341272622b4458889910da28ec11f837107bd0196005803b0d5205dc0328ebb097611ec4dd8e5900d63a4404680051c5a012402d86a70e223a2412880ed00ea2544040c6f30fee02f2035c9bb1cb21aa400580651d7612ec23d84eb007603dc744808110ce3ab2032c177001600ec35484d500ca11ec27580a11d5a06ac74480e11d2203dc72c81030d4201acb2c40f7849e001471680ed2b7503c60d48e3e81c30284756881f0f463aca050c6a900160194040847a811b3ab4040c4ef00e737e40dc8eb280d7185c308406582ee1aac039806d096e12bc7568eab03563a2401c8e5900ba040c46291e7117639e40ff82910b1500e626a805b0072381c07c802710e622b40ea86730f3500e60bb81ab1d1213540028e2d007218dc6918e91001239fa01cc6ab0d4e03fc6fc80391cfe0b0432a8220807303fc6fc80051c5a016c36a95ed095600bc2cd95ef1a560dc415c829b0289009e0028e2d0d561a9c0bb86371a463a4494a8e7e8017002c72c890b1132001471680391d62009c70a817700d603b4077897300ca3a247568e7f1c7e1c445558e9080d7002c72c88ff115e001474a8e2c804f002c72c80391d6223fc4579393001639644838897122623040028e2d00d603b407380ef1d1237e47568711025e3a441a08eb3029a14340138e7880df093c128835e8073002c72c8907112e001471680391c2a042c2c7969880cf169c207406581ce06946fc404783523aca01cc90b0076001471680490d561aa475981a91c7e044442c8099037237e2005c90b007600e40238eb10b1e002c70a40479226232c02e890f10f2241c485803b000a38b4024805b0d561aa40238ead00ca037408080f501f601d47448e071bf2055c12782492b5e025c73f8e911cf20a2c42c8cd702163852032c0471d5a05ec48988cb00ba242c48b803b000a38b435380651d5658642078eb70b361a3c337884b0c0d01964838913000a38b4024805b0d4e131c5b9823f00ea03940788e071d123914496835d04ba3aec73f8e9103ca39e2023c17b1226232c02e890b122e24340028e2d0d4e040c26886a100a61844707823f0fee166c379840f1d763aac0bc8d23008d01760028e2d0d4e12e425b84bb095e3ac47568ebb1d5605ec081875b02f2011e8f3803f9cfe3a4416e8e788073241c44b80051c5a00e41b18e148073242c01d800b800a38b402486ab0d5206c40ce8df91c7e02640888858800b001407080050072340c71f810d00163a9c02d86a728f2166c01f8919081e3aac2df8eb10b1e26b4100403f800a00e46818e3f021a002c753803b0d561aa447f82011d6216fc755804d08fd00e672c800b1d4e001402d86a7251e00e401f8eb12b3a4fc44fe85bf0b363adc75584af08c6006448b81c3115a1a541dc8eac807f00e4002928f1c2a002c753805b0972163c03788ff120e24fc44b85f3014e166c93d8e3e807300149478e1500163a9c35380391d6212e433b858f00de3adc4858907122e225c05396991c7e042493d80670b36118c7554039800a00e475686731be605c426892f9100e184201cc005007d002e002800b1d5a011c01c8e59007f19ec33c8eb113fa3ada01cc03f1c7e00149478e1500723a246f9816d28f24f9c08f805d1d7601940468e91117e1ad4449808080bb0014a3c859b02da011c9478e15006e00e4744800b1d5a03c435486a704a212fc3c0851d0de23ac44b58675122e3adc24b85c71d55011e002928f00163ab401c8e890d4e011c0b6947927ce047c02e891d117e023475d8251097e1e04378408d9c2a37cc0328e91049e048202ec005008e4f9c08f947902da) (q (ReplayFast.packedGroup 6 0x18943a080810f925e7a040c1bb037204e40408ca681ff30cc5fd40218042421494d908881fb009401587f315a503ee3f9923081ef29741b987f481eb09b4169409f813e059c9ef40f1934624c44d386470fa2177c75e82b681d726c44d7893110c64d7c51740e798262fb429b8c2281c3436c87c82c11eb1037e41285d281a31f040b440c5a8122e0a053c62d1aa90286259887a812f10ec443408d88c2081a040c643032e06543ee407f837e18ec0e4406d862601b2039ca2d17b101c62a08bd908562ea2037cbc108122f62036c6ff193101ae2048bf280cf2f5c032c4091801018e5eb805d978610ac5d3401b86e2006c2a0405b978610a45eb403586ee00d2024cf1519e9011e1a28ed0807f1ebc293403b8876465201cc7cd085629bcc05403785ae4b3a01ad0d906ee401c1bd9116804f04441bc815b1a660312008d697251e236c916400f82fa06bc307400ba5de25b2002c02700223ac403280051c5a003c70a810b006e002c753867300fe226c45180351bf23accb2b806709663aaa01ac0051c5a003c70a810b006a00dc02486ab0d52216c04c80970071009e0028e2d001e385408580111d62019403f889b0d521aac0028e2d001e385408580350092216c0058ea7006e132c4958df9012e3acc70385052ca5004601d800f1c2a00dc01f8e59002237e407380271d560014716805b0ce61a2c0e78eb7115a16a40d0403b801e00dc01f803b1c0e00440058ea70e6a154201fc03b1c0e002c7538037099637cc350881080771aa435580051c5a003c70a810b006a01240088df9012e216c44d888310b2009c755803700b600ec4c5958b283e166c24583710572241410c8e7f29ea39e4037824b1d121c44748403b800a38b40078e15021600d402480111bf2025c06f80d0804f002c7538063006d00460078e15000a38b400889211146262c01b800b1d4e142426596571d56001471685a91d6e1a2cab5401180163a9c01b96571d5629dc01480111d7612d40028e2d0d521a9c24b85a91d6e1a2c4954011806e002c753960b051603fc0078e15000a38b435a8e79002222fc449812f06923a440be86528023003c70a86ab1416536c73f8aa11d21003e0058ea7006e132c355801102ee011c0078df90a1203fc01d8a7700a639e401695b12dbe0a2ca0781ff298a009a007c00b1d4e00440bb803709960014716805b00ba003c7448711020a06ac349892d04ba00fc7488ebb1cfe39e446288cb096a0dec45d88a11d56566c52583410b3604e40848142801f01740058ea7006e003c75d84b51d56018eac88eb28073381cb358e3e801f011c008817700163a9c01b84cb0d56003c444803900a6009c13088c51cf222ec67b400f80ba01b4023800b1d4e004401b84cb000a38b446580270206396400788ad1d2900e6008805d00da011c01b81031cb200e475580f91c0e05dcae685291d6e1a2c1c9400f806e002c75384cb008e0044465802701f2381c04b88c1006a001471680490d561aa44408859283e042415c82c12dbe39fc031800f1b0101760238011006a002c753803709960014716804900b61aa4353805d122e2204439803f1d1203a4435890d00d63aec013810301f2396470380392b9a3aac29484971d6e166c3458d4880d7011c0088177006e1a9c040403f802205dc0058ea7006e132c0028e2d0d4e1c440828693125a097401f405d808e004401a803700163a9c0028e2d0092016c353896b10be039c0748e591d121a84331858d1d761fdc379404780163a9c0088177006e08fc3498e8904a209240aa8eba802300dc0058ea7000a38b475880651d66564475584b300ba06cc4908e5911460044078403b81fe132c0bb8a9100a500de01d8035806e00d40398e1480773ab40358e5901de002c75380051c5a016c354803b1d6e19e40238e150216073c4568917113239f40469574808f011c050403b80763ac434680a11d6606a43138e150cd200ec7588ead000a38b42cd85b700e23aaa050ce3f01d602646fc80e1111e229c0358e59000a38b475680ef00163a9c01d8eb1099a1c943d38eb30a2606e4aef8e151d56029c25880710b2202842d4892f1d6e4a148e986870c36168c0c48e911b3e5e9a075c0051c5a044402486ab0d52216c070c8af00d639640028e2d1d5a03bc74a406b80163a9c01d8eb1099a3ab40028e2d0092016c35586a902f601ac71f8111076e37e401a80eb0132216c42c887501c2381c07a8053047e21a425895d72cba3aaa070c0051c5a0444070406b80163a9c01d8eb1099a0014716806b0b36383c3478eb70b520452035c0051c5a067470a810b006e012435586a91316226c42d819f1bf2025c03540718d521a9c0d3406bac52381a01dc06b1cb200ec70a80051c5a03dc088807081ef01ac72c803b1c2a019407b819d137238fa07bc0051c5a012435586a900fe226c42d80350b150386072800b1d4e0014716804900b61aac354885b01a2226c2928141011b2424755403b80163a9c0028e2d00760232068c6ab0d520342046c0051c5a042c01b80490d561aa44c5889b10b63acc0da8df9012e026470396291c7d01ae75684bd01de19ec035806500ce3aca035c05b116a073a033c00b1d4e0014716805b1242251c02e85f71d561904aef406580163a9c002803b1c59017635486a70b4e125a01dc59b0b4e) (ReplayFast.packedGroup 6 0x1d140058c5b105226748cf801517fe03d462292b528d2343a07ac01517fe1d14414899d250a002c62d80f5189a192c92c86d702fe47446c340158e8a002c62d8015028a311200ac00b18b61d14414899d233e39a45f589a512aa03d46268a1318761d8417e8bd511862ef421c837d18a63454957400b826e2ffc3bf874501ea313450f8a23105226944ce89a71246249c4aa928510ca05ec3f58c210a7a05cc166811f04a23114332858127ca28246e88bbd01b604c46088565174633cc62f91cd1c12108435380050976005400586f282f703d46268a1f144630ec61081798e8a20a44d38865134a255429e864d02e60b344ad868104a213042f091ae826f1d14414843701ea313450f8a23134a26744d3892712aa4a144328c21026e0654622811faf9e047a09bc41501ea31348e5929102622e8a07ac84f0e8a316c3b0817b02f22ffc0be8beb026e109407a8bd5083e0f0c6cd951116c607e45d182f1052d03d6617884f02f6316c3b0874502f205f45f58137084a2ffc2158bbd031230ec2b98dc3081203d40608325000a4fea0c4c65f0b02365c2468a092d7d04de4278c5b0ec21d143bf817b02f22ffc2ad8ba302fa2fac1f38c2f2a222f5420482ef064a2a7461d8645026d05f64278c5b0ec21d140bd817919722ffa0bdcc45109e1d1462d8145a4ce308207acbff018226748cf8341109e316c3bf8145188a18f421080f502fe4d5c6f44145909e316c2108bff018226748cf93231876474c4d289550e8a230c5de8eeb17d60c9420487611746051421c837d18a61a9c3ea8dbc82f3101cbb584051876370c46e8c2082df1084394416985fa008a0b1c43508260af20b0c3c3065a1fc421c973e82470a84641409d8f820cdc09184da804718f404e885500450276bb5808911ae0ebc427885517d231ac4748c571be2178c5ba8c8a8113197c46b8161075e5b9431e976b1b2e12340b181e10d4a17e42fe884f1cbe1cdc39f873103261dfc412808908aa11243a2809d268202b4a6a92ab12ee365435f409d880a0bac5308d411b0e4bdc46f40898efe397c39b873f0e62064c0b48b9d295605bc0bc8ab50112357422f844704fe02744bb86be82f30abc083820500a505be03b970882d31cc4b598193031e146a0b1c1610efe197c46b816303be1a8490b85ce82c7197c0b0863d2d661a7c32f858112be173cb2087da82c31dfc31e802282bf1d1c61140238cbe235c9ab8d032b3a008c992415d8fe638ca0acc27d175504de0c5817f07dd03d662b8bd517461d1407a40e1826e03820abc02f005a0c0a0aad697289a11e20a9ca5b08c10396757909901ca3cfa0a8c5b511b5053e0af92332b150536381808f01161dec640834f093e08bc018414584da18641f941438f9a192c3908575151a0c8469683a9241224bcbaa4141844a2fa2098c749177a0b2461040e38c9e30ea069c2fd072102f66578cc48163283c41440798a66197433c86751f0d005607183568013227c42a87930f2e1e743c79419109a01e44288015065e209c00380bd14be0d9caa1843305be333ca7a89e101623fe409886710c8636ac282850d0d86002467588e301a504c605e9543109a005442a8079000e1e4c3c781310e2a18ac9f6413190aa213403c866e817b213400a885500f2001c1e9844b07a2157cbf4864281232e945c7842d171501e6426832f00f2100490e80bd002a209ca0c897d264a1e3c3cb879310aa112c3de836729ea5c2cb4a85cf108619b203cc79d0282114419780bd0e6609ec14287c900f20504048848f07f210943e5828710a2005429988550286157c58981c5037e190c094928f13361914a4a8131180a30bc60a8661186104c60988c5b174630443a7942682870cbc1e8821106cd034e0e688b114424a7c25d91708123024426984cb2842034a0a0c0bd0f92123ca049325050a0a1c00a814107e206540c680310cda173c23387972f3d0506a04832f03c60674538825f241104de2ac8f49057e3d3a098cd2516a502f61e9813714bd005619780bd237a0cbc05e920902fa0db412f8014817b05dc42880bc825f096412a8366824f5b6cb8041218aea192c696898f125e34940098a8d262a1c842c98253064a0caca5b411f8e8a13743b18649153214f40b986cd0a5e14ac33e868104a2038c25a85f48237268c4d891a6822b24bc48a919f1346469a085c0e3049e042a086c3372229042e161937482132ebc32b8bb4820709dc159872f12dd040611a922f1a3103ee85990ad0696443a073d02321ce0dec8974009a266442481390e900123da2041c3ff285a07b200ec7530a310036006885502ee015c18d831d06260c64428845d08aa11642278791109a1e5430386ff292a05dc3498b73003a1cec39f8cad11f2020c2dc85b10cda1824317913915aa2e72041c01f1a822c1c1fd401d89aa13340bb869316e600740008cad05fe5e7a040c001195900760bb85b90b6219b430288252c6a064c00e9728801b0204426800c81030c7418c81770372215402b84cd06361a4c5b9831310a2115422c844f109a1d4c0d486070a32020c36984e10cda32b416a80fb1b26167c1dd87711ab100360bb805710a2215430386ff292a1354266831b0d260c745b98313063211743218825195a116422787910f2a23e400680e701021b246c98d411a3d0206321882502ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4ff43f4823d109a003c0d681950c8604cc6228c431882057c5da4133886e05fc39f873302921f843f586470c3a4a144ab813309061462099c5331d2619f40708948801f1054aa6818d0062065401a800f08b62e240998c270c8e065a099c5db0265065e5869162801f0bb46b28605001d060e21b9444815b02b49b8840282931fb43f487e10fd61eec21b9445109a05245c78c9f193632743a286e502be31749b99419080a31a449d882a82bf087463841498fc221340a4814d8016315a0a4c7e90fd630dc42687ed0fd605240a68cc11aa21d9417a86e50c05053642681490fd630e43f58817176505263dd841526e5030e0618b3a826b192c36b412d8bbe301a093c501281e1c145d54119800e2082011c0230872062202ac0550045041e3ab944d078a366c09a820d04221134271830281f303e4623863d0bfa03e4623816926ae5ca461888d718262f5c611869f0bf6316c5138a2b0ce61a8c9af8855134a3164709895502be264c7db90970dde1bb4096959881f31a5c34f8107184630c42ba85d90d46215462c8b6b1346267448a92850b261644b91812908ea05fc0e185171a4e5bd422a844929560bac07c4107986215d42ec8c13197a4d7c0bf89a51346248c48a859302521a8c0e08855016a384cbba40f98efe176435183e726ae30c45df8c470e8a15d441489a51346233c48a85930252070405a81c30842101414c8ba4805b00b40128149030d02ae055822b040659ca06fc4e900310206040949481930cd41fe40ad85024f0a045c4190a7d01966028c15132630b2003c3d508a6001a02dcbf317fa2fc41738bf480a32fcc5ef8bc91dd630c2015cbb3177e284c5dd4007904a0f341ee8813000e214c425845908b6112c4288809103a206c337893d01be00ac02888d5104a070c0e485632956374caac82e5036e0324578801880a3206c40e88131012212c4298007051a00ae337858101be209431f95df06a5001e1ee885310960f3422d844b10a220944048813103a2184a4d800700561f0431483fd0f0a06fc00c805118d6016c652957f098a16845f08c3d196a2fd202dc06f00b601942148a1317e901464288825079a0f744098861103a2024a4d802b08b6214c42580070c52112c3c28019037e2594010402b88b62074429884b101220941e683dd102621841ed84590896214440d954500560144045949b000e1b2431f80ad15f6006465280210193006c03740ada74600640c1856f0d8101460458825079a0f74430949b000e0f6c0568ca10c7e014417282bd2ab2032408c40ad8116065c0cc8127029a08e2028c08b1412035a015c8252a8a116c40e8853109620241e683dd10262184a4d83db08b2112c428881b00a202b40798107005603e436481190f0a0aa40c18c29073a10bc7914183963e3292015c82505ca1b840f98101165600ac19f41078e7a0b9411c81f3020232040c184a481e70af40798102815b0144412954508b62074429884b10120f341ee881310c2526c00383db08b2214440d81c703de4e8caf48759015a041c2828564815b561c44e80ac838f20241e688130896206c36481832cee1b020decca5003106de5188018830720942c3931e827f44d478b903b1ea204fc7fe4181a26a344c89b413d9d1e0da422f409982620c942048573036e1f4409e8183013206020c1c71d0e4e36f20c0ce8307e61c648eb413d864a26c44d7898910c604f204cc1bd11be06dc0988409064a0264a4a87d1002606f40c0817f030615cc6de871f0d4e166ca53969b24ae191431e848d0c6618d45198a0d0f7211b20c1c7170e961d343a28b8f030620d492b86452a7634ea0c1ccfb293a23a20c0c1b70fa204c419284090ae6060438c8a8e830306f40db80130bba1f4409884090ae653946de89a51346267439386a90d560014467891511c224e4498919f05a624cc194923b2dc258e41d981c70302060c524941310b610841a484bb10d235145c741c796d2495c6a141bd8132213ca4a41b7813252544278131064a10242b981b71ad21f5c6e787ac836f04c47758c5a813304c419284090ae6166c33985db105a181c4d189a710ca02645f58eeb0fbe16cc64b8ed902562da431f8a7f15163712095c00b09f902660988409105a268c48a8d0b025634042b9899906a20c9449889390b3619cc30385db0fa20d0c6e496e10afa0ca43938719000a3b6425d83b305a61aac0de81b71bfe39b404c9734826304c45e140fb81f639aa07fc0ff17cd06ee5eb840d174906e63c887952cbd06d620b8ba483670d648e641b196d626944aa89270e8a192429e952923d245620d7cc4717ee32d45f141a797a615ac5e341a1843a2fea0c7d6271071062e39f873709ce1394bcb853b00be16243e141858aae61040ca8625030905f63a596a082f7274459e414584d6233c2768298826f467c9f5887082632f540f38bc881eb2fc463c8bdc80ab4d5c32f809d02b900ae01580250ac6015200ac015188e03d4609800b1862237c3a28829134e21941468195082a18f429f80191a4a19148d140f58bda237a044c4250d9100560058745105226748cf801501ea364cc2792570ca2385c044801881eb2fdc7348be2802b26748cf955f084a613c32289a3126226944aa87610e8a10543648d6b17c65014b8085ad179a06440c68c412d3a1b8c11d84f68017) (ReplayFast.packedGroup 6 0x3064322820d0919079e429803683ab10f43be80b0826b04d460f883303aa0f844288d9283ab2f745f88d1724e226bc431941b082e2e5209acbdd0fb220cc0a88019026a00541f581d50852345a0f2c1d5175e10e4a7481e3883e014c0aa41d583aa2fc495b8b952a22214460f81d517e210ac1f58bdc83ab214460f83731afe2f720a8cbdd182a07544ce919f10aa307c0f1884f18461f644bc864510a60054309857502a213da0f1c855183e07544ce919f17ba2fc4734884f184507565b58d8e81671d144d2899d12aa467c957883b14ce1a2460e84250166305a0e9cbf126be03048d08c03178e0e8c5ca40b386fa2eba049c41503a61fcc219833523a20b84aa6817f031a324493e899101262674942981128621c2c4298c030166308442a81d51839024e0e991d103221054219954d031a05fc64887f3066a024cb17941b17261f142a285af27522e520e9c1e316d6079432b81d283cb20cc9de87d91b0e21445f441e3933a4a14c0881d38aea2f743ec93bd0c8a05449af8b6b2836300c60f8ce3025d054620a83e1134626748cf9271175e345c21a92b127662f1caa6818d03222c1ca388b1b183904be5ca8b8f0fb24ea2028cbdf182a01443ec8c63135e218c085d269180a4e04a0d8c2d19c62e5a028cc1517be49a4602876d10662fcc0288fa707462e5a084c7370e7e1fcc2eb85d10bf24d0c118838680f71bdc6b7405385fa214c3df88510032014c5fe8c43185a1c8c48892d70faa26bc628868902c22eea029c83310a6006419687c9021253a42838147083e2cf4097807b00a61f1a03dc507065a107c09787f3078e00b4a74885110a60544ad385ff0002077408283d880a707ac42886f90e1a1abc935805300f607741ec410990a60bf421280aa81bb4db45cb40ab90660b540e9403785fa20cc0a687cd015600dc16a86d6806f1d143b087cd16d626944d1899d12aa24c48cf8835106e191421280dd0a6619cc1a087f306e20f0c0f09623308a2d8c3ed88c9006e17640a88b811c0a20041ba8e7281bb1d143b08c610f0d02ae0a687cd05fa310c61693a9183d01d63b087f30f9a17f42fc85d90b36600c3a28e652d36109402e89a51346248c493895512621ff440086e30dda1bbc37283a9076a37bc01680ab00a6037408488d709e6078c21589e317e22fbc03a84d90a7213c474289931242042c207852c83c713cc4e98baf175a01d442f84d9148e14e4490888109ea103ca0f852c8213078c215810883c7328c5f941df97762ff4c258bd283af1de405841d59c3a307a0e9ce1f16d5073e2668e4e81a720941e280d2839b065432141458eca0512083c41f0c82041a0e3cba130ce2ff20e0c42529d106de08a8592834f35844c282cc833b41d465896e082f728644d784091a0a4afc8dc403b82f600ea0ccc27108561dbc96241498032349461097cf188902c6426800e80b72ac432680f4804f0f5c616400f909e0064425814d0162191441f800f17d2307c0a08c2d1a4a055cbf4804f0cd1003e42580b10c8a05344278019001e547c70689ef004e4acc2f683c1036e0672013c14d03321f4c02d8ab101ea0c9c00982e90a7a1d8c3a28c05058a36141878bc9172e107c205882b1c4244dc800878913461bbc01394028163213c42388b90fd602c40a4400f90960534427801903822f7407a800f108e069c33441c1803214f43a28b6b12b626944d38d250bde17c44aa886513ea27e454c81730d021bbc8d741b7803214f43a28b6b12b626944d38d250bde17c44aa886513ea27e45cb81730d020be417d929e834f05345ee80f5182a306402793f5034d067660b8c15238e267c5b5419997be2f741738be082db1b940cb816d195e2f1a0b6c16d2d39065e6578bdc82db265c4c8895510c62a640608bf082af2f4c0a6935b1d7a303c4c8804310c623d45d0414993de050407f8ab101ea4e5c00541418282315a056d389108a4e1a050d7e708820cd4a228823082a0b848e892410076553439f8287031a00c405680a108b234a454188bd2c2e567cb0a82571ca208da056c441066a02b2050c2e1050e47440c68441109e1054aa68031248200eca3480a1034606a40d6845f07960524acf961509be01fa0a4c4412a9a490401d833502660e840a48642814347440c68441109e1054aa6924100760b8419a946906e204cc0508a830742116c0a48669078215942cd90972032154c18841498cd202ce14385448143212c170828723a20634220884f082a5534018873f248200ec19a8373288a56e405983c90796116c10a919d2966567cb0a967f08e646ac26f8e19078215941999183212e437c2a990a5139e059c050929e8167212c8e8884f082a490401d95b905c20a1c0c684412a9a00c439f833506e6511409988bd08be553c0b6819d03ba567cb0a8473059e1b64a8486fb02ae03ec66a8bd50166460a099c84f0163006400787ed026605243f080b10bbe176c6a640b18fda2e3c0a487ed0f961eec21b841507fa06545f1874d0c8e02c2099c7bb030503c607888f4801f1fac3dd8437082a0ff40ca86690f7610dc20a83fd07f60a1c39f87330fda55343f493b3047a1fac9fe818302921f843dc87af109a003c0d481a30266297c22f8f1f25a259ec35e4133886e105422c87b90fd61f843f6954d0f760fec14383fd031a00c439f81492766)) (q (ReplayFast.packedGroup 6 0x1fc024954d079e064400ec01d090600c203fc11d024a0a4c06588fb29ed01263a9819b2cbe00fe3368000803f214442a94950f3a115422c884d00221d4c189831d089e117437e84e301aa00fc97289d7001a070c00f87f3005a066caa68302803f004422a87990ea61e74271845906260c7406a885110aa525422e803f13ae00340a981c90386113c00f884d2b3a3504aa6818d0d2223f407d8035009100fe42688550cda00443a9879d09c62134428845d08aa215437e879108b20c64189844f104a538414684e12f8e362405281a503e20a2457c80fb03ea04c401f815c8023113c22a80110f3a214442a9495040620cc18c8313063a1174766807f162e029c006866d13ad01fe0088455089e215418c831b039a0ff404187b50f325832023c573036d00463ce885110aa5254101883308aa0c64189831d089e11740088ab52cca011c31d807f0dfa00345788a311a822c7c17e866c808f1e543c8845906260044b32879d10a22154a4a82031066115418c831b08ba011c6a0808f162e00344eb408f800220cc32181a90c56512c3a08063163e07b404486510675011e008879d10a22154a4a800103721e543c8845908aa0c64189844f08ba007c01086430352181c314862b0e822be414481f11b42011c098803f25450046101883310aa214422a844f08ba0044a4a879d00020c64189831d0f221e54b248ad5038a06fc321800d194a008458f820501a63502008c79d10a22154a4a845506320c7422e80110c86358c58b8201038a00343ca811680231e744288855292a080c419845506320c4c18d831d089e1174309882508b21e443cc87952c922b5403f81c50f62003431286230e820044653820519ca04fc6a08cab11f6032c09c81ed03e2023c01496770c02059c6b3420590662c7c65583bb1a9627ac039420390a2113c1018645109a081436488df08aa080c3228205089e1b24103885110aa525418c858114125c2422e831d062603541088825109a0c6c17e8c75030e00440a381c900ae18ac22c8319089e1174aa183e50f2232943a0860503e200fc2bd41878fe648dc47c85d70946061a108c581104a213418c885108ba06fc0ba88df001a004465287f312be1752103c855109a3792102c2030c8a215422a83190626214418e845d292a190c58b879d13ae0364006420390aa080a08bc11715a9080e4289495109a02246098c5b186234949ad420188aa0c6422e822906fe0712078c0f117d507fe85b913b0afe40241478fac82cf3c2c77e850f1a6e4a7c0b28167221907ce9fc8bfc82eb05d45d2412384ba048a038c77f10ad006e00d80708097012c0268a2b24b628520f7cfad207a42241f48e2483d75c240df41e5980205245d240f197c22f8c5c780f11781075e5f6882f17c1074e3918c5882a317fc725414988161e2209ac4152a9903d629e808881d71df442684430167028400740978e8a323c52340898112025c0a88019182a02cc6118a13182e03ac0498c1881d7025ca348151011202cc6118b6b133a467c04b8bdd2a6e49e421286450d920b52059c1510032022460a8097086e02cc5ee81d503ae2ebc60e8b8510963082059c77f014102260448851183d022660a8c1f012e0f840a880b3109a308c16a80eb133a467c04483731a2e49c45ee408982a202cc60f8c211a4a191442682d518461f340448097178e3af4a348bdc81d7025c9af85ed1805022604b808907e902ce6108c1f0166213461140b382a2349400c809713e227b43e693bd16b609e460c80eb106a1dbc95a8bae812f025c07a80b31096308a059c09717ba2fc47758135178d025e0a88c150292017c426884b183e308418081d3183a1e943e88161182e2f1cc1e809680bf10e415c837102a200645f889f113da308c0f58c2110a207941e687e7183e339c5e3810d0e8a284c5b583250812305c4d2899d016600b44b4895523a6191416a805f06fa160431c8c1d02fe1a9c3ea83f31b7a09d413985770af2216c48c88c503de2634636850a83df1b9c3748493043e0ec20f5c43902a200645f887cd1222306441281d3183e5ef460e86a70ece1d440f586e318f614cc1c28279172a19146d8874d04da468417e8581134a2f1c3958d3d05a507ae3e681d3183e054400c8911183234944468c7d0cce305c10b82fd1b662c020e9c1511a4a1d1418081d32a4d05265f88baf0292308c21592b71b762e54a888bc6829330540a48c1702a200644268c1f16d6268c48a8d0b02521fb421d8bf10a8e2f1c19297a910963074aae8c20829330544268c1f16d626748e9843b17e22ebc01d8bc7064a10246f0817f234a212c04bc1510032213460f8b6b1346245460c85751332269c432899d250a24c44f889ed18420524a218cfd26ba4b042a4854b253e0ecc3778802807710ec41183c3012e306c01d41d38dc60e9460e415190aa307c3a281d302a2213c6118ce703ce2f1c0f58bf129ca230c19289a513462ebc4aa802308720df460c8c1d0d4e1f547468c1483d7074c0a8884f184651a460c80931829074e0a8885310aa213c6118ce71b86307c3a281d328d20dccb1784f7178e3cec5ca41d390a6308442a884f1846339c6e188c9182e307c3a28bf103a62f1c204803d0c1616945d7864509ee3074b5996a483a72fc442a884f1846339c60b8c1f167a30540e98cdd0166) (q (ReplayFast.packedGroup 6 0x53f2011c11b026e26244ce93fe803b009c017801d105a46842048ba12a222f4a00ec02f003a3164013899d23a6008c3e587d70faa1f3461c8c5118ae0f340298bd300662eec21c9197074a08cc3bd810d005a132458d82830ac1008e4ce919f003a31640118ce71069008e00e8c59004600de3288088805f007462c802707c22fa424287d9005e26748cf8ce7106d00be013801d18b22fa47758bd307c2121419381c726be0e8c6074027803a008c62c8bfd004e2fa43ec8911188600bc4d7886326be17b4607402f803a3164011802717d21f644888c4317fa4ad415d402797fa007462c80230ce600bcb17837317422f4c3a688f5081a26748cf92af18a202a45dd97db18ae25ecaa78026805f478c0e9401d811200744258c56803b00bc5f480230ce61fdc6928013044a007421b800f0e724edc0ab402f805e00dc4688bd2806f008c0178c391096315c0448371006a10240508bfc806b1f4432685db0ae620b49e589a51346249c48a89390686164c93b87250e3e24d40a7402f887600bc6218089004619cc425981f234a589c17e8c57177605fc5e98d25006a478c204968b1bc100d6011935b0c7e303a017c0230ce6184c04484e92f9e253c4d3884b18ae3494416941b0a2a10145d08129289a58bc0f940298ae6548a00fc4952d4a465c1198a4f0ef6007a011c0190046213c20a8c59080e310c4298c572626024c61c402390a62ff462b8141109e31640148bd308120c9441681df134600bc61c802318865fbc02f402f92625ea491d977d18a100a662b80370a8e30e40949075122a041c4d1935f181d009e3e286f92cde5b8c396978e804b10e421083090206067c1ec401fa6ee00a401787b52d8e1ccc955401da3c6037a006c011001a028c3f5884b108e1df439b87391172213ca4a801f27ee319c012801d2a9a4874bae823d02a2117c0138171006a05345f4819717cd0076425884f003e319c9d39495004a063c008800d0fd6007405188b90336377408e8ece804b00440d6800c803f213c008800d1096525400e97d11ba606b44eb401d8146161401d400d90961fac423877d002222e4427889d002e116418b8c99003e525400687c127a20e7c022803f003a11a414a401da92a00940d4814b2412021c00e403f909e212ca4a87eb002222e42ea803f0352275a022c7eb108e1df445c80171932227422c800d0f820e7c9e8884f10965254008803f02ee4db4b94403fa412053407f816d0281003645c87eb108e227400f8029062e1cdc3968011109e00349d394b10bae05c403b81cf109e212c00880250322064c04086432da10036427884b292a1fac42388b92fa200348f5836f0a3e064c321403b8f8216049e8819a803f213c45c80110fd6211c3be884b113a116418a80170e6e1cb4109820b00fa007c09e802702e2279c63b86bb0f6a4f44044814d01fe05046579494804f01f418a831700ee2dcc302880f0bad007e03e831708b2212c3f580111172213c2e897d1023a47ac1b78031093a01dc723814702d61ed4a4a93d1003b32940228131068e197403c8fb50cee3e12008c84d003e0074008875d0efa212c010814117fa2eec138802708122f4c01d8154804f20b404488b918a21a9c4278019134a26745b69285181e5a24013402182664df2008c84b1172007c3ba8c510d4e00444ce91d30efa2eec39c83ff17fa268c39b884f029a05043e7837114ca2f4c20483251bc226242b8863901be41f480183e328e9004600f87390eea00441ff87f717fa05045328bd3081220b200fd195016100463ba8010803b007c3be801d16d60ea404488b90022213c00c8745134a255416689a3126211143728c37177246940d88c40803f4654007401d8e8a213c00c845f05e202240b9897f10c62daa008c84b02990036000845d13ae173408291ea80030c4c428844f08ba00443a9884d0f3a1e4442a9495003e18fc00e81a9009200fca168d410cda00040109649001900fe024803f003e004431f885110aa52543ce8459109a0c64227845d00ae181c3358dab0042011407889ef06f2408202bc313063a0364024803f003e00740d480110c7e214442a94950f3a115442683190626113c22e800d00ae0ff4336948480af350458f8180809300fc00f801d0352004431f88550f221e7422a8459109a1d4c18c8313089e117465580c9052659240068b1f0cda06f201fc01d089e4a3cb4b922d02d62cf442e806d00ad0076008801f0c7e214442a94950f221e7422a8459109a0c64189831b063a113c22e8049007e209caa683cf1d9a297c35888fd003a06fc1fe8513067a19b416a807f01ca4be40f78ca5008a19741a383a680ff0b540ff8091074e103419d401d807e209c3c880110ea6113c22a954d079e1d04143801f0f3a06b40c6801c807f004400f863f10a22154a4a87990f221e7422a8459109a1d4c18c831308ba01fc041803f0db9020e18980490022007c31f845d089e214418c884d08b211543ce87910f3221546a0807f1aee23f405794950ea619b400082d509fe27a40ff407f8c7e52540df80bf0a06054c03f40498022007c31f885110aa52543c8879d08aa116442683190626113c22e944d009206fc064850300ff19b43a98001014a0b5458f833b1d2d012622a8011003e18fc4288855292a1e443ce8459109a0c4c18d844f035a) (ReplayFast.packedGroup 6 0xdc957403d97ea00f45d940b78b026174a8b4095805e017c0218833012a129c416899d233e029e16a92ae812b00bc3ea80430072025495786d7135e0004431935f105a1014204848117dd025601b8018805f006401b8043007200645fd817b1bde109420483250a223bac5f38a11142a017c620882d134a26744d38955233e21940178b9f061202543e580310e8a02246b08a990a7a05cc260868104a203b4ab64095820220d2017c03900862fec2048019012a00bc04440958e9a102441689a710ca26944aa8eeb17ce1f343eb8c53186e024c1e680890f8a069a02fc0430072017c044408d992a002a02fc095270210240498bff2fde2fca021c039003220cc02f804301120b540538095081a02340978b96814f1db45cd874d081a12a4b4d87d90faa31146fb80930a7a0a92046d1d102fe46a424c924b0f9a024c3a68ba28087010cb17805f17c60224b1792692702029c5ed404380be00e441983230fb2022416a876d106a26c44d7886326be010c60493ff1d1a042a03ec833011252b4c28405f80721054a3492b5032a17b429f864500be01f45ed8fb317261d34a3f407d8e964d7c4ce919f255e0234938947f00fa2ee2046d2af17522f9ca23807d884a01f202fc01905160184959844f084a61043dd87b504f60a3420a81950a7e18942f692b528d220cc5ed8bad24e20fac4d989b101c2030c33780d912d2239c0468c0d041e336c9968c110dc617fc08c403980be2e9c05b8039179a51a45e09271135e218c067804313d62f12067d41b171900e605b805f0072101400c88330e16033c1d3962f28d62e340bf90d2819f2e9c3b780ce816f017c5d3876f007200644198063016e129c067c8e5179102de01c805f1066018c00c8e97174e101405b809300022f5453489af10c64d7c2408bc4816f2dac4ce919f2402022202fc0390032017c5e18b1f081650045e28061816e022202fc039080a58ac9488bc102fe4ad43ec8bcd0e1646a201cc03917aa0064082805f2c762f443ea80930ec201845c6803724e5018602f83cd020a10e43f380cf0eb2018418484211bf60ac4a1e405f9782017c65a8bc280bf2f043ec810501261d8402f8b8d26164ad45e6405f886a0c24209805f2396064407980d6820b2e9c0498745265e2f0c0828bc52772150c4ce82a5233e2e34938962f178104165d380930e8a4cbc5e18757020a58bc4bd8b8d2a9e0bd4b3786e30a1504165d380930e8a22dc5e04039820a00040868ba7020e1d2c3a68bc5171a4a2401c8bc2821b041c3a5874d178a50045c641078f9a040c00c41058f9a00643a281038952022206fc159175647c45f740d598aa031661e97a91861028e609817d177d023e0528bb481171884044403184ee2094051808f018a022c06a80312956062c35980de82031db404440f1834e0222077c2cd0111032e37180ca81d7506c5c7407b8efe05ba012c77f0049007603d801c81cb1dfc0f3400180020072032c77f00c9003e3bf800e8187030c00e402b8efe00aa004c0090039038652a801c81bf513c00e40d988ee007206ac3850039032e104801c81931dfc59540bb81760072062d2d9003902fe383801c817b1c0400e40b99d320072059ca57003902c6389801c815f5e7c00e40ad84360072054c1130039029e671801c814b5ef400e40a3ad4e0072050c9830039027637b801c8127214400e408f8eee0072046c7730039022e3aa801c810f1d4400e4057909a0072027c855003900c63cf801c801b06543bf800d188e1d140bf8c3110522674942972301110086426800c80232ed446b8bac801b007400680eb0142004421b8086802310dc425884f0266015c42388b90022006445c8bbd16d6268c4988021195e2ee2010ccb3101a58fa008ccc3197e02f4663400d801a1164425843708aa0ae409980a100221f2452e8c8727ba013c9db8a5b08de3c7c23587332a9500460458011001a115421b894d2a9a1174425884f057200c48e583fd037e00846948f1f19061ed419e85c9011900c60c681cd035a00c402183cf0eae120c694967b0a3206ac35f408b8022003422a8437129a553415c80a108ba212c0e4812301162c5c0c18315054e1ed46c58a7b2d95022e0068455086e2534aa6845d0022070c0c682b9109e010c78f95630605008622e91cb03d50046006845508ba212c21b884f292a023c00881a9199a24dcb94400d801a10dc22b954d057202840ee8ecd011e22e4010823d0115023e05084370125022e0d18332810719249e29280801b10dc099800d0106211c39c91ad0266211c39c8335015a022a041c00d104e105422f854d0f6a0ff40509388801b04d400e808305ea213c15c800d011e006404493710ada472c0d88b9a811f2104059400d82660074425800b011e1b2c0068093908202c2006c01d01060bd442780e1011200643268caf117230dc5cf84130019023e05084150202096422f408b882a117a041c0a1109e006400e84370106021e420800e8107212c00584370e8a1b2445c808903622f8c43f8c408103179c0a1407f90aa053203ec0c9018901e60ca808a80ef106c0c2406d813a02e202fd62f02c5015e0998c84809305948db4045a4361b6a01fc7e519b100ee04a808880671084529401d803a30b2017c76d24e500b643193ff130d009e2ed9477021e49dc65b893901de)))) (q (q (ReplayFast.packedGroup 6 0x8c00c8b6b134e2194513899d250a26944aa8a2b124e1fdc017402ba63a30c2004c0370056008c01c8c010126316c6c38049134624c40048023006e00e4600802b0126316c02489a3126224546c387c91c0204a40218c308093506c0da4043803234942cc931508ea1b8c05740098822002400083a908961ffc06593b68073008c01b802b07c2024c46f403780ae00ae044803700720084015801913de016c4ad4037807200840158019006e010c2cf87eb0f921c3c5bd8665016e0cc425181da808700840058089195e03fa01bc01916d62674942803700721fac3e480190ae22a7c19880430ef2003c21e939d011212244924043807200ac0058019007702240ea8caf03622ee201cc02b004600546c38b6b007200ec21f8b40807700ac00a861305a900e6015801500322dac4ce92850f5600de5db808880570064011802b109630f461882e7011100ae425802b0fca1d143e4802318020cbc20880cd1c6605fc6188c4705aa23ca015c7f70032008c0158b6b134a26744d3892712aa4a14432884b1456289c623802f823e0222015c02310962fb43e4893d06421f942c0860910960f5400c802316d626748e9802702fe05245d2850112c62efa013cb6b134a25542c086390c8a02244ad89851531008e00c8833005e1f240158613006e008c3a28b6b142626944ce89a712aa467c4328e69004e00545f083d501e1009e015802f05fa00640118a130ec200dc419841f01a654445cc855b038201c2011c037005600bc1a080190072010c01d8023004e2e5c612874d256e102c4528bb10ece011e0b08c2a804f0064017802b006e00e402183410076008c04989ef1b86009c202840b289a2e64094864f008d009e01d8019005e00ac01b8039008620b44ce919f004e1c5c3a681fd1731009e00c8037105a268c4988915005e00ac01c80430682024c4f78dc30f92009c071931d262a094c0438a512f2215e4a5b4027803220b44d38865006e00bc015803900860d0401d8023012627bc6e183c30002509c33f842518dd008e1f08bdf17c201cc5c787d70c9e176c53985730e9a2924013802280770064017802b006e00e41f088252a2200ea021c2fd07c22094419803b00e62e3c3a680931b0e040a01dcbdf1066503c05f80ad0dc6361c5f5801b07ea4c5201cc037064e10a41b883e10056209401788330126619c6ac83a3015a352c4f583ba806f00ac0178341003200dc01c8bd917e60bf45fa87d71426193c2ed85730126544408d81150b262ffc5c8893912621d3493b931d262a0b6ca2a4039805600bc3e4801910660cbc1b9803909422f9c1fb92af135e218c20b80ea80730dcc3e4832f0072024c4198411007500e63098833002a284c49e8be0806f00bc01b941900722ec493889af10c6105ca0d8b96807300e4015802f106619bc03c403b80120004a0c80a901ee2c2c068820d03ed00e600c802b005e506419787d906e2184c3e48833127a128400a80890ca21db408d804b16fe24c44d788631052506c38e841717162e8c0488b9f1392087498e91bb0dd6012441e4037805e006401b87d90dae00e45fd80890eda20d44d7886328362e4404e940e80734abc4d788632836049c5c8402b805e00ac01c804300762fdc5f19419105a357c5da403b807200ea021c3e1007200ac419803b035d00e6015802f003200e41f0840b0086014c46c8be308520fac049405387c20064419870b27b64b5c6748bdb135e01cca00801b1109010e5ef8c27172e10a453e83a3180900e6015801900a6010c5ec87d90071010e029802f00560064a0c804317521f644888bb0808700ac017941900860214a7a9631251e0cbc029870b00320f543fb840510661dbc0498499135205fc4aa942d0aba52fc2008425089e0a1c472878b0cd6017c8739023220e44bc073824302b60444ae7405f805e024c1ea84050c862e5c53c86e302a5014e017804300562fdc5f19419176a49c41718092808700ac017804317ee2f8ca0c8bb524e226bc431841728362e6a021c02f003220cc6c3804300a615749e0817f084a252a029d4191066361c4888bdf17622e5c216874d1b4d010e4198d87007324445f9402b805e00641b9802b17ee00ec202803917fe02045f9403981264e04044402b808600e40178019005620b44ce8199176a2ec46448bbc805720cc04980530e8a4cbc0154043805e010c04987e703c6372c0554043805e1014205803907860cb4021936d1735010e017801900862ef4617876f08562392021c3c3065a020406e4039805e0f0c00c80390126010c202840b289a02c45cd8ba301022e5a021c05f008620b202fc039012600bc0b080191882314c3e681211855010e4ce919f1066029a01cc02f08720cb401c81e32c3900e64198070805f20cc01c804300be00bc03084a717ee06bc76082d5176a0e9404786f901190186017804300720064030882d133a467c03480950126022c7608bbd0f9a01f2045c08b17fd025600c8039008600bc0308069105a26748cf80890ca21db441a80a51066024c6c34069905a26944aa88330e8a20bc0348bf51dd63b040eb8bb3074a1b8c0774069905a269c43289a512aa1fbc04486511ac22a6404685d90dc61f1408c4061808600e400c840500d21034204806117de01ec0008480805f010c04a8b1f005e0064416899d233e) (q (ReplayFast.packedGroup 6 0x14f43b189a5124e255454c81730dc609441d28bbf05ea0bdc5d2962f1802019c0058dbb02fe0b0c012864512b614c429785e50bd211941b040258b0218e42108a090192036c7a940138012008c0098067011230f45eb800706e20064618803505ce504200dd4691801002e004802317ae0c941f0800318aa001c0f287e3092a2efa001c00900462f5c36280291802019c192882d1346035400180010016001c3f9800900462f5c0148067105a267460086a70112006c2108481182600843a58cf300622efa00dc0890ed200240118bd70052019c41689a518020c9400586a7174a0794c30817f2272304a001c0230012000c62d802900ce00643af86e501ea3882001c009004600a40338c0100162f5c00380931cca26944ce895523a600bc00d800302fe37840128bbe8007160400c800701260f343f3882501122a6437187c515120c1c0138003067213e200dc00900462f5c005802900ce00bc00c8007012639944d2875f079a300419286a7174a079491e817f09ae006a017c0931cca268c004802318020c9406240298016004ea34800680171a9c0048023188e002c0498c5b0f9e004c61840218012001c01184250872028a009c00900462f5c0038d250aea0d0c4d188f5105a2e94b178066801700240118019188e2dac4d38865133a4a1451389a512aa28ac493800b005d002602b80330011002e00c8caf0111002600480070876002c009802105fa2342010cbd1136e2f2a009c0070112002402b80190b360b9c4688bc88017002c044400f97962ecc0b08c368017001c02b8b6b133a4a144d28955124e002400c87450a7a1d8c0b98a990dc6002c00784dd0c9214bc30f895b013e020a007cbcd188205845da400b85ea06c45e6940f1735002602b884b001600643a280210112003c009800916d626944aa8a990dca2fec6208bb908121852004c013001e001c02b80890ec6006429e80090876212c0058745004200a401b8bfb0fc605fc8d28c3705ce30aa01bc0570067022400c884b195e002a014c02101be2ee4204887c802700cc004400f8032001c02b80890a7a002421d884b0016125445c8421001e199403d82ab2bf200a42048013228a177c5d94029800e10ec45c800f0cca022402b80190042278c4ef817917e9004e29e8745081203040029145133a33cc096400f800e10ec45c86450012125402b80890ec6006429e874500422dac4d2892712aa05cc54c86e303a212244928531176a2fdc1618e608013022400c800700ae212c005874500420d0458f882b134e21944ce91d3134a25541b880230a7a05cc54c86e30dde1bb4372800905725c741d2864517f6284450a8b9f064a53ec17d8431120221b41da85f10dea38d43414009800e015c21d884b001600643a2802106822c7c41589a512aa2a6437286e302e61d8c29e892700122e2c5c88b9f1cc222e40e882c30c8a51f2004c00700ae10ec425800b003226944aa8a990dca1b8c3a281730ec614f44ce91d3124e00841b8802305ea0bec5d58bb9064a0524a7d88b903a210c4322848912061edc2984007800e0024425812a8013001c010800900522c7c0078bc117862e349b4899d23a62d1c0ea8ba6801f00643fb8029000e0084004803700262f645c78325029205fc0078be101322f7a007c02100ae003c8d28779007605b46ab40138012001c014803700422c7c01f80131756015c007815f1bad004e01c8013027500fe0ea80068073075419180392d160fb201cc3ad06461f4c0108bab172223d44d188e7083a06841c0403780422c7c02b843d084a008473289a3133a24c48e980372d3a0c8c20e86e507da2fea01bcbd929f62e3a015cbf508122f2a014c421001200a40038021003204c401b8745001600ac73289a3126200e41808d2501fe3af43bc8bd903aa003c19283bb084a1ea201cc74500422f7c5f9897114a62ec2015c4090056179c5f9403780ae001a015c06f12ea3af2014c84b000d006e3e28026800f00240118bd700362e9447a899d23a626943a6803717da0c8c00384151802079413694fb02fe150489c8c1301121364ba78c550082237a003c00900462f5c00d8ba511ea268c498899d134a06ec01b8bed06460014015803903ca05fc0038c1329c230c40148c3c800f008c01b801b174a00240dd8bd711ea269400289a3126200ac01c899d23a63004a7d842517da0c8c3098015000e269c4328955104a00642a187c500860bc422f81cb03b21a0434288610c8a17642ce86b7007e30f2021c993011100e695a85ed177e304c17a8144803700dc0118019084200e400d80b30bda4acc3a28b6b1826113c4d28089055a248c47b401b8012008c5eb8bed084200e46008043182650040638bbf00363984050404380461d2c4b88bbf0eb20d9201cc0890012008c5f68037084200e40fc80190086012c41489a512460124003809318620b9c61e8195308201dc3da80268093006401b86130046005405d80b5239a0122025c74b009307a4609404380462efc0048bd71802006c73083830126375201cc1f90516008c5eb801905724ad4a008c0100ce304c002874b26be26944d1892312aa23841a693ad18b60eac04980890ec606cc0b9402b804600240498c5b1b0e375401540378046002401b809318b6361c6ea8023188e006416a937b186100de0118c4700e2) (ReplayFast.packedGroup 5 0x1f343a28e65118e26944d1842512d225544708931191a58e400683e1118624cc00c800f0022004c1be8c40801f39944d28955124e248c29c899309b21d1471086ef0dda003c27a895d283d006661b801f0079004e3a2800111ae2eb41be8c0c801f1d1426c809709ea14b4074804d2bfa103a006c001000601fc3e68007001200540058e65134624c4b1c89a512d21d140448955191a249c46384250cb219143b0800d17ee2fd45fd858111ae1fcc1be8bef175601d429c899309b217341619736801b39944d289690e8a02244aa8c8d11a6233c1b8962f28d228145cd8df714f20bd415a826b05321bbc376878703f60b2ca52400b81121d843e687450002309c0068e65118e1fe44d284250cb225a44aa8c25191a235c615806506fa2ec469a82f5001500365e4946900d500263b08001000601fc3e68745000e002404493a90cae2f24b4d8409081a002e5f9962f172d00260008003001a01fa003c001000601fc003800900160054006c0892fde0142004c41f06e61f341a08001289a04a400580e500122dac4d289a3133a25a448a919f20ea49245fa842508562174bee800e8017013c000400986e62fcc00080e5184a54445cb92b708162ec42d28046800f00040018c31000e184c0b4804f002a37f461e874506e615cc20f944d025254440ba8a48800f30c4000800300fe311c0278007083e0dcc60083410aea2dac4d28955144e268c4da8c5502c22efc1388915133a1d14a2681290b2e11d404493e30c6205d40024007868230c462385750002000c03f804f16d626944aa8a27134626d462a8931122a1f2446f832f0822067461e800d0921000e42980018012008c61880090046001c0008373180254445d2826d0e9a000c62a8829134a002c62397bf0111002e00c8023001200040039511174a1d3441489a3122a0bf461e8d0b0252151a001c0090046001c0008161177e1fc41e18373065a1f2400c9511174a05d43a68003188e209417e87c3187a30c441685710bb626944d18a49119e24540948d0106d611d40fc82b50171000e00380010012008ca888ba502c22efc3628019150e1dc40444001804600240058c4705aa30c42ba80010e8a54a404440018012008c618800318aa002c16a8c4700324b5c4ac8001012602a46cc8c5a801700240118bd7000e004c0bf94691802019c192800b105a1c746f64013800e008c004800318aa009405e8093002616045eb80270e361d0ca708a0918020084052801d132a061a013c009004630c4012809318b634940098089003219149ad94e11825009601180091862000c62a80130112166c5eb8a271456001c00c874516d6))) (q (ReplayFast.packedGroup 4 0x4001807f0012001c5eb800d001e1d146de801a801f00043e587d10f9e30f462a865f01f2235ca4d80fd2a2e304c0a384a30e8e1b8c0228d96801b002461887450002000c03f8c4716d626944ce896912aa4a14044876309ba3344b918c8d02fe315400687a10c6209a49538c011d3e48f45df84951749003600480011862311c3a28089053e30f407c800300fe2dac4ce92852e4605fc2ba800717ae289c515800d0c6236f413492a7180100365b589a3126258e43a28cd10c8a1d8c4d28955000200343c1853303c21f6a006cb6b134a25543a280010ce61bbc376800b83c2212402c8e708013000c00480150ec2000403f87cd0e8a001c044800b179a003473288c70ff22694212865912d225545e58c8d11ae2f445e2837d0a7201745d382a52c5e2e32006c0070012002c5e68001000601fc00a80890f9a51a4171924924ae109403181890055002e000800300fe001c004801500161d843a2800d309e5a6c4d889af080a10242068863001e4d7ca3481e117de2c7c46b87572362031c187970517ea005c09486b90b2900360008003000e002400a80890c8a196400684050812103400794690c7a123458f802b00aa01b497f858102123a04105922d071e03ea007cbf72c5e2e6a006c0890cb20004001807f000e002400a800b0ec2) (q (ReplayFast.packedGroup 3 0x1c943d08c550fe20224002859b0cbe03e446b9517182614d4244935f0e8e26944d186ef0dda248c4938955126213d41c589932c7237ac4a9865a800b0224004800f0d4e315438f8727001a001c5eb8745000251a431e8c0100ce53941698005134a05fc21088cf12aa4b545d28bbf05ea3a1414c8787182602d429987572f91003e044800d001230c4000800300fe003c62a876b2c3e1d1c61e88d71825003e000800300fe0024618800717ae00340078763144e28ac3a280110ae615e42bb8c3d11ae304c29a935f0e8e13644d289a30dc61bbc376872b1246255449883a509ea264cb1c8bbf01d2026c137923e8023) (ReplayFast.packedGroup 2 0x6213c00040038002013c0038001000601fc3398745001228ac5138c3117ae00145f68d871baa0054191857516d600b44d1897f1322262475e96390ffe1c7c2ec85eb0dde002a002c00700122f5c6188a2b0e8a0004001807f0ce60034309800f0d4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36577 : (runProg 6 (evenMask 217) (s36577,get4 s36577 0) p36577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h46 h58 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s36577 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3075 u58 58) u64 64),Z7252,(R u1 Z4 1)⟩,⟨(R Z888 u50 50),(R (R Z4089 u15 15) u79 79),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1498,(R (R Z4978 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2278,Z6020,Z2278,Z2278⟩⟩,⟨⟨(R u68 Z165 68),Z3382,Z7454,(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),Z4252,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u114 Z1741 114),Z5134,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6425,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z3609,(R Z7674 u46 46),(R u68 Z377 68)⟩,⟨Z1205,Z4510,Z1205,Z1205⟩,⟨Z1957,Z5354,Z1957,Z1957⟩,⟨Z2699,Z6785,Z2699,Z2699⟩⟩,⟨⟨Z618,Z3829,Z7830,Z618⟩,⟨Z1363,Z4708,Z1363,Z1363⟩,⟨(R u121 Z2121 121),Z5567,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z7074,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3102,Z7284,(R u65 Z26 65)⟩,⟨Z940,(R (R Z4110 u15 15) u79 79),Z940,Z940⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6152,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z202 65),Z3428,(R Z7483 u46 46),(R u65 Z202 65)⟩,⟨Z1114,Z4310,Z1114,Z1114⟩,⟨Z1799,Z5164,Z1799,Z1799⟩,⟨Z2498,(R Z6520 u46 46),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z428 65),Z3651,Z7716,(R u65 Z428 65)⟩,⟨Z1235,(R Z4550 u103 103),Z1235,Z1235⟩,⟨Z1978,Z5382,Z1978,Z1978⟩,⟨(R u53 Z2728 53),Z6861,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3875,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1390,(R (R Z4917 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2194,Z5692,Z2194,Z2194⟩,⟨(R u57 Z2920 57),(R Z7124 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u128 Z3245 128),(R Z7392 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),Z4142,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1592,(R (R Z5031 u15 15) u79 79),Z1592,Z1592⟩,⟨(R u78 Z2389 78),Z6256,(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨Z264,Z3495,(R Z7562 u46 46),Z264⟩,⟨Z1135,Z4350,Z1135,Z1135⟩,⟨(R u4 Z1838 4),Z5213,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z6585 u46 46),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R Z515 u15 15),Z3727,Z7749,(R Z515 u15 15)⟩,⟨Z1288,Z4594,Z1288,Z1288⟩,⟨Z2042,Z5453,Z2042,Z2042⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6944,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u78 Z700 78),(R Z3930 u103 103),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1420 u32 32),(R (R Z4937 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2225,(R Z5744 u103 103),Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R Z7167 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3325,(R Z7430 u46 46),(R u4 Z148 4)⟩,⟨(R u68 Z1012 68),Z4187,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1659,Z5068,Z1659,Z1659⟩,⟨Z2430,Z6317,Z2430,Z2430⟩⟩,⟨⟨(R u4 Z339 4),Z3566,Z7620,(R u4 Z339 4)⟩,⟨Z1172,Z4410,Z1172,Z1172⟩,⟨(R u117 Z1905 117),(R Z5274 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2665 u113 113),Z6704,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u4 Z560 4),Z3763,Z7788,(R u4 Z560 4)⟩,⟨Z1331,Z4646,Z1331,Z1331⟩,⟨Z2073,Z5493,Z2073,Z2073⟩,⟨(R u53 Z2808 53),Z7024,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4066 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1447,(R (R Z4957 u15 15) u79 79),Z1447,Z1447⟩,⟨Z2249,Z5818,Z2249,Z2249⟩,⟨(R u121 Z3026 121),Z7221,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3085 128),Z7262,(R u1 Z12 1)⟩,⟨Z895,(R (R Z4093 u15 15) u79 79),Z895,Z895⟩,⟨(R u62 Z1507 62),(R (R Z4994 u15 15) u79 79),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2290 u106 106),Z6077,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R u68 Z169 68),Z3388,Z7458,(R u68 Z169 68)⟩,⟨Z1070,Z4258,Z1070,Z1070⟩,⟨Z1765,(R Z5141 u103 103),Z1765,Z1765⟩,⟨(R u128 Z2483 128),Z6453,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨Z387,Z3620,Z7685,Z387⟩,⟨(R u96 Z1210 96),(R Z4520 u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1963,Z5359,Z1963,Z1963⟩,⟨(R u114 Z2704 114),Z6790,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3837,(R Z7837 u46 46),(R (R Z622 u14 14) u15 15)⟩,⟨Z1370,Z4726,Z1370,Z1370⟩,⟨(R u121 Z2128 121),(R Z5656 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2884 u64 64),(R Z7078 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),Z7295,(R u65 Z30 65)⟩,⟨Z950,(R (R Z4118 u15 15) u79 79),Z950,Z950⟩,⟨Z1566,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1566,Z1566⟩,⟨Z2328,Z6176,Z2328,Z2328⟩⟩,⟨⟨(R u65 Z212 65),Z3445,Z7513,(R u65 Z212 65)⟩,⟨Z1121,Z4316,Z1121,Z1121⟩,⟨Z1815,Z5173,Z1815,Z1815⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6540,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z440,Z3689,Z7721,Z440⟩,⟨(R u57 Z1250 57),(R Z4562 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1995,Z5390,Z1995,Z1995⟩,⟨(R u53 Z2735 53),(R Z6878 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3879,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1394,(R (R Z4922 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2207,(R (R Z5713 u103 103) u106 106),Z2207,Z2207⟩,⟨(R u57 Z2927 57),(R Z7133 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u128 Z3295 128),Z7405,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),(R Z4148 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5037 u15 15) u79 79),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2403,(R Z6280 u46 46),Z2403,Z2403⟩⟩,⟨⟨Z277,Z3503,Z7575,Z277⟩,⟨Z1151,Z4358,Z1151,Z1151⟩,⟨(R u68 Z1854 68),Z5221,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,Z6632,Z2634,Z2634⟩⟩,⟨⟨Z535,Z3733,Z7756,Z535⟩,⟨Z1302,Z4608,Z1302,Z1302⟩,⟨Z2047,(R Z5466 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2757 53),Z6968,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4049 u15 15) u79 79),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 Z1425 96),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2234,(R Z5769 u106 106),Z2234,Z2234⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7190,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3351,Z7438,(R u4 Z152 4)⟩,⟨Z1023,Z4194,Z1023,Z1023⟩,⟨(R u65 Z1692 65),Z5079,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6325,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩⟩,⟨⟨(R u4 Z346 4),Z3582,Z7630,(R u4 Z346 4)⟩,⟨Z1178,(R Z4472 u103 103),Z1178,Z1178⟩,⟨(R Z1919 u103 103),Z5287,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2673,Z6725,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z566 4),Z3789,(R Z7799 u46 46),(R u4 Z566 4)⟩,⟨Z1337,Z4656,Z1337,Z1337⟩,⟨(R Z2079 u103 103),Z5507,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2818 53),Z7034,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z833,(R (R Z4074 u15 15) u79 79),Z833,Z833⟩,⟨Z1461,(R (R Z4962 u15 15) u79 79),Z1461,Z1461⟩,⟨Z2255,Z5836,Z2255,Z2255⟩,⟨(R u121 Z3036 121),Z7232,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3090 128),(R Z7274 u46 46),(R u1 Z17 1)⟩,⟨(R u114 Z905 114),(R (R Z4101 u15 15) u79 79),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u96 Z1527 96),(R (R Z4999 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2294 u106 106),Z6112,(R Z2294 u106 106),(R Z2294 u106 106)⟩⟩,⟨⟨(R u68 Z173 68),Z3415,Z7469,(R u68 Z173 68)⟩,⟨Z1088,(R Z4270 u103 103),Z1088,Z1088⟩,⟨Z1782,(R Z5149 u106 106),Z1782,Z1782⟩,⟨(R u128 Z2488 128),Z6493,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3637,Z7694,(R u1 Z398 1)⟩,⟨(R u96 Z1216 96),(R Z4526 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1967,(R Z5366 u103 103),Z1967,Z1967⟩,⟨Z2709,(R Z6825 u46 46),Z2709,Z2709⟩⟩,⟨⟨(R u78 Z633 78),Z3859,Z7846,(R u78 Z633 78)⟩,⟨Z1377,(R (R Z4907 u15 15) u79 79),Z1377,Z1377⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5671 u106 106),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u128 Z2894 128),(R Z7091 u46 46),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z7304,(R u65 Z34 65)⟩,⟨Z958,Z4125,Z958,Z958⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R (R Z5020 u15 15) u79 79) u106 106),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2342,Z6212,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z219 65),Z3471,Z7526,(R u65 Z219 65)⟩,⟨Z1125,(R Z4330 u106 106),Z1125,Z1125⟩,⟨(R u4 Z1825 4),Z5196,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2600 114),Z6549,(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R Z462 u14 14),Z3710,(R Z7728 u46 46),(R Z462 u14 14)⟩,⟨(R u121 Z1270 121),(R Z4576 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2002,Z5398,Z2002,Z2002⟩,⟨(R u117 Z2740 117),Z6910,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3883,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1404,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1404,Z1404⟩,⟨Z2216,(R Z5724 u103 103),Z2216,Z2216⟩,⟨(R u121 Z2931 121),(R Z7148 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u128 (R u96 Z3308 96) 128),Z7416,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),Z4164,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5047 u15 15) u79 79),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2409,Z6301,Z2409,Z2409⟩⟩,⟨⟨(R Z303 u15 15),Z3534,Z7586,(R Z303 u15 15)⟩,⟨Z1157,Z4376,Z1157,Z1157⟩,⟨(R u68 Z1862 68),Z5254,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2646,(R Z6657 u46 46),Z2646,Z2646⟩⟩,⟨⟨(R Z544 u79 79),Z3750,(R Z7763 u46 46),(R Z544 u79 79)⟩,⟨(R Z1313 u58 58),Z4620,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2053,Z5477,Z2053,Z2053⟩,⟨(R u117 (R u114 Z2780 114) 117),Z6992,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4054 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1431 96),(R (R Z4947 u15 15) u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2238,Z5789,Z2238,Z2238⟩,⟨(R u57 Z3002 57),Z7197,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3357,Z7442,(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R Z4210 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u65 Z1703 65),Z5095,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z6333 u46 46),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩⟩,⟨⟨(R u4 Z353 4),Z3587,Z7641,(R u4 Z353 4)⟩,⟨Z1182,Z4482,Z1182,Z1182⟩,⟨(R Z1945 u46 46),Z5297,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2689 u50 50),Z6758,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u68 Z581 68),Z3799,Z7809,(R u68 Z581 68)⟩,⟨Z1341,Z4669,Z1341,Z1341⟩,⟨Z2083,(R Z5535 u103 103),Z2083,Z2083⟩,⟨(R u53 Z2822 53),Z7050,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4079 u15 15) u79 79) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1471 u61 61),(R (R (R Z4968 u15 15) u79 79) u103 103),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2261,Z5870,Z2261,Z2261⟩,⟨(R u121 Z3040 121),Z7241,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3095 128),(R Z7279 u46 46),(R u65 Z22 65)⟩,⟨Z922,(R (R Z4106 u15 15) u79 79),Z922,Z922⟩,⟨(R u78 Z1532 78),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2313,Z6136,Z2313,Z2313⟩⟩,⟨⟨(R u1 Z180 1),Z3422,Z7476,(R u1 Z180 1)⟩,⟨Z1100,Z4286,Z1100,Z1100⟩,⟨Z1790,Z5158,Z1790,Z1790⟩,⟨Z2493,Z6509,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z421 65),Z3644,Z7702,(R u65 Z421 65)⟩,⟨(R u96 Z1223 96),(R Z4540 u103 103),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1973,(R Z5374 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z6843,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z645,Z3866,Z645,Z645⟩,⟨Z1386,(R (R Z4912 u15 15) u79 79),Z1386,Z1386⟩,⟨(R (R Z2162 u46 46) u58 58),Z5679,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u128 Z2903 128),(R Z7114 u46 46),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3234 u61 61) u64 64),(R Z7339 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z967,Z4132,Z967,Z967⟩,⟨(R u96 Z1584 96),(R (R Z5025 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2347,Z6228,Z2347,Z2347⟩⟩,⟨⟨(R Z250 u14 14),Z3488,Z7547,(R Z250 u14 14)⟩,⟨Z1129,Z4338,Z1129,Z1129⟩,⟨(R u4 Z1833 4),Z5201,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2606 114),Z6560,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R Z490 u106 106),Z3719,(R Z7737 u46 46),(R Z490 u106 106)⟩,⟨(R u121 Z1277 121),(R Z4588 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2033,Z5424,Z2033,Z2033⟩,⟨(R u117 Z2745 117),Z6934,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3902,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1416 u32 32),(R (R Z4932 u15 15) u79 79),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2221,(R Z5731 u103 103),Z2221,Z2221⟩,⟨(R u121 Z2937 121),Z7160,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3317,Z7423,(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),Z4175,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R Z5053 u15 15) u79 79),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2418,Z6309,Z2418,Z2418⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3547,(R Z7601 u46 46),(R (R Z332 u79 79) u103 103)⟩,⟨Z1162,(R Z4384 u106 106),Z1162,Z1162⟩,⟨(R u53 Z1874 53),(R Z5267 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2660 u113 113),(R Z6673 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u4 Z551 4),Z3759,Z7782,(R u4 Z551 4)⟩,⟨Z1325,Z4634,Z1325,Z1325⟩,⟨Z2068,Z5484,Z2068,Z2068⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7006,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4060 u15 15) u79 79),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1436,(R (R Z4952 u15 15) u79 79),Z1436,Z1436⟩,⟨Z2242,Z5797,Z2242,Z2242⟩,⟨(R u57 Z3012 57),Z7204,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3375,Z7448,(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z4226,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1723,(R Z5128 u106 106),Z1723,Z1723⟩,⟨Z2463,Z6361,Z2463,Z2463⟩⟩,⟨⟨(R u68 Z367 68),Z3594,Z7657,(R u68 Z367 68)⟩,⟨Z1195,Z4498,Z1195,Z1195⟩,⟨Z1951,Z5333,Z1951,Z1951⟩,⟨(R u114 Z2694 114),Z6779,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u68 Z589 68),Z3806,Z7820,(R u68 Z589 68)⟩,⟨Z1347,Z4696,Z1347,Z1347⟩,⟨(R u57 Z2093 57),(R Z5544 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2843 117),Z7069,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z864,(R (R (R Z4083 u15 15) u79 79) u106 106),Z864,Z864⟩,⟨Z1487,(R (R Z4972 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2273,Z5989,Z2273,Z2273⟩,⟨Z3061,Z7245,Z3061,Z3061⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3078 u58 58) u64 64),Z7254,(R u1 Z8 1)⟩,⟨(R Z890 u50 50),(R (R Z4090 u15 15) u79 79),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1499,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1499,Z1499⟩,⟨Z2285,Z6041,Z2285,Z2285⟩⟩,⟨⟨(R u68 Z166 68),Z3384,Z7455,(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),Z4254,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u114 Z1744 114),Z5137,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2479 u64 64),Z6429,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3610,Z7676,(R u68 Z378 68)⟩,⟨(R Z1207 u32 32),Z4511,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1959,Z5355,Z1959,Z1959⟩,⟨Z2700,Z6787,Z2700,Z2700⟩⟩,⟨⟨Z619,Z3830,(R Z7833 u46 46),Z619⟩,⟨Z1364,Z4718,Z1364,Z1364⟩,⟨(R u121 Z2123 121),Z5568,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2880 u64 64),Z7075,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 (R u117 Z3142 117) 121),(R Z7287 u46 46),(R u65 Z27 65)⟩,⟨Z941,(R (R Z4111 u15 15) u79 79),Z941,Z941⟩,⟨(R u78 Z1543 78),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2322,(R Z6156 u46 46),Z2322,Z2322⟩⟩,⟨⟨(R u65 Z206 65),Z3430,(R Z7484 u46 46),(R u65 Z206 65)⟩,⟨Z1115,Z4311,Z1115,Z1115⟩,⟨Z1805,Z5165,Z1805,Z1805⟩,⟨(R u128 Z2499 128),Z6524,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3675,Z7718,(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z4552 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1982,Z5383,Z1982,Z1982⟩,⟨(R u53 Z2729 53),Z6864,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3876,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1391,(R (R Z4918 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2195,Z5704,Z2195,Z2195⟩,⟨(R u57 Z2921 57),Z7126,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u128 Z3246 128),(R Z7393 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),Z4143,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1594,(R (R Z5032 u15 15) u79 79),Z1594,Z1594⟩,⟨(R (R Z2395 u106 106) u126 126),Z6268,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨(R u78 Z268 78),Z3498,Z7567,(R u78 Z268 78)⟩,⟨Z1137,Z4352,Z1137,Z1137⟩,⟨(R u68 Z1848 68),Z5215,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z6588 u46 46),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨Z517,Z3729,Z7751,Z517⟩,⟨Z1291,Z4596,Z1291,Z1291⟩,⟨Z2044,(R Z5456 u103 103),Z2044,Z2044⟩,⟨Z2753,Z6964,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z701 78),Z3938,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u96 Z1421 96),(R (R Z4938 u15 15) u79 79),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2228,(R Z5749 u103 103),Z2228,Z2228⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7168 u46 46),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3331,Z7431,(R u4 Z149 4)⟩,⟨(R u68 Z1013 68),Z4188,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u1 Z1663 1),Z5076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2433,Z6320,Z2433,Z2433⟩⟩,⟨⟨(R u4 Z340 4),Z3570,(R Z7623 u46 46),(R u4 Z340 4)⟩,⟨Z1174,Z4418,Z1174,Z1174⟩,⟨(R u117 Z1907 117),Z5278,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2666,Z6716,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z561 4),Z3784,(R Z7791 u46 46),(R u4 Z561 4)⟩,⟨Z1334,Z4647,Z1334,Z1334⟩,⟨Z2076,Z5500,Z2076,Z2076⟩,⟨(R u53 Z2809 53),Z7028,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z811,(R (R Z4067 u15 15) u79 79),Z811,Z811⟩,⟨Z1448,(R (R Z4958 u15 15) u79 79),Z1448,Z1448⟩,⟨Z2252,Z5819,Z2252,Z2252⟩,⟨(R u121 Z3027 121),(R Z7223 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3086,Z7269,(R u1 Z13 1)⟩,⟨(R u114 Z897 114),(R (R Z4094 u15 15) u79 79),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u62 Z1509 62),(R (R Z4995 u15 15) u79 79),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2291 u106 106),Z6080,(R Z2291 u106 106),(R Z2291 u106 106)⟩⟩,⟨⟨(R u68 Z170 68),Z3390,Z7459,(R u68 Z170 68)⟩,⟨Z1076,Z4265,Z1076,Z1076⟩,⟨Z1770,(R Z5143 u103 103),Z1770,Z1770⟩,⟨Z2485,Z6472,Z2485,Z2485⟩⟩,⟨⟨(R u1 Z389 1),Z3632,Z7688,(R u1 Z389 1)⟩,⟨Z1211,(R Z4521 u103 103),Z1211,Z1211⟩,⟨Z1964,Z5362,Z1964,Z1964⟩,⟨(R u114 Z2705 114),Z6798,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3841,(R Z7838 u46 46),(R (R Z623 u14 14) u15 15)⟩,⟨Z1372,(R (R Z4904 u15 15) u79 79),Z1372,Z1372⟩,⟨(R Z2131 u106 106),(R Z5664 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2885 u64 64),Z7079,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z7298,(R u65 Z31 65)⟩,⟨Z952,(R (R Z4119 u15 15) u79 79),Z952,Z952⟩,⟨Z1568,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1568,Z1568⟩,⟨Z2330,Z6188,Z2330,Z2330⟩⟩,⟨⟨(R u65 Z213 65),Z3446,Z7517,(R u65 Z213 65)⟩,⟨Z1122,Z4322,Z1122,Z1122⟩,⟨(R Z1816 u103 103),Z5174,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6541,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z450,Z3691,(R Z7723 u46 46),Z450⟩,⟨(R u57 Z1254 57),(R Z4570 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1998,Z5392,Z1998,Z1998⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6879 u46 46),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z686 78),Z3880,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1396,(R (R Z4923 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2210,(R Z5717 u103 103),Z2210,Z2210⟩,⟨(R u57 Z2928 57),Z7134,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u128 (R u96 Z3297 96) 128),(R Z7407 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),(R Z4150 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5038 u15 15) u79 79),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2404,Z6284,Z2404,Z2404⟩⟩,⟨⟨Z281,Z3505,Z7576,Z281⟩,⟨Z1152,Z4366,Z1152,Z1152⟩,⟨(R u68 Z1857 68),(R Z5248 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,Z6644,Z2635,Z2635⟩⟩,⟨⟨(R Z540 u79 79),Z3735,Z7757,(R Z540 u79 79)⟩,⟨Z1305,Z4612,Z1305,Z1305⟩,⟨Z2050,(R Z5469 u106 106),Z2050,Z2050⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6976,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨Z758,(R (R Z4050 u15 15) u79 79),Z758,Z758⟩,⟨(R u96 Z1426 96),(R (R Z4943 u15 15) u79 79),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2235,(R Z5770 u106 106),Z2235,Z2235⟩,⟨Z2999,Z7191,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3352,Z7439,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z4196,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1694 65),Z5080,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2450 u79 79),Z6328,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u4 Z347 4),Z3583,Z7637,(R u4 Z347 4)⟩,⟨Z1179,(R Z4474 u106 106),Z1179,Z1179⟩,⟨Z1924,Z5288,Z1924,Z1924⟩,⟨Z2674,Z6733,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z574 68),Z3793,Z7803,(R u68 Z574 68)⟩,⟨Z1338,Z4658,Z1338,Z1338⟩,⟨(R Z2080 u103 103),Z5528,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2819 53),Z7038,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4076 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1464,(R (R Z4963 u15 15) u79 79),Z1464,Z1464⟩,⟨Z2256,Z5843,Z2256,Z2256⟩,⟨(R u121 Z3037 121),(R Z7234 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3091 128),Z7275,(R u1 Z18 1)⟩,⟨(R u114 Z908 114),(R (R Z4102 u15 15) u79 79),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u96 Z1528 96),(R (R Z5001 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2295,Z6124,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z174 68),Z3417,Z7472,(R u68 Z174 68)⟩,⟨Z1090,(R Z4273 u106 106),Z1090,Z1090⟩,⟨Z1787,(R Z5150 u106 106),Z1787,Z1787⟩,⟨(R u128 Z2490 128),Z6500,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u1 Z405 1),Z3639,Z7699,(R u1 Z405 1)⟩,⟨(R u96 Z1217 96),(R Z4534 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1968,(R Z5369 u103 103),Z1968,Z1968⟩,⟨Z2710,Z6826,Z2710,Z2710⟩⟩,⟨⟨(R u78 Z634 78),Z3860,(R Z7849 u46 46),(R u78 Z634 78)⟩,⟨Z1379,(R (R Z4909 u15 15) u79 79),Z1379,Z1379⟩,⟨(R (R Z2159 u46 46) u58 58),Z5673,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u128 Z2899 128),Z7105,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨Z35,Z3211,Z7305,Z35⟩,⟨Z961,Z4126,Z961,Z961⟩,⟨(R u96 Z1580 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2344,(R Z6217 u46 46),Z2344,Z2344⟩⟩,⟨⟨Z225,Z3472,(R Z7527 u46 46),Z225⟩,⟨Z1126,(R Z4332 u106 106),Z1126,Z1126⟩,⟨(R u4 Z1827 4),(R Z5197 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2601 114),(R Z6553 u46 46),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R Z466 u14 14),Z3712,Z7730,(R Z466 u14 14)⟩,⟨(R u121 Z1271 121),(R Z4578 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z5399,Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z6912,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z691 78),Z3884,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1409,(R (R Z4928 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2217,(R Z5725 u103 103),Z2217,Z2217⟩,⟨(R u121 Z2933 121),Z7153,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u128 (R u96 Z3309 96) 128),Z7418,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),Z4170,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5048 u15 15) u79 79),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2412,Z6304,Z2412,Z2412⟩⟩,⟨⟨(R Z307 u15 15),Z3540,Z7592,(R Z307 u15 15)⟩,⟨Z1158,(R Z4378 u103 103),Z1158,Z1158⟩,⟨(R u68 Z1863 68),(R Z5261 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2647,(R Z6660 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R Z545 u79 79),Z3754,Z7773,(R Z545 u79 79)⟩,⟨Z1316,Z4622,Z1316,Z1316⟩,⟨Z2054,Z5478,Z2054,Z2054⟩,⟨(R u117 Z2782 117),Z6995,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4055 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1432 96),(R (R Z4948 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2239,Z5791,Z2239,Z2239⟩,⟨(R u57 Z3003 57),(R Z7198 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3359,Z7444,(R u4 Z157 4)⟩,⟨(R u53 Z1041 53),(R Z4214 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1706 u113 113),Z5108,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2454,(R Z6336 u46 46),Z2454,Z2454⟩⟩,⟨⟨(R u68 Z361 68),Z3589,Z7647,(R u68 Z361 68)⟩,⟨Z1183,Z4486,Z1183,Z1183⟩,⟨Z1947,Z5320,Z1947,Z1947⟩,⟨(R Z2690 u50 50),Z6761,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u68 Z583 68),Z3800,Z7810,(R u68 Z583 68)⟩,⟨Z1342,Z4670,Z1342,Z1342⟩,⟨(R u57 Z2086 57),(R Z5538 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2833 117),Z7051,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4080 u15 15) u79 79) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1472 u61 61),(R (R (R Z4969 u15 15) u79 79) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2264,Z5914,Z2264,Z2264⟩,⟨(R u121 Z3041 121),Z7242,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3096 128),Z7280,(R u65 Z23 65)⟩,⟨Z928,(R (R Z4107 u15 15) u79 79),Z928,Z928⟩,⟨(R u78 Z1534 78),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6144,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u1 Z181 1),Z3424,Z7477,(R u1 Z181 1)⟩,⟨Z1101,Z4288,Z1101,Z1101⟩,⟨Z1791,Z5160,Z1791,Z1791⟩,⟨(R u128 Z2494 128),Z6512,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u65 Z422 65),Z3645,(R Z7708 u46 46),(R u65 Z422 65)⟩,⟨(R u96 Z1226 96),(R Z4542 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1974,(R Z5375 u106 106),Z1974,Z1974⟩,⟨(R u53 Z2724 53),Z6845,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z651 u79 79),Z3868,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1387,(R (R Z4913 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2189,Z5680,Z2189,Z2189⟩,⟨Z2904,Z7119,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3235 u61 61) u64 64),Z7353,(R u4 (R u1 Z39 1) 4)⟩,⟨Z968,Z4133,Z968,Z968⟩,⟨(R u96 Z1586 96),(R (R Z5026 u15 15) u79 79),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2376,Z6236,Z2376,Z2376⟩⟩,⟨⟨Z251,Z3489,(R Z7553 u46 46),Z251⟩,⟨Z1130,Z4340,Z1130,Z1130⟩,⟨(R u4 Z1834 4),Z5203,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6561,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨Z493,Z3721,Z7738,Z493⟩,⟨(R u121 Z1279 121),Z4589,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2036,(R Z5443 u103 103),Z2036,Z2036⟩,⟨(R u117 Z2749 117),Z6937,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3910,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1417 u32 32),(R (R Z4933 u15 15) u79 79),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2222,(R Z5733 u103 103),Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z7161,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3319,Z7425,(R u4 Z145 4)⟩,⟨(R u68 Z1006 68),Z4178,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5055 u15 15) u79 79),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R Z2424 u15 15),Z6312,(R Z2424 u15 15),(R Z2424 u15 15)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3548,Z7602,(R (R Z333 u79 79) u103 103)⟩,⟨Z1165,Z4388,Z1165,Z1165⟩,⟨(R u53 Z1879 53),(R Z5268 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2661 u113 113),(R Z6676 u46 46),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u4 Z554 4),Z3760,(R Z7783 u46 46),(R u4 Z554 4)⟩,⟨Z1328,Z4636,Z1328,Z1328⟩,⟨Z2070,Z5487,Z2070,Z2070⟩,⟨(R u117 Z2789 117),Z7017,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4062 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 Z1438 96),(R (R Z4954 u15 15) u79 79),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2243,Z5798,Z2243,Z2243⟩,⟨(R u57 Z3013 57),Z7209,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3376,(R Z7449 u46 46),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z4228,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1735 u50 50),Z5129,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2472,Z6377,Z2472,Z2472⟩⟩,⟨⟨(R u68 Z371 68),Z3596,Z7667,(R u68 Z371 68)⟩,⟨Z1198,Z4499,Z1198,Z1198⟩,⟨Z1952,Z5339,Z1952,Z1952⟩,⟨(R u114 Z2696 114),Z6781,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u68 Z590 68),Z3823,Z7821,(R u68 Z590 68)⟩,⟨Z1349,Z4698,Z1349,Z1349⟩,⟨(R u57 Z2095 57),(R Z5548 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z7070,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z869,(R (R (R Z4084 u15 15) u79 79) u106 106),Z869,Z869⟩,⟨Z1495,(R (R Z4974 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2274,Z5992,Z2274,Z2274⟩,⟨Z3072,Z7246,Z3072,Z3072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3083 128),Z7259,(R u1 Z9 1)⟩,⟨Z891,(R (R Z4091 u15 15) u79 79),Z891,Z891⟩,⟨Z1500,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1500,Z1500⟩,⟨Z2287,Z6044,Z2287,Z2287⟩⟩,⟨⟨(R u68 Z167 68),Z3385,Z7456,(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z4256,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u114 Z1750 114),(R Z5139 u103 103),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6433 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z3611,(R Z7678 u46 46),(R u68 Z379 68)⟩,⟨(R Z1208 u32 32),Z4512,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1961,Z5356,Z1961,Z1961⟩,⟨Z2701,Z6788,Z2701,Z2701⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3833,Z7834,(R (R Z620 u14 14) u15 15)⟩,⟨Z1365,Z4719,Z1365,Z1365⟩,⟨(R u121 Z2125 121),Z5571,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2881 u64 64),Z7076,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 (R u117 Z3148 117) 121),(R Z7288 u46 46),(R u65 Z28 65)⟩,⟨Z942,(R (R Z4112 u15 15) u79 79),Z942,Z942⟩,⟨Z1553,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1553,Z1553⟩,⟨Z2323,Z6160,Z2323,Z2323⟩⟩,⟨⟨(R u65 Z207 65),Z3441,Z7506,(R u65 Z207 65)⟩,⟨Z1117,Z4312,Z1117,Z1117⟩,⟨(R Z1813 u103 103),Z5167,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2502,Z6533,Z2502,Z2502⟩⟩,⟨⟨(R u65 Z431 65),Z3680,(R Z7719 u46 46),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z4554 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1984,Z5386,Z1984,Z1984⟩,⟨(R u53 Z2731 53),(R Z6870 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3877,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1392,(R (R Z4920 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2196,Z5706,Z2196,Z2196⟩,⟨(R u57 Z2922 57),Z7128,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨Z88,(R u128 Z3247 128),Z7399,Z88⟩,⟨(R u4 Z978 4),Z4144,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1597,(R (R Z5033 u15 15) u79 79),Z1597,Z1597⟩,⟨Z2401,Z6272,Z2401,Z2401⟩⟩,⟨⟨(R u78 Z269 78),Z3500,Z7572,(R u78 Z269 78)⟩,⟨Z1143,Z4354,Z1143,Z1143⟩,⟨(R u68 Z1851 68),Z5217,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩⟩,⟨⟨(R Z518 u15 15),Z3730,Z7754,(R Z518 u15 15)⟩,⟨Z1299,Z4604,Z1299,Z1299⟩,⟨Z2045,(R Z5457 u103 103),Z2045,Z2045⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6965,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u78 Z702 78),Z3942,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1423,(R (R Z4940 u15 15) u79 79),Z1423,Z1423⟩,⟨Z2230,(R Z5751 u103 103),Z2230,Z2230⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7182,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3337,Z7432,(R u4 Z150 4)⟩,⟨(R u68 Z1015 68),Z4190,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u1 Z1672 1),(R Z5077 u103 103),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2439,Z6321,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z341 4),Z3574,Z7624,(R u4 Z341 4)⟩,⟨Z1176,Z4420,Z1176,Z1176⟩,⟨(R u117 Z1914 117),Z5282,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2671,Z6719,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z563 4),Z3786,(R Z7792 u46 46),(R u4 Z563 4)⟩,⟨Z1335,Z4648,Z1335,Z1335⟩,⟨(R Z2077 u103 103),Z5502,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2810 53),(R Z7031 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4068 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1450,(R (R Z4959 u15 15) u79 79),Z1450,Z1450⟩,⟨Z2253,Z5822,Z2253,Z2253⟩,⟨(R u121 Z3028 121),Z7224,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3087,Z7272,(R u1 Z14 1)⟩,⟨(R u114 Z899 114),(R (R Z4095 u15 15) u79 79),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u62 Z1518 62),(R (R Z4997 u15 15) u79 79),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2292 u106 106),Z6108,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R u68 Z171 68),Z3412,(R Z7464 u46 46),(R u68 Z171 68)⟩,⟨Z1078,Z4266,Z1078,Z1078⟩,⟨Z1771,(R Z5144 u103 103),Z1771,Z1771⟩,⟨(R u128 Z2486 128),Z6473,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u1 Z392 1),Z3633,Z7692,(R u1 Z392 1)⟩,⟨Z1212,(R Z4522 u103 103),Z1212,Z1212⟩,⟨Z1965,(R (R Z5363 u103 103) u106 106),Z1965,Z1965⟩,⟨(R u114 Z2706 114),Z6811,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u78 Z631 78),Z3854,Z7840,(R u78 Z631 78)⟩,⟨Z1373,(R (R Z4905 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2140,(R Z5667 u106 106),Z2140,Z2140⟩,⟨Z2891,Z7080,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7301,(R u65 Z32 65)⟩,⟨Z954,(R (R Z4120 u15 15) u79 79),Z954,Z954⟩,⟨Z1571,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1571,Z1571⟩,⟨Z2334,Z6193,Z2334,Z2334⟩⟩,⟨⟨(R u65 Z214 65),Z3469,(R Z7518 u46 46),(R u65 Z214 65)⟩,⟨Z1123,Z4324,Z1123,Z1123⟩,⟨Z1818,Z5177,Z1818,Z1818⟩,⟨(R u114 Z2598 114),Z6545,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z456,Z3696,Z7724,Z456⟩,⟨(R u121 Z1265 121),(R Z4572 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2000,Z5393,Z2000,Z2000⟩,⟨(R u117 Z2737 117),Z6904,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3881,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1398,(R (R Z4925 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2212,(R Z5718 u103 103),Z2212,Z2212⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7142,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u128 (R u96 Z3299 96) 128),Z7409,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z4158,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u96 Z1640 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2406,Z6296,Z2406,Z2406⟩⟩,⟨⟨Z291,Z3506,Z7582,Z291⟩,⟨Z1155,Z4368,Z1155,Z1155⟩,⟨(R u68 Z1859 68),Z5250,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z6653,Z2639,Z2639⟩⟩,⟨⟨(R Z541 u79 79),Z3737,(R Z7759 u46 46),(R Z541 u79 79)⟩,⟨(R Z1310 u58 58),Z4618,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2051,(R Z5470 u106 106),Z2051,Z2051⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6978 u46 46),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4052 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1427 96),(R (R Z4944 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2236,(R Z5773 u106 106),Z2236,Z2236⟩,⟨(R u57 Z3000 57),Z7193,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3353,(R Z7440 u46 46),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z4198,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u65 Z1698 65),Z5081,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6329,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩⟩,⟨⟨(R u4 Z351 4),Z3585,(R Z7639 u46 46),(R u4 Z351 4)⟩,⟨Z1180,Z4478,Z1180,Z1180⟩,⟨Z1928,Z5293,Z1928,Z1928⟩,⟨Z2683,Z6734,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z577 68),Z3794,(R Z7804 u46 46),(R u68 Z577 68)⟩,⟨Z1339,Z4660,Z1339,Z1339⟩,⟨(R Z2081 u103 103),Z5531,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2820 53),Z7042,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4077 u15 15) u79 79) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1469 u61 61),(R (R Z4965 u15 15) u79 79),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2258,Z5846,Z2258,Z2258⟩,⟨(R u121 Z3038 121),Z7235,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3092,Z7276,(R u65 Z20 65)⟩,⟨Z911,(R (R Z4103 u15 15) u79 79),Z911,Z911⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R (R Z5002 u15 15) u79 79) u103 103) u106 106),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2308,Z6129,Z2308,Z2308⟩⟩,⟨⟨Z175,Z3418,Z7474,Z175⟩,⟨Z1093,(R Z4274 u106 106),Z1093,Z1093⟩,⟨Z1788,(R Z5153 u106 106),Z1788,Z1788⟩,⟨Z2491,Z6501,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z415 65),Z3641,Z7700,(R u65 Z415 65)⟩,⟨(R u96 Z1219 96),(R Z4536 u103 103),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1971,(R Z5372 u103 103),Z1971,Z1971⟩,⟨Z2717,Z6831,Z2717,Z2717⟩⟩,⟨⟨(R u78 Z635 78),Z3861,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1381,(R (R (R Z4910 u15 15) u79 79) u103 103),Z1381,Z1381⟩,⟨(R Z2160 u58 58),Z5675,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u128 Z2900 128),Z7107,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3232 u61 61) u64 64),Z7333,(R u4 (R u1 Z36 1) 4)⟩,⟨Z964,Z4128,Z964,Z964⟩,⟨(R u96 Z1581 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2345,(R Z6220 u46 46),Z2345,Z2345⟩⟩,⟨⟨Z228,Z3475,Z7528,Z228⟩,⟨Z1127,Z4334,Z1127,Z1127⟩,⟨(R u4 Z1828 4),(R Z5198 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2602 114),(R Z6556 u46 46),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u78 Z472 78),Z3713,Z7735,(R u78 Z472 78)⟩,⟨(R u121 Z1274 121),(R Z4580 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2031,Z5402,Z2031,Z2031⟩,⟨(R u117 Z2743 117),Z6914,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3885,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1410,(R (R Z4929 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2219,(R Z5728 u103 103),Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z7158,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u128 (R u96 Z3310 96) 128),Z7420,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),Z4171,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R Z5050 u15 15) u79 79),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2413,Z6305,Z2413,Z2413⟩⟩,⟨⟨(R Z328 u79 79),Z3545,Z7595,(R Z328 u79 79)⟩,⟨Z1160,(R Z4381 u106 106),Z1160,Z1160⟩,⟨(R u68 Z1864 68),(R Z5263 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2649,Z6664,Z2649,Z2649⟩⟩,⟨⟨Z546,Z3756,Z7779,Z546⟩,⟨Z1317,Z4624,Z1317,Z1317⟩,⟨Z2055,Z5481,Z2055,Z2055⟩,⟨(R u117 Z2783 117),Z6998,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4056 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1433 96),(R (R Z4949 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2240,Z5792,Z2240,Z2240⟩,⟨(R u57 Z3010 57),Z7199,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3372,Z7445,(R u4 Z158 4)⟩,⟨(R u53 Z1043 53),Z4220,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1712,Z5114,Z1712,Z1712⟩,⟨Z2459,Z6340,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z365 68),Z3591,Z7654,(R u68 Z365 68)⟩,⟨Z1186,Z4488,Z1186,Z1186⟩,⟨(R Z1948 u46 46),Z5326,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2692 u50 50),Z6767,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u68 Z586 68),Z3801,(R Z7812 u46 46),(R u68 Z586 68)⟩,⟨Z1343,Z4671,Z1343,Z1343⟩,⟨(R u57 Z2089 57),(R Z5539 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2834 117),Z7062,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1473 u61 61),(R (R Z4970 u15 15) u79 79),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2266,Z5969,Z2266,Z2266⟩,⟨Z3050,Z7243,Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3097 128),Z7281,(R u65 Z24 65)⟩,⟨Z935,(R (R Z4108 u15 15) u79 79),Z935,Z935⟩,⟨(R u96 Z1537 96),(R (R (R Z5007 u15 15) u79 79) u103 103),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6145,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u1 Z182 1),Z3425,(R Z7479 u46 46),(R u1 Z182 1)⟩,⟨Z1103,Z4298,Z1103,Z1103⟩,⟨Z1793,Z5161,Z1793,Z1793⟩,⟨(R u128 Z2496 128),Z6516,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3647,Z7712,(R u65 Z424 65)⟩,⟨(R u96 Z1228 96),(R Z4544 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1975,(R Z5377 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2725 53),Z6846,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3873,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1388,(R (R Z4914 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2190,Z5688,Z2190,Z2190⟩,⟨(R u128 Z2905 128),Z7122,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3237 u61 61),Z7367,(R u68 (R u65 Z62 65) 68)⟩,⟨Z969,Z4134,Z969,Z969⟩,⟨(R u96 Z1588 96),(R (R Z5028 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u78 Z2378 78),Z6252,(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨(R Z254 u14 14),Z3491,(R Z7557 u46 46),(R Z254 u14 14)⟩,⟨Z1132,Z4342,Z1132,Z1132⟩,⟨(R u4 Z1836 4),Z5204,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6577,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨Z509,Z3722,Z7745,Z509⟩,⟨(R u121 Z1280 121),Z4591,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,Z5447,Z2038,Z2038⟩,⟨(R u117 Z2750 117),Z6940,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3915,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1418,(R (R Z4934 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2223,(R Z5734 u103 103),Z2223,Z2223⟩,⟨(R u121 Z2940 121),(R Z7163 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3321,Z7428,(R u4 Z146 4)⟩,⟨(R u68 Z1008 68),Z4179,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5064,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R Z2426 u15 15),Z6313,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨Z334,Z3550,Z7615,Z334⟩,⟨Z1167,Z4390,Z1167,Z1167⟩,⟨(R u53 Z1885 53),(R Z5270 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2662 u113 113),Z6680,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u4 Z555 4),Z3761,Z7784,(R u4 Z555 4)⟩,⟨Z1329,Z4638,Z1329,Z1329⟩,⟨Z2071,Z5489,Z2071,Z2071⟩,⟨Z2806,(R Z7018 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4064 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1439 96),(R (R (R Z4955 u15 15) u79 79) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2245,Z5801,Z2245,Z2245⟩,⟨(R u57 Z3014 57),Z7212,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3378,Z7450,(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z4238,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1736 u50 50),Z5130,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6392,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3603,Z7671,(R u68 Z372 68)⟩,⟨(R Z1203 u32 32),Z4502,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1954,(R Z5352 u103 103),Z1954,Z1954⟩,⟨Z2697,Z6783,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z592 68),Z3826,Z7824,(R u68 Z592 68)⟩,⟨Z1355,Z4700,Z1355,Z1355⟩,⟨(R u57 Z2097 57),Z5552,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2847 117),Z7071,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z885,(R (R Z4086 u15 15) u79 79),Z885,Z885⟩,⟨Z1496,(R (R Z4975 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2275,Z6008,Z2275,Z2275⟩,⟨(R (R Z3073 u58 58) u64 64),Z7248,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3084 128),(R Z7261 u46 46),(R u1 Z10 1)⟩,⟨(R u114 Z894 114),(R (R Z4092 u15 15) u79 79),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1505,(R (R Z4993 u15 15) u79 79),Z1505,Z1505⟩,⟨(R Z2289 u106 106),Z6061,(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨(R u68 Z168 68),Z3386,(R Z7457 u46 46),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z4257,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1760 u106 106),(R Z5140 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2481,Z6440,Z2481,Z2481⟩⟩,⟨⟨Z384,Z3613,(R Z7682 u46 46),Z384⟩,⟨Z1209,(R (R Z4514 u103 103) u106 106),Z1209,Z1209⟩,⟨Z1962,Z5358,Z1962,Z1962⟩,⟨(R u114 Z2703 114),(R Z6789 u46 46),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3835,Z7835,(R (R Z621 u14 14) u15 15)⟩,⟨Z1367,Z4720,Z1367,Z1367⟩,⟨(R u121 Z2126 121),Z5583,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2883 u64 64),Z7077,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 (R u117 Z3149 117) 121),Z7290,(R u65 Z29 65)⟩,⟨Z943,(R (R Z4117 u15 15) u79 79),Z943,Z943⟩,⟨Z1564,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1564,Z1564⟩,⟨Z2325,Z6164,Z2325,Z2325⟩⟩,⟨⟨(R u65 Z208 65),Z3443,Z7512,(R u65 Z208 65)⟩,⟨Z1118,Z4314,Z1118,Z1118⟩,⟨(R Z1814 u103 103),Z5171,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6537,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z436,Z3684,Z7720,Z436⟩,⟨(R u57 Z1248 57),(R Z4556 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1986,Z5389,Z1986,Z1986⟩,⟨(R u53 Z2732 53),(R Z6874 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3878,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1393,(R (R Z4921 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2198,(R (R Z5710 u103 103) u106 106),Z2198,Z2198⟩,⟨(R u57 Z2926 57),Z7132,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3263,Z7402,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),(R Z4146 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1605 u79 79),(R (R Z5035 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2402,Z6276,Z2402,Z2402⟩⟩,⟨⟨(R u78 Z274 78),Z3501,(R Z7574 u46 46),(R u78 Z274 78)⟩,⟨Z1146,Z4356,Z1146,Z1146⟩,⟨(R u68 Z1853 68),Z5219,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,Z6620,Z2623,Z2623⟩⟩,⟨⟨Z529,Z3732,(R Z7755 u46 46),Z529⟩,⟨Z1300,Z4606,Z1300,Z1300⟩,⟨Z2046,(R Z5459 u103 103),Z2046,Z2046⟩,⟨(R u53 Z2756 53),(R Z6967 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z703 78),Z3955,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1424,(R (R (R Z4941 u15 15) u79 79) u103 103),Z1424,Z1424⟩,⟨Z2233,(R Z5764 u106 106),Z2233,Z2233⟩,⟨(R u121 Z2976 121),Z7185,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3341,Z7435,(R u4 Z151 4)⟩,⟨(R u68 Z1016 68),Z4192,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1689 65),(R Z5078 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2448 u103 103),Z6324,(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨(R u4 Z345 4),Z3575,(R Z7627 u46 46),(R u4 Z345 4)⟩,⟨Z1177,(R Z4470 u103 103),Z1177,Z1177⟩,⟨(R u117 Z1917 117),Z5285,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2672,Z6721,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z564 4),Z3787,Z7798,(R u4 Z564 4)⟩,⟨Z1336,Z4654,Z1336,Z1336⟩,⟨(R Z2078 u103 103),Z5505,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2817 53),(R Z7032 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4073 u15 15) u79 79),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1459,(R (R Z4961 u15 15) u79 79),Z1459,Z1459⟩,⟨Z2254,Z5834,Z2254,Z2254⟩,⟨(R u121 Z3029 121),Z7227,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3089 128),Z7273,(R u1 Z15 1)⟩,⟨(R u114 Z903 114),(R (R Z4096 u15 15) u79 79),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z4998 u15 15) u79 79),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2293,Z6109,Z2293,Z2293⟩⟩,⟨⟨(R u68 Z172 68),Z3413,Z7468,(R u68 Z172 68)⟩,⟨Z1087,Z4267,Z1087,Z1087⟩,⟨Z1773,(R Z5147 u103 103),Z1773,Z1773⟩,⟨Z2487,Z6484,Z2487,Z2487⟩⟩,⟨⟨(R u1 Z395 1),Z3635,(R Z7693 u46 46),(R u1 Z395 1)⟩,⟨(R u96 Z1213 96),(R Z4524 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1966,(R Z5365 u103 103),Z1966,Z1966⟩,⟨(R u114 Z2707 114),Z6823,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u78 Z632 78),Z3858,(R Z7843 u46 46),(R u78 Z632 78)⟩,⟨Z1375,(R (R Z4906 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2151,(R Z5668 u106 106),Z2151,Z2151⟩,⟨(R u128 Z2893 128),Z7086,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7302,(R u65 Z33 65)⟩,⟨Z956,Z4122,Z956,Z956⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R (R Z5018 u15 15) u79 79) u106 106),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2336,Z6196,Z2336,Z2336⟩⟩,⟨⟨(R u65 Z218 65),Z3470,Z7522,(R u65 Z218 65)⟩,⟨Z1124,(R Z4326 u103 103),Z1124,Z1124⟩,⟨(R u4 Z1822 4),Z5189,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2599 114),Z6548,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R Z461 u14 14),Z3707,(R Z7727 u46 46),(R Z461 u14 14)⟩,⟨(R u121 Z1268 121),(R Z4574 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2001,Z5396,Z2001,Z2001⟩,⟨(R u117 Z2739 117),Z6907,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3882,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1403,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1403,Z1403⟩,⟨Z2213,(R Z5721 u103 103),Z2213,Z2213⟩,⟨(R u121 Z2930 121),Z7143,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u128 (R u96 Z3300 96) 128),Z7414,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),Z4160,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5041 u15 15) u79 79),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2407,Z6300,Z2407,Z2407⟩⟩,⟨⟨(R Z302 u15 15),Z3531,(R Z7584 u46 46),(R Z302 u15 15)⟩,⟨Z1156,Z4374,Z1156,Z1156⟩,⟨(R u68 Z1860 68),Z5251,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2645,Z6656,Z2645,Z2645⟩⟩,⟨⟨Z543,Z3739,Z7760,Z543⟩,⟨(R Z1311 u58 58),Z4619,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2052,Z5474,Z2052,Z2052⟩,⟨(R u53 Z2763 53),Z6979,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4053 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1429,(R (R Z4945 u15 15) u79 79),Z1429,Z1429⟩,⟨Z2237,(R Z5785 u106 106),Z2237,Z2237⟩,⟨(R u57 Z3001 57),Z7196,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3355,Z7441,(R u4 Z155 4)⟩,⟨(R u53 Z1036 53),Z4206,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u65 Z1700 65),Z5087,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6332,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩⟩,⟨⟨(R u4 Z352 4),Z3586,Z7640,(R u4 Z352 4)⟩,⟨Z1181,Z4480,Z1181,Z1181⟩,⟨Z1937,Z5294,Z1937,Z1937⟩,⟨Z2684,(R Z6744 u46 46),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z580 68),Z3797,Z7806,(R u68 Z580 68)⟩,⟨Z1340,Z4662,Z1340,Z1340⟩,⟨Z2082,(R Z5534 u103 103),Z2082,Z2082⟩,⟨(R u53 Z2821 53),Z7047,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4078 u15 15) u79 79) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1470 u61 61),(R (R Z4967 u15 15) u79 79),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2259,Z5849,Z2259,Z2259⟩,⟨(R u121 Z3039 121),Z7236,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3093,Z7278,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4104 u15 15) u79 79),Z917,Z917⟩,⟨Z1531,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1531,Z1531⟩,⟨Z2310,Z6132,Z2310,Z2310⟩⟩,⟨⟨(R u1 Z176 1),Z3420,(R Z7475 u46 46),(R u1 Z176 1)⟩,⟨Z1098,Z4282,Z1098,Z1098⟩,⟨Z1789,Z5157,Z1789,Z1789⟩,⟨(R u128 Z2492 128),Z6508,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3642,(R Z7701 u46 46),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),(R Z4538 u103 103),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1972,(R Z5373 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2721 53),Z6839,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z644,Z3862,Z644,Z644⟩,⟨Z1384,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1384,Z1384⟩,⟨(R (R Z2161 u46 46) u58 58),Z5676,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u128 Z2902 128),Z7112,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3233 u61 61) u64 64),Z7337,(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,Z4130,Z966,Z966⟩,⟨(R u96 Z1583 96),(R (R Z5024 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2346,Z6224,Z2346,Z2346⟩⟩,⟨⟨(R Z249 u14 14),Z3486,Z7536,(R Z249 u14 14)⟩,⟨Z1128,Z4336,Z1128,Z1128⟩,⟨(R u4 Z1831 4),Z5200,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2605 114),Z6557,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u78 Z478 78),Z3718,Z7736,(R u78 Z478 78)⟩,⟨(R u121 Z1276 121),(R Z4586 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2032,Z5414,Z2032,Z2032⟩,⟨(R u117 Z2744 117),Z6920,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3886,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R Z1415 u32 32),(R (R Z4930 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2220,(R Z5729 u103 103),Z2220,Z2220⟩,⟨(R u121 Z2935 121),(R Z7159 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R u128 (R Z3311 u126 126) 128),Z7421,(R u4 Z143 4)⟩,⟨(R u68 Z1002 68),Z4174,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R Z5051 u15 15) u79 79),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2415,Z6308,Z2415,Z2415⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3546,Z7599,(R (R Z329 u79 79) u103 103)⟩,⟨Z1161,(R Z4382 u106 106),Z1161,Z1161⟩,⟨Z1871,(R Z5265 u103 103),Z1871,Z1871⟩,⟨Z2658,Z6668,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z548 4),Z3758,Z7780,(R u4 Z548 4)⟩,⟨Z1322,Z4632,Z1322,Z1322⟩,⟨Z2067,Z5483,Z2067,Z2067⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7005 u46 46),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4058 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1435,(R (R Z4951 u15 15) u79 79),Z1435,Z1435⟩,⟨Z2241,Z5795,Z2241,Z2241⟩,⟨(R u57 Z3011 57),Z7200,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3373,Z7447,(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z4222,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1717,(R Z5127 u103 103),Z1717,Z1717⟩,⟨Z2461,Z6344,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z366 68),Z3593,(R Z7656 u46 46),(R u68 Z366 68)⟩,⟨Z1192,Z4494,Z1192,Z1192⟩,⟨(R Z1949 u46 46),(R Z5329 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u114 Z2693 114),Z6773,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u68 Z587 68),Z3803,(R Z7819 u46 46),(R u68 Z587 68)⟩,⟨Z1346,Z4672,Z1346,Z1346⟩,⟨(R u57 Z2091 57),(R Z5541 u103 103),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2836 117),Z7068,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z859 u113 113),(R (R (R Z4082 u15 15) u79 79) u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1479,(R (R Z4971 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2267,Z5972,Z2267,Z2267⟩,⟨Z3052,(R Z7244 u46 46),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3098,(R Z7283 u46 46),(R u65 Z25 65)⟩,⟨Z938,(R (R Z4109 u15 15) u79 79),Z938,Z938⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R (R Z5008 u15 15) u79 79) u103 103),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6148,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u1 Z186 1),Z3427,Z7480,(R u1 Z186 1)⟩,⟨Z1108,Z4302,Z1108,Z1108⟩,⟨Z1794,Z5162,Z1794,Z1794⟩,⟨(R u128 Z2497 128),(R Z6517 u46 46),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3649,Z7715,(R u65 Z427 65)⟩,⟨Z1231,(R Z4549 u103 103),Z1231,Z1231⟩,⟨Z1976,(R Z5378 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2726 53),Z6858,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3874,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1389,(R (R Z4916 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2191,Z5689,Z2191,Z2191⟩,⟨Z2908,Z7123,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u128 Z3243 128),(R Z7384 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,Z4141,Z970,Z970⟩,⟨Z1590,(R (R Z5029 u15 15) u79 79),Z1590,Z1590⟩,⟨(R u78 Z2383 78),Z6253,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u78 Z263 78),Z3493,(R Z7561 u46 46),(R u78 Z263 78)⟩,⟨Z1134,Z4344,Z1134,Z1134⟩,⟨(R u4 Z1837 4),(R Z5211 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6581,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R Z514 u15 15),Z3726,Z7746,(R Z514 u15 15)⟩,⟨Z1282,Z4592,Z1282,Z1282⟩,⟨Z2040,Z5450,Z2040,Z2040⟩,⟨(R u117 Z2751 117),Z6943,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3926,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1419 u32 32),(R (R Z4936 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2224,(R Z5737 u103 103),Z2224,Z2224⟩,⟨(R u121 Z2941 121),Z7164,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3323,Z7429,(R u4 Z147 4)⟩,⟨(R u68 Z1010 68),Z4186,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u96 Z1653 96),Z5066,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2428,Z6316,Z2428,Z2428⟩⟩,⟨⟨(R u4 Z335 4),Z3551,(R Z7619 u46 46),(R u4 Z335 4)⟩,⟨Z1169,Z4406,Z1169,Z1169⟩,⟨(R u117 Z1903 117),(R Z5273 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2663 u113 113),(R Z6692 u46 46),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u4 Z557 4),Z3762,(R Z7787 u46 46),(R u4 Z557 4)⟩,⟨Z1330,Z4640,Z1330,Z1330⟩,⟨Z2072,Z5490,Z2072,Z2072⟩,⟨(R u53 Z2807 53),(R Z7023 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4065 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1444,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1444,Z1444⟩,⟨Z2248,Z5813,Z2248,Z2248⟩,⟨(R u57 Z3015 57),Z7220,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3380,Z7453,(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z4242,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1737 u50 50),Z5131,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6409,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3606,Z7673,(R u68 Z373 68)⟩,⟨(R Z1204 u32 32),Z4504,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z1955,(R Z5353 u106 106),Z1955,Z1955⟩,⟨Z2698,Z6784,Z2698,Z2698⟩⟩,⟨⟨Z599,Z3827,(R Z7827 u46 46),Z599⟩,⟨Z1358,Z4706,Z1358,Z1358⟩,⟨(R u57 Z2100 57),Z5559,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2859,Z7073,Z2859,Z2859⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4088 u15 15) u79 79),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1497,(R (R Z4976 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2276,Z6009,Z2276,Z2276⟩,⟨(R (R Z3074 u58 58) u64 64),Z7250,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36577 ok36577)
