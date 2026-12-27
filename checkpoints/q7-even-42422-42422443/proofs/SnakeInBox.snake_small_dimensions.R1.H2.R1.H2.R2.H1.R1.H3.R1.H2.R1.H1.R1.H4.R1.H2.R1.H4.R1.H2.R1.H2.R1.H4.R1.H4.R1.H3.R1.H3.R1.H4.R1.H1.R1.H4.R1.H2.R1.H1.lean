import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s35878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16712114405) (lf 8560289131788860375062) (lf 90117)) (node (lf 87421577519247) (lf 3424627) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091061) (lf 126456320278586) (lf 16980091061) (lf 16980091061)) (node (lf 16711885015) (lf 1022439174492110918) (lf 16711885015) (lf 16711885015))) (node (node (lf 1384593) (lf 1139548161054572732) (lf 846766893926121508) (lf 1384593)) (node (lf 100616656707747) (lf 12214255623) (lf 100616656707747) (lf 100616656707747)) (node (lf 47834058006599) (lf 136355548954736) (lf 47834058006599) (lf 47834058006599)) (node (lf 1144036915530088654) (lf 6493929531958414721038) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 14026940559) (lf 3522847) (lf 999903577189630008) (lf 14026940559)) (node (lf 12819243179) (lf 6641602572536254922782) (lf 12819243179) (lf 12819243179)) (node (lf 121510062301387) (lf 124807186710548) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789388489) (lf 990874387567788052) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671579283) (lf 3342663) (lf 10671579283) (lf 10671579283)) (node (lf 1499191) (lf 9371981911925203976236) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 1022439172210409508) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7449927759) (lf 5903651740395191353366) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1335431) (lf 8523800631) (lf 999883785980280858) (lf 1335431)) (node (lf 1318945) (lf 3383707) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 126457528238156) (lf 12819325087) (lf 12819325087)) (node (lf 104576584816600607743361050) (lf 738667307118788620) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 10403045515) (lf 8523817073) (lf 6936768496512700645414) (lf 10403045515)) (node (lf 3825606697) (lf 13691297868) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 9372081023002843512934) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 6493974567954688507918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161207443) (lf 3227943) (lf 8560226102284798001212) (lf 14161207443)) (node (lf 1071953479747289230) (lf 113260301500446) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854109071898083468) (lf 846759199962005526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 1044923081459761172) (lf 909411) (lf 909411))) (node (node (lf 14832378011) (lf 3424599) (lf 14832378011) (lf 14832378011)) (node (lf 135801968320663) (lf 9298086853637220974644) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 1022425978875985968) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 8191075027137100775446) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1105927) (lf 66528305946681) (lf 6936723457217891975200) (lf 1105927)) (node (lf 11476967587) (lf 1080950779503951879) (lf 11476967587) (lf 11476967587)) (node (lf 12819243169) (lf 9150611994532729618510) (lf 12819243169) (lf 12819243169)) (node (lf 14832853197) (lf 720652909951582220) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758505101) (lf 3293449) (lf 8191210143922015158310) (lf 13758505101)) (node (lf 12550774955) (lf 14630838362) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 1022425976460066828) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563297027211302) (lf 7674638246268285353998) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 118208171548823) (lf 3522869) (lf 8191291225207982391364) (lf 118208171548823)) (node (lf 132503030833297) (lf 7527082324569524437036) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609573945487) (lf 1022420479841370138) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859787) (lf 936845484885409812) (lf 1859787) (lf 1859787))) (node (node (lf 34636831121435) (lf 3293533) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638710399027) (lf 9150620987438333214772) (lf 34638710399027) (lf 34638710399027)) (node (lf 52232775721043) (lf 127558583386168) (lf 52232775721043) (lf 52232775721043)) (node (lf 958515) (lf 7010555464011580047382) (lf 958515) (lf 958515)))) (node (node (node (lf 335889) (lf 1040507) (lf 8191201133424225517600) (lf 335889)) (node (lf 99517413531813) (lf 837768495663366196) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 138553095848026) (lf 1613893) (lf 1613893)) (node (lf 69825364451359) (lf 8191201122429109239820) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 13892837519) (lf 3277077) (lf 8191291214212866113584) (lf 13892837519)) (node (lf 95119232770189) (lf 16912523388) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 1022421578547707918) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642341) (lf 8191291195521168441358) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214797333) (lf 3195197) (lf 2214797333) (lf 2214797333)) (node (lf 6863008549520194945170) (lf 9371783753541599313964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843418129) (lf 990879885596262432) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177957) (lf 936852081955274772) (lf 16175177957) (lf 16175177957))) (node (node (lf 52231030431767) (lf 3211625) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224227823600260169882) (lf 126456051843126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804250415303) (lf 1130525564877914172) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 8117414151631694954518) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 548871) (lf 2072821) (lf 7674566195271317061658) (lf 548871)) (node (lf 122606218076303) (lf 3252619) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685058221) (lf 139650460008506) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 1022438075651555408) (lf 16711885001) (lf 16711885001))) (node (node (lf 1646761) (lf 8523800639) (lf 7674692301558441803812) (lf 1646761)) (node (lf 15503515811) (lf 1035927978913873974) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821732469624815622) (lf 139654620758136) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144036915261587614) (lf 7305586271203111387150) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 11879587985) (lf 3277089) (lf 1044949469739221048) (lf 11879587985)) (node (lf 16040468647) (lf 9371720695450234617886) (lf 16040468647) (lf 16040468647)) (node (lf 130306155323589) (lf 124807857881108) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 846761396367736852) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12550627475) (lf 3408207) (lf 12550627475) (lf 12550627475)) (node (lf 31339772698647) (lf 9372080991117006307372) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 846767996055027750) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 7674539171474529533974) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1597579) (lf 17114800375) (lf 8117423161029972967450) (lf 1597579)) (node (lf 158331889238032) (lf 3506559) (lf 158331889238032) (lf 158331889238032)) (node (lf 17114325175) (lf 139651667968076) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 990868890009632780) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 13624369291) (lf 3195139) (lf 8560081975002093977638) (lf 13624369291)) (node (lf 11879653543) (lf 13825515598) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 124803965157388) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644037) (lf 7674566188674247294990) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10182836929063844724740) (lf 3375405) (lf 8117450202418946539582) (lf 10182836929063844724740)) (node (lf 1450033) (lf 126454441230366) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 1022424877619511318) (lf 44535523106831) (lf 44535523106831)) (node (lf 811051) (lf 855774093314916372) (lf 811051) (lf 811051))) (node (node (lf 12684894349) (lf 3227993) (lf 12684894349) (lf 12684894349)) (node (lf 1107986125593821334) (lf 125356405981236) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564352197) (lf 1130525564072607792) (lf 14564352197) (lf 14564352197)) (node (lf 132507192074449) (lf 7674584207470803320854) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 581639) (lf 66527500640313) (lf 8117360113933724549152) (lf 581639)) (node (lf 12013887651) (lf 810742494416699399) (lf 12013887651) (lf 12013887651)) (node (lf 12752224416) (lf 125358687682646) (lf 12752224416) (lf 12752224416)) (node (lf 14832853197) (lf 8560009903114404757516) (lf 14832853197) (lf 14832853197))) (node (node (lf 43432789811215) (lf 3244301) (lf 846773490995888176) (lf 43432789811215)) (node (lf 1400971) (lf 1144034161046044762) (lf 1400971) (lf 1400971)) (node (lf 15638077641) (lf 1130525561656688652) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 846754799298215950) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 118209782145171) (lf 3178809) (lf 8191345269503022563398) (lf 118209782145171)) (node (lf 3691421747) (lf 8412526040109193527340) (lf 3691421747) (lf 3691421747)) (node (lf 122609439662223) (lf 1022439171539320858) (lf 122609439662223) (lf 122609439662223)) (node (lf 1663147) (lf 103358120001556) (lf 1663147) (lf 1663147))) (node (node (lf 52229017165847) (lf 3514795) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178124558541550665770) (lf 9298276004821570879540) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48934106488855) (lf 1022424880169648188) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 8560081966206000955414) (lf 811091) (lf 811091)))) (node (node (node (lf 598057) (lf 2089211) (lf 7674728328156437577760) (lf 598057)) (node (lf 6641602578041397330052) (lf 12080021511) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 9371981937213971415130) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69825364353055) (lf 8191291194421656813580) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 2214731791) (lf 3211543) (lf 8560289146082511536176) (lf 2214731791)) (node (lf 130304007577765) (lf 17046757502) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1022435872199081998) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 8560289127390813863950) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5972959257) (lf 3547567) (lf 5972959257) (lf 5972959257)) (node (lf 31339638464533) (lf 8486430109994477797420) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716465226540220432) (lf 1044959918857977888) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16980484325) (lf 882809985133166612) (lf 16980484325) (lf 16980484325))) (node (node (lf 86441664369572614550798350) (lf 3342697) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570860077) (lf 139650191573046) (lf 68723570860077) (lf 68723570860077)) (node (lf 122609976533143) (lf 1022431477373730878) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 7674701301061115166742) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 286739) (lf 2007221) (lf 8117306067439661121562) (lf 286739)) (node (lf 122608365592727) (lf 3219847) (lf 122608365592727) (lf 122608365592727)) (node (lf 1564735) (lf 9372026955618059157562) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 1044959923018727518) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1812045835) (lf 140204310257855) (lf 8191210142822503530532) (lf 1812045835)) (node (lf 1384489) (lf 12483338298) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 9371981942711529554020) (lf 118211393151171) (lf 118211393151171)) (node (lf 811043) (lf 8559964868217642598414) (lf 811043) (lf 811043))) (node (node (lf 1204243) (lf 3178789) (lf 1044957166320730168) (lf 1204243)) (node (lf 12819194023) (lf 9371756724247253647390) (lf 12819194023) (lf 12819194023)) (node (lf 130306155323533) (lf 124809468690452) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 87964688580628) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14698373275) (lf 3539279) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730989123407855638) (lf 7600896326860307644468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586627) (lf 1022425978204897318) (lf 6107586627) (lf 6107586627)) (node (lf 1958119) (lf 6051252714582900473878) (lf 1958119) (lf 1958119)))) (node (node (node (lf 7158066364012550996100) (lf 17114783975) (lf 8117504225823265783834) (lf 7158066364012550996100)) (node (lf 10805829785) (lf 774706006386376734) (lf 10805829785) (lf 10805829785)) (node (lf 12819325087) (lf 117661569302606) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029609626) (lf 675616913677795340) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 9887652990688889487364) (lf 3326211) (lf 1044926379994841126) (lf 9887652990688889487364)) (node (lf 15637815465) (lf 1117005966346223694) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 1022407284762116108) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229124) (lf 6936714440123032567822) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1243022086067363844) (lf 3522861) (lf 8560181067388035842110) (lf 1243022086067363844)) (node (lf 1450157) (lf 139648580960286) (lf 1450157) (lf 1450157)) (node (lf 100949364644900102929465358) (lf 1130525562327777302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941731) (lf 846767993437601812) (lf 1941731) (lf 1941731))) (node (node (lf 103364831690892) (lf 3359067) (lf 103364831690892) (lf 103364831690892)) (node (lf 31339772813337) (lf 138550545711156) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443449541) (lf 138001326243896) (lf 16443449541) (lf 16443449541)) (node (lf 132506789224625) (lf 7231871356900223533078) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1630343) (lf 1121531563521933528) (lf 936836688792453152) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 11543814188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 139652339056726) (lf 4765294659) (lf 4765294659)) (node (lf 2072797) (lf 7674638245168773726220) (lf 2072797) (lf 2072797))) (node (node (lf 9961593097067841052678) (lf 3162383) (lf 1044931877552980016) (lf 9961593097067841052678)) (node (lf 33538393350181) (lf 15436144742) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 1022401787338113038) (lf 6107537483) (lf 6107537483)) (node (lf 9076870067985174806694) (lf 1044913185855307790) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7896026202252887867526) (lf 3309881) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 8781587041621250719886) (lf 1022413883174158368) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584194637) (lf 114354578456596) (lf 7584194637) (lf 7584194637))) (node (node (lf 17044242358287) (lf 3506533) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124557991190806554) (lf 102266795671606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038939215151126) (lf 1022431477239513148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 990874387568066582) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1253511) (lf 8389566573) (lf 8191291205416773091360) (lf 1253511)) (node (lf 8412526040113757855876) (lf 1035926879268028468) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 131956697071716) (lf 125907840311491) (lf 125907840311491)) (node (lf 122610245099679) (lf 792711602964168718) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 3288473613) (lf 3326231) (lf 936852081955274808) (lf 3288473613)) (node (lf 130304812884109) (lf 1080990361923141639) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140421) (lf 124804636262420) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835916005) (lf 792716001010696212) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14563942553) (lf 3260741) (lf 14563942553) (lf 14563942553)) (node (lf 93091568025198314593337364) (lf 119858310889516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595533) (lf 846766896543399972) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980484269) (lf 990896377800671252) (lf 16980484269) (lf 16980484269))) (node (node (lf 88521357615247) (lf 3457387) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107373) (lf 112162668904506) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 1022425980218163268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 8191237156723686408214) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1335429) (lf 8121147479) (lf 8560081968405024210970) (lf 1335429)) (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 117661435084876) (lf 69823216672799) (lf 69823216672799)) (node (lf 50033349713947) (lf 6936615359831718608908) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 9597722763) (lf 1148555359906676926) (lf 8191291207615796346916) (lf 9597722763)) (node (lf 7046766631) (lf 1080966172666970119) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 9372063007504822370404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859747) (lf 7010456380421731205134) (lf 1859747) (lf 1859747))) (node (node (lf 1812127763) (lf 3309861) (lf 8191237177614407335996) (lf 1812127763)) (node (lf 16040583335) (lf 8855274911780210950174) (lf 16040583335) (lf 16040583335)) (node (lf 8117504253868195217548) (lf 1022407285433204758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909421) (lf 936836688792256532) (lf 909421) (lf 909421))) (node (node (lf 120409073901723) (lf 3260753) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841239) (lf 113261777895476) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 124806381371440) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 7010483406417541988374) (lf 1974385) (lf 1974385)))) (node (node (node (lf 565253) (lf 16577781943) (lf 738678303577374752) (lf 565253)) (node (lf 1335331) (lf 981871589245796382) (lf 1335331) (lf 1335331)) (node (lf 140200551833759) (lf 131955220676686) (lf 140200551833759) (lf 140200551833759)) (node (lf 68725718605901) (lf 693631312187310092) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 11610988683) (lf 3178761) (lf 8560136018197622521894) (lf 11610988683)) (node (lf 3959775267) (lf 1026938371710943318) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 846753702403866636) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 7010510423617259749390) (lf 1892455) (lf 1892455))) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 8191345265104976052286) (lf 84022336846697872777953286)) (node (lf 1974449) (lf 9371981904228622581790) (lf 1974449) (lf 1974449)) (node (lf 122609573945543) (lf 1022408385213284378) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958115) (lf 999890383049900052) (lf 1958115) (lf 1958115))) (node (node (lf 120958896832652) (lf 3490139) (lf 120958896832652) (lf 120958896832652)) (node (lf 94300641405253634983526424) (lf 9150611980239078457396) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 134154915823812) (lf 124808529051704) (lf 134154915823812) (lf 134154915823812)) (node (lf 1085498367919390896) (lf 8117315072439892623382) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 335879) (lf 136905708339416) (lf 1044923081459957792) (lf 335879)) (node (lf 125905424130211) (lf 1080958476085460999) (lf 125905424130211) (lf 125905424130211)) (node (lf 13624713411) (lf 125358956118106) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 990868890009927692) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13892722831) (lf 3326223) (lf 8117423173124600873008) (lf 13892722831)) (node (lf 90673421238059478307651620) (lf 16643981317) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698520779) (lf 1022413881966198798) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498697) (lf 7674701296663068655630) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1677910037) (lf 3440955) (lf 1677910037) (lf 1677910037)) (node (lf 12282388643) (lf 7896044227642150830124) (lf 12282388643) (lf 12282388643)) (node (lf 1712209) (lf 1022424878290599968) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 127550328602644) (lf 7315693613) (lf 7315693613))) (node (node (lf 52228882915343) (lf 3424615) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029098) (lf 117659958689846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441748119) (lf 990895278759051324) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 7231970436092025864214) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1253509) (lf 8389369917) (lf 6936723459416915230756) (lf 1253509)) (node (lf 10847144904496058220550) (lf 1144013270459334708) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15369576645) (lf 131956831289446) (lf 15369576645) (lf 15369576645)) (node (lf 140202699579599) (lf 936826793187508238) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5436219409) (lf 3293467) (lf 891817184522125368) (lf 5436219409)) (node (lf 8707709976289488486540) (lf 1144040758250029158) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59929625468941) (lf 124805710135316) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789404841) (lf 882787994900283412) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 50031738740763) (lf 3211591) (lf 50031738740763) (lf 50031738740763)) (node (lf 134153036538034) (lf 131952938975276) (lf 134153036538034) (lf 134153036538034)) (node (lf 132505178579145) (lf 1022424878559035428) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584211047) (lf 999907975236206612) (lf 7584211047) (lf 7584211047))) (node (node (lf 122606352326807) (lf 3441009) (lf 122606352326807) (lf 122606352326807)) (node (lf 12685107373) (lf 117660227125306) (lf 12685107373) (lf 12685107373)) (node (lf 1549287205854838808) (lf 1022439174357893188) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8389566565) (lf 8191291199919214952470) (lf 8389566565) (lf 8389566565)))))) (node (node (node (node (node (lf 90119) (lf 2040053) (lf 6493974574551758274586) (lf 90119)) (node (lf 105014032031895) (lf 3473779) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548461) (lf 131953878499386) (lf 1548461) (lf 1548461)) (node (lf 14564384921) (lf 1130525565549002822) (lf 14564384921) (lf 14564384921))) (node (node (lf 1646737) (lf 1139548160517701820) (lf 855774093315080228) (lf 1646737)) (node (lf 12282306727) (lf 12214919222) (lf 12282306727) (lf 12282306727)) (node (lf 56630687948871) (lf 138554572243056) (lf 56630687948871) (lf 56630687948871)) (node (lf 1004422578034032798) (lf 675618013189423118) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10805715085) (lf 3178785) (lf 1044939574134423608) (lf 10805715085)) (node (lf 11879669903) (lf 6862963501421172195358) (lf 11879669903) (lf 11879669903)) (node (lf 114912724082829) (lf 138001326243860) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 999881586956746772) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671579275) (lf 3375437) (lf 10671579275) (lf 10671579275)) (node (lf 31339772796967) (lf 9150666019036560490540) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080978823360118928) (lf 1044959919126413348) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523735119) (lf 6493947550754970746902) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1597575) (lf 7986798679) (lf 1044919782925074458) (lf 1597575)) (node (lf 1297054836638023696) (lf 3408255) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 17114325179) (lf 131955086458956) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825607806998102042) (lf 792710503452540940) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 11476787339) (lf 8389599345) (lf 7674638259462424887334) (lf 11476787339)) (node (lf 7046832169) (lf 13691314252) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 9372081028500401651824) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 720654009463209998) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013756563) (lf 3260711) (lf 8191327249606954909756) (lf 12013756563)) (node (lf 1071961176731369614) (lf 117658348077086) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1695823) (lf 1022420479572934678) (lf 1695823) (lf 1695823)) (node (lf 909387) (lf 792723697592205332) (lf 909387) (lf 909387))) (node (node (lf 12684845197) (lf 3490135) (lf 12684845197) (lf 12684845197)) (node (lf 855784546461073558) (lf 117659824472116) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14698569923) (lf 1022431476434206768) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 8560009908611962896406) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 122887) (lf 8121032793) (lf 7674593220167616217120) (lf 122887)) (node (lf 12013838499) (lf 1080950781048127518) (lf 12013838499) (lf 12013838499)) (node (lf 12685025441) (lf 9298185947122674466894) (lf 12685025441) (lf 12685025441)) (node (lf 16980353243) (lf 6936696424625011425292) (lf 16980353243) (lf 16980353243))) (node (node (lf 13758734477) (lf 3326217) (lf 8560145025396877279270) (lf 13758734477)) (node (lf 11611234443) (lf 1080983764853276679) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 1022431474018287628) (lf 14564270277) (lf 14564270277)) (node (lf 131407277777095) (lf 8117360104038119899150) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 118209782161559) (lf 3408183) (lf 8560226106682844512324) (lf 118209782161559)) (node (lf 16174686377) (lf 7600869300864496861228) (lf 16174686377) (lf 16174686377)) (node (lf 122609439695047) (lf 1022424877887946778) (lf 122609439695047) (lf 122609439695047)) (node (lf 1859755) (lf 990888681219162132) (lf 1859755) (lf 1859755))) (node (node (lf 52229017165851) (lf 3342685) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638576115755) (lf 9371981916323250487348) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232775721031) (lf 855787289937690684) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007735) (lf 7674638250666331865110) (lf 1007735) (lf 1007735)))) (node (node (node (lf 598033) (lf 1007707) (lf 7674701306558673305632) (lf 598033)) (node (lf 125905692598437) (lf 918833289090400308) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505183301) (lf 139652607492186) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364418639) (lf 8117423153333391573004) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7600770206283894702214) (lf 3293461) (lf 8560226095687728234544) (lf 7600770206283894702214)) (node (lf 103915460059277) (lf 16912539772) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 1022424877082640398) (lf 14698504387) (lf 14698504387)) (node (lf 62129454227529) (lf 8560226076996030562318) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3825410069) (lf 3162431) (lf 3825410069) (lf 3825410069)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 12396716465226540220488) (lf 1022438072430329888) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16980517101) (lf 972880879511109652) (lf 16980517101) (lf 16980517101))) (node (node (lf 52231030431759) (lf 3228009) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548349) (lf 131953610063926) (lf 1548349) (lf 1548349)) (node (lf 119311441649815) (lf 1044938474623098940) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 8191201127926667378710) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 155659) (lf 16980549813) (lf 8191075029336124031002) (lf 155659)) (node (lf 122608365592731) (lf 3424633) (lf 122608365592731) (lf 122608365592731)) (node (lf 139100905971885) (lf 8486529196882861523002) (lf 139100905971885) (lf 139100905971885)) (node (lf 16711884953) (lf 1022439175163199568) (lf 16711884953) (lf 16711884953))) (node (node (lf 7379454317793767374980) (lf 8523735103) (lf 7969840206738331500580) (lf 7379454317793767374980)) (node (lf 127005875298467) (lf 1080963973643681799) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768159698950) (lf 139654889193596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827491) (lf 7674521152677973508110) (lf 827491) (lf 827491))) (node (node (lf 14027071633) (lf 3293473) (lf 999917870841004088) (lf 14027071633)) (node (lf 12819243151) (lf 6862999530218191224862) (lf 12819243151) (lf 12819243151)) (node (lf 114912724033677) (lf 124808529051668) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803241) (lf 936833390257324052) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14698111123) (lf 3440975) (lf 14698111123) (lf 14698111123)) (node (lf 65424767508519) (lf 100067638165556) (lf 65424767508519) (lf 65424767508519)) (node (lf 6107619411) (lf 1022420480646676518) (lf 6107619411) (lf 6107619411)) (node (lf 1974511) (lf 8117261029244364079126) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1335443) (lf 16712130791) (lf 8191210137324945391642) (lf 1335443)) (node (lf 1297054836638023696) (lf 3539327) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1564831) (lf 9150666036628746534988) (lf 1564831) (lf 1564831)) (node (lf 122610245001371) (lf 999876089398591500) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7453250302387237781643) (lf 3227907) (lf 846767993437749286) (lf 7453250302387237781643)) (node (lf 15637749927) (lf 13825531982) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 1022399588180606988) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644005) (lf 8191075022739054264334) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1243006692703223812) (lf 3440941) (lf 7674737351848366751806) (lf 1243006692703223812)) (node (lf 1369121227708629008) (lf 131951999451166) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 52232238784527) (lf 1022425977131155478) (lf 52232238784527) (lf 52232238784527)) (node (lf 614443) (lf 936838887815544852) (lf 614443) (lf 614443))) (node (node (lf 14832377997) (lf 3277145) (lf 14832377997) (lf 14832377997)) (node (lf 1107989974220062870) (lf 126455917625396) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832787653) (lf 1044959919931719728) (lf 14832787653) (lf 14832787653)) (node (lf 132507191877809) (lf 8191093041535610290198) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1171591) (lf 113643491687329514818043960) (lf 8191147090228696973344) (lf 1171591)) (node (lf 8338730055520019054755) (lf 810742499986800684) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 104466222547104) (lf 131955757547606) (lf 104466222547104) (lf 104466222547104)) (node (lf 16980353243) (lf 8191093036038052151308) (lf 16980353243) (lf 16980353243))) (node (node (lf 9961376916589078724614) (lf 3260685) (lf 936845484885475376) (lf 9961376916589078724614)) (node (lf 12550758563) (lf 15301910628) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 1044959917515800588) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 855761998687174670) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 118209782210711) (lf 3211577) (lf 8191345275000580702288) (lf 118209782210711)) (node (lf 3959857203) (lf 8486313016404165951532) (lf 3959857203) (lf 3959857203)) (node (lf 131405532684431) (lf 1044959918455324698) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023323630321834) (lf 104457765847060) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 34636831121423) (lf 3375461) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 9372062981116543303732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232641470487) (lf 891816086956720188) (lf 52232641470487) (lf 52232641470487)) (node (lf 811059) (lf 846759197344727062) (lf 811059) (lf 811059)))) (node (node (node (lf 79791760605869320014184452) (lf 2056411) (lf 8560172043696106668064) (lf 79791760605869320014184452)) (node (lf 8412490009117514285188) (lf 12080701492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512599404548) (lf 9372063002007264231514) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12913288357382309134366) (lf 8191345237617185357836) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 3288473615) (lf 3227927) (lf 855787287454646328) (lf 3288473615)) (node (lf 103915728511117) (lf 1035953267547095140) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458688581) (lf 1022439170734014478) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807751488355205487591464) (lf 720658405899026452) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5973155865) (lf 3178821) (lf 5973155865) (lf 5973155865)) (node (lf 64325255864341) (lf 9298086849239174463532) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716465226540187664) (lf 1022408385884373028) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906676941) (lf 891817184522125332) (lf 15906676941) (lf 15906676941))) (node (node (lf 86441664369572614550765582) (lf 3359083) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570810925) (lf 8486529194683838267446) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076798002144061571270) (lf 1022439173955239998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1859763) (lf 8117423158830949711894) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023543) (lf 7010555466210603302938) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 3375485) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638576148511) (lf 9372062984415078187066) (lf 34638576148511) (lf 34638576148511)) (node (lf 51133398278171) (lf 5903597691702104670220) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 2885787659) (lf 1148555360443678942) (lf 8560145024297365651492) (lf 2885787659)) (node (lf 2751782949) (lf 12483354682) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 9298240002412830916708) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876195) (lf 5903651735997144842254) (lf 1876195) (lf 1876195))) (node (node (lf 1543675923) (lf 3195173) (lf 7231979464182001549372) (lf 1543675923)) (node (lf 11476983951) (lf 100066161770526) (lf 11476983951) (lf 11476983951)) (node (lf 121509793800333) (lf 127558583386132) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150634525732254580904) (lf 846764694902669332) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104703966975552176150) (lf 102266661453876) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6107586579) (lf 1022431475763118118) (lf 6107586579) (lf 6107586579)) (node (lf 17114718415) (lf 6493974572352735019030) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 106501) (lf 17114783959) (lf 8560226083593100328986) (lf 106501)) (node (lf 10805829777) (lf 810734803405406238) (lf 10805829777) (lf 10805829777)) (node (lf 17114325179) (lf 8412679181188222074958) (lf 17114325179) (lf 17114325179)) (node (lf 9224362949183415074970) (lf 6936651388628737638412) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 9887797105876965343236) (lf 3416479) (lf 7010609516003201613862) (lf 9887797105876965343236)) (node (lf 1044931881915957412) (lf 1135020364855738446) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5973352521) (lf 1022408384273760268) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229092) (lf 8191093037137563779086) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1237015) (lf 3211569) (lf 8191291221909447508030) (lf 1237015)) (node (lf 16174686381) (lf 8486529181489698734110) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644899552838074382) (lf 1044959918186889238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056429) (lf 855775192826560532) (lf 2056429) (lf 2056429))) (node (node (lf 120957017735308) (lf 3391835) (lf 120957017735308) (lf 120957017735308)) (node (lf 66524279136309) (lf 139650057355316) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269854691524) (lf 124807320944696) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1085498367919587536) (lf 7305658333195195957270) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 57349) (lf 136905708437736) (lf 972865486348288032) (lf 57349)) (node (lf 88255274378863047984037892) (lf 11543085063) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5570617411) (lf 9150611998930776129622) (lf 5570617411) (lf 5570617411)) (node (lf 16980353229) (lf 8191147079233580695564) (lf 16980353229) (lf 16980353229))) (node (node (lf 9961593097067773902854) (lf 3211535) (lf 7674692308155511570480) (lf 9961593097067773902854)) (node (lf 26941055082509) (lf 16107044869) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 1022405085873045518) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 7674692289463813898254) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900678) (lf 3326265) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12148170915) (lf 100067101294636) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297806) (lf 124805307629600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194605) (lf 118753161838612) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636696870935) (lf 3539301) (lf 34636696870935) (lf 34636696870935)) (node (lf 105016045559963) (lf 112162400469046) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511432038939215052822) (lf 972880880249536572) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056437) (lf 999881586957025302) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1384583) (lf 8389566557) (lf 8560226086891635212320) (lf 1384583)) (node (lf 1368103) (lf 1080962874132037639) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 136354743648356) (lf 15369543875) (lf 15369543875)) (node (lf 140202699612367) (lf 78069083832334) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5435957261) (lf 3162395) (lf 972880879511109688) (lf 5435957261)) (node (lf 6936768500368374268044) (lf 1080990363466727526) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 124804904730644) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608659625) (lf 82467130359828) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 118757994471574) (lf 3293509) (lf 118757994471574) (lf 118757994471574)) (node (lf 93091568025196665124454420) (lf 9298140892434703007788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912858316945) (lf 1022420480512458788) (lf 114912858316945) (lf 114912858316945)) (node (lf 15906480301) (lf 999903577189629972) (lf 15906480301) (lf 15906480301))) (node (node (lf 122606352326811) (lf 3506539) (lf 122606352326811) (lf 122606352326811)) (node (lf 1548475) (lf 9298077849736501100602) (lf 1548475) (lf 1548475)) (node (lf 9076798002144061472918) (lf 1022431477776384068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389599349) (lf 8117459187627968741398) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1597573) (lf 8121147447) (lf 846761396367982618) (lf 1597573)) (node (lf 8191210140627843104910) (lf 3473789) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1432213954964668446) (lf 119860458373196) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 104576584825608357357961290) (lf 7674485122781442850828) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 10403029131) (lf 9408965512754617893054) (lf 8560226089090658467876) (lf 10403029131)) (node (lf 3288670245) (lf 1080966174210916410) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 9372026979807314968678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 7674539167076483022862) (lf 1876069) (lf 1876069))) (node (node (lf 5570256915) (lf 3326245) (lf 7674737350748855124028) (lf 5570256915)) (node (lf 16040386703) (lf 9297996769550045495326) (lf 16040386703) (lf 16040386703)) (node (lf 8707800064226900869260) (lf 1022408384944848918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 972865486348091412) (lf 893027) (lf 893027))) (node (node (lf 8043618172539877081226) (lf 3293521) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 100617327796375) (lf 8412643138097551884340) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728659) (lf 846773493613166640) (lf 1728659) (lf 1728659)) (node (lf 7584211049) (lf 7231844335302459260950) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 1155205) (lf 16577650871) (lf 6936714450018637217824) (lf 1155205)) (node (lf 2617548835) (lf 10604290078) (lf 2617548835) (lf 2617548835)) (node (lf 17114325151) (lf 136353267253326) (lf 17114325151) (lf 17114325151)) (node (lf 191321265094732) (lf 7010456379322219577356) (lf 191321265094732) (lf 191321265094732))) (node (node (lf 13758472331) (lf 3211529) (lf 7305766428382346068006) (lf 13758472331)) (node (lf 3959775243) (lf 1135024762902249558) (lf 3959775243) (lf 3959775243)) (node (lf 14027399367) (lf 1022420478901846028) (lf 14027399367) (lf 14027399367)) (node (lf 57731273252903) (lf 7305658328797149446158) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 84023517438318590189256710) (lf 3391797) (lf 8560280146579838173246) (lf 84023517438318590189256710)) (node (lf 11879686313) (lf 9372026940224896368670) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967751) (lf 1022413882771505178) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056431) (lf 1044926379994693652) (lf 2056431) (lf 2056431))) (node (node (lf 1302559) (lf 3539291) (lf 1302559) (lf 1302559)) (node (lf 11511308765289750265880) (lf 9298185932829023305780) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 134155184259268) (lf 124809065988152) (lf 134155184259268) (lf 134155184259268)) (node (lf 1085498367650955440) (lf 8191102048734865047574) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 598023) (lf 136905574121688) (lf 7010609512704666730528) (lf 598023)) (node (lf 99517413499043) (lf 1080958477629521964) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624729795) (lf 126458467762266) (lf 13624729795) (lf 13624729795)) (node (lf 52232909938719) (lf 999876089398886412) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 10671480971) (lf 3178773) (lf 8191210149419573297200) (lf 10671480971)) (node (lf 90673421238059478307651596) (lf 16644087928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 124804099670030) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498665) (lf 8191210130727875624974) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214797335) (lf 3473723) (lf 2214797335) (lf 2214797335)) (node (lf 12282388627) (lf 102266124582956) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434573) (lf 1022425977802244128) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 855787287454646292) (lf 8389501005) (lf 8389501005))) (node (node (lf 52231030431771) (lf 3457383) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224227824150620029082) (lf 9298122883533751631926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610110881991) (lf 1022438074309378108) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 7305757412386998288406) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1384581) (lf 114852565098911132447113276) (lf 792723698129174564) (lf 1384581)) (node (lf 88859811120682653817520134) (lf 927841587856785462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369609413) (lf 136354877866086) (lf 15369609413) (lf 15369609413)) (node (lf 122609976598687) (lf 999877188910219278) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 9731956877) (lf 3408159) (lf 936853181466918968) (lf 9731956877)) (node (lf 8707709974640019669132) (lf 1135039056553410672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 124806381305876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 891795194289242132) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 50031738707987) (lf 3227975) (lf 50031738707987) (lf 50031738707987)) (node (lf 134152566751396) (lf 136350985551916) (lf 134152566751396) (lf 134152566751396)) (node (lf 132505178579089) (lf 1022425978070679588) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523751535) (lf 999913472794427412) (lf 8523751535) (lf 8523751535))) (node (node (lf 105014166282383) (lf 3482023) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980091067) (lf 119859250413626) (lf 16980091067) (lf 16980091067)) (node (lf 12691900403601495359512) (lf 1044959921273897028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389566517) (lf 8560226081394077073430) (lf 8389566517) (lf 8389566517)))))) (node (node (node (node (node (lf 155655) (lf 16712114357) (lf 6936696432321592819738) (lf 155655)) (node (lf 122606218076311) (lf 3506547) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091053) (lf 136351925076026) (lf 16980091053) (lf 16980091053)) (node (lf 136903762043081) (lf 1044959921408114758) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1384601) (lf 9335178535360133824700) (lf 936838887815708708) (lf 1384601)) (node (lf 15503532199) (lf 1026920779524898870) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 139654083887216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144036915530088606) (lf 6936651389728249266190) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 11879456909) (lf 3211553) (lf 936857579513495608) (lf 11879456909)) (node (lf 12819243175) (lf 94568603549726) (lf 12819243175) (lf 12819243175)) (node (lf 112713566560397) (lf 138001460477972) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835899593) (lf 1044917583901540372) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12550660251) (lf 3457357) (lf 12550660251) (lf 12550660251)) (node (lf 34638441930791) (lf 9298239971626505338924) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360086160) (lf 1022413883576811558) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175194343) (lf 6936669408524805292054) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1204363) (lf 7986798647) (lf 7231979445490303877146) (lf 1204363)) (node (lf 1297054836638023696) (lf 3441023) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1564855) (lf 136353133035596) (lf 1564855) (lf 1564855)) (node (lf 122610379350171) (lf 846753699786293260) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 13624270987) (lf 211114689233008) (lf 8117360117232259432486) (lf 13624270987)) (node (lf 7046897705) (lf 963883579015348302) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 138001326563388) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 6936696425724523053070) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14161240211) (lf 3309863) (lf 8191345264005464424508) (lf 14161240211)) (node (lf 1071961176731336846) (lf 119857371365406) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 44535523139599) (lf 846759201572618262) (lf 44535523139599) (lf 44535523139599)) (node (lf 909355) (lf 90163711868948) (lf 909355) (lf 909355))) (node (node (lf 14832328845) (lf 3178841) (lf 14832328845) (lf 14832328845)) (node (lf 1107989974220161190) (lf 119858847760436) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698569875) (lf 1022438073504071728) (lf 14698569875) (lf 14698569875)) (node (lf 7583965233) (lf 738672806019235862) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 188423) (lf 8121032761) (lf 8560036935707285307424) (lf 188423)) (node (lf 11476983971) (lf 1134993976576671774) (lf 11476983971) (lf 11476983971)) (node (lf 104466222547104) (lf 9298194954321929224270) (lf 104466222547104) (lf 104466222547104)) (node (lf 1810651) (lf 7231844329804901122060) (lf 1810651) (lf 1810651))) (node (node (lf 7527046280383705464964) (lf 3178765) (lf 8191291208715307974694) (lf 7527046280383705464964)) (node (lf 1400995) (lf 1080983766396960858) (lf 1400995) (lf 1400995)) (node (lf 15638012101) (lf 1022438071088152588) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288199) (lf 8191147080333092323342) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 100615985488019) (lf 3424567) (lf 8191345268403510935620) (lf 100615985488019)) (node (lf 16174686353) (lf 7896017206044386557996) (lf 16174686353) (lf 16174686353)) (node (lf 113813078204559) (lf 1022425977399590938) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056395) (lf 999895880608120852) (lf 2056395) (lf 2056395))) (node (node (lf 18144022421519) (lf 3244383) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638576115739) (lf 9150666023434607001652) (lf 34638576115739) (lf 34638576115739)) (node (lf 65427317923927) (lf 1022421581634715708) (lf 65427317923927) (lf 65427317923927)) (node (lf 974947) (lf 8117360108436166410262) (lf 974947) (lf 974947)))) (node (node (node (lf 335897) (lf 1007675) (lf 8191210140623480274976) (lf 335897)) (node (lf 125906229469349) (lf 927840488345157684) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953832472922519257092) (lf 8486529214475047567450) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 52232641437727) (lf 8191210129628363997196) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1187857) (lf 3326229) (lf 8191345257408394657840) (lf 1187857)) (node (lf 103915728511141) (lf 17046741118) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504331) (lf 1022425976594284558) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642313) (lf 8191345238716696985614) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5972893717) (lf 3244351) (lf 5972893717) (lf 5972893717)) (node (lf 33538930286629) (lf 113261241024556) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396576851988690042896) (lf 1022439171941974048) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16175177933) (lf 999902477677985812) (lf 16175177933) (lf 16175177933))) (node (node (lf 86440483642843358226989070) (lf 3260777) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 33539064504365) (lf 136351656640566) (lf 33539064504365) (lf 33539064504365)) (node (lf 135804250415255) (lf 1044959920737026108) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 8560136009401529499670) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 286731) (lf 2007269) (lf 8560009910810986151962) (lf 286731)) (node (lf 105014031999119) (lf 3449251) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 9371972912422530613306) (lf 16980091061) (lf 16980091061)) (node (lf 1117012018962432152) (lf 1044959922079203408) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1138699) (lf 8523604031) (lf 8191201135623248773156) (lf 1138699)) (node (lf 15503646887) (lf 1080963975187660854) (lf 15503646887) (lf 15503646887)) (node (lf 127007486189767) (lf 9150621013826612281444) (lf 127007486189767) (lf 127007486189767)) (node (lf 843875) (lf 8117243010447808053262) (lf 843875) (lf 843875))) (node (node (lf 14027202705) (lf 3326241) (lf 999920069864292408) (lf 14027202705)) (node (lf 16040583345) (lf 98966650126366) (lf 16040583345) (lf 16040583345)) (node (lf 130306960662733) (lf 124809065988116) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579048063176) (lf 990876586591076372) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12550627467) (lf 3457359) (lf 12550627467) (lf 12550627467)) (node (lf 34638307581975) (lf 8486322028001467220020) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 1022421580158320678) (lf 5839151171) (lf 5839151171)) (node (lf 17114718439) (lf 8191048005539336503318) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1597587) (lf 16712130775) (lf 8560145018799807512602) (lf 1597587)) (node (lf 158331889188880) (lf 3309953) (lf 158331889188880) (lf 158331889188880)) (node (lf 2089151) (lf 9298239989218691383372) (lf 2089151) (lf 2089151)) (node (lf 9224371956933029675210) (lf 5903633720499123699724) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1155085) (lf 3260675) (lf 936839987327336486) (lf 1155085)) (node (lf 11879653541) (lf 1080977167783411719) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1022401787203895308) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 8560009904213916385294) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10182836929063844724740) (lf 3457325) (lf 8117459209618201296958) (lf 10182836929063844724740)) (node (lf 1369155862660448272) (lf 136350046027806) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 52232104501263) (lf 1022431474689376278) (lf 52232104501263) (lf 52232104501263)) (node (lf 109412288176133264657432618) (lf 1044925280483049492) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14832607393) (lf 3293529) (lf 14832607393) (lf 14832607393)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832836805) (lf 103360737280056) (lf 14832836805) (lf 14832836805)) (node (lf 132507057856721) (lf 747680005273993238) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1237127) (lf 136905775456473) (lf 8560081971703559094304) (lf 1237127)) (node (lf 1351717) (lf 837764097616855084) (lf 1351717) (lf 1351717)) (node (lf 12752126112) (lf 136353804124246) (lf 12752126112) (lf 12752126112)) (node (lf 16980353229) (lf 6936723446222775697420) (lf 16980353229) (lf 16980353229))) (node (node (lf 81605370651179753903570950) (lf 3293453) (lf 990888681219227696) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 15301927012) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 124804099375118) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 936826793187803150) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6715326495144419672198) (lf 3227961) (lf 8560289163674697580624) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 8855247897879028072492) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 1022407286104293408) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 107756703383572) (lf 1941613) (lf 1941613))) (node (node (lf 52229017165839) (lf 3424613) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124558541550600218) (lf 9372080995515052818484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232641372183) (lf 1022425979681292348) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 855766396733685782) (lf 679987) (lf 679987)))) (node (node (node (lf 1106053) (lf 2056379) (lf 7674737335355692335136) (lf 1106053)) (node (lf 8412526037914533249156) (lf 1026919680013271092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755716) (lf 9372081016405773746266) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 122610245099727) (lf 675618010907705358) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5435957263) (lf 3277079) (lf 882808885621522488) (lf 5435957263)) (node (lf 103915460010125) (lf 1135032459349426276) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1130525561790906382) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205353373736) (lf 738672804676943892) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10805780631) (lf 3195205) (lf 10805780631) (lf 10805780631)) (node (lf 33538661720085) (lf 117659287601196) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716465226405969936) (lf 1022413883442593828) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676909) (lf 936853181466918932) (lf 15906676909) (lf 15906676909))) (node (node (lf 86441664369572064459407374) (lf 3391851) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423205656064114732) (lf 9150611981338590085174) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 8191327264458147414166) (lf 1130525565012131902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1728691) (lf 8191210135125922136086) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 1138821) (lf 8523817079) (lf 7674638252865355120666) (lf 1138821)) (node (lf 7010483411371519295630) (lf 3391869) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705591) (lf 9372080998813587701818) (lf 69823216705591) (lf 69823216705591)) (node (lf 51133398212635) (lf 6051171644292049518604) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 1812062219) (lf 1148555360443678910) (lf 7674737337554715590692) (lf 1812062219)) (node (lf 3288670247) (lf 1026922978548154426) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 9372026978707803340900) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892579) (lf 6493947546356924235790) (lf 1892579) (lf 1892579))) (node (node (lf 1812111379) (lf 3227941) (lf 8117423179721670639676) (lf 1812111379)) (node (lf 12819193999) (lf 8412535039611866890270) (lf 12819193999) (lf 12819193999)) (node (lf 130305886822541) (lf 1022401787874983958) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579047833768) (lf 882793492458504212) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730988573316399126) (lf 9371783757939645825076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761491) (lf 1022439172344627238) (lf 1761491) (lf 1761491)) (node (lf 2089199) (lf 720658407509721110) (lf 2089199) (lf 2089199)))) (node (node (node (lf 172037) (lf 17114783927) (lf 8191345245313766752282) (lf 172037)) (node (lf 1319065) (lf 927828393717252126) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 119860592590926) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956382669815962) (lf 8117243009348296425484) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 9887797121270128132100) (lf 3514795) (lf 7305757421183091310630) (lf 9887797121270128132100)) (node (lf 1400875) (lf 14362386518) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1022413881831981068) (lf 7047094345) (lf 7047094345)) (node (lf 9003056068993060733092) (lf 8560027918612425900046) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 30238650343447) (lf 3244337) (lf 8560226103384309628990) (lf 30238650343447)) (node (lf 1450153) (lf 9150611968144450551838) (lf 1450153) (lf 1450153)) (node (lf 114912858300615) (lf 1022405086678351898) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941707) (lf 936839987327189012) (lf 1941707) (lf 1941707))) (node (node (lf 120958896832666) (lf 3440987) (lf 120958896832666) (lf 120958896832666)) (node (lf 66524279136281) (lf 8486529193584326639668) (lf 66524279136281) (lf 66524279136281)) (node (lf 120960776290500) (lf 124807723647032) (lf 120960776290500) (lf 120960776290500)) (node (lf 1085498367919587504) (lf 7674593214670058078230) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 139271) (lf 136905708437720) (lf 990879885126205472) (lf 139271)) (node (lf 88255274414891845003001860) (lf 11543830572) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570650179) (lf 9150666042126304673878) (lf 5570650179) (lf 5570650179)) (node (lf 1826911) (lf 8560081960708442816524) (lf 1826911) (lf 1826911))) (node (node (lf 10671497359) (lf 3244303) (lf 8191201142220318539824) (lf 10671497359)) (node (lf 33538393350157) (lf 16107217008) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893214411) (lf 1022407284896333838) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243941) (lf 7969840194643703595022) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7896026205551422750854) (lf 3359035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148170899) (lf 9297978762848117375020) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125265038) (lf 846764697520144416) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501029) (lf 120952453529620) (lf 8389501029) (lf 8389501029))) (node (node (lf 52228882915351) (lf 3359079) (lf 52228882915351) (lf 52228882915351)) (node (lf 103916399583387) (lf 8486421108292781178934) (lf 103916399583387) (lf 103916399583387)) (node (lf 103367511432038389123694614) (lf 1022435875286089788) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 1044917583901818902) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1646727) (lf 8389566525) (lf 8560280130087163756576) (lf 1646727)) (node (lf 56627600613411) (lf 1135006071204577332) (lf 56627600613411) (lf 56627600613411)) (node (lf 13758963909) (lf 138553766936676) (lf 13758963909) (lf 13758963909)) (node (lf 122610245034143) (lf 846754799297921038) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 3288604689) (lf 3244315) (lf 999902477677985848) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 1135033558995271782) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140365) (lf 124805307432980) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803303) (lf 846759197344448532) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 103366241173668) (lf 125355869110316) (lf 103366241173668) (lf 103366241173668)) (node (lf 132505178595529) (lf 1130506871569350692) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007367613317292) (lf 1044939574134423572) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 88521357582479) (lf 3539307) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091067) (lf 113262180548666) (lf 16980091067) (lf 16980091067)) (node (lf 9076798001593970114710) (lf 1022435875822960708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 8191246163922941165590) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 1138823) (lf 8523800679) (lf 855768595756941338) (lf 1138823)) (node (lf 8191210140627843072142) (lf 3506557) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325111) (lf 9298140910026889052236) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 675616911396077580) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 11476770955) (lf 8523849849) (lf 8191345250811324891172) (lf 11476770955)) (node (lf 3825541157) (lf 1116994971229945914) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 9298276032309361573990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731139018789) (lf 8117261024846317568014) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403111059) (lf 3162407) (lf 8191246184813662093372) (lf 10403111059)) (node (lf 855780697633505422) (lf 112160789856286) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8707854109071898132620) (lf 1022413882503069718) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 990879885126008852) (lf 893003) (lf 893003))) (node (node (lf 10805797005) (lf 3342673) (lf 10805797005) (lf 10805797005)) (node (lf 105015642742935) (lf 8486430114392524308532) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698602707) (lf 1022420481317765168) (lf 14698602707) (lf 14698602707)) (node (lf 7584210993) (lf 7674566193072293806102) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 1351813) (lf 2039929) (lf 8191093047033168429088) (lf 1351813)) (node (lf 87650737709102135901454371) (lf 10604306462) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12819341489) (lf 138552290541646) (lf 12819341489) (lf 12819341489)) (node (lf 191323345494106) (lf 8117261023746805940236) (lf 191323345494106) (lf 191323345494106))) (node (node (lf 112711552835723) (lf 3227913) (lf 7674701309857208188966) (lf 112711552835723)) (node (lf 1417387) (lf 14630821978) (lf 1417387) (lf 1417387)) (node (lf 14564270279) (lf 1022421578413490188) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798918) (lf 8560036925811680657422) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 84023517546404981246148614) (lf 3424565) (lf 8560289153779092930622) (lf 84023517546404981246148614)) (node (lf 11879686289) (lf 9372062969021915398174) (lf 11879686289) (lf 11879686289)) (node (lf 114912858267791) (lf 124804904976410) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958091) (lf 96760781733908) (lf 1958091) (lf 1958091))) (node (node (lf 18144022454295) (lf 3195229) (lf 18144022454295) (lf 18144022454295)) (node (lf 11511308765289616048152) (lf 9371972909123995729972) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 134155184308420) (lf 124809468690488) (lf 134155184308420) (lf 134155184308420)) (node (lf 1085497268139327664) (lf 792716001547780118) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 598021) (lf 2056315) (lf 7674692299359418548256) (lf 598021)) (node (lf 125905692565667) (lf 1135001673158066220) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 131956025983066) (lf 14161600707) (lf 14161600707)) (node (lf 69825364451407) (lf 1044912086343680012) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 113810124955787) (lf 3195157) (lf 7674728336952530599984) (lf 113810124955787)) (node (lf 90673421238057828838834188) (lf 16643981319) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 846754801915494414) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 8560145012202737745934) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3825410071) (lf 3506491) (lf 3825410071) (lf 3825410071)) (node (lf 12550824099) (lf 8412553061706957799468) (lf 12550824099) (lf 12550824099)) (node (lf 62127843434513) (lf 1022431475360464928) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389500973) (lf 882808885621522452) (lf 8389500973) (lf 8389500973))) (node (node (lf 34636696838159) (lf 3506535) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227824150619963546) (lf 119858981978166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 135804653084887) (lf 999902478013808700) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 7674692293861860409366) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1646725) (lf 1139548161054703836) (lf 6936768495413189017636) (lf 1646725)) (node (lf 10847144912192706764806) (lf 981884783251111990) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8412634141899923931268) (lf 138553901154406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699579551) (lf 5682272792713718054926) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10805715087) (lf 3440927) (lf 972881979022753848) (lf 10805715087)) (node (lf 8707709976289488437388) (lf 1144046255204073479) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939107644646129676) (lf 15234170900) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835915945) (lf 936831191234035732) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 50031738707979) (lf 3260743) (lf 50031738707979) (lf 50031738707979)) (node (lf 1098981675319574692) (lf 138550008840236) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1080978823360118984) (lf 1022431475628900388) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7584211023) (lf 1044949469739221012) (lf 7584211023) (lf 7584211023))) (node (node (lf 122606352326799) (lf 3359091) (lf 122606352326799) (lf 122606352326799)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 1549304248486395928) (lf 1022431477910601798) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 7852564533) (lf 8191345243114743496726) (lf 7852564533) (lf 7852564533)))))) (node (node (node (node (node (lf 286727) (lf 16980549861) (lf 7010483408616565243930) (lf 286727)) (node (lf 105014032031887) (lf 3539315) (lf 105014032031887) (lf 105014032031887)) (node (lf 2072765) (lf 138550948364346) (lf 2072765) (lf 2072765)) (node (lf 136903762043033) (lf 1022435876628267088) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1646745) (lf 2089087) (lf 7010609514903689986084) (lf 1646745)) (node (lf 12282290339) (lf 1035927978779656246) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 138555109113976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144036915530023070) (lf 7010438366023221690382) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 14026940557) (lf 3244321) (lf 999913472794427448) (lf 14026940557)) (node (lf 11879637135) (lf 9297933719155262193694) (lf 11879637135) (lf 11879637135)) (node (lf 121510062301381) (lf 124807723646996) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899561) (lf 84666153648148) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14698143899) (lf 3490125) (lf 14698143899) (lf 14698143899)) (node (lf 34638441930775) (lf 9372062976718496792620) (lf 34638441930775) (lf 34638441930775)) (node (lf 1080978823225868432) (lf 124805710282790) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114734831) (lf 7010456384819777716246) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1335435) (lf 7986667575) (lf 7674701303260138422298) (lf 1335435)) (node (lf 158331889238040) (lf 3473791) (lf 158331889238040) (lf 158331889238040)) (node (lf 12819292319) (lf 138552156323916) (lf 12819292319) (lf 12819292319)) (node (lf 121510733373595) (lf 936825693675880460) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 11476885643) (lf 3162371) (lf 8191147093527231856678) (lf 11476885643)) (node (lf 11342766245) (lf 981897977524863054) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 1022395190134030348) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132901) (lf 7010483402019495477262) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 945853788618670227) (lf 3326247) (lf 8560289152679581302844) (lf 945853788618670227)) (node (lf 1071961176328683662) (lf 125354929586206) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 52232238784583) (lf 1130506870629826582) (lf 52232238784583) (lf 52232238784583)) (node (lf 811083) (lf 846766893925957652) (lf 811083) (lf 811083))) (node (node (lf 14832607387) (lf 3211609) (lf 14832607387) (lf 14832607387)) (node (lf 1107989974220161174) (lf 9371927873127721943092) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832836819) (lf 1022439173015715888) (lf 14832836819) (lf 14832836819)) (node (lf 111225344864161882050265136) (lf 6936714444521079078934) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 319495) (lf 8120901689) (lf 7674638256163890004000) (lf 319495)) (node (lf 12013854883) (lf 810742499852582956) (lf 12013854883) (lf 12013854883)) (node (lf 12752224432) (lf 119861129461846) (lf 12752224432) (lf 12752224432)) (node (lf 139103053766861) (lf 7674566187574735667212) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1171471) (lf 3195149) (lf 8560280133385698639910) (lf 1171471)) (node (lf 1532075) (lf 1135026961925505114) (lf 1532075) (lf 1532075)) (node (lf 14564335817) (lf 1022439170599796748) (lf 14564335817) (lf 14564335817)) (node (lf 135805324288167) (lf 8560081961807954444302) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 118208171532435) (lf 3522871) (lf 8560226107782356140102) (lf 118208171532435)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 122609439694991) (lf 1022431474957811738) (lf 122609439694991) (lf 122609439694991)) (node (lf 2056363) (lf 1044931877552914452) (lf 2056363) (lf 2056363))) (node (node (lf 34636831121431) (lf 3318163) (lf 34636831121431) (lf 34636831121431)) (node (lf 32439015923739) (lf 9298239976024551850036) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232775720983) (lf 882808887701962812) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 8191147084731138834454) (lf 974899) (lf 974899)))) (node (node (node (lf 598041) (lf 2072827) (lf 8560145022098342395936) (lf 598041)) (node (lf 125906229502117) (lf 12080685108) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9371972930014716657754) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825364418591) (lf 8191237151226128269324) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1140973581) (lf 3162391) (lf 8560280138883256778800) (lf 1140973581)) (node (lf 97318390243469) (lf 17046683655) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 1022431474152505358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807456308923179341512744) (lf 8560280120191559106574) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3825475609) (lf 3350935) (lf 3825475609) (lf 3825475609)) (node (lf 33538930286613) (lf 8412643133699505373228) (lf 33538930286613) (lf 33538930286613)) (node (lf 101553901283135817486237712) (lf 1130525562998865952) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177901) (lf 1044938474622779412) (lf 16175177901) (lf 16175177901))) (node (node (lf 86441664369572614550798358) (lf 3309929) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860085) (lf 138550679928886) (lf 68723570860085) (lf 68723570860085)) (node (lf 122609976631447) (lf 1022424880303865918) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 7305766419586253045782) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 548875) (lf 16443547829) (lf 6936714446720102334490) (lf 548875)) (node (lf 122606218043535) (lf 3187075) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091053) (lf 9298239979323086733370) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 1044959922616074328) (lf 1794139) (lf 1794139))) (node (node (lf 1006739467) (lf 115457101795695841518534718) (lf 8117423166527531106340) (lf 1006739467)) (node (lf 8486322021408760414342) (lf 1144014369836744758) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 9298194966416557129828) (lf 127008023060679) (lf 127008023060679)) (node (lf 811075) (lf 8191029986742780477454) (lf 811075) (lf 811075))) (node (node (lf 7674638256168252850316) (lf 3359011) (lf 1044956066809086008) (lf 7674638256168252850316)) (node (lf 16040468623) (lf 9297969747952281223198) (lf 16040468623) (lf 16040468623)) (node (lf 121510062301325) (lf 124809334456340) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579048063144) (lf 738678302235164692) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14698111115) (lf 3490127) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730989123407855654) (lf 9297978767246163886132) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839151123) (lf 1022424878693253158) (lf 5839151123) (lf 5839151123)) (node (lf 16040911055) (lf 8559982887014198624278) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1597603) (lf 16712130743) (lf 8117459189826991996954) (lf 1597603)) (node (lf 1319071) (lf 131950321729543) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 9298276018015710412876) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675162) (lf 6493929530858903093260) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 42334217707533) (lf 3293443) (lf 990883183661088806) (lf 42334217707533)) (node (lf 15637749925) (lf 1080977169327194190) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 1022405085738827788) (lf 5973286981) (lf 5973286981)) (node (lf 130307497435301) (lf 6493992582353198022670) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1243022085866012676) (lf 3506477) (lf 8191246185913173721150) (lf 1243022085866012676)) (node (lf 11216124826914660876304) (lf 138549069316126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100949364644900102929465414) (lf 1022439171270885398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958125) (lf 91263223513108) (lf 1958125) (lf 1958125))) (node (node (lf 14832607373) (lf 3342681) (lf 14832607373) (lf 14832607373)) (node (lf 31339772813353) (lf 136351522422836) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443482329) (lf 124807186710584) (lf 16443482329) (lf 16443482329)) (node (lf 132507057660081) (lf 6936723451720333836310) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1368199) (lf 136905641238745) (lf 846764694902865952) (lf 1368199)) (node (lf 55528894341157) (lf 11543085061) (lf 55528894341157) (lf 55528894341157)) (node (lf 12617908384) (lf 138552827412566) (lf 12617908384) (lf 12617908384)) (node (lf 1810637) (lf 6936768482219049484300) (lf 1810637) (lf 1810637))) (node (node (lf 9961593089371192508422) (lf 3326221) (lf 999895880608186416) (lf 9961593089371192508422)) (node (lf 1417261) (lf 15436128358) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1022399588314824718) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394278) (lf 999877188910514190) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7895918115861830975622) (lf 3277113) (lf 8560289168072744091736) (lf 7895918115861830975622)) (node (lf 12282405043) (lf 9297969755648862617644) (lf 12282405043) (lf 12282405043)) (node (lf 8191291231262545068174) (lf 1022408385615937568) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389533805) (lf 108856349229076) (lf 8389533805) (lf 8389533805))) (node (node (lf 52231030448159) (lf 3457381) (lf 52231030448159) (lf 52231030448159)) (node (lf 94905178115550791936065562) (lf 7527109351664846848054) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038939215151174) (lf 936852083230507068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 936831191234314262) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1187975) (lf 2072701) (lf 8191246169420499304480) (lf 1187975)) (node (lf 8412526040113556504708) (lf 1026919680147488820) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931139) (lf 126459138850916) (lf 13758931139) (lf 13758931139)) (node (lf 140202699612375) (lf 720654007852498958) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 2214731789) (lf 3293463) (lf 891816085010481208) (lf 2214731789)) (node (lf 130303739076749) (lf 1135032459483644004) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458688525) (lf 1044959917650018318) (lf 51132458688525) (lf 51132458688525)) (node (lf 132506789404901) (lf 747680004065902612) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14563877015) (lf 3227973) (lf 14563877015) (lf 14563877015)) (node (lf 93091568025198314593337380) (lf 9298122878036193493036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858317001) (lf 124805576065060) (lf 114912858317001) (lf 114912858317001)) (node (lf 16980484301) (lf 972881979022753812) (lf 16980484301) (lf 16980484301))) (node (node (lf 88521357615255) (lf 3441003) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107381) (lf 9150620988537844842550) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 1044959920871243838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056518695862450) (lf 8560145016600784257046) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 1204357) (lf 8121147495) (lf 8117360110635189665818) (lf 1204357)) (node (lf 8191075032088930599054) (lf 3416479) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705567) (lf 113263388508236) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909840411) (lf 6493893502061884063756) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 5033385995) (lf 1148555360443547838) (lf 8191246171619522560036) (lf 5033385995)) (node (lf 3825541159) (lf 1026922978682372154) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 9298276031209849946212) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859779) (lf 6936669404126758780942) (lf 1859779) (lf 1859779))) (node (node (lf 5570207763) (lf 3260709) (lf 8560145037491505184828) (lf 5570207763)) (node (lf 12819161231) (lf 102265185058846) (lf 12819161231) (lf 12819161231)) (node (lf 8707854109071898132676) (lf 1022405086409916438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052578913616040) (lf 891800691847462932) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 120407194820747) (lf 3244369) (lf 120407194820747) (lf 120407194820747)) (node (lf 105015642841255) (lf 112162266251316) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794259) (lf 1044959919260631078) (lf 1794259) (lf 1794259)) (node (lf 1958095) (lf 6936696430122569564182) (lf 1958095) (lf 1958095)))) (node (node (node (lf 303109) (lf 16577781975) (lf 8560280126788628873242) (lf 303109)) (node (lf 1319057) (lf 963857190736281630) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 125358150811726) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 8191029985643268849676) (lf 1810525) (lf 1810525))) (node (node (lf 9887797121270329483268) (lf 3383707) (lf 8191201136722760400934) (lf 9887797121270329483268)) (node (lf 3959791659) (lf 14362402902) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 124803965452300) (lf 7047159881) (lf 7047159881)) (node (lf 9003074083391570215076) (lf 6936723447322287325198) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 47832447049751) (lf 3260721) (lf 8560262132181328658494) (lf 47832447049751)) (node (lf 1450129) (lf 9371972897029367824414) (lf 1450129) (lf 1450129)) (node (lf 114912858300559) (lf 1022407285701640218) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941675) (lf 990883183660941332) (lf 1941675) (lf 1941675))) (node (node (lf 120958896783500) (lf 3473755) (lf 120958896783500) (lf 120958896783500)) (node (lf 11511025036863824265240) (lf 8855464075059188760628) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134155184308434) (lf 124807857881144) (lf 134155184308434) (lf 134155184308434)) (node (lf 8892402629997261095088) (lf 7969741119849947774998) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 204807) (lf 1121531563521933528) (lf 999887084515164192) (lf 204807)) (node (lf 88255274414894044227608580) (lf 1026915279751708679) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13356277955) (lf 9298239994716249522262) (lf 13356277955) (lf 13356277955)) (node (lf 52232909938767) (lf 846753699786588172) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 113810124972175) (lf 3293455) (lf 8560136023695180660784) (lf 113810124972175)) (node (lf 33538124849165) (lf 16107233392) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980291) (lf 1022408384407977998) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 8191201123528620867598) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (node (lf 12550856883) (lf 7600896322462261133356) (lf 12550856883) (lf 12550856883)) (node (lf 8781650092016033906830) (lf 1022420480244023328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693645) (lf 122052099375124) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636696870927) (lf 3408231) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911276699) (lf 113261912113206) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110882003) (lf 1130522266342981692) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 7010609507207108591638) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1187973) (lf 8389501021) (lf 8560289137286418513952) (lf 1187973)) (node (lf 10846928731713944436742) (lf 1144013270325116980) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 125907840344261) (lf 139653278580836) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612319) (lf 855761998686879758) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 5436088337) (lf 3277083) (lf 1044938474622779448) (lf 5436088337)) (node (lf 8707655931444491223180) (lf 1144040758115811430) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 124805575901204) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404873) (lf 855766396733407252) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 32437673615371) (lf 3162439) (lf 32437673615371) (lf 32437673615371)) (node (lf 1098981675319574692) (lf 126455380754476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 132505178595473) (lf 1022421580024102948) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 936857579513495572) (lf 1957999) (lf 1957999))) (node (node (lf 105014166282391) (lf 3285391) (lf 105014166282391) (lf 105014166282391)) (node (lf 12685107381) (lf 8412643141396086767674) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 1022438074846249028) (lf 1777753) (lf 1777753)) (node (lf 8121131061) (lf 8117504223624242528278) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1204359) (lf 8523800663) (lf 990876586591322138) (lf 1204359)) (node (lf 8191210140077751713934) (lf 3539325) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564859) (lf 125358016593996) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357895706) (lf 720652908340871180) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 13624254603) (lf 8523849841) (lf 792724797640802342) (lf 13624254603)) (node (lf 7046766629) (lf 1135009369739460666) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 9372063008604333998182) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280644) (lf 8191048001141289992206) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013723795) (lf 3211559) (lf 8191291220809935880252) (lf 12013723795)) (node (lf 1071961176731369638) (lf 9298077834343338311710) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707854107422429315212) (lf 124804636540950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 999887084514967572) (lf 892971) (lf 892971))) (node (node (lf 12684894363) (lf 3408215) (lf 12684894363) (lf 12684894363)) (node (lf 135802505322647) (lf 9150512901047276126260) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134467) (lf 1022424879364341808) (lf 14430134467) (lf 14430134467)) (node (lf 7584161873) (lf 8117288050842128351254) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1613957) (lf 8121147497) (lf 747685502832132128) (lf 1613957)) (node (lf 11208532131) (lf 1026907585519583262) (lf 11208532131) (lf 11208532131)) (node (lf 12819341473) (lf 139651802185806) (lf 12819341473) (lf 12819341473)) (node (lf 191323345494092) (lf 6493974566855176880140) (lf 191323345494092) (lf 191323345494092))) (node (node (lf 11611021453) (lf 3260681) (lf 8117423167627042734118) (lf 11611021453)) (node (lf 11611234467) (lf 14630469639) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 1022424876948422668) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798886) (lf 6936768483318561112078) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 100615985504407) (lf 3473717) (lf 8560181070686570725444) (lf 100615985504407)) (node (lf 16174686381) (lf 9372080983420424912926) (lf 16174686381) (lf 16174686381)) (node (lf 131406606508239) (lf 846761398985261082) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958059) (lf 846773490995822612) (lf 1958059) (lf 1958059))) (node (node (lf 18144022454287) (lf 3277149) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 8855473082258443518004) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 138003608223800) (lf 1761367) (lf 1761367)) (node (lf 958547) (lf 6936768487716607623190) (lf 958547) (lf 958547)))) (node (node (node (lf 204817) (lf 1024123) (lf 7969840204539308245024) (lf 204817)) (node (lf 125906229436579) (lf 819754097153851444) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 136354072559706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909873183) (lf 7010609501709550452748) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 13892706443) (lf 3227925) (lf 7674737344151785357360) (lf 13892706443)) (node (lf 97318390292645) (lf 16644104312) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698537163) (lf 1022420479036063758) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243913) (lf 8560181040999756775438) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5972893719) (lf 3522875) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 9297996777246626889772) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 1022435873407041568) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315497005) (lf 891816085010481172) (lf 7315497005) (lf 7315497005))) (node (node (lf 52228882882575) (lf 3178857) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224218816401005428890) (lf 125356540198966) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610110881943) (lf 1022439173821022268) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 7969840199041750106134) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1253521) (lf 1139548161054703804) (lf 8191147092427720228900) (lf 1253521)) (node (lf 11342766243) (lf 12214902838) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 139653412798566) (lf 1630279) (lf 1630279)) (node (lf 140202699514015) (lf 5903633721598635327502) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 11879456911) (lf 3490079) (lf 990896377800671288) (lf 11879456911)) (node (lf 11879669927) (lf 1135043454599921784) (lf 11879669927) (lf 11879669927)) (node (lf 114912724082885) (lf 103360737280020) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 972859988789870612) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10404368998033136959498) (lf 3293511) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 134153036538020) (lf 139649520484396) (lf 134153036538020) (lf 134153036538020)) (node (lf 941365585509941392) (lf 1022438072698765348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523735143) (lf 999920069864292372) (lf 8523735143) (lf 8523735143))) (node (node (lf 122608365609119) (lf 3391859) (lf 122608365609119) (lf 122608365609119)) (node (lf 1548469) (lf 125356808634426) (lf 1548469) (lf 1548469)) (node (lf 14564384969) (lf 1022435875957178438) (lf 14564384969) (lf 14564384969)) (node (lf 16980582645) (lf 8560280124589605617686) (lf 16980582645) (lf 16980582645)))))))
set_option maxRecDepth 524288 in
private def p35878 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f065ae87d30fb6214c385870924ee29bc9358b5d0fa61f6c429870b0e121cec3dc87c115da2bbc5dd808a94df49ac5ae87d30fb6214c3858709152a29bc1f38c74952b1cec4368a97152a49cc6ba808a94df1f9c3a387d306f229ba6bac7b91777042c2274a6f94de2eec53683e90116498c5a48d03817e0be25aecd030dfe2d72681c7db0fa6214a5aed26b0e7649f43dc8c75067e1f9c3e98379175201e4042886d04e2340c1f383eb16b9340e3f387d306f236c46818d7506d22ea293ec7db0fa6214c42a87b102e2113a935c7db0fa62154305926aa4f71cec93d526ba4d631d41f1873b0f8249ee19c87b88f831f4c3ed88530e121c2c43487b124ea042c22687c118ed49e602288e9027530ce32c865d18651f06208886b10da2ffc5658acd18b2022c2bb857b186e307c32e84d30eb618e43e0817908562c9a93bc34524eb2b2c566808aa4e72a5c54a926292170cbc49c822d138e242a938c913117549be4ab8942a4db22f45048996922b282448a526b8fb61f4c934c6ff10a5499e080808aa4cb0ce42265263868a0d0c0455261856e0fa41e6525f866649763c58322a2bb05740b585d08b7b219c328915c8b6b16d43eb85bca4b74904319874b0b4a168c1619259857e00c292bc45d08ae16ca8c5c185231547f6434879523f9495643488310f1a225291fc827247d190e4358642a4a7219c404865110f9488e9118894934328344d0470f8b2e1c3a4f6c77d0ab61cb44f6852e931f27244c75251821a022a927c96912bd4936198831ea4970cc419149db93f6276a8eec865082a4772924c865069a104c1e45247a31e284a91bc86d246d49161f981912435477e34691dea48703fc07152418e821fa4319523f826e0e5291ec4830d7948ee3ec835d0b6648e62378030a46f0f643ec887ea46b1d8c43f523389aa145a918c4c5011547e636987b2a2b713642cb86410c654566436915907be456c1ae835f23f1461e436888111061f648c348f3941e23ca917c909117f22fc035515990da1d2416582cd22b148b6483922b94122532914c2af0e2927b64f68a17131125464e38950a44f162c2e852258eca1eca911c7e107b148863c587b893e327c4396521f8f0e224a90ec767240b137c90251f78f160c7a50ac86d0fda0d741af91f70c6922ce4598a14a43721b4163841f07b94866163874aa42f03842a9521588f6145a909c7d90fda16da907c773241d484616083f9241f030c17c49b1944226c2906c49722a9482e4048651110148263c38898a40f04740aa45f38b32166c01845ed8be61f7c2f652058f121d2a901c4e109ba00c2360c68d0d81480634a878f092e20dc36851ff9066224a8fec433112947a621b889493d71d0415582a723d122de45b89eb0e5926e619c844a916b22d44dc51fb942e26ca8fcc4e523ef138c01844d789b6135c01851f58ab613ea2c1c583136547ce36a86bea3e3478451251ef8d2e1a6401851ed8b3a19c431a498593f626128f5c69523d31cd440686b2a3cf038416384310645479641d814b074d478e1f983d8a3c328344ec5165a2ca1cb28efc4830d8147761a683c8a3b7167441d8671029617d2321c8090c8621f24c1c61b09f626c45108982a1d31e943cf90e8a3b326c45108a12a3af1e4414751d58f22395a5a6cb4d16a2227c5a751d3877601ac4a788bf93ee22fa8e8c4570935473e01f809f0a0a03121bfc03d054e08fc136437586ea1f641bf412982c204540948227239b23748e5ca11120947262ce862ea38f0d441ec5155907245522ebc5d70bba1fba8e2c7a50ad5470e36484bf2355470611f826aa37f0abc38951bd90220de28ddc05108b6135424c51b78d261a5c23e506ba36e41ac2569072a373356c2538d5c8a87150c22d8498a36f12d42589068a36b1e3c26a874aa357013c8d551b385420eda8d8c62b0e9546be15e8773233f13643a540018536003400082d104a2467c19551ad942224ca8d5c28f005e12728d4c4bb0a7216128d3c051097e022a8d2c7a10f4a41ca8d1c69510d220c43f751a183520df28cfc933122728444894019809e006272bc2a7009e08fc1474e399c72406c0ce8e569c7306a40cf8e3880330a3c00c808a92ef283c4bb519d90d220a48cc47c190be466c30f83cb13621f0445b8a1310f5466e42f895512ba22dc45a8a131372187430f87bf0e3a21ea8ccc795085a22528cbc8670ed2201c43f519590c2208420c888ea3271324045471b8e3621ec50988b712aa27f41e487290f9d1c6e38d871f0f9e0f248c8ca01141a25620cbc7970aad06560ca81970061463e510895485030d6414083a4a31b08c409f821c8b0722cc511457d8afa020c2c15157a2ae18d28c5c2c107e20f728c4c771080a0be28b5c68b0ffa1d648b551878e6e0f628c2c8670ee22024202887ea3071a4c358518190761fba8bfc32905b545f643584d90c6545ee0bc83d0a2f304dc0f35177846a0984045517590d6167433684df0c5945ce435859d0cda137c31a51718d2611ec35b516f9446255e50b8956a2db1a2c8b5c24f0d4545a62628714a2cf23445078992a2cb285c4f65163869a0f3a8b0c35706ba0a3a8afc86302f20f328aec8091109456e31987ed07bd456631991578b46169401851558d2a1e4414686d0a2a7116c2505151906a226a387c6430c591c3638680890e1d) (ReplayFast.packedGroup 6 0x47fa8ebc04f23ad482e433920aa3a301448e851e78f2e479a903c04d240d47b643591eca39321ac8e451c790da471a2a1c0510a85470615391c0a3870aac8e1519990d24662147c04f051d1276028849c89430144250449b80a2126a24cc0510931127e028849ea2a701448a9489790d2225a44ac869112922664348898912721a4449489b90d2226a8a8c86922a109ae01e826a8c6321ac318462f90d618ba1f0c86d07c118d643586348c5b21ac316463390d618ca387c86b0e1d2206433888084971a64125445f8d2e117a368c6950da1053e026814e82a301340a84155809a05520a9c04d02a5038e02580e2818b00ec062414d809a0532359c6930d651ad634986b48d9f1a5436746cd8d2a1b32134c03d04d109c601e827084db00f4136426f807a09ba23ec03f08f90f6643683d887b721b41ed43dd90da0f721efc86d07bd1ade34986b6910b219c442488390ce220a43fc86710fd21f6433887ca5bf012c9764bfd90be2ff295cc85f25bd456e435915a951f00f454746b18ec21ac2920c767257146de4359240a33700fc8db515f87d205e48cd915e914f229c00940a5814a1d2a97bc49d0d2e11743f752f58fde049c97945a18b3e168401852f38e861d0405591eea5e3428486483891f7d4bbe0dc81b501360312976c1010a6e4b9a975c53525d3116c24d52e7814a038a961c695051a4b0a5fec86310ca2ff2972c6ff10a14b8e3ac824f05b14b866308661165d4b7e431886118d94b76345868d191d4b6e401860b10a94b6661e8663189d4b5e416880325ab180442a52778052138493b52c985820fe40ce82f8a53716542dc485b987a1974630485990b21f4442d51e382de21528b0c78909aa154a7bcc8030b2e1fba576c82f0e16214a564d03d1e3e0da482b4a8f80e600841364a7d9ef639ec2948f78948f1e242b887b892ab1e242bb87b880db04fc1d340198f8201ec01e806d15c2262c37a916100320f8c1ba8a46803300f495b87c115c200fc35891e325ae2b2c03b807b00f2262c37a807d003201b419c878b22c21b4c8ce929b063e0ad43a48a91151e255452f841525a925563fc868b0eba217c127834b15da1a849648415139a28845438a0d12aa27f440e8a19079e1f3c43d81750c26162431b863314f92a3e3fc868b0eba217c5478a7715ee0d24412824f0d424b244e68a21141a25544fe8a1922c61f3c43d81750c26162431b863315914a6e3fc875d0f16217c208929aa5af478c3e0807b00da0ce43c5898b0dea45848ce8ae1007e1ac4212844d045e4b5c5488ae5082e28ea96bc07900ee01ec03e927525ab1d7442f87f925372a445338aed856e093c1a58aed2591478e95c8a50a2c30ce43c582c7083e0c7c8b091e294c320bc94d4a4d845e1132523c03b007a0f8c9698a4714c20fac52652d3867e0bf2968c7d70bb22152967c68b13961a843698852a59b1a5496152cb90524aaa964c68b139624a435082d90da60ca43da52c7a1023e9c1c49078925b27ec49652c5807a34046b983691b5d4b0e37a882b152d4b0637a87850f6926364fd898ca57f0d843f752b3900a4aca95ec5970b754aee01e92b6939f0dbc49fc9cf13f624fa95cc03b007a0ccc15e82f6a56f0ffc1ba52b5939a28344955191a3221f3a959c03d069e0dea958c24f1ae54abe1498d9699db33b403552ad86060c2c1f052ab8f0e225294dc427074949ee213844c95db28844aa83c8952f1e1436749d98b2e19142dd498b8f162a5a4a6c82f10a51ac634986b090bb2764506898a8d63200437f86b08f83253401d803d007e2bb436987c10e8e1d1493d87b105ee4a6c28f863715c229443aa803d0fce1f4c1bd885ca5372a8494d8ae0a55318042f5529b8eae00f401f86d30fce1f943e985bb0c6e0dec528885d8ff21a2c42e8a6707d6093c43d929b0d414a9e4fd89ce91a3010c50788d10199033e02180ce81a3010c06852a58efe1af2951d29f0ad54a864cc89f7121122f650488bd00d54a7e4ce822512ce2432936d26d00d54a761ff8378a4e301ac9388250a53727345068a18929b253493d52999aea17ea94bc9a511cf283c47349ff942e27fc3e7529581c215fa949c0f504592a564d388dd942223724a6c7db0fa62a54576894d10a946b663186391851231e46391ad065d4a26499832e9c070f9c5ad4da996a20f9c5b04d67895e17f2676cb5d11753326483822c929b1ec437a8799107a4a4c083810b020215dc30080e500de21ac4348681093e4a246648dbf1b52380c6b38ced011e0a840248167129a34c40e2832d019624e44e388d6929b0a84072807f00de0cb449a89391412271c4a688d70776032c1c081bb02a54a4e3d8870b0e8e1cec305928f01154a4631c8aa2a51f012c0278320a51b044c09d528990d24a24945d28b187e195c628528b8cb21974618528990d621a4943cc63250b30d43318c46a50701ac45e8a09126a0cb2940c16f029949fe645927d98c2196462751cba396231a93bc49d0aad49ce1bf831e971f0d2c1a68b8e928b28344a2526b8ffa28065068a010f9d24ee50b893a935328244d45269920636c650788d09aeb26a450489069777241c1124995932a2d7650888c695df05c4084808a95db1cec54bc3390f69291e1f483e7148d1f063ed87d324d21f0254ac7db0e761f4c38487b3098e2142537c10b0115)) (q (ReplayFast.packedGroup 6 0x1d6c61153a59052225a9d1c09900614e8641586d0a70b107c9c2539f883e4e76198844a89fb118427e539b8f06465298dc75b26352016402885497072e0c6415399937622d49278a2914161c948ca539784ce1aca5c1cb830d0a321496b9392a72b20844da88b5140228a43909194a72722746405391906e1b3a9c7c3eb10f54e363468825140130462098c10a71732049c4c89d19094e1e40885b8a70b0b1c1f7522f856e0fa49244f7981861dcc62ac2bd06620be25c1cb83165530ae917822297073174216864f270e4e146418be3069a104c92a86371ef21e548cc881310662e0c3f98863184631e4625868d0b164ccc9684b83985631545c192d1057a0cc44da831f128a09cc91f5387905222543c992d70d054e1660183f326e94cee99d85d0a7071d2417c5227826e209c9135381869a0f2a9bfc16f02a54df61b789410f9d4dee26a8682a6f31cbc39b8a0ea6ef1f443ec88950e7e0f629bac795058e283a9b9c24900614dc640885b6a6df203425c847ca6db16dc2da936b901a11f29b4c5950b6d4d9e03f8586a6cb0d441bc536382da05329b0c8dd11714d7e26c934ea6bb0adc1a583cea6b71e5c3a553598b7605c4261860ca6af0b041ec535589b21924319526da4da159a9a5c25b05e94d264159348a38f125c2a645cfa696173a1f7c3ef238d4be637892f8a6a71c3c39a8642a6a3107c990534f8ee6030c28e534d87e6486a9a5c47f0d994d263789344a68f165c2d953458f221b328acc19107e645629a1c7750e954d0622b8498a67f19042cb933d88f616ea91cc353247216ea99dc9a313e54ce63c68831097a132c36653378f1a20c436886cd05561c5a403c46512ea01aa3b4c769100e21f223bc76b08ee460a99ac3e310f54cce45a89f2a663132c42a532f9006182442a532d8bee212a995c4d30b16275c4ee91fb131e268c311853303a21752994c8bb264f249413b532586460c94162828ea647173c4d089b4a6430b1c1ec531fa636187a4afc41712be26ca98ec24f22c54be63b592f8a29f165423d864f0b65444642388432221442e8a7910aa637476443d531987e60f6298bc5970c8211ec2d953159152234a989c80506f14c4609e88e711614c3e4069182a44720b4042860710b2488c42a52158ed64852986c0a101c54c2e2038882a61320a44495307866e0cd404553058c824c0e2cb862ca60310b497fc79511314bf62039196a5f71dac40692f988f6460a976c79323fd19363b7864d10f9453e422914ea5a7176c30652d18b1618e4967c4d10c354ab615091d2a54b0ab4138528d85621c4293bc4d30c35498619e833b0115496e08e814ca47b134430f523b917624e4197522390021c428f9c75510f547a61588714a38b20a48c6c7931125153e39e854ea2f7115c24e51638ffa4b3a8afc35f2475455e435925a93db133c4f6498390c6260a38dc85f0e353de615b915e945b007493b4a2190d6455a508c8232479283e4349222941b12cc8e24a0b90ca45ea504c7df25a1281e4358f78940b21a48f44a0390da4ab24fec045251927ee34692a493ef1d9c96949f190ca49824f2c42723190f3643283cc8d3f1a2c34f46bd8d1a1af2129c03704a5095601b825484a300dc128446b807211aa233c03908cd119601c846488d300e423440b5806602d2058c033016102ce01980b2816f00cc05b413d808a04f209dc045027504e60228138825b00d409640cb8086032a066c0430199034e02180d284f3011c13c427b808e09ea13bc04704ed04c601a813088db00e42364257806e095a13ec04704f904be01a812e825700d409549e390ca458a243c049090d12260248488890b0124242448b8092122a35fc68d0d7d243e510890e847b288411e49d594422752456c9f7115925c64fb8970924727dc491491793ee245a465c9f7119527264fb89e4926f27dc49b499993ee26624bec9f712f922ae50488aa92f728244f1496f941225ba490ca09124123ae50488ea91bf282446f4969941225ea4a3c969128d25064b48940926325a4498490192d224024d1c9c91345261e4e4898691ff272447f49e993f627c24e6ca0d141524f6506893c938728344e6496792ce270a4bac96712e9279e4b389e8935f259c4d7499d92ce26724c0c9671301271e4e389e69273271c49c4925938e249248cc9c7123127d64e38a2c9153284445449bd942226f24b6ca1112d925865088960914f283c4534963941e258a48eca0f12391f3e50387ce93e728143e749ef94061f3a487c9fd0f9d1cb64fa872c918727cc39648c193de1cb211ec90f047901ae461806a9177230403548b9917601aa458c8b900d5004e4588012915b22b400948af915e004a455c8ab002522a6454801292bf257c4b48a2b111d285e3bc868d23e526ce330841702f20f2c3e68861079a1cac3e38725111e288c50b89b30c450f2643283c887a321941e843cb90ca0f2a1e7c865079d21ee42f887a911f2184447461f90c6187a311c8630c45186e431861a8c3b218c30e462190c61882350c68b0d411a8e34586a2a5d3014497452eb80a24baa973c04b25cd4a060269280a59721a496552ab90d24aaa921c04b24852a5e34a8a96a2c315c48b04a478eca291a908c77324211f0643387c0a31721b48c5525f857a497a904c869241148d64339234a43f21a490f51ff90d2) (q (ReplayFast.packedGroup 6 0x55360ad813aaa9725c44765549809201146954dbbaa92210c4228dbaaa9337044238e0eaa8f035c2a955458e561882aa1c6930d320abc13655418a82506aa9fc3410f71466e326919aaa7b1a5434b85db093954ee2839539898211f2a9bc58b271954d61c48d16aa67360c68983691b8154c633f867d098e52242c2552f8982041c2858586aa5b1a4c34a807500e61c42a95cd6f0d3a36d2a43c107290d54a670687a51b55549e083857eaa4b198c5904c318cd230c2942c88725164a12a91cd531a9a0da467a552186661ed2a8fc6930d2a547604380850e21546e4dd924f0795546633b8b2caa2f18cc62f551589921ec4a89c10d0b0954460c7818b0061543e3c9867f22a14e5e4079396aa1b19645fc550b8e5e1cdc191550992fa26aaa83c24706c154163b69182aa0705bc2f18150aa0325c44d554ff847e09a2326c8090c9953f61ae82cb07b153ee35b82af23051ebe730908d05a643523d5c7af0f561d2a10fc04d0096087a0ccc199142a066416683e0942b1fb450a42cd8e920b2c1668a20a9f313542b891c6a9ef136431654f58f0a1bd43d953e78b72144c2db531b8b2a4f9a3ded2d10c724c6a1fac3f524691eee3de872f0f7528463468a10a9e705b40a751d9a3b21882a78c79f0a5d53be4198896a9db19bc44d54eb88464e9250ac63509ca2852a74c497106e17aa664c8bd19914fa641793e8a36b1a548da54e788c21a7a9f4c86d27d145c64069170a9cb04dc7eb54e381e20cac0588b5d1265538641b86cc86af0d5c1ec54df8dde1e143d954dd93d227baa6dc2af04e15366262847ca9af21a441a834f0fdd535615b83c8a9a711ec35854d189b2138c23e5179883245e2133c2670eda0bd2a67c35506f153363b585170a3e460c08387070e0a022aa65c5970c8a4dc2a64c19122b5531e0ba83d0a72f1db49cb54c5829e10e40a854c38e16006404554c18afa161c0808556a97f161437a849e909b213c42687eea97b019c03483b9295204b2a5dc0e9037e088aa5cc36904a14fee24e849923764feaa5bc151296b048408f87eea967260446c54b18f220c7aa57c16f0bc6053aa56c72f0e7a146a290c71127421c5a28cc5210e6a146294fc0f7253e1592a55c12d076e52a64a888e2a94f1294228812b28e21192a52c6bb04f1528e3b686b2a94303dc4838997044a15940dd85232835527e01980f311615276352850908f9526e361854b0935178636285e1093950dea1b88b8a9331cdc3a4851ca8b713242c387ad0f521d2a2aac4c50eca516a2a7c54f0aa9525e02480451fe952563c6889a92235164488549388ca25d446754918e2a523e042860ca91b09043a5548b821a161aa44c07f0c19521e2878586a90b041c2c254838272004413b5481900620a4429547fa8e204aaa3ec5970c8a51ee0c3862ea60b136498254798fa21f7c2db54778f2a10ec44c54758e5e1cf428e54738c9e16daa38c97511c951be0b8860ca8db02240408584a8d702544685469895622f2a33c8390f220a3436754658e6a1d2417a43ab8a0614443a543a387561f841d1546382ca044c2e4813ca8c308ec02f8061124a254448c827b07721b5c12a545f8c1a200c41587eea8bb16a42d887eea8ab056408981df02565154066545b8d4a11f2a2cc91d04f1504607d9410a8af07642b4812b28ab237c46a545382461fbaa28c1130255513e121826ca89b1aac136544b8d5a1c5aa24c06700c601a4128891911c62334a23c12d288b002c058544380ce018c0068011016251069f9812aa87f0454095543d8a7217a424c543b93fa50e6474943791ba04aaa1ac49b0dde1602a19c00b016550c6033806904aa50be098942d9232238aa15c389047609eaa14c5cd1896313c44f8c50a83b023ca0e542796ba234aa12c0c50eda1d2c17086b2a84704b49fe813aa843023c067541d819a5074469541f823205fc09d88eb11e950765ae80b2a837026407d80e2a8331fac3ee83a8a82f137c33a8634a82b0ab41365413905e0e92918c03f2461504604c80c4a81f3cfc79382d31c49503632c8c5897b7206c40c8bdaa817209c1a6871a8ad3025406645638ac6018c2b445a18b4217baa04c127006145ee25c917aa80f08ec128540585ce09aa5c1cb830c4a4d32a01c16d02a550063c7828b0da14ffe09693fd91ba23a29fdc78f0e954fe60e88ea6a7ef0d249c64b83970631729d8c43327614fd621183f307b60f743f0873f11294fce46588e0a7e32eb4638824f16f14dd62199374a7df04740a753ed86920e429f5c13707214fa61ab87eea7cf20443f74b838ca22e0a9f2c77127c7101443f53e186ae10741ec53df8f1e20dc24b86cca7bb0d5c20e9320a7b7132c38b53d9849e1ff435053d78e560f429e8c3f308912e0e5c193d12716320a9eac34f23794f4e3e3888ea7a3183c0dd93cfa5ae1a129dcc3f307b64de60d08448a6af0fc49ab4b83a7720e0430781bb0ca22e0a9bbc42307ea4ddc9bc887ea79b205c50053cb9016100443f53c9869e4f1e408929ca78b1c7c43d53c3857a0be29e0c2bd06454efe15e874aa77b03bc05b53bb82f20f3a9dccbe3276f20d48cc53b5849e0dba9d9c80310a94ec616391fd26ea1f840d383e0a7330d342099398a75f200c1f99364a75b20dc3f751c78f1e471a9d5c80f23054ea6393861aa71f1fec3ae938ea74f) (ReplayFast.packedGroup 6 0x128c9a0859508ae59b4aea850708f616dc408826eabb70234a128e3300c6349c69185230a7614e429e85350e963f8c74280a71f0a076406688d52bb65072b3dc457284a38cc01f84a308fa1abc77a96752ced59e60ec80ccacef16b4251857f021606e2b3ac05100ce018c6938d230a4614ec29e85350e963a14120808f2ce2236cb39cdb1019d509622b84a31a4e348cb398fdd020e142c23e95c5101a1abc2bf853b0a6a027ca12567388ae014401f84a31a4e348c25984b51fbe3f94ae286ad055e1784b0f945d048609ac05e8030abb713a422b84a31dea11f43578051007e019c6938d2311be576c29d85350e960904b38d43f02563e1408880a70061576e2748457094657147f284b71fbe16b42bf810b020e06e202ec90516ba240c6d884e900c6128c04780b1059e0b4c0658fa700ba576c7cb405d837613a40e681bf1fc63e1402e8fd909ee12942578fe11fb63f7c31285db0d050176033806300ba01a4251966d1fb651a47f295c50d5a0abcb37c02f04d559b625184572baa57147ef84b71fc9556e047806700c60894aad8902acd71504080857eacd31d943a5536fa8f216dc2da936f0be129be0b68a6eaccf0d341ca926f07915406a808464accb20cc95556638e561c944c689db0a5e1e7c35e56618f2a10ec44a565f86a60d54901565d831a06248f7565b8eca1354ad49160acb31f5c3ef88548bdb17b44168a090bd5595e25d849aa91303a446a80d08f8b101c90543258106522218ec3250e7e0c723e1c7c50f861cb2b2ac6f128cd594e44087ff10162ebab28c6310c661674344564f9142320a8cad179120228ac8ca564d81fa4c32b25c59d0cde18b2b24c677112d50e60899438abdb12b422885272bd951460ac9450ac8f22fc4d585faac8b1d8435956438a160312a29c953077904960929452ac8313d4b1fc08f264d58f60738e4eac771c348b8c76b22e14c9e07380b291df4c9c477563985c21d2ab02c5272c0958de25e808aab830254ae056358bc21fbab19c1d72b8155061079540ac6312ec29e8498ac5f15240fe941aac5b2604035562b823a06c2b14c7990af958862639620ac4f0af417a5625a9520ef2b11c36907790bf626595b485e70bcc39b82fcac4305c4085801eac3f00ac356826d2a970d548de546388a2518caa58468ab6b05c4ada561d90562142b0dc6ad0e255406a8085f8ac331b241475617897e1272b0ac4cb0c19584e134950504d94a6694c822cac2304b48e6d1cd0445583e285857eac1b03cc27980b2ac1713d4b04c0910165581e0b081c92bdd58162538484ac072cc4597889d1659580632295ff8b2e18caafcc42d0d1155ae0b895e70a8257e2a1cc159287255aaafec835112957ee0f793eeabf34674344545581ce5152afbc6ff0ec21ed2afad4b5029d0e7e1cc839f0fdd57ce25e8498abe3241411655ef8226564aaf6c5cd090957ae15791a6abd3165c31755e7898e1832a34c04928d1007e00b801f011557961218360803b005400e808aab930814ae4544796ba511aaf1c16306ce46ccaf0d4a90261577e27b80b2abbb131caedc10b0afd576622c847cabaf27fc4eb86c0abab131c29c85db0931574e416882b0939574603482d32886094c48a891711922384058800b0255573e60f8c590c7231d2aa6c1c92a9957363c786cea8b7041c28595c50052116406282e128b5572e0b0943e813f027404f874aab93177cadb55c7806a08b4482890711ba22f4002812aab8b1ab423e55c38a56073406654ff854e53faae0c529019956fe0e88568a86f00d4a1b55bd806a05942599436ab77114435d8486aa7f1d9ca9f55b990122202adbc16f27dd56d601d8103011556ce4b68978ab631e4c44d55af89aa56b63cb854ca5db19e497655ab8cea18b22a5c5450a961d2aad4c303061e1d2a281c1070a06027c06255a7822a0da40964bb9852e2ee2ad2c4bf0d924ba2a25c4c5289535d61128d750bf1568e355837eab4305bc2ef814eab3f08ec99353298476011c9944a95822a05940958a950bf156762a392e6ab3704749405599852608ec12a55978a924c32a1dc5950c02200c2dc458182b2044c0ea943a8a1b14343d68580ab2b16142bf87650a3d564e11291cd0255564625c85492681464e0869192ab1f025406553e38ee21f549f1558d8b9234caac5c0a123dd55fe3a1957eab1301340279418ab0f0c1ca095585809a04748f781830299560eab68d6f1b5e0db467e558181d2339aabfc2fb282a0be2abeccf502ca357aabdc6bb173955e61b38163025955de0ac956b822604e25dcc385076d2ede263948a976b1a4c34a8bb517721b745db5569aad237ec2568e0ca55f55ac9578d82aaeb0db4a034d0d82d20584686557391c204aaab8c03d00760beaab7c09101615056349869928292f160fe832697832f145e0556daada34041b28cf6aadb0d9c1b48d72aad70a7c14c8d6aaad312d42588df2a4e308ec9385563aac622e2ab3c0ef01ee330aab2c8bd11722324a23c8dd288d558e46e8130aac300d401c8d06a4771e8c91d4d859b0a36ac14a8d969b0b0a8c14c8d84aa7b12f4a9e555f93d2256c1e74bc58daa2f12aaec0e7117d556e6d880caaab302c48e58224aaaf555c63786e118f1555e36b86dd18e155566dc8db509e632daaa9cd3d1a6e0da467955518a7a126aaa7c69d1ab1)))) (q (q (ReplayFast.packedGroup 6 0x1d2c05394571c660af4a1a545780ce018cae8537382463f6c2538fdd00ce018c251952f29164dcc719490b82463f6c2548fdf0b523bd43138fa700ce01a4485883d1f960da49fdd62502614a264a883bc952f008c23e490b8946048c7ed84a71fba12ac7f2806700c601a46938d230e261c5c3cc87b10f0a1eb47df874b014e2a5ca1a819d059e242c7cb4a9782463f6c2538fdd09563f9425187170f623efc7d38ef5119f38cc16994432cf65122313c1231fb612ac7f284a71fba019c03180690946349c691945b0d5a0abc71986270e26512c3cc87b10f0a1eb47df874b048209ac13682cf06c6511c944462789523f7c2558fe5055e019c03180691a4e348c41e884d1f96090ca27826b06c60b3ca23894b077917863d8844e8247048c54b845700c6128c2f08f850c4e3f9425b8fdf2baa3f8c9fd8e330122515c27485071fc2184405988cf12ce18eaa2bc5e11f0a128c54b81230c4e3f9425b8fdf27f638cc048806700c6526cb3b53fb820e142cacf46278946189c22b8123293a1b0c6938d2327f60b143a55435820e590a313c4a308ae048ca4e86c30bc23e14028803f00ce018c6938d230c4e38cc083850b013e11f401894350222148c29c853d1dea3f8ca2b8e848c4f128c09185e11f0a2a5c7d3806300d2024431384e90166232446289211b6255648e886b90d923ebc11d8278aab3148c29c853d1fc659e474246278bc23e14048812300ce018c313949b8a4614e429e8fe31d0a076406688d511be50fc77a51938562464a313c457094611f4091862723a14fee09184a309fe14d4aec92eb0c4f1bbc2be45e18bc23bd2054c0a9014e1d2a2f0c5e11c66189c7f284b71fbe4fec0918a971f4e019c03184a329363e5cacf84e92c16232446f9558ac1758fc0598e85011a14f40f880e2ab3f115c23e85872ab72034b225559acf604c2a4dc5e11c66189c7f284b71fbe4fec22b81232baa3f8c033806328ba564c112800b120a2d7405984e92ab659dc29e8e84a8bb06ec0e68e850a7a4c329fdc457024657547f18a971f4e019c031810d021604047df8f971d0a0b4c0e6808f2ab1189e2f086270246115c028803f0946349c69186c327f652743a580a7284b0b14018536f8216161a313c12308ae128c27f853501524d04b3b84e70b2a189c9b753fb8946115c09186c30bc238cc54b8fa7007e349c691802b27f613a4a1284ff0a121d2a361c6c30a76126aa12c05100ce018cb3888e1119658fc05b8e8505a60c0c7df53fb8bc238cc0918a971f4e115c03380630946349c691847d0d36203409286c52ba64c9c9b9d5d11f7d4c9e3d891e88bc3048c54b845700a200fc03380630946349c691809b020e142c062847d033a1db44068ef51f2e1acca1a853b0a7214f429a8fe31d0a1d2c0e682bf2b2604440184123952e3e9c22b8051007e128c6938d231fba12cc25a8fdf1fca1784993847d28ba1a6c77a937302465094719809b27f600c2a12cd271fba12cc7ef8457094612d47f285e11a464c9ca2e9373024616b47f08ef508fa1a9434d8a971f4e014401f806700c613d49fd95d100623efc05480a1014e0ac45778e850e963e5ca1286c31fc6176c8bd53739fba12cc7ef85ad1fc23bd403380631f0a045409588e111964dccb058e32a6e72a5c7d38fdd09663f7c25a8fe5264e349c22b84a30bc2348ca2e847d0d363bd47c293fb00ce045409588db1b621a94028803f00c64dcc018809f01321b0c742917b0936176c2918fe303b215a29fdc2392cf650c29b9c0671dea3e1408a812b11c2245c7d3802b004a0d6c9b9808105624feca3280c4a6e758647e58faf06d25662993c45709463f742598fdf096a3f942d885e1152e3e9c028803f1a4e348c99385ad0a0a1454a2e847b26e6044409293fb05fa06d29fdcf851dea019c03484a31a4e348c1558faf1f9608ec1b4812d11b6238c6d8891d2b3e0e147eb93fb1d0a526c18a874aa7f7018c03484a3012a09e406786b90a46126a9b9c0512cda4fec04e9372a7f71d2c9fd86c30c02176c24d91610e1959ee1b48fca922308ec4889598a64f3f742598fdf0b5a4c9ab3ac3690f4a2eb2b36c05129361d2c12480a30061587e1a98030a84b14ac0e6941ca64f2a5ca4c8e3309d23f7425a8fe509663f7c7d3845700a200fc2518d271a4611ec77a94250a3a4fec26a95a50c0618042ed8faf1fc608ec99382b11f963efc1b495db85a65122993ce330e2e48c43cc95db1d0a023c993852b119e26742b155db81fa06e2a12c4e9096a3f942598fdf00ce018c25187651f960da409888e1119658fc05b8e8505a63efc07f82b1234e182c38b4a9788ae014401f84a31a4e348ca128a971fba12cc25a8fdf1fca571435682af0bc251742d682432c3e51d4a4c826b09ae1dcc3a54a978946115cb3e94251c6600fc54b96751de92a5ea1284a3268247442ca8837152e59b4b3b85ee952f128c9a091d1106e576c22b967d00a200fc6938d2309fe11ecb3d8fe5096e3f7ca2e824300620d541bf944f152e51b2b3dc45700a200fc15786c30e960904b0f8030abb7128c22b967d284a349c69180272bb64d048e8967b0b2a20dc16182f9021a0ab400e86031fbe17bc25b966d1fca13fc361874aacfb1424357847cacf700fc251934123a2165441b967d0bde59ec23d826b238251b41578a96acfb) (ReplayFast.packedGroup 6 0x54062579500a913072ca44545b898e516aafcc2132bf157be0ad95eeab270584ac954ab82c652aa995c65f26554e564309394a5ef014497b49ed8ea227b24c1c4d113051aae25b86aaac3f03b4b1954638952518a8cac66723295436a868bfaa2f3199c8bc54bb82ce52eaa48c4cb29214cfe260857ea223203499f495f8cc2257a885d1112215488e0439222825300d409455df869a577a7edc4a91fb514460b1851094df013453755a782c6569aae0c0ed2b81570e07695c2ab7712c4add5575852655d2a5cc16102555076073941ca94b0a64a52539f853a52e25c1c65517054e66330939887e30fc49cf53b3905e4eca9c9c89f272508f6348823c941b03e450654579062515aa13c16f284d4c9e157932691a30abc468549d89925272361c4bf0d85586e260967ca89b0abca2655e782e2579aa25c2af2895571626295c4ac330aacb0c55ab89be56aaa03c293280d55fe398957eab2f0824acb4a118f022842a6fc76129bd50f625d943ca80320e4a00542181ce5082a02c2ad28094be640092f89ef3100c7bc539b8cd24e6a98bc80d262d27f60ac89fc93f720744fd550f8872543aa4ac83129294d0625c9340a5d712ec97547c18e661f028e8c4b923a1470601e91c0ac171e5c0708326abbf0adc20a83c8abb707140e48ecea4b30d54b0f515781861a4c26c91570a3e1d2c0c5818f08e24962441c3332785103e2078882aba320a490f559f89b2192431855598cba187a507c423141d54264199198a97f101c91a46ff8dfe20044a6549b8dfe262aa2ec8390da1515e33e9494a88b11f401480c4a8870ab413454278bca05429d5c80d0d694c9e262961aa38b1e5ca0d5167aa1217e27edc5c30a4e12127ecc269275609aa693c8010d6526fe164831b014925be080854104124c32485c7970aa12346356826c919f04540b2812a8d570a940b588bc8ca71d9c3db4465807225bc45e800908c914368b3856482471cfc3a4855680bb017477a40a7ac7e509c067405d80ba029c7ec84a51fb612bc7ef84b11fca12b47ee806700c6128c329803d055e143448281230c1a469c2ed810b02023f8c7cb8e850a8707341114123814e3f642578fdf00ce018c0b88f970246088a286c50d1c66019c0318b5d11ba1aac09582cf2889048e0538fd9095e3f7c0b88f970c0601fc28681231f0a12947ed84ad1fba128c0dd945d1fc614e42a1857f2b2a213e32086828d57029c7ec84b11fca194c157850d1c6612bc7ef84a51fb6019c03184a31a4e348c5ae88dd025604c400583632bbe536c1348fe10d5600bc12185a72c69194e2868e3300ba029c7ec84b11fca12b47ee84a31f4e194c0428fcb06d21eb47df82d3288651223d6c7b1291645c438b465380ba029c7ec84af1fbe12947ed84b11fca12b47ee84a30c1a194c7df9515092e4c9a329c8cf0a1b048c7c280a71fb212bc7ef84a51fb612c47f284ad1fba019c03184a30076041c286890b234e3f8c1578fa71f963bd428888dd120a06747cb945d044914461b481308a1b029c7ec84ad1fba12bc7ef84b11fca05c42869515089d14360538fd9095a3f740918f85095e3f7c77a81711f2e041c2528fdb00ce018c29185390a7a3f8c742945d044a564c481800b11a101764df80a71fb212c47f284af1fbe12947ed8051095a3f74251851100ba3a14080857f0b0a52fc2868653238901760918f850a22069471980a71fb212c47f284ad1fba26fca8a81a11f2e3efc0338063045a2414483805d16ba58fa288c0a71fb212c47f284af1fbe12b47ee89bf109e12947ed806700c6128c7f088810a2238cc27b87ad021604047cb8e852c7e50be8e5822c8f5b54542c295950f5a4b04975451180a2041ca938585297e14448e2c607298526fe0538fd9094a3f6c2568fdd00ce018c29185390a7a3f8c74289bf1f2e073411589031b62033400595931de926fe0918f85137e06847f049bf814e3f642568fdd094a3f6c0918f850a7a3a1429c8fe3238a148c03189bf285e067471984f7283950be330865b287631424dfc0a71fb212b47ee84a51fb6048c7c2853d1d0a067471984f70c7658fc46589be8247048c77a490b8a72176ca5f860c8247048c08a80a71fb212b47ee806700c6042c0808f971d0a06fcac9462791ba57c2091c0a71fb204542528fdb09623f942568fdd00ce018c03484a30256236c4708db1126e189c74280952ab2048a313c937014e3f642528fdb09623f942568fdd00c601a4251853d024754542c28fbf0f320cb2053c06700c6128c0918fdb0952129c7ef8fdd014e3e142d485ad1dea3f8408a812b11c2232c485810b285e15fca2b8e850a6e59ac31a86271fc63e9c3088fcb06ea0da45d2545782463f6c2538fdd1216042c2518063014e3e1477a8067022a04ac47088cb285e15fc29188db1b620254067542f89d2142cb048e32a6e74cdc386490b814e048c7ed84a91fbe16b40da47a9837e563a281c72f0e7e0bd2053c1231fb612ac7f284a71fba128c05384ff2bb21a6c3568fa71dea4dcc3d88fbf28ca515c2818e32814f048c7ed84ab1fca129c7ee84a91fbe019c03485a91dea189c7d380a705560ac47e58faf1f7e0da411d95db1c66026ca1a82cf285e501a053c1231fb612a47ef85a91dea189c7d384ab1fca129c7ee8d271a46242c34d847b0d4a4dcc3d887a91f7e)) (q (ReplayFast.packedGroup 6 0x5e4e49e836eaf230fcc9ba54758e5e51d2925c795249551d6a3a851f09821612248c49108bd593ebc1964f19155e3e026804b04295e36203887e84cf0cc413353ad8b3a4eb235bc6930d6d4a56bc6978909924a52bc6c08101aa4c92114c8ad04514ea650c8a13140226c49d442299212089e113805f0451575e3c095d6af171d84377898aa44b15c49125781a96a0552a45d781180d4f162648339291522ce4ab88b3278a0f22bc4c31d05564c92bc3c22f08915d763b0975caf0b13242bf5783907a228c9c5576788065d9abbec1872ef9099e15e8266af0322746045545aa8a0f42b84d709056e2df2bbfc865056e5ad626796b4aefb20dc24b94e92b3617d2a3bc65528ed5dee39587272322282a44cc7930cfe2262b5fc413069a05e4b5f57798eb2230abbbc339148d5dd619f8a46a56b4ad49715773865211323b7c401232d191e3b78646a91b105ca6a52218672488235bc3390f161ee428385010d6e5234b4851e5884e4792bb8c339088d5da63ac9768aedf0adc4f4576d81c21e5c90b976b8e920c8abb4c34b07ca53541279634aecf0cfc22357658ec64f2abb1d18f13955d861a783a4aebf192c405c80b081a2202a76d4ed0e7a592abaec6ef0f695d6e1179264aeb308d42265757906a225e44a88970f261a0abaac403067e112aba9c6752d255d468ba81a122e55d3e39f82f8ae9b1924a7b574b8ab214c2ba4c76123055d1e3b382f6ae8b195431a574388e2117ab4dc2872d355d063b382f8ae7f0cc417c941b27815b4634696d0ae7b1cfc907573b87e64f72b9cc77f0d815cde32c8b22ae6b1b8463757338c925a02b50c2bd06625a82b80c1b50372026c0cd5699ad325c04045573181fa038ab97c7d50d2647041bb572d906a10a49555729ae522e5ab65c3592d955cae3b682bd0f160ccc3dc87b505f21c04a935723830e5c8ab43c2bd2d0d102e4058771081621fab94cbad0ab62e62b93c67728ed5c9626f86750c615c8e33891c88f97255c3e59164ae4318b40d38634ae3f592c39e91feae3b19ccad854ed906653b2b8dc0e106395c663338c468c8f191c442570d8ae21edaa92c86512ae5c32a12d1b7284a18ca618cc310cce5492618cc3116455c5e435878b235d160e2c19276ae2b5c54b8b86690cc230d2b8bcc630cbe30fab8acb31164a1974590566d8f1659b2b2dd65b148d4866434879524315c4e419866f112d5c46339918cae1f19f444b55fd8faa21fa8ffc66f23fd10e621c95fcae1b1f2c4ff54258b461694a12874aad731d942b896b887ef0d441fb8432ae170ccc15e920eae130ad4b83c333241d4ffe089815927fd5c1633f95b0886710cc99057038f1a1b329dfc77127c64efa93cc8a902b249e221dc8330f2a19f421d5701807e00f435b56ff8f2a10ee21d889aadfb0af49e0969b283608fc17b56fb89b21472b7cc6ef28cd4f3634693ccadef2714335499791be265a27dc55909f55bd63a087eeade749643f747cb8e521f2c1e445c58b8a2802b78c4b511795bbe3eb8632addb1e5c2a953eb904e4faa218c43107b95bae41586ccadd31dac69356e7899e27a2b72c92312115b8e02780510da15b8626884faadbf05d43104995932a1592b6ed26904494ffe9ff8138ac230584b08569590461a34269865709065a5446156c18d1a5b02b6dc461099a02b428f52bf805a00bc95f542585925092b6cc4df242d043e06a810eadaf1d6434f54998812030ca4c920eadab1a343c089e8ada716743f756d18f0222dab67c14b04315b3601784712d215b2e1ad8030ad93188439583ccad8f1e5c26f874aad8b0a341d256c392b218843938a00ad83208c50056bf90ca26d44dd8a01249e1ca41e854a1917a5282995c4832656284283bd0771d5a077c7d156bd858a0a2412556bb807a00ec17944378f2a10dc8a856b989aa14728cfc02d03350496092819aa0931d948cf4ec3a0923b0c0e28fc4ad6f041406256b58ebe27a2273cea51f2e077c830445988b2139aaedd5db1fc6073474255db8392071476b5057abb6415a130c26106e9415e82b8f9503be3a8aaedd5db1fa607347414f1f9dd63c7c0ef8e6ead67134c3114a15839a3a02166c2cd142a0f7a64ec6e119395ac63ef8634ad5f02b416d56ad921e272ab55c72f0e7a145ab54c6f12d4f20ac36756a583720414977449580a2125401856a382de053ab50c28d29615a7e36e8c90ad3b0134025821cad370c7c9218326ad335a4404484c504d21aca16dc75305b55a5e28c851d007e135a8b4c6b322d21adaaebc8270d1a120caeb89f3071a5a564d185d4ad27038410d56918d6e53ec13452178f2e485ab47c2c708620f82b46c33f2d171d9c3dc534b857e4d2ab44c34d02f2162c8c89380ad0f1e2c19987670f6a0bd4369824d0eaa1fe43505685ad06544431786310b4a139401856838b46138c316568189b2030cb3fc7730a3d59f63f6862cacf7255c1e856798ec64aac3e8887eaabf2194aaf567790522252b38c78b057a0ccc3b3831f06fe0bd21abc2c106ad59b615e87670e9559168aa94672c8712fc24c531f89a218e498f563387ca58caa6ac34b07ca5352b1ac7fd12b62564953893d0d4221141b7563386960adc1e4895b125a4b8c1948446abaf1a34aeb55c782c2571aa61c7092985533640094cca8bf1a54a2f515f8fda457a3d6c2b10f59) (q (ReplayFast.packedGroup 6 0x4f4e4308783099e27a44ad8a2727a60f22c18c917129d60be430834d23224772c16c425088d5c46b888c5ea67721941a68137104e4cea995c823265560ae32d92d0ac9310bcb2458298f164122c13c42d2555609626f8634ad8b1f643e896c4a9cb481ca7258238092011cb9c5821885e4aaa64bc6dd0daa325ac0fc4410f7160763249174b03712f424e581989be19cc316581788de5ccac0ac53f0e955c1e2019706ae830cfcba05671880659c2c09c4292ead340e3b38d02824b02a40925811a7e651424c8c9471321603e26f97bcb01b165ca0bc187282d602e0c3915ab01320bc42a58078da64f62359c80d0d654b96406882d0c024b92c02c76109aa11ec2b8864f0a2d600e16296c6a95b16b4a5658018b2a18042f754838a9a15440708684a4e30a4c93848eb91d62484a4157ff811e032abfec153029a20b4a5a57fb89aa5fe62b8851688630b1c0c28430af274e3c1f5824f2f2628629b2c81126c94d6e163935aafef162c32b9276a9cf165cad5517f8eb213542b896b90f12539c056917eafeb195c3de57f38caa575abf8c113286d5fbe26889e892230a4c488572f8fd65cbab66c76b2d995b1e43596c6a09321ac824556b83fa55aab0fc0952c3d5fb61fe8266af6b207cbda53ad90d64eb29afc64926bd5a8621296a0ae732074b9c570f90665c3a9dfc867277d5b6633a96d8a7b31d649ec52398fb248e2994c03726515fae20197e98662113abf3c22f1371589e1989626939f1d649ec824f139d5f963e4955eafc71d943da57e18dde4beabefc161286d325636b8c94afb35f6498057dd906246629c6d38d11814e76201939cafb70a4413c57d98f0e466421683391316488441897892faf1324b3557d5885a5dc21a2c7610dde20dc3c293df0f6a1ecc3668345091e15fa4dcc42b13715f4e263857eae071cbc39b8326881f1dc4207517790625c0a4ddc33f22ed1ca64da89bb1402493c39483ceafa30abc1ba579b8eba5e6a5c4c3e517115f362179254af97104c1e85177a41e1cfc8bb57c987fe08d4bd55157ad7621ac3249156af7b03840cb5457885e515a6b0c4131ac1508e0899422af4320dcbde579f88ae11f29ebc95723f64f5aa82c80d2a092f1646f945083ff07fc5e255218ece1e2ca905693845e10ac33d9692a35f21ac34a8791235d203e407847b0b761fb41bc54e78f6e145c36994e689fb02b427e579d8c8a57a29ebd3d70c455d1643584df2d8e18cc0c591eeae1308bc0c381b4adcf08fc46854f98eb65b9aa63c47d0b7547e63fa834d0766093ca6a83e52f2625628e7c865056e1d4c4f44a0b8b125d12229c7c5113a114c20a888710360d34b2797cd045e2cbc8e78c6102f2282cb8497cb23f20f42505c7c5113a5f341178b2f239e31840bc939925c208d411b8221110e5e64b278453082a206c1a68381184e134431187c90b16313ca7c8b7d067e1d9ca638a27144628a4953895711fe282cbcf81e9056a1e2406382f506420934be48e56a98f1d9c19f8ae12f6e223c61e87770efe5a343da8c7d0aea531aa7ccae1082a0d3443282b70ebe5e741e88c3d12b627a43bf8c7d27be1bdca63c6f90115473e3e2889d2f9a08bc5978237110e593c2298415069a165c32294f9239e5f44bd09709298e456abe8c221082a0d3426f97510c66313c0ba83d10e4a4652bd0c767067e5e7c0ba86330e921cf4bd0579f8ece0cfc1a6979ea39f19142cb8b7d056e53541e88bb102ea204431981b7239e16eaa7cc6450b2e206c41e924f29f228ac1d9939b176230f4a6588112ea24d62be7c4c30b755f363e288872c9e114cbd554f992b2493c4a28a2b07224e6c09b8c3d22ea313a2c1d7b70cba160a8fcc76512b6493c39189db1456313cbdb888f187a19543c4857123f253e2be5c7650f0630f42b89220af3f0f4415a82f924425e7c4c557c98f0a5d743da86d30d4231d2be3c4610b751a863fa87570d415f16070842b06621e5c9e057c38c8a5c8a229c3ff08a553e62b884d50f1253e42a68c7d08fe27ea391d24f1456257445a858b0cb2223c391862288a72274450840708a6320abddc797063d114e44e840708a6100c5be45cb88560c7a229c89d080e0f8c20a881b069a2194aef895b12b2493c4ed893d128a27345158bb107661fdcbdd837106de0e4463a811302b25144126880d0ec21acc46d86d30dde25dc473884b18fa5f0c3bf938d13f6223c2e5845309521212be1d7b5273604eabe0c6dd14215efebbf895aaf7b125c2fa57bb849e1d64b1a52258f124892bdcc76313155ede3c1865d111d5ed63c18663111d5ece15e8320af631cd439e87b4af5f20dc3c886ce85d31d9491042df85be0ba43a5532d8da64cb2bd6c6f7106e1e1424786ccaf570ce422757a98306036c10d57a78302051c10c56c38176136c28e53ed87664fb2aa2c4df0c594eb634a93aca9c31e44a704d61869a218c0bc96bf2d865512114c68f0d2208a46b057a59206089abd1c22f089d5ac633984df2d625c42b40c7670f6945de3b28403067e45dcb4087b4af430be4b4687b52f3f1324a935247a48e0f22bcec78327365dfc513579b87d248bc923d24710f55d763c2975caf332ba4bcbc89d15c545de3b3833f0f6a5a342648403018615ec4fb9177089d5cf639e8320a2af5cf48ab5681867e1924061920f2d0227dcbcac2bf11a1) (ReplayFast.packedGroup 6 0x1d5e3ab87f9239f18e443d51af93f630943ab819518be1e2c50e89d1277e321cb4387f90c724cd24fdc19518be0ce40578c05148e30ec26993210aea3de45bd45758d16219415b9778832b0ce43c58a1d13a202bc6028adf15b621ac8d78b7b0aea473c612876509b248844c585790af61b4c0ca8c730eb24f645d79765190e61141f487f910f65b5c31b8461284a0674aca4195a39e30943b2898b0da613642ba8c3b26420ce43c58a2913ba02bc6028adf15b61a4cbae904918f60b145088c4d23fe1674644881d13f6455423f8b2d2e8606528e7c57518764c840578c05235e2dec15b833910ca1d7c26791cf118631cc346975d18f54c863c187810b673224bee8c7a8aeb02bc60291af16f60adc19c895d143a137c5238c250ebe15d43b0876318e6321c3fc83e910f618dc2cb98190c6656ac644817530722cb22bac339235e2dec4ae89d115be2b6c910898b12aa15d499082c505924ddc5d797c901161c0c37c85b2a6ef137c0578c05056e2b7c56d834b29aa0f941e781752d6228846448675082e2cb22d9c9d1067246bc5238c25131648842ba932105920b143698b7b0ebe28740578c0515be2b6c639871327b202145d788112eca17cc64383e90ff221ecb6b863708c245d430685b2a6431b4c5bd96c70faa1a6434987eb18e611c49ec837b175d46be4e88767057a46bcb63869327c631cc64391fd88065a1a8d7c78b2d1a548426486d3057a1d9c19c89dd15be2b6c61d91e52e2e46bc34b86990d2631ec3898a11055e0aac62682f706420654a0d51e5aa4e100c17c51d9868e1f1c44786590cc231348f28b2ca39f1a2c3ab84cf1185445620888988b27164c82dc0af0d6e30122c9cbaf0b26416c6439679232e49546408c730e1a31ec36a911721860dfc849836d1ee9416e2c980af180a2ebc1a5886507ce1fec82d8b7b056e53544ac93b723324bfc5f288131066462cb338c4d18be04dca8c505b8662111a2c9c2730b262dec72fc2bd246d164e5d78593015e3014a6a895907ca0d2c432963318e6465c64387fb276e2f948cc88332316313462f92ff0cee53945964593ac922ebc8cc85932ee232022c9c83118f61f7c0578c0529aa493c50f895912b60f946e1834b10ca1de48e784cd2c6631cc8cb8c870ff64e3c8c586372a2d02be057934c88e30abc13543f7837e3b22057c0af0322317a1f7cef5038a39d21a8d5b1106660da160cec9038a3f2a057c0af184a0d446449377190e108c56f8adb031206341f994fd0062135c2c983f70c9e02b4a7e91fd05822dec88a83eb05ae0b545d7908f21b20fbc156826b0e6e11c428f4593a9fa2b7c56d86370be611bc2dd8811101a5d4a1fbc3f326ee321c21191fd05822dec1fb9115034a397a057c3511912108c16084e9031a0fcc05793212d6e067422240af86a232242119377190e18e41f991fd015e5d5488a40af85822dec05783511912108c9bb8c870c720fcc268817523fa0684baa905b1eb60584116890511ba04c4095938f0b264762baac2c107ee2dea990c42307e64ddc64391fd05822dec72f83f787d60fdc5d7435186a219840c28b2c86a30fcc20f835087f711cc2dd435185822dec1fd8c870eba06340c4817515be2b6ca7e803126421f641a88baf2ea60fac3fd96cd263e3092ba9cc7329fa47f41608b7b175e09bc1f5824f210d0fee1fd920aa3bf1e048ef5739a4aa31ea8fed70f165a47f464484192e762f928fed7390fc247f2b9cc411058e4c62b8ec18527e95c3e0c2934caab3134caac553788e65a42926c787141d48de3ca924ca31720cc4188c4d2a6e31ea160c3f905811dc6210918a8583107c160970f190e1dc491b570f85820f749ba8c8927261d9c19f92c9089556c632a865f2b6230eab69c09b00615a5643596d2abaf061c31954f1ae7221742995155882e19a4447487187c60f9c9ea8bae8d830f2435bc86910ca104492a91552e2631ec32a8b2d0d1a19dcb87867f18be313461d84d30b161e049db8be5069a575c3f886b7190e21c43fc87fb10e631cc5d792772fda26dcbb78b7a8d6f1e0424188230b16134c346886527ca2dec15b86b711825a548f0838d0d811ade9f28b7b0e9a1d643a9875f10fa4f2c6398c810d6e30924c4c78109061a34460916523c22624a788a10ae27104cb24d3b717c9455620892fea2a31fec1f3834b082230943ad915110f618dcaf485970c661cd43a4873d22aa322433b8895165a20d4c27515588224e4c19c898b24425f5c19151518822286c50991511912105c20a8b2d17ca08bcba98c3b0f06133c3ad886527265d545bd82b72efe5b443458c7b2df231ca8a8ca1b131a2864b249151165a19dc322862ea2a31044b898c4d0f2a104c5f2972d22a2320432a86731876133c3be855b0a5e11fc241915518f559262089713189a21942c487df0b465b04b8e964918f65914596984f88262f92c26c811007a0deaaa3c5732a8d612e1a791e4800f0a6c1958935122a22f40038250b0931b5c50858478b1605e4311584587fe113a441c7671105610e28b81af0a3559360f8964ca3db0b7407882d8832b13640ca91eca54705a407b92a2b083109c224583f82ce08b491683b6b07b069428b583b856e278ac1cc4170799471ebd08497238e50040a492028a8b1d242a28326b06f196c62658359042223ac19c18726a9))))) (q (q (q (ReplayFast.packedGroup 6 0x301456f8adb0b3a45d48e493550c6630ec32a866f184a138c2728c8924b2105c9d693d30d1a31ea280c17b18be46dc0578c05056e2cb456f8adb26aa18bc3198c2509be138c2728c3b0d124964a6b91a317ca31ec924868d0f025efa202c17b18be14045d784050c3e14045d783c11902197e11783ff1371187e0bd972718bd14060bd8c5f030e02bc6028501190e5f0c626980b0c8a57a48a897250cee30ec64484fb16f6185ea6a85d5a2de5ed2280c64b0c86101c39a96ef11010d46215939c82f705ec3e28c8684531a5441b84970f1e5e843f786d1029652d4a83417b82f608a431c87c6845308a4596817b0e3e100c1a8850119110d462178592845302bc602817b0e3e2ebc1f3834b032a22d40bc82291426463c9dd89b307961cac644841106a2187a114c0af180a05e40bd871f175e0f9c3fd8195116a21ec38e875b0e9e187c6128c810cbe21c20bdc5d5015e30144078be5069a2dec3df861b184a1d741f482b70c9e05ec1e7924f143e21ec9c787f9113105ee2ea80af180a203c5f2834d16f61f2464087bf0eba0fa415b8add15b205ec0bc817d165a08bc21782290d6e31ec36084d30c2e30ec33f911522711b063bc80af180a21944f4895b0d811ade2178195116a20c4a2b97050d6e31322eac80f17ca2dec3e48c810f7e1d740578c05056e17540bc86150c262cb4217892f2e71261e1ff81b4925f02bc602834d10ca1a343bc882510e653722eac0af180a203c5f28b7b0f9232043df875d07d20adc2ea930091332ebc44c8c728bab02bc602834d079e25644a28195134623fc45a8add15b219544978c3b0cfe19e45968c4d0826162c4139227026e48fc1c885d503ce07b414b915d095203a4664492f89a61df4bf28622901f2dec9db87be8f9302bc60282b707d21efcb968be5069a1f241e4924f143e186c612875d125e21ec9c787f9175e31cc1ff864f101d24be3df80af180a5cb45f2834d0f920adc1f483c912b22194439918b233122661ff880e8f93416c3dfc0af180a32241e08c810f7e104420b975b16591efe3df8639184a21cc31b83c1190232243ae80af180a0fa43e483c529aa2f949e48bae8f9302bc60282b712b6493c51587c91876134c3c188898f865eda3e4c92d254e1d940578c05056e60148bf8c728f7f0f046408c89015e30140ca88b50f92556461d87bf09a25ddc61247bf8eba0fa415b86210c3e1efc3e6888d248d1f261e08c8119121d740578c0507d20adc4328179165a08bc4dc83ff175e0d2c3fd938f248e286c444888d11164ea43e4861913d121c6bba8c3a8e3f065445a80af180a1c7c5968f7902f2309426886390c36187c3308c888e3f1c7c3e3cf7918491c7e11783fd0c360f044dc8c808d6f5fdc61d461b815e301430d83e90e3e2dea30dc63909a2065445a80af180a186c59681790d6d186e31c861b0f8e162c438461b8c7213440ca88b50f7e51dc30d4871832a22d40578c052fee30ec88a950f28162f9238fc71f165a18e40ca88b50eae30ecbfb87c7887631323abc42f11311c7e2688195116a02bc6028179230a321c31c86b7b056187c62686550cbe20cc8c68c3a8a6f1a54349871289f7140462f9393067e1d9c3fd80af180a0f9c1a58195130e2b7c56d8403137630943ad8537248e0ad439582f9015a13ec910453795b62b7c2808c5f272618dc2cb840313761d9c15e88832a42488405c80bf09925d142bf4501a7261d9c0ca898708065c2c4419221184a02b42ac875b0c725b82205d22d04591016baf8c8688031dfcbc58c7a879b4a9c9ec43c587d2577a1e0c89f191106560578c05032a1f14643939319120f041f48b7b07c60cc41e1c42d088d0f063e28c87032a4e4c64483c516f60af4216923704e60f0c1e08195190227744ae80af180a1adc8cc925507921f444098c7b1cae1c9435f8a170da6528c63943c592ba0f040578c05056e0f241e18be52bbe10121e1c1950f8a321c9db939319110f060578c05068e0d2c1a68baf17ca0f0c1e0850119120f34643842908160f121e6c0af180a0d345f28871078706540578c050a6e0f0c643939308090f1641a881108025d841bb919723810f0e29b875716f602bc60283c3078a065438f834b175e20441a3892f12ba10041bb824d05b20ca41e64757815e30141a5840b175d1c7e0578c0506962ebc64087530e9e2dec2058c868a6f02bc602834d17ca14049db8c888a0302bc602834b175e0d345f287c7032a3204514877b111e4e4c32a8c872796476439a870f18bd101635b8c88832b28740578c050672065462f840518e61d84910898b09924bf4643850116f60af4bf68baf06960f9c3fd85370e3e21ec31c9707184914de15e895d015e30149dd8b2d2f8a3de48f2450192ba065462f840518e64bf464383392eba31ec0578c05056e0fa42808baf07fe0f340bc97e716590f360578c05079a10442234501815e30141f482b70d1a257450e886506964e3c3fd94d5079e1adc3098c89103a27ca202c3390f1627444fd87350e9248844c584c90eae321cbb2933516f6103c20293e52312140417a95a32a4e14dc190475793a21d5c8fe8b7a8eaf27ec266819518be0ce450e80af180a15d41f493210eae30ec5238c2493f7065462f8a1d13a202bc60289fb184a46bc5bd9335190e0fa43ab5335af725d9436993d9175d) (ReplayFast.packedGroup 6 0x4f2c6fe4c9ba77e356a64ac52323a1313662686930d2a02bc64a8c9aa7c712ac2548e0ea7a71a4c34b953aa797383435d8d92a77f353c35d8d68a75b12c425b8df4a75337c434e8d7a90fb21fc0d6887ca2db45b46b451c98e861fac8e45377a6522dfa99ac70917d136ee39892208e1336ec38487d5297d4cc649882dca6534f64bb194d4a643132c98ac2b10a6d3096349869918494a7605786d718fd499e6be8cb109e635e291fccbf09ea37ca6d4cda907d60fa45ca5237997637242798dd0a35b46b4645522d995e35441698d4ca3ff345466881c51a6947f62539436a39359741ef43a7ab120e9a384cdbb06724724ac48dbb0fba1fac11a870923fa0e92384d1c90e1210fc3ea87eb06ee560c5d943a78fba1fac1d383a502da47f639c86930e621a543dc87b50992042c15594c30e25479614e82a11ad9477e39c87310f7147266dd89f1884a4992384cdbb0d261a6438482ad066609aa384c7091b761ce43989181055e27c2384d1c91b761f743ea8853007a56243ee87390d261cc434c87d50e121c2c238953f0f72022c8f1917ea39300f4ac48dbb0faa47648e4810b02e2203c4a651d98fba1f5442a51c99b761a4c34c87d5129a550c3d88471236f0ff422751af9b0e1aec6db519785060aca8c6c50b08f9462e34a86970bc612728c4cd6b0d3a363a8c0c7390e621ed28bfc7dd0fd60e9c1829418a2db553c6a6515187fe2f3288ac7312bf936ee1c0905b222a36ec6e08d1302c64544a998d83053a4576af083b6a2a31a4c34c941504de36ac20195e31bc936ee64291151b7545260789328a22b1fac3ee8ad9084a0e9282dc7eb0faa4a72772c037053a33226ddc7d5129a313262fc6990d2e317a64fc34b07ce0dba644c7310faa06a40d58884990f01f403a87dd0fd21fac3f187d503424bd2640c1ab0a2d31ee3498695010602043884c738e1a1f743ea8b7a989b1a546264c5faa2246da626cc4d0dc21b5464f4c4d8d261a54b4f8c9898771f743f5830b060e0e92172c6930d320b94612c2ad04d530163f487d517cb130c2db4bcb801652e25d7c2f9299e02e48f74b7b90aa132c9464b2d8fba1f5442b8dbb015d2b7e08e958a95b31f7434986950faa1c341558ad895bb132c3884ad9a6621c4250ec6930d2a02042bb8710942f1e3c24b945c93f7109422649f3898e1612391c78b0e4527c63dc89d1899214da4ddcbcb177a1b5c5e1473f8e6e1cfc3da49b382c2088a4d1d64f191124beb2780ae9133131c93348818c022142438d6cb2301043e119810e901f1c24385808a8f93452c772852922911f1e2ce94f68f871e3441896e28f7f485c20297bc8ec71bd4b7547238ece0ccc92f87b9018e5d2a38fc03d2bd51c7625e95030bc600b424c46c1825a004412a46b79896196462e40cda62a033227cc4f909de27a2351c82f140d19be02896368923135423784908c97080cacd46438b3a5df231ac1752d2501b6213806c8c3f0e9410183a88b6756cc2444593837e3b6a280c5970c8a60621e8c6590b161c8c9eb83d109f7288c392888e8903162cb59446389aa5bb2206c7630c85101625d849c880310b493243afa2de27c20f3c34b0ff6491a0cac82323bd05ee408886b0e821394b7940c990d65bd431a40af82f6317c0578c05080a2cb430f80c9190e192c207876916f631cc3ac81950ffa5354127895b254e1a8c2308809257906560bd8c5f0192321c3258baf081a594a064c17b18be19140bd8c5f0a02062c0ba8405165a187c0ca88ff015e301456e8ad909f62dec4f88959128a03245d7834b08024edc3ca866f17ca47fc61d8c4d02aa199409b88270722079c0f683b1075e03a46649199085a128c2408831093e3f9a200c50102ea02bc6028405165a187c27d8b7b13e2493c0648baf0ff60d2c5158959128a256c953875d02f6317c0ca88ff15ba2b6464493930672164c5f2939b104230ec8ba8a47189a309409b866722f20e440f6888f01d2059c1d78401199231cc231916c8b270ce42128447033e11321e0c81d111d03262808175015e30142028b2d0c3e13ec5bd89f1249e28ac4ac894507d205ec62f818b01920f0464083ff067260b41ff8c89080a2cb430f817b18be065447f80af180a2b7456c8be52f920d349cd8821029a30ec8ba8c4d026e48fc3339179072201740f680e902ce0a5c66440c98a0205d40578c05080a2cb430f84fb16f627c44ac894507d205ec62f818b032a23fc56e8ad9276e1e545f291ff069a31340aa8137104e48fc1c882970cde30ec33281ed03ce03240b38cc907fe017227dcadb15be05ec62f85010316063c8f7886b09f62ebc2d985932cda32041e0866fb0321f7cb88459398762b6c56f817b18be14040c5818f23de1014596886b1ef2102461285b32cda32042be83c10ab6592c9db8c4d240e2f9409b8fdd10f23fda280c17b18be2b7c56d866f0b262ebc40885010b67102440884e509c61cd4198934b299e00c22c9c17b18be19bc2028b2d0c3e02bc60284fb16f60adca6a895b249e57a432a8a2b02f6317c26c8c250eb6137c61d84cd015e3014432932129f21f0c346888f0b6513ee2028b2d0c3e13ec1b18403085a164a337c17b2bfe317a27dc4fb1911187e0578c05082e5c4c644450196f61d740578c0507d20adc2028b2d02f6317c30f85970a01187e0bd8c5f015e)) (q (ReplayFast.packedGroup 6 0x4546da816318e604b4471895122a2550c6fd88450779458e04880f1016131ce64c8d431b6a45440b180350fba1fa43f587e30d261a5434c86970faa0da41b38d791b9200f4635826d2a862a3c137837f05da367c0448dfb059e363c65f80f1008e55bc46488bd28d231cc6f8955125e9326664c8d590fd21f5488ac1a10b7532666da8163222a03d407780e91b3e32fc6718c6b0076068c025896f15be560c6fc8d2919320724a1151518d261a5414882a5054237ec6cf87b109921c4288acdb502c644541164a49806a0b4c058944714920034a2488b8a22b36d40b180350d261a5448289071212237491589371bee35e46358d9f054244541b1812d077a001441e8845117a37ec25191bea22b36d46358d9f05421a4c34c826f059e0caa6fbc90511ba14426e2c2a328d136a627a80b69ad70db40964d3d8e821cc417581af0a2e5042691d23f1a37069c6fb4bbd9be61a4c34c80f901da03cc07b8d9f19c632fc6ac81a9280a2ef46e48d79059e55d266fc0f70459328607b8224993316fc34a86970b8e17346fa981b1be132460238299117132060fc815297db2c245f64c15877260c4128487d8562042434987310d2a1f5429b928d10fa530a609c1ad10fd30363ee86930d2a1f546358c15071234a460684a318e637ec98a928d10aa1ec48c58df3094e37c2606cc6b182a0e146f38c131ab230346838d7906d2058cab08297008e22fc4a78ba7974e0ef2606c0e9181931ce25193ad095631b68c58df0982731ac60a8d071af20da40b18297182604445d39625025931ae3f587d505ca0de4a0a4c159a0e058c14b8d7904760da413b891d12920eda5d3cba7107a4c5426588471be9304e1c08389070a34a46f3816d03ee0532606c30b19c52f0e0d48dc8977b1d043988c8128212e9e4228dfa972b0a5c1c4827696f722341bb4b6181d203d466c43a7874e1cc44c59221166f0aac4e843a786721f743ea8853137610942268447080e0e9a588c7dd0faa2b644294b098dae02ba526c1c519a11c2660a83b1837a06fc6674377a66a0ec4208870906ee09cc5de8bc3174d0dde1d884110e122c241bb8af914992c261d884110e122ef45e18d9686ef1a4c1d8933518d62cdc1bb84110e122d845888c13172a2dec5844b958e120ec4208837718261d0c3988b9496c30ec41bb84110e121d0c3988c1316c22e56198840305e92d8638483b108220ddc63593350826304c5ca8693166e2dec5b04b37981a104c59b4c6b876210443a187eb263131a639c8743189b012c027832698271ce43a186951cae505418f437786ee1c2439c83b108221d0c18f89bb189a1f7460943778762104419883ff06ed31363ea87312f192ef639c87430d261a544dd831f067231ca5bdc24f17862dea1bbc7390e861fac3ea972f06ee309418f4ba79b820e146cb4b7b9ade360c1c289bb1ad5172e39c87310f72042ca6143b1a66a1a4c34a83b10b962dec21e833917862e9a5bdc5cb06722d463ee86930d2a1f545bd885295f31a5434c82a9051d29de57c8d528b971c242e5842b14ed172e38485cb14ef2f0c62645cb8762172c53b83e30fd21a4c3ea841f178631a41ff8b9516a22ef4588834d0eba0adc3fc922f248e256c31b92a72f8e1a7a634c403076129de2e58a7722a20ec260acd1703a2334a2e5cc150b95304e39887d510a61ed44d145cb86c60ec438487dd0d261a643ea83f3080630341378b61049e35bc6bb83b3178610ac60985cb10aa26ec6b583891a3205bc96b8152989b1ce43a1831f137637ba60acbc30d260ec4201937718ed172e60a85ca97871f7439887d50da6262c4298c4c974f1c346f74b87869a2e0615b9246967b463c8b14af7901e460253bc407076126ee34a869905560a3a2e5c7dd0d261cc43ea88531316304c64c8b87189a4ca21d8caf70b9637146d789bb076229dc96291c894ef2e046d789bb14ee47221d8c7eb0faa0de45d987090d2a0ec46c58e572b050ec66d783b307620d8c38486930d320e246918b3d174e0214136956c967b0d8c6d787dd0d261a5434c86970faa0474ab68d412a8609b46f280890d76373424d849d2316051c8b98857167a31ac0bc8c12974f05340dd820303ee08346a08d5719be03a459fd6dd2b1d29e648182229377013402793e48b971a4c5c085cb151e560c53c45cb97022bdc38487390fd21d0c3f586930e621a5434c86970faa44545e195712afe4d4419882f51cae550c13683210b9602240428099283600c459f8b95018611f45e6869316221c243f487eb0d2a049c0a99173174e05e46a5943b13752cfe38487e90fd61a4c34b80c308fa31a459f83e7181a049c0a9943b18261b5c60ac3b31b812cfe60a8b3f0e121fa43f5812702a645cc636817919e60d9c69e4c698fd21f545e6c1a50b752f0e3f59351171336a460a8b8917992ebe68d8d330d7634aa2e5c7390e86172a5c0c7d50fd60de259cc33106412be6a9a8d4e95ef1a5488a8ca10fd61f545d78dc508562bdc1bc869517021a4c648869904de4ac45e14af78d2a2ce46d787eb26a2300457b8af90e121ce43a186930e621a6434b87d506620bd417c8e571b160c841c4941b0132348c018811d06f235041368179010a31a48b98152975f1a543f5935118022bdc57c87430e621f541f483e717022f0c1988baea7cb348c1c48d8aa77f) (q (ReplayFast.packedGroup 6 0x32dc0b18ca8825f18442e6941e81a7338c063803f195a04bc04a80d311aa237c6878cab009a4bcc088812b195104be0eb84411979033e6718ccb27a633143ee87eb0e621f540cf925318d632ec8de8853196e560c43c88451791000623f84c50002039c075851319c62d5c65a40018d261a5c262847d09d211fc3a187310d3204bc46488d52c7e144c6718b57196a033c04a8cad033e0be465d84712b06000465845138d261a5c262847d018e144a687d451195104be46f869308fe031c3a187310d3234a46ac800b011e02546878ce3195a067c65482f9025e11c4ac14d59818e11fc69486930d2e131423e84e9019e235c469893916ba02cc6878ce3196a35643cc832d074e0a546594d5991be1a4c26286950e220abc65b8cb10a2232a2687c6930d2e131423e85138e721d042a88cc30a261d043a187eb0d261a643ea934f033a32240d484711a1d34a63498697098a11f439c87410e861fac34c87d516ae2e84602934f033a32240d48551280a343e1ef837d1ba2342c5c88d7c96af1a4c34a8b56981b1a4c34b8d5d0982338c23e8caf09d2029e04780e7014d2d5e3d8928c932b00444ca8b571ac616b46068ba18d261a5c262864f08f92d5e4ca8b5700212dae1f4887a96af1d0423f8739018e15642a880ed008600fc3a187eb0d261a6434b87d5174230142d681a1035a02ac1ef8d4108fa194403a8089098a00c40888d2916871fac349869904d646f45a18b571a1e35ca5abcb911baa379414f95bc968732a46808cf705ae2d0c5b583e716ad35063278c049a530de4abf4d0fab062d0a5d0c7410e861fac3ea819d035632240d483df1bb6343c5f2934f06f21a4c34c826f172235fa4cac74108fe1ce406385590aa2129c00887430fd61a4c34c86371a522654602819d191206a41ef8d4119e62f949a791bd04de34dc5c8c36d16872e445d083e916852f963f486930d2e1f545f24c058e821a4c39886970a3a301423e49959a6a35640768caf011e13d44ca80b29ab318dc3a08739018e15642a887310faa068c4428c3d034621e46ab4d438bbe1a0a694c6370fd21a4c34b87d51a5213a45f2cbe508f934a625380ed012a1594b3989929a47211c0574d1b81da031c39c87410d2a47448bd85230aa615942f489930e1251aa683c7390d261cc434a870d262a1ee2671c6930d2e13048c64cbf86ee1f743f4869523a217d49424c739c1614a47004c6d82da57ea60ec04d023a3262606cd691abe1f743ea8c0c97e714ac2968dfc963f30745f98179163d30364288843015d00460088d0697871f743f4804d00a217c25dec9bb015d2e56a9687b1251d2d2e62d8c210c7231f25a4c04b274526ee34986952aad248e3a087312ff110160ae8389172a0eec491894e85db056c11242518d2a1a5c2024011802236d4150829d1b3e31ac6bc4011969237cc6da8163002234a408989bb197e0bb409688e104a2245c07c8bbd1b3e363c534d17f15f10bb66da86930d320d8c1b483671af23724176826e937700446948113008a2d246f98db502c600d4349869901e60944096836306d235e4635954304de367c6fd956918d9094608980451be636d40b180350d2a1a5c46d88e111ce22fc2519569094e37c424e85bf027a0e041c489bb1b1d00465a48df31b6a058c01a804d169629a44708bc3181a338c02188b916ba244c6398d7906d2569c0968d43022200441288c99197e58fc16b923f1a36372264cc6990d2e00ecb694c73969237cc5e18035169636d40b18c0d19c6010c45c8b5d14d2238402687eb0d321a5c3ea803d18e60d8c1bc812d022204540188d43013632fc691963e98e731ac6cf80431b6a058c01a86930d32550c1378dfb18db0b3c91d4c0d969237cc5e18a6911c22d2c0268db502c600d43498699181a367c6368d79007a2b7c6a18115025a0d8c1b3837f2a8609bc6e48d8f1bf60b3c1768c91197e2d748b14c6d94d223846068d9f169237cc5e18b4b009a36d40b1803506d2569c0968d43000a004456f88b90076244c65f82d304a130360268db502c631ac6bc83692b4e04b46a1811115be080403c8c3b02992f0e6da80f901da367c6718c0d178529a65a48df3122e29a407c80ed177a367c6718bc3860e363a5d3c849015d29a601a8b491be62d2c6da8163117e011c6c780051b6a1a4c5d3837f1af20da45344ba78fd61a543ea836306f652ac1c08e569697128c25984a718da37d25a4cc991a8604546da816316920d8c09688e312a21fac3ea837b06f2454434a94ab0702395c6c78bb91bce2d2c21f8d58969732646a181151b6a2d241b187eb0faa0dec0b1812d11ba241463592931b3d2d2664c8d43022a36d48a88163006a1a5c639812d11c2237449b8905169235645a58d9f01ea52ac11183810376070c0de81bf1bf234a46718541287a04040718df1004a0124196814d250222fc3cc951f27c52d2e64c8d43022a36d40b18c73025a238c4a89151174d2d2664c8d43022a36d40b18c73025a238c4a89151174e46046bc8c991a8604546da816318e604b447088cb1b3e2d2465f82d322c52d266cf91811af232646a181151b6a058c639812d11c62544470891722a24ac45a482d117852d266da81630d261a545a48b4b280e46fc6c78dfb23660e044dd52b1a3021d0c39881a905e946fe6da81630dae0ef28c0cc991a86) (ReplayFast.packedGroup 6 0x29eca9687111622317c14882af06f60bdc524956b16ce07d4adb9403036e10fca094b678e861cc417b87eb0faa0dec5b38d1f1a3234746788cab05a60da45a34b678fba1fac1d4873911262d9c5d08db7285236f25d0c7dd0e72224c1bb838917420e240ae8d11198e369c6c08369022652f48a44ba18d6e2e7e44f8be696cf1f7439c88931b2250a46ca4a7b8e6215c4a61804d0096013cac48ccf19b6335c1c48a7a965b004459684c516cd2e7634a8bc117692d9e3f486930d2e1f54a39847c814f1fa43ea80a727a616dc05384c10d261a5c23e8ce302164f4c291803f0e721d0c34c81710b0a2b645ab822f2e0e0e9c82d847116ce022c1488a49261a2da60db843f063d29266668ca719b6336466a81630a220da407893f314912d9e039804d009614dc6678ccd194e336c66b8cd919aa20f40ac838906d20a7411d82d318292b6639c87310f6a05c4931844316d1159e0259262814f148c01f87410fd21fac39886990d2e029c2d68be50a3a033c0ff85670096506c04c81f503e250222b3c7310e721ecc289cbbd19dd07fe3ee87d510a5033e39885ad17ca1d0428e84c30e721d0c3498695019e4a343888ad9055e07fca0d81fb063d07fe3f587d506f6339c6668cdb19b259d466a40cf8986341c39885ad17ca1d0428e810302e200fc3ee873903fe203c4499305009a012c65f8cea814f1f743ea80a7165a215468340a7898a2cb2000c0110002029c00885670d2a148c8e88bf318e6031c3f486930d2e1f5428985b70c9e06840d68645035611f4643808903f21a0c3438a65019e039c0768cc294cb1f7439c84411129033e34c86930e621d0c17c826b0d2a148c8e887e90fba17c45e180c7007e4bcc0a4828f019e14a46a38d931b4637446618095118b0a5416a94e2819f010c6608dff1a1236446bd80cf1b9a00cc259816506da0b5c93845138d2a148c8e88bf318e600fc3a086930e621a5c26185ad08fa14740ce87e90fd6148c3a086330a26049c398851d0d321a5cb6181a9006246f434c80730d262d9a0ffc7e90e621a4c34b84c308fa1d042d6851d033a1fac3198513024e00fc3ee87390d325b0c018804f03fe607c95541ff8e721d0c0ff86868acf00443f493d30faa16dc2b384c10216148c2c28ce314ca23125cdc41506ed2e46204826a94cb29946344b6980e61fac34986990faa0de45b3c26d1687560c5354a658e721d0c220928e918b1e643f487d50b6e05c4349869708fa13a4063803f0fba1d0c3f587e30d32022c97a829124c6067cb8391bd04de0e9cac188c5195632a465b8cb3132b044c466c38929552316073963f1192233446f8939118a0cb467d48c5a8a204c40b18d1e8acf130408585230b0a05c467193d3007e1a6434b804d14de0a442b395c903de5444ac2819f07025cb493188c51b4e34446de95e31bbd231629197148acf01343cc81710d261a5c23e84e90d2a148c8e880c7007e1f7439c87410fd218cc97985130db6039cb1f88cd118a24e46d88567028e06dc931843f11365c541968da68acf039c02681710faa1834407856703765ffa4c9c52325091b6e660852d198d159e4a681528a2707e46a140a78d2a148c8e88d5b0a5214b46ae8d650d261a5c260847d09d2338c657963f1192237c9e987e90faa33d42db81b328a2572468b400180221fa434986950d2e1f5400080a71ab6474425c847d09d2144c6718539195e3594a0e81df1a2e462ca3945138d261a5c25c847d0d2a45ec8e880c70e721d043f487d50aa654f42f48d1727ce13a4657963f11922f1467a40a780221a4c34b85130982338c23e84e90ace029c66045678d261a5c260847d19c64f4c3f486950faa47448bd85390ae2159c2db86010e19159e3f487d50b6e462c3008567011e2ef46654567977a38446658d1328aa34ca289c0c700221ce43a087e90d261a5434b87d50ace131423e86db23a2144c2a946db8022159c06387410e7215443498697098a11f43a187eb0d321f545d0934f180a3424238819d035232246bd91a11b9a0f7c5c84567819e031c39c87410fd21d0c3f586930d2a26542a88e051a1229940d58be509d2067406181a9191218cc6a28dcd07be1b6c2b38c4518020fa45b446db98862d9c1f48bf68acf00d425a80ed00861b5436d856724da264c0ac81651b6234ac6ff8569037607646a18e0094cb031c4ca8d090e821ce42a880cf01da010c01f86930d2e33040478d4108fa2f9403a8089098637fc0b281a1035a4bcc6a291c902221944a1f8b4311c20b3c46580b0932b1ce43a087e90d261a5434b87d523a212e42a9847d0a2754f4a3940cf818e1ce43a087e90d261a5434b87d51bfa474425c917b0aa611f4a9e85e909d234b468593e728a2330c47088cb2c7d00060088995181a000406785130e8211fc39c80c70aa21d0c1918db91a16383401f87dd0fd61a4c34a87d518d635f41bd8369173a2e6c53293cb0dae0aa45cf885709862bba289ce0d0fba1ce439887d508821edc4298bbc819f1a4c34b84c108fa13a40538ce30086332c25580cf196a03ac1518513198a32a40b6811d03de05341c0819f1976578c65b4cc599c632ac65488d782b25fc2289c0eb19c600fc6568513195656fc46a88df1a1d144e15180eb0956010c063804d25e60444654943702c632da069c92511ad033e67180cf01a6)))) (q (q (ReplayFast.packedGroup 6 0x33ec07a806523a245eca9e918b0a4618046888cf10392056c0ff870d0f3215c4685822b2542158a0ffc011165a1a54032917b0c0216b405791d100ce2f9439c87311a265c344dd406580222cb42d68be509d200040338cfb01ea34240ff8d0b094e0ec42b6899d121a266c49c822d00ca0cb21d8c0670f4a33ea0ffc00100ce00445968cfb01ea16b45f284e90d261a646718ca903fe344c67e8167045a24145ae80b7059e0b4c2388cf683ff33f42558067002233ec1518ce3195200cc000804901ea2fca033c011165a16b45f284c30e821cc4033851d16ae0ec468981ff1a122efc1528cfc83ff019c0088b2d076232a439885ad17ca1d0428e84e900021a548e881ff1612148c66681c528392efe00083b100222cb467e816700ce32a4077803309861cc42d68be50e8214745ab8d13009212ac66443b180222cb426187310b5a2f943a080670a3a2d5c00087eb0d2a1f541d880ef01d2332c65381ff060e33046598c6b06f632dc35d8cb106d22eaa1d8c3b100020584a174b0980222cb426187310b5a2f943a080670a3a2d5c34a91d122f6462c2b8860114f72ef469943b18e62004459685ad17ca1d04033851d0d2a2efc58483b1198229368e8917b0ae218045de43b1977e2c24526800102c2004459684c30e6216b45f2874100ce14745ab84e9007e0ec4b1f80b3011a000c00594371792581c53d804d231647bc08e8d4494f71a5453d81ff199d2f2659680110d2a30540ff8bc91a893056672953d19d52f2634a81ff12de38025dfc011165a130c39885ad17ca1d04033851d16ae13a4000803f19960ec4b1f8d4b19de012c4b78adf16233844b038d32961301240008161006a004459685ad17ca019c27484ab149a22e4a1b88dd001604c40598363282a32c42888cb6949b019c152829f196e004459684c30e6216b45f2874100ce14745ab84e9000258fc9de82cf184a4abc1838cd4876303bcae593f32c11019e5e481a3020a1a6434994050022338c59685ad17ca13a42618001007e1fa43f5806701ee2cdc7048d0b1afa351c0258099060e572c8f78d931b72238c472812706d2259c0b7863b011618441588e0b1c1a177c10794610702054a033cbc9034600446718b2d0b5a2f94274800104420ec46858cf3149a33340df8b0911b236c44ce8903044a019c2b28d1b0a523422584c001037e004434a8bbf0ad232546844a4d8d321a4ca028011165a0ec467b8ce31a162f240d18b090b5a2f9427484c3000200fc3f487eb0096026418391ef19f233f409380470526059c8c58d09094e52821d8cbc9034604140088ce3165a130c000803f0e721d043f487eb0762012c04c91ef0222049cac9816f231606ec071854d1876177c0a943b19792068c34c8693280a00446718001149a0ec45888c151a2a1a64349940500222cb4082803f09862f240d1955319c6351c3f587d506f61ce43a0869502de462c045855105620aa469c8d451a9614a4abd4c15822a06fcac94b11800205840088b2d0986336c6688ce719aa333c14e918b19ca01242538bc08763000409983b0949b00040b0804d00a2305458883b18226564c1d88a4c9623004459685ad17ca13a40008d2b199e34542538b108c4f189ca284c1580022cdc6738d2d038a57ba606c4a7117d301625588be979300445e4800102c21a6434994052b0604c4471895119c6301403080f7166e36e418383b71b260e141858de8980b2f2400081610d321a4ca02958317ef189c0984bc980222cb434c8693280a2c240828ce30986000401f8d0b01ee2f24026816f2316022c6848cfd052201242538bf382ce33225e4c0010022338c68580f70d321a4ca028cf719e245fcac18cfd15f20a7467c8389307d2f0608a9436962306fc5884bbf837e57025dac7e90faa16da5d0d1e5053635ba5cec0f501de32d25b4c0af0f662254b274b678092011c6c84b3781ee5602588c529253d2c2601a803719ed2b66707958d1c0929ee69984ab1a55144e04c80a1036d029e34a8bb5173a2c243708bbe8003000400880a719a6144c53d8ce309822d5c56c8caf1aa203c4349869708fa13a467a8d5302c602dc46488df02620d8caa1952295b31a4c34c82cf08e248b2289c04b007e1d0434987310d2a1a6434b8d5d14f61314683851308fa466c300860b0b5a45ec6a98cf50a3a356c8dc816301f6026402494c3011600c494682910222354407c943694f71f743ea8d691aa6214c524c845015d144e26291d91a0d033e3cf9528814f00443ee87d5165a029c42980cf19c6042c05384c3233616b401f87dd0fd21a4c34c95e715b21614289853d25da150402585f515be06dc1ff840304de0ddc5de93932c9e54cc5e441ff8a7a4742067c0a7098616b45f2803f0e821cc428e81ff02061cc439c87b30e821fa43f586990d2e51bc289804b013200c406780e3033a049c8c585df0a99033e3f487eb03ea07c409340a78b5a2f94261803f0e721d043f487430e621a540538d07019e1474300917b0aa2012c04c9745233a520a053c5ad17ca130c5ab8ce3007e1f743f487430fd61a4c39886950faa029c38695e70e264c9c59b857100e60a441bd82f71492474462f8a7b0bea07f48cc868694f71ce43a18adf16d1029e2d68be509862d5c671810b233605c4053803f0e861fac34987310d2a1f5441e860122f6) (q (ReplayFast.packedGroup 6 0x3bc09480112ace23b466580e9194e0c1c659846d19821aec09c804b15be004a09cc0010d261a5401e8aeb0d3a32c2009c0ef025232b400880e9194e0c1c659956711da332c2368cc10d76012c00087dd0e721d0c3f586930d2a04e41728cb10d3a004c575830b23de32f41f081c118022ccc107814511362e6c5f54013825203bc00880e9194e0c1c6598cb104760004ab388ed19961a74654811508da330435d845100aa018c01c86930d2a02341858cbd0382004c4568b33130223dc10795bb091205fc32b8cc6827308840d84129802203dc072800108c21a4c34c940502722cdc69e8d7d01320c1c6e88d930976158c6a3830b1a1637a41b681c10251158e34c8693280a35f400084610e821cc46859575059e60f406244bb81ee04e4000869900221a4ca028d7d166e012c01d809923de04442308d3d00be245c4708dd11ad6342a09cc69900221a4ca0280e900021f743ea88ed027233bc66a869d097633942b1899b19d2293457c8305070233845848c1d19a2215c66d89bb038221246208b350906052c6294b0999d233940008ccf28c63332526c0e90272266c67484bb19ca000400888ed19de1a64349940519aa1a743ee86950faa335c35d8a4d10a23232526c8ed108633ba4ddcce919de1f7434986950faa215c66d88491919266e074813909763394000801111da33bc34c8693280a335434e86951336333c5348cd70d7645fc66d838917d5266e263800101d204e425d8ce508a200444768cef0d321a4ca028cd50d3a00ec03180e5009a05bc0458cdb0552335c35d88f312e611a2479c23b00c601844928919138e09ecacc83b30dd1158e00080e9027212ec6728451002223b467786990d26501466a869d0076018c07285230ac6013447784c702de022c23482a912d6335c4bb95ba91df000423087e90faa16e22b1c52301d23394074801111da33bc0748ccf000200440308a6919ae56ec35d897f124a50ac66d406780be018c03344bb8002004447680e9027233bc34c8693280a335434e8051028e14e42b18001097611843f487d5231616e22b1cceb04421a4c66781c922fe336c57c8cd707122c5410b8181193111b629e8146827304e43ea81a504fb000423087e90b750946000846127521aec8c4417d90420d341e84139809600ec04c91ef00221a6434994050fba05f4921830b04a2550409c96ff1b022dec6bb42518fd21fac09341478d2a1a5cb2b4139800204e434e809902fa0044921804b007647bc18387dd0fd21fac34986950faa55040a380c92dfe09441bb827d1a2233e42b18d0884fb026492187dd2dfe0ddc3f587d50fd20324000869d0376012c01d91ef02220c1c349869504fa0db42368ddf1b1637342b1cc330d763192236c0010d3a012c01d809923de044402f806301ca0bac06284e928fe11b4000427d80be0184349812d11b6238447989172b32095469c8d95001a30cc0bf4139802202640be830b248604e447687dd1a6637bcaa096ff16f638420bec139009600ec04c91ef0222004447686990d2650143ee87390a46150429e817d04fa0c2c44d8b7b1bdd09f634c80110d2650144768099009600ec8f781110272148c2a0853d02fa158c0e1827c8ac70c1c0008d391a6e3514add823b12fe2494a52427d8d32004434994050a46150429e87eb0fba0c1c030800108c21ce43a186950616226c1f080e106ee158c8c4869d275256ec6bb86bb12fe3004492841504f9158e3498b2682fb1fac3ea87dd0fd20324008830700aa000401c87430d261a546ca8d811a9234bc7008e110476158c228869d0d7656ec5998c6512f2083445483e102fa302a476c4c916ad158e0e0830b1bd504e609c81bb037a0724a0d85411a91019e033813a87631144242413980220264025803b23de0c2c1d8811100220c1c02f81390ac60e341c48db28ac736341c38d868763239cbd241ff91de04e2033c8ed12fa1212008c0f501ee1fa43f58b61173a368c0258099007647bc008813300ce36940d2812680cf18dc032c00108c21fa43ea85ba802333ec68e8c1d2a8234ec6d381c32b9623744828226800300040328161006a019c0088b2d0b5a2f9427481ff19c62e744cd89bb0ac6241448383b1196a37146604563800200440ff8ce300ce2e742b149bb933607fc0088b2d0b5a2f9434a8a4c9337000400881ff19c6019c5ce806502c2266caf8800100222cb42d68067173a01940b08be509d223741d88131196e0d8c1b495431961266e0008011165a16b40ff8ce300ce2e74032816117ca13a466595f107632d7446e8bcb016507fe0338011165a16b45f287410e6214741d889bb03fe38346d58b09054237020ffc06703fe2c4415282a31b3107fe0088695096a12ac4cd8dfd120e01440ff91d096230ec403295c700012c265848049094e000403281611782235c6a58c1d1a652c260328011165a130c0008e052a7a462c58849bb8762004459684c30d261a54584870d0e22180414882af22f62efc000806502c208b4ae38905094e23744dd4bbf80ca36e46be8df713352c2603391de937701946bd85111b6d266e1d880010ac701940b0822c8763019c00080f701ea368a0ffc8df0e62004459685ad17ca1d0428e800100ca058401f87392a7a154c04c91ef022204aa032c06700222cb42d68be509d2130c00086930d2a) (ReplayFast.packedGroup 6 0x196455e40578082022c02b8a3a832f20ec408834f2d29064e44f8ad480b70cc4b5d40578082022c32a843715ca015c32a84370082022c02d84df007e199c55a943b0e1e04e6057889d15c1016e57286691551015e020808b157a0104045805700b3195421b8ae480af198451d40418caa10dc0208ae880ab013c02587490e7a0c9a020c6550082015402b8435043e01645528659030e2a9a02cc663156d015e02b8a370cc628d202bc6670cd22a9202ac051009e013432a883b0bea1fb42ce83ad086a014e02986610cd22a9a029ca350cba28e2020c051009e012c32a8797032e137c0918327086a28f43308ac0800f01040038e368083014c16780410702010c74780471f760c1c7e3800500b20b4c7d594ff06c63f4ca558f02800f001c02a805b00b206a47d095c71e05014e003819300863a3c0298e3701f6026417881fb0189014e0218e8f008e3eec1838fc700060164a714007808e3eec0218e8f060e3f1c00180591fc604e400394e31c6d001e0238fbb00863a3c1838fc70272064c029805500ae016c0fd941105de001c7d541fb808e3eec0218e8f060e3f1c0c987370e5e34c469783ab0ee61d947fc87a514b104e60c980431d1e011c7dd82cf05a20b547d58e3723821daca08404180863a3c0238fbb060e3f1c029805500ae016c0208e571f5604e416781fb1fc6001e003836d1e0507ee2018139808e3eec0208e571f56010c74783171fda0c1c7e3800500aa294c16982d11c6e3f8c09c81a91f1a3e8478181c12b2501060238fbb00863a3c1838fc703261cd4a4b8d311a5e1b2480080412cda1d943b091c128223eac71b82d314ae1a747f8819989725e7a020d497008e3eec364900100863a3c18b94950d723fb41838fc70f42015402d805900860104023804915162bf45178415083220841968a99148224d48f39385033225ec5568a7315861bac3c1834909a60ecc29989910725064e0218e8f008e3eeca4b8d311a5e064c04180ff02023fe418983170636035406c8fed0e96569497490010f6e519ca4a81fb17c62bf420c8a4083f707ec3d18fc68327010c74780471f76525c6988d2f06260c1c18b831b137e152c7e38fed0e96038cad290010f421ed4a4b845b099a01045178aad04a20f848a9964505125254545803115fa105454c819306be5a3a1f0c043008e0124247843b15e22bf43c094f084a328bc22d95a500824ba424c86cb050a0a24a3394950116168424a8a8b15fa05c420a821903262a620fdc0431d1e011c1838fba83e300cc021955c828f50b4ad3413985a2068c7f1412986b6049a009c011000211843f487d5002604e40948d16827b14e40a341398026000423087e90faa2f3400980110fd21fac09380c90272334c69a80eb0e123544534801119ea29dca1c41398fd2004c00084610faa04a60d585ba819300ec34c86971691004e00084610fd21f5400985b880cf26bc2fc40138fba1f5409484bd002603cc03380f11b46039c67383071b26012c0088d5d02e234b43498db922fe0e2443e8e0d0192214c4228bec8253004c07380f300ce339c02580111aba05c40788da30252132c43e4129802603c40798da301ce339c1838e0d277e032600980f301e2368c0738ce7060e364c696800108c21d04398851b0d261a546dc917f07122fac5ea869d18d6499a033c0e5000211843a084c700ce0324aee864f2b29032600080c9002603c40738cd908da36842288d1d00c6148c2a08da70b9a12144bc88dd28a233ea064c06702e2004c07380e500021a4c476812908da333c677917f19b62be466b8389019219bc1568cd50d3a2f7a064c0010d2600f40648a84825304a4476917f15f22ebc09e813919de339435d8cd6827b2be43f58693007a613409e8251235e29b4221956c827b1facc26803d1b2e54cc6e0838914bd04a647684c70fd61a4c34a8a6922fe04a409c803d15d661345438a712a660004230869d231254ac1c48d188273012c4768171098e1f743f487d515de214ca3785f50ace1504a364129a2fe00043498695199e33bc66b8cdb07122a245f58a870d3a2bbc1568cd481931a7466a4067802603c4073801119a6354423688ed060e353c64d8d691a2e1f7434a87d51aa645fc4298389108a2fba009c7e9000211843ea80131982019c663953d0b71019e0098cc119560044657805f00ce16fc6548113000211843f487d528a2236c473813b03aa44546564067800211843ee87e90fd61f8c34a87d525ee12f42dc4013995600043ee87e908fe11446548113002619542e685f5019204a409c8ca703be14b403341398b9a0004228805f00c60394986852300ce12140f08981197a23c418b813d19660e2465b41298192173465681d5164503262e686550002114423f8011195e1f7439c87e90fd61f540dd80670db6329c0fd81f1113603244c98376802732ac0098ca70252330c07c8cb5060e32cc6548113002232bc030844318d632dcac188cc8253331c0088caf0026329c02f812909d232ac6548113294e0002094c541000211843f487d52bba16e2009cca900021144655806301da03ac6618cb511da332c009869d18d632c2009c00108d225d44729450802304a407780131956559c0748ca700220c1c65988ed199611b466086bb0fd61a543ea8ca918d632dc1bd917f19620da41c48b8c8027))) (q (ReplayFast.packedGroup 6 0x5cfa4cdc0272df9264e9db97d893231dac8ab49238e7a51d247bc7fd139d235e671945a919b0af492544ed802a132c1588aee88cb570c9348542801f044c096400389e6119446480b30006003c276489b910a1b2497b48859022568a440c0f7181921f619897a290171db4406847b22e209742dd80bd802a11ec2cd85f309ae02f428f47ff913e2b8a3e4c7ff110900860108ae9009601443e48ad70f1215443a48339251d1f260258051081e227c9858ae28ed32284057464789aa242a28bc5950c021d8a207c72f0e6a1542010c02115d110363c5922106721cdc9474053839607747ce402180422aac02986890b3a103c2068acd0c4e145c057462780a20134300882d0be1145e44e876915c5103601180750d3611f428b8601015e228456b889d081a2b8a28bc59d00a201349a387d10be1103e2ce8051009a103ca3c85f0881f180420780af11422b5a207c601015e13648ad87652df6145c2d881a30c8e5e5a029ca3d0cd21f24207805326a657a49828ae3033a067c55188791cc213d488f440f8cd20144025804d081e3b8474780f702b6189c53e440f80a201340e28ff50a523fe2174c1cb038e3a3a029c051009641c4755852920dd00863438ae900a62ba4038806f004201cc03a8ac115561f241748ae3081e202c3b4887d14aa09ac5359275049e4262174c89f25220ba456b487d80e201bc0288021009601cc03a840f10161da452a826b14d649d412790970a523aca3e4c05100961f22324d225148e15c426a87890d2e1a543ee80012c2e11842a6855112460c2c95586490d0917be00a9225148e0ac42b8878909aa45842a6965b01fe12fc8d387d50fd21f7429b860723c617ba1bdc81106f521762ef937e8f7f0d3c3df45338eca01e496686950f824b04a7a853305fe46ec3d5485785aa458a403d2df01c616142bf80a30f1659a23dfc83b26350ede0b18369076d1ec622884a508d11eb629e80e28d7b165441692a88a5f1af442e852e8ec7200c2db474d895a12d489f472d806a00cc70f470f899e1df429746f7905a200c44046eb86621b6e9e0831d23aa140a16cc3e5056e0d2c12787fd0eb2286c50c8a13254e24b449e918f22d60b648f68c9f06e60f3c25882a102c62f02365c34907660e4a35fc1a1033e05b408e81ef029a31b405080fd27ba038c8ba819a8d73057c09d46b58592037c05546b18ab62fd232ec2f305f20904136461d802a022c15888528c3700548c988528beb03b429480d08b43178ca81802d0939159e1c3957686f320441ba8379055a090c1354563802a193c4088379299e1fb491c45338eca1e142bc86f70f6513be00a96a5089513b601c84f3095a201a275c8a3015d12eea6a824f167910c641a8a0487271ff49da41fb8eb20e4a0f3c40313ed064e1f5875b0d16093c0f3916b03f64e3c50d892d032627a20fdc4eb09ee4cc439641e787d61d6c4e589d3138622dc4988a1905ba13bc9c7419389da0b7203cc7850ec5016e1f993e0807f0d2403b403d90021ad201dc41507d22e1a00cc7f90f79005603c8803007e50ec00a8887007600f43e292bb00b614cc0fd8a6703260ce400c83f308622b843428a5107d61eba0c9c19315c1006603c80190eca1d3400a84bb14fe200c01f943b15c2079c5284533807e27620f3c03f0ff60fac0f38ab51542052c31b92bd1579079e0f384151521079e1f58a91056e079a25dc079002a00fc3e28ae1113e12ec56586b115a912ee00a87c515c2227c03c8803007e50ec9598a67156a2b5440f878b24824b0c00c894d067210945288acf0e6e1b4c3bf831f27b209cc4e589d50d7d10de02288d686df2084c17414b8cb21ef209cc3b306920dba03ec045262101e600a8139101201e401f807d0296165430686510b69052e01f86510b75005600a8ae480f7052c28f40778d1649aa00dc2d520fd005600a87df2331005603b801b002a01e401f807d0b72183421d8a3a80ef00543e896611475006e4149661002a28ea00bc5970335005600a8437233100560dd87950076005c00a86450a66006c1f181b103360b1c507401b8c6e1914328864f0ac64ec455e807900ee01ec03e8a911542467402d861b097629443f9801b2f3629fa2b1c65115c114ce3288ae10c6e1914328864f00f201dc8ce805b03424d3456d807b00fa1fcc5488a5107d25e6c25d801b14fd12ee0578abd15222b8455081790fe6126e3ad931e891f07640e88fa0890b3aac0ea8e7e88db40e41b6904e88b71fb42dd4437807e10d63e887df0b750f863f685b8875b401c9fc8f988637546c30e43139052598202dc40300b509461c38efe829713542c2405982ce3d4a02bc32724aa0a3a020c75d1701006e020808b00b2010404580570296094418980e10f2e10d400d865506360a3424e87bf0a9e048c26a83230672161a1c9c68b116e24a4971431b81c210d400d803d0caa582c18e82b50e920af416383290f7e485ca8694670f5a1b4c959965514ce0c6c10f8a508637503455c431381c210d400d86552db2603c24e9467051a0c743d893050b0d094602b814b01c210d432a831a82970104045839304a20104045801b00ae10d41d6814b23b60c4c24d43ad872601040458aa90cc62ad21c9c04100b2022a128c25115790c6e0a5822f04390c4e14683a284a31974554421fa7b20f9495a41fb956a) (q (ReplayFast.packedGroup 6 0x9041344c9582ca05a40b58f1099131d0439c8550990f14a4b0f94b3090d1b060b183690d8131ce01a956498d31ab4b3795c498cb041c260960e98bf05a46ba4309847e0c2402784c50d5a470416f84d72bb1314e089954c989b165c26f8c458c8a18b2247c1bf091d310e74a9003038a3e0a2e7c68b0696219441196ad0b9d31063cb94829877598c4c44c33848e0a3a612cb53026e2db260ed16f2bbd2efe5df8b70982b59642dc4bcd86962f32606d025204e13cc71d4c0b896617f25f9c0ff01152fbe34286830f2659da168c2d11662314432d8c6297db2fb471380f71c3d2fb607980ef1e312fae35694da97cb2f845f28beb06d23dec27a8f7e97d7443427a910697cb426427a909c97c338ac72d83691c952f5e23094d900024afa5eac04d009e0e8a5e6c34917a12f2e02782ab01152f26342820b08912f06105868497570f045d54bbf8cb22db23d7cba50cb22e8a168c2d12e322c92168c6612e6d006e3d7801b05a20b5c729401b8036392a49fc393127e45aa5d7c2d7173b1a745ba4b9b905a6002358c6b117e12e365c687a50f4240ca5c6d0150f3e4062536ca6d1d620b4c70c4b8781c2542a5c0c7a121c12dee5b58b7b09062f6420a8c5096f72f5c20a8c3e96d72f8420a8c7e96c32d845f48b31082630225b0cb61082a106458b4b6197a2105c5894b578e6e1cbc6264b49a9fe09c419a831e8dab1b549944b3d8eb24c7259bc11502263e1a59ad28b250d2cb67ba869d1ed119267c681c51d3d17be7ba836922050c5618a92df0e950fd62f786492cb508ce40483f4846308c4119880e9187421c87583691eb51d7e27184e50061094e1a9826a847708ec1498253285a514238cc2a1199118860ba95fe82f7138c0bd45cf8daa4f62145cf6506d24232140d11f1ef60db484c41e79eb63d241c28f3081bb021c9b340d7855e0dea036c1e70c8a318c59688c30ebe1c642e781e70c8a194495c85950b321f7c2c4864f0c6e2ba46148c090eb613449e48bb30ff60f9c1a587bd0e3621ec32a865b2516104450c8a13166201b4b6089b1045e31fc310878f02ea086c06e80d70be60a041459401011612fc3674b2d91861d7c38c85cf03ce16542c4864f0c8a18dc6148c6317d230243ad84d1069a260c5d987fb07ce35843de871b10f62cc432a928b0822284c070822f13625b7c10d49838fda4f1a461c1e70ca2322a3afc7ed07e64d4238cc1e70b2a3142350c4af08d1173e0f3859518a22064057882703ce169c9d98be88aeb0ffc98941e783ce169c3ef87d70ae901de1a580768aeb215405741e78c8a194495c85ab0b2a1fb42c487d70c9e18dc40a889d189e2ccc51b8c61184e2cb426889b7136a22d4953898d1342079c61e87830b0610442ba872316f9079e51484d1146e20543f687d70c6e1e2459b855903ce223c208976716fa15d63af88c30aea31f463a86ef2e91079e51b88150fda162438c877f130631f405683392eba31d42e786a1166a09340f38b7c8b9f1f7c2c486d31086173a59bd68d16fa1d7c4618c7d29be31d419c87bb0da62cd69ec86a1176209341bd45759452223c2ba84111669230e514868d0efe0f044618411056e2cd69dc8c06966719646304b2d98c24b3c6134b15af9e16da588c601015d2c26089957895fb00cc07888be95f3057c25485c90bf12bde0af85fb252e1ae2321c68d090627b20a4c59d22e619b40a4864295e35834279949295df1a4c40087ee91d71db469341ff852a23ac46a80cb001600340ff4ac78a56034250bd6dd13ed279641586f11002214a3e6c7cd07950d16bf08344907308bcc20459f88565e1a1e0c77f078101b603689e501ba2b0a04fc09f018905269ef8a1705560a2c24b88390f1e5b8c56385eb2f4205240b78a771132155a069c59f01a609da575c8632fdd2b96086951508ee1612570c42325952b7e11b8235101d2b6e1af8a7695ab108c9e847c78caa1f1a08bc11702552b3e1c493fe802b005457b4899802a2262565c0152391203e00a880e82f700540bd466f802a19ba438c01510e12b1e00a91c6859b00541664ac3802a5b2a55ec0152849125600a849495730054b424a6f802a29ba55ac0152cbd2ab600a9258955300548ac4aa7802a5442552c01523252a8600a94cc9533005491c4a91802a4c1a545c01525dd2a2600a92f4950f00549304a85802a2bba53fc01524c529f600a915e94ef005490144d7802a135a2f9c0150be5288600a8a2094e700548d34031802a00c2045c015011529c63f08854943b2b1c55d8ab3143a2bd2536c2d505a23852535c7f923e529a60ca91f12f69299e0a0821c94bf1fa43ef87e50fae5e0252cc015098e494252bc4b325452206024888080771d7401d419390be064a176c0ef05d9101614b840487a3207c1e84a5182ce08b2526c7fb2f251c3e2ad870e948321b49ad421f856e087a51dc7fb193d033e2ac80ce94731d745b54a37910e593a087c337021d190e3368642946b1e0c8aa4a2f89aa551a2a2c7970a8928763c0932a941f196c913400f82b2003a3d6c1152af11ea608087ac876312941d846b589c21ad22d0c4bd0b41167e07487a88107020c50e44918b3e1242502c42d1cbd27de07397fe919b10b4466437d90220df2313c5950c4d001e022800693b32044a2649d3884a0cd4141831c939f2194b4449bb857a) (ReplayFast.packedGroup 6 0x3752132c3ff004602c4408836305224f1c2b083750fda373413285bb1b6e37340198da711c2232c6ea8cd109d206646ed90cb02c636426edd6410abe10dc7e24dd59d823b1c6c78e809ba308bc1ff88111b6646f43f087ed23324dc458a80211509373607380f31d8137263cf8fc89b6f3d047a18db71ce1371625a82a5086d36e60588d629b6f13d46684db5854a000a668c033008658fc46488df1b4e3bc47a08f471e7a05746684db3855a0dd26d3d4510262058c7de45618ac2388a6d2cec10f3e3b1a6d0c8cb006a039c6d08fc302b236426d0c79f2c82439a6b1ce550f3e39422b0ce171caa394471780ed1b1d15762b0855d182d09ae1a780230352040c11a8d6310220dd48de87ed06a62c54135801d25f603126b1c811011201cc8de8d630fda0dd42dd8265288936566ca80ef01ee39426cace3f01e6411a133c2671d42039c71f434f869e3652545ca8b1b4a3682029c0531d51369607980ed1c25368672380e71d512a2e07780f701d2386a308c6110c750d3e545834e9b3f40343cf90089517020403983ff278e358c545434f869e36561ff81b89b23438c60290de9b1f12d421b4cf3808600d47168fa31f3e3e54b20816319e5014e02990628acf3b3474585671db133b6b2084b5008a05741528cec942f285c7134d8d838a07247624d8b9e321e7c7904d7f82ce056c7794d75864a2a2a6b5c04b01f6022a1a7c3ff036a026c011834e9a731b74b9a4d2da08e1e7c82647119e8e1e7c7a0434f90220dd48de87ed06a616ec13592fb08e60d3c545462d9a7234b473645219d423e4c0ef904a84cf03bc0748e16804720443cc8d6b0a2e35d42048023037206dc6bf84cb0c164e141338375237a552c15787ed0b761c441178237003a2f2c539808b033614843e194d10c5a1e3c3444d7f8812291669893708047102440880c3017e2914265860b04ce0dd48de82af0fda022c2dd802329b129169b885b50fda1664ae2837c943b28745224d7b89d258fa4e7c827139d35d66ba8d6a9af3162c99d4d7590220ffc98983750fda0d4c2dd86ad08e135ae3cc83ff102246f41ba87ed1ad529763a7875314b931a605081b0930746643b440b1930602c203dc07b0b0d02c61ff80b092e33c6477e81c51cf10d3e0378aac816335d496b954b237a0d3c634860b02a21e640588375055e1f8426583291022113c8ce97a31ade013c6bb87110d5a16ec322864f0d0a0b444b887a5220e447c8628f7b1ff20e24af14d778f225b8a6bac3750f3202c41578c6909961c548de87e106521e44b718d6f889e05c411b808a9ad7512c2dd4c69816220446b588552cb230543f0947306f646f406b840918d135ae4c180b10f324e1ca2592b68eeb1a943ba4d6582c64fea052c2c9014a0c826b1c3550fda02ec54c4d5f8a1657126adc775013d356602884b90115352674d81c51f1102de16980b69a8f010c7444d4585a62e726a1c0eb01e2384a6a0c161239a04c224cd3410932117622e85ba9a7b07340e290009a7707340e28f029a7307140e58ef69a6f07140e58fee9a6b080c9404c0580923012699c10b102209f49c291bd0fc21fb4117885326e216ec58a89712bce54bc2848585303a06dc3cb81249a631fb48de4d2f9c5a391468dc4b1086d324608e815092e3042c68d400986c6058c09888e312a20ef437288490dc223844b888dd006a0ffc69788bf19220024234844f029a34547db85ad1f61346e2c38cb71a3502c63d080b09a5f04c421b88e30dca4a22696c1c71ced02c61ff80b09773059c5dc922b03822eea695c1070b0d34a6101920697ef03d40b08bf69a37131c2dc40b181620ca422740b18162345602783ff27aa08dc11a91bd06ea395c3f087ed23aa0a9c366808b0cde12e49c340b19a2a0ca4671881106c60ffc8de87e11a363d6485890f70162440c3e288531a3902c6a2888db123a0e349ff827703a60034811819d1cba0b5407880b09a3734541948ce306c6057468d94511a1e238c1c3838912a2430c1de883d0f8a347621687689a370ffc8de87e127aa34544088f3b07121f1442989a3815e228c5f347698f321da44d14d159a2a05347824d198f4a3df20a6c16d07fe4f54117954b029934561948ce306c61e641ff93d5045e08d4aa5814d0f8a111c7ea81630262238c4a883bd085a593a687c16322b9342679084371f4533ee3b297fa99f31db467bc801230533d64c583392a1533ce66888c88f5f1ebc5d94cf193fa4ff4a284cef82de1832675c86910d61a12674c7310e82146a673c2e72d6d338e6708ce305460a548584ce399c2427c14c90d099c30a5c15282a12151336e14c82a5207d3366822829720b1335e1b3836d21053356a3887b099a7059c7724cd1854a5bc256dc29d2c45290620f9351148253f456d421faee6087a667cea5200a07447cb4ccd9f0e401c0e28e98998f331c0eb81c103a639fa663c3ad037e06f4743448f890a123c0de81c31d1d1216663848f0909331e7498f8103be402a536ca6d1d7e385c16b8eae998b0a541508fac816360440584cc382c650da660c72f0e6e0c8265fc4ad000532f62378030996f13042c34cb38fc21f6442987050e0e022a658c0e91da532b63ca88949957162c99197f69953209c2c586391ac105f60bc817c994f0af4349876d0e95327e2ca85ff0b71226602588989933)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1116201844480072a5c0018cdb0d4d000e2ae800299db132c9144561ac26513c2b046e399e633b236fc6df0dc6451c25291429a3b01246a34d1b8bb60c948d44acf959e3bac0ae8f109a2b34540e081bd1f81345680981c71f05159e2b38d411f9e0da47d44d0b8d065674aff4d098f325ca238bc4cb0e2e4dcc042874c85c3118400095d92685081e10382e099e703d46ca4ced9b2a03e40788e4699c700d401b80331c410e5e014919e848f091c1cb8360996b45b49168b74991b00041798cb51b3a36ac5d78d6c8dcb3ab43728fa28e9b12f496946e583ba419a371c4a70e991b7e37186e50dbe3232670cd371dc5336e66d90fb1fd20e2485e4cdb99b63f3c1c28fb499b70e1c1c690ac99a30e1c1c690ae875b2c746688b24804300841d6445b8fb2116a66cc02b0335334631c8b2e999b166c2cb9700998f3c2ca1c8f8899633db4a1c8fe897e70a8414a8f2e8d2f1a5c95f4a17959e285a5dbd4ff2a0a0dfa098d45102612c7e0e68e7c95e3091c0184a17a86e10dc08a8f808aa7154c2a784dd0939008e022802292e303dc65843ad875a331c74981dd1f0125460de81c7039240aa2b3d45111b623744738905044603dc07485668263053409848e382c235fa396c1152b251a9e7ce94391e310bb60e482ec8ac31a643f7455f853a0da46b2454b854211b61b38d6487732a2c73c8971142d008e02480471f65000e2ac906b1a12008c5678d2f086e000c7cd4379809e0aa4045414d829a3e941b68fca869f11b41b3836920750a7e1a78f59053e3c921a7c29d054a3cb2170c2e11e3a1cb47378eeb1c3e3c446768f2085c303b407b8e6e840f1564545820728a2238446582e11b8a415472096411d450b8683a8ead2c823922103c559151633cc73f414d86ce0da47d340a18b16358200bc009029a005c32880a10ed105362ba87e1100902860508017029a06b41e1414d8142611205fc4eb15c502c65788f1508a23c5a050c009002e1914328881106f206b40848db3237a1f843f69387046a08bc220814d1ab221542f888970ed1026601a956280b3325402c40098f32005c3278009098e161c037808107fe1a9c6b740098d4e005c058834f00120264728804b07fe16b432293852a960dd40508235046e081c7a083632196058c09888e312a2053468a8ce1077202fa004c099069e012c35383ff002e19149c2954b06ea028411a82370012081e26582af0115002600b864507fe1a9c1a78099270a552c050814d034208bc8de87e10c9e194405888111a2a338c6b1871110a62e3407984eb0012157c58f40098d4e005c05884371f9200247de40a1836211140508207033502661a786a7002e16b42d3864f2822026407d804b07fe416c8de8375155a0bbc170854b2f46038a2a5c7e70096152a1a7c6a7002e02c45db8ec11e820ffc9ea85ad06c6552c865816302622374482834f1ca237345f98235046e06840a69015017e3f0c2658bcb03a215825f9cf41088a411c0d88d411a6a07147e1434f835606941a79046976f1a9c1ff80170ca20dd45db8235046e2fcc26582af0116111c3ff842d15d12fce5db814d002e068411780b10d4e0ffc8de87e10ca220445c688531b4a1e7c50e81d11f912edec2286a7802e193c3cc8bb70d4d2ad6839906920da56ec8214a1d89d62cba4c1cd39015d1a9e1ff80170ca220448de87e10d4e012c50e84ed10a6260a50ec3ff06161122353c379046a0ffc6d982370cde110400b822f237a1f8432286510d4e13b426586d30f3246646bb805515d247a44858601113e2872353c37907fe36cc2208017237a0d4c1ba85ad1a2a0cc4b818fd886f30ffc8de83530fc21f9c00b86450ca24e141ba905b0c9e20442248ab503620de45f9459f811e570a1bcc3ff06ea416c40883310b3e0c341bc86a702492fce40888531a3a112255ac44905ce5014082842d061a027c35388530ed1152e55a854b08bd2bc678c8e1f1e2a39bc04784ad15e12b3e0b1816102b23e5254bccdb19b11afe2568468817f3d0487190dd219602fc7e145639a261e7c685451380962fca1a7d4bb202909f6723879f1c9102fe1528d1a80473c648358f111dd6387c7908f1502ba36d2010ccc7199a072c0e38e7c802f005c2048a45002e10241308023102209f43cc8021098e02fc11a82372c42161c00e8585018613540db834f241e1d1c699434f845e10249c291bd06ea066c3f382df0a7e313205fc021098e005c20487990372030c05f85868043005c204826100464e5c4088513046a08dc01094991a620992010c237045e08d42048261102211041a79385237a552c0db87e10fda214c58a860d003a2a140cd94ed0041144e00b84090372113c1a7c40905ce0dd2135c4c70b0d09962dd8b15152e022a00bc0230f320d3c13583ff148a0d3c117826501fa0ffc289938501c6374411a804b004602c44088563036e1afc3888d63159e022c58a859b002d2b3e11783ff06c602241488acf2a9620f40cd917528dd2b3e6b290d121962b3c7de456387fe144c025856328210ee602f80f321c6432c7e190a3108a0e241dc4acf81e6363a2b0cacf214504be0ea812e84cb0d3c011879904ca09ae1ff91bd0fce34ca132c34f07fe09ac6e88a4507fe06dc11b822f046a4f54011959b04ca19bc6dc80b100461c446e683631a2a369c67188e11b42) (ReplayFast.packedGroup 6 0x81e9db828e81630374274919d000657243cc81bb0cfe082c0f9953124aa2a2c19294910492193497d84390c9e238c27580531346323c6998223016224144de863e804300847e14053840e014c35340dd8f8a10b406e4243901a1db409240dd877246740048da512c61e6406e80032b9221a492a949105d6090c3c98673112a0e5cbab87d10fbe1f74c0d844d0892069c21a8b1508fa103c2a395a9060e1abc2758a1d1346301c66d84130f3e17bc5d8440f8aa2103c3a48db722d1090e1758799233a4954a4883b9064a037400195c9261a13ac50e80530486338405786dd18f90bae8ce800328de068426182ea87731f14001820b03e60ee40d3844887731e648ce8003041607cc06e8209151619fc0dd80092b9206e420182430d4e4edc47189a30772336ca7f85668d4f418c3538f9d070e41424b1c003233a2b540b8819f0342377a491c79f0f4a435a029c6e50f3e014a44bd579053a0a5c83c48918346112241ac40303711cb64148cac8e23132c38a82af2c751c2626c937a88372c3c58083e91615008e6fb822c8007000c3cc864f0e12008ca9782eb886a4662011c41b0006456cc09937f233a193c341864d0f32376c38b8711233220c4448872d05d6008a396c7df0fa24d62388d19d0006106c3268a1c86db0db479e83651e451c26001864f22b6106c3418793233a06cc68c81b68dbf2dd45aa8b4f16be2dcc5b787fd1af11ac60d9843f036d16be3ea87eb0fd22a2228dc70923fd145607a8d428a0b1dcc6b085ad0a35106e21780030f320c4ca98864f10d2019420d84c328de18340d9816f0a0a145410a95a90899106eb55843511290f0e3b982f8849352b44914003800616bc00180090786467420d864530264dfc34193f50f3203742d6920b02e251bcb0a874d267213ac50e82490882301c36f86b113460c1c66d46b18f3e1ac236fc40f261e323c358cbe71762104c881911706ce3dd220dc22f08350f0e00183c30b5f10b4224441b885e11221e1d19d28de130c1178249088209f621a88968493000c1e140cf848e0d84124832081631e7c5f38fff22760e1c88740578f4a3722011cd9520ce3e8c0e98d9e80431e847fd401f885e1132001c0570ca2015c00f81ad233a16b43cc80dd0006008432281af1a16148c3c985490e22524421e9813060e4dfc50e80231b2a13ac3cf8cdb17cd008e01188e320d609f46cf8d8b152e50fc50b88db01e625dc55a40218006015c00f81ad233a16bc3cc80dd0c8a1a0c6448835087a008450e4003803e015c8ce85ad0f32037444381bb0cfe06b40d780cf0162084c107830711c6000c1218cdb1962331c20d896512c6237c48195cb17da088a121c4eb184e156c61e40cfaf9a5242058ca8b001206ec6d2842f27ea100c92a82150486127c9d59661276e509c0158111051e02c40678bb91a5e0bae2758c8e819f34244c18d7f0d62087c2758b7c8163336436f8a8b152e02c466184eb191e416200fc0570ca2467402b8da50f3203742d783250c8a06b40d780cf05d6007c34187930a921c44a488a1d085a310a388d25510620c5c36842eb8dc61e640dd821324aa52445c68d2d0e5a1c42067c057035a1e648ce80dd0b5e369419282eb003e033a175c057035a0bac108844c85d7015c0d6842f0429015e8ce8d151a9236940d982eb2d6e5044013809d087a4edc3ca80569a931e5468cd46f098610d421f88949887310c6964d15a33a46643e887df162a51bc448844c81bb131c06e860c819f033c50e4897912a225c39e95fe8e231c443d08d18988734543d08d94819f310c6f58de71bd2352200fd5a102de20d400f84cb019d37ae3d28c429bd306fc0de87a51d15379e3d28de69887310c6f481bf037a3a026f4cea103a23e4a30ec0ff0c39342ea0d86830c8a06cc07e8d0a9bcf3e7475481d12011368e37e808a819f54a406787a11b4534b68d28d2c9bbf1834261845b26a136566ca902d037a3fba6edc4d5242937562cb98189b6b13d47194d3d9a7a36d474844db840656da055c4db015530ce72b8c3306f537460228ff284a7094c8de4dcd89ae32f422f425384a60dd26e2caad23790db669a836d06ce41ea6dcd1bd06ea1fac177425b84b600c20ffc38903fd36de72b83269a3b011468e4db583923ba26d9d683072d369e0b78c90906b05bc41a4da58112523a6d0c2b10a2536560e081c71f1d3226a9e8c889b231354b3f42fb8e621d0c17d4d8f8b2e5a0c98294c687530dfc1d44d7f986e156c60f483590d2053c9bf8835296935de39a9382959f1cbcba743fb8be60fea471c8e3159d35b678283871eb1127e25e849e9ac7130c23e4d618ee614726a3c2b72abd3506120826e87f720341fd8030803b007c00e819a9a6734cc89a4d39901a528a69ad07d21920da479f4d33a2120e1c7fd45ef8bde424a698cfcb21d60e3485542ef85de58e2583c4ab19852c0e58183e7160d33ce0b08c2a88bf00c42f9845e8b9f162c2e7424382de5854306808909862edc679802b298a090a679d613101a09b2121c02b0486054441a83a4869f0d3c7878f1106ca3c4a5dcd6111eda3d447858bb91e69327664e8cf31ec20da48444d2fa212426c1b48f7c85d706cc17581b4993b33cc1b383651e55325e1b48d0e991f325c64e8c8e99e742147a8836d21e13366024804700863aea2aec02719b1)) (q (ReplayFast.packedGroup 6 0x3d41968295053642dca7f908c81a306ec11389031b62154429181bb01c23b5c07480d084db44941298175075a105c6a1889d0a0602ba12dc35104b62efc13680c3037109b61368b3b925e140e666876284db15741cb833f1a5e1f5c4068b3b0a0609b4044936c977f5eac608892e8eeb1d84a4d4665986231445988665187d0826adc82088c8f26d4311462ba4d215a2314cb7f16a610545ad448d8df620ac246934488df114c5ee4209841206d2192c33f089d08261048bc8860346b41298ce1177e0d2c44f8711082a350a16fc5093029082610481870d1218a416f96b90ec624ba16fd7e90c56113c224886b067224bc68488590eea0c02104c09b05be0c943428681178208240c097c50b6a13bc23780310c8e0b148bd82892c15350e63083d1189d33865d88ba50c722e5a66dcbb11766227c5d6455199b615441f58e0299b72ec45c983e9168d15465be83e5180d0c96608892f030e0c94697880d0b6a1a2431582df0f12336c2a8846f19c22a9a69ed48b16fa31d49948bb085bf2f24315886b013634642da966d2869090e16f82429a730b9c1214d37a016074c7d04d359d663eac0e2903c9a6753fc64c960a997b1dcc6bb920f0a3e0b0c15f8cbc9a5f33342db4b3b8ece0e5c68a85b496332c6459d4d2d89b2137c2be4ae595ca15f268dc797194d30462cb876296772f8c6088b3a96332f8c20a8b18864332641904b1988322c620ffd07521ce443c8638ee71ffe07140ff4d19aa5e16d2402c8050fc24c4a585c2c5161515460dc85b5282206642a84d15a9b254e43db407790ca01da685c74519093426401934699c30b14c144cdb90d659b22bdc89d015d15e62bd85790115336615f8030998f165c317c5050c5d32fe435921c84b74dc40da87ed0b3616640dc837d0136096a658d50d181128fe51f8c06991f3dcc88083692121322675581dd1f41321e08097d2988731dc5ff845317bd2fb6a45889d147f28fc6454b4186d20b4c5a04bbf9906317431c8c2297731ce43988d070f652e365c6895a973f289c5c6d2a717035f1c8b548078202201a129c25317e12dce0eb81dd1f152d7e3c597890f692d5626584c70f6d2d3e3c286f90d99155e3c48556963f131cb354b0f8996131c3dd4b0b84fe0c82580c001096212947024af185060e8a51fc45317cd28ce30e88990f7128c628d8a93146228cc9948a3e95b7012c028854e95ab1cd439e87b889771d6425d43cd9476093469342d994360b641e64ac7a5ce56a255ed10f02ba3ffa30ec04b0c392ad618683050da12a662ce97208a3b1cf439781a3034e147254bcc3f113e30f2180c301061a1d2a0ecc1d91d4d2a2e2538c8688cb02542324a51a20a3ddc1b49094945b114425284888c9329dcad6448f92ee1222242c48f090a19240e48b1e942f4704204837e827724249494057920624144738b5d286604ea010c0570041285630084072a121da24e5c59d22f9150e0748542930703cc65f446581ee1192273d5db09cd25960798da880b3058402c40b781e202da247c175091d05f620a817c92c705a4605494d82c62b6a475c0ed158d21f6201887c876f0a741db47ff852650aa1fec4eb271509861fe826084cf1c1c13342298cf608a23afc7ed153114be3c0852e8e8b30fc2ad8c288e773fac81481d522711c5e4838a508e232e7c5f44709843a5a7408e80308de7227c5d88c0718ea31f436a8b7c8dcb01246e846df8e761d142ab42b3848a090415946af90021c1c42946a9984e227c61446a79c5a0b4c7c8462d870e0e147dc45ef9006214a2e7d037095640ba2b3c3a3179625322a3c7ff15d114868748b812299145644f8b308a0b1a1434484df2bfd11f6bb58abc8873574c22b8434881f2efc5bf440b80a200c42f984570b750f5e406933c87730ee48a58e6b09e645121eacc49281a31da1e9c1990de645ea1dcc3b91cce13c473443b989ea13dc8a0436d8e5e1cdc18f426384c634e2192c18503221a12175c0e901de3862121c2ad048509c63af95fe84cf098c475425397f618e4603424980a257342498af08487094c138420790e621e4103869e8447042c4f9420ba82228b4062400380064c0206ec0dd0f4234f483b42079396463c1e541578a0e06e206ec0dd0a41049628a826681bb363450a8fc68163102c1dd405386da34d2004cc990e95000e2168009000606744484009a33a000c3cc80dd00a6002438892550c9e1c44265896f0412146409285a92b220f5c99b86a92345002606e864f0006014c104919d064a4edc986867301ba25bc28c92fb0e12141400484c30c9a51bc0dc959122ee19542fb83f309d6287496e86df015e31846278c7d18ea301c5d887f70b9d014e06e919d000621a43cc80b10c9e014c265871128de1a5492a878d106206e41e981251a361c5c36880092222090ca7f9170824b1c44418878d0d2a21a438b85190ed61aa4b7d812480a7467406e864f0162000cae487990446014caf38d1b064a369438481b922ee27cc3c98673085a01943268869112a5d5c21a85090e960f542ae820709d628744d18c8f0dca34dc1058ebd070a3b72029c42d044646746d2800901ba02c4384850504e21464261860d02ae193400182491516572492a84eb143a014c647862d1a6e082c1168df71d690926a3781a109861462111d2fb01b9082e76881c51fa9) (q (ReplayFast.packedGroup 6 0x10440d38409035e31ec1bd82f700320fccb96982126fe28c42d74019963e1504109884e802b1f743ea885323b21bcc30084c707c620f439c87410fd61f8c398840918f61c2c30586450c9e28cc00a8557166a2b7200ac7c50d26195434080830032005263dc4c718f6193c2c346f38fba1f54379885282cf05840b34add9b7a36042af8d1082cf059c67e46f3a3b21bcc39c86930e621a5463582af0f722b72379c6f31b762d42379c7eb06f647640d786510e861cc417b800108c21d04c2187390f7211341f9841119ca377c379837699cb0004230869318464fc493346f38d261a543794019956e2b8c5668ac100322a8a5b3cce5060e2d9a5d7d4a912990bee17d80010d262eba6a2c0010d2632ec6b98d451bc935460088d5101e232ba6a7cd4d0526353a5d0cba11af93396024804319c9102634986992a8610242384d99800212b42578e069a1b3434abe4d9391da214a6abc2af06f92ebe6a68d57195e2ebc6b44d7da3ca366268fcd93052635f268bc07500de161a64dcb0f0c191b5e0578acd0dae2b425aac7390e622d5229bc07500e614da45dcd4f1a2e004c00080392a9222ec4928c9b0ffd056e0ad8d5302ba345a0adc15b02ce347a051d2012962028cb984b5faa162d7a6acc59726b235622bec5410af933be6758cee8aab1d843b285552a721eea6f9c9a317c52d562ef8b549be317cc2db4def90d646c26f5c7612d2133be34292050d112d565aa8cee85830b048274de99f0a071474b4de79086211c88147138f721eec3c28712840f1d5410346c78d8e1c326f0c2af2e9209ba14dc2a1053642026efca150005376e34196650d0d32ae3e88caa9ba30bccbca82f89b5328745954923924644843d090d29b1b29cc6d44d319b1a34c47eb83892165151e2a38ad69b9317b453988589b6f11ec40685b89b5320b4b2c85f09b47423c86c82d31cc5367ebcc80ae8ad314b42b44d8d9a620e1c1c28fae99a316542dd462d99a218b47e8438d9de63cbc1c68f4a973b449c846911900362e72178c16302ba3bd2171c2e305e21d2a03ec11300f932563d1856c80b3016464a8d8c9b2b00d401b8f269b1b414c0b181671e35362e37d96a68c0f181c302808a99ef1bc467b46fb8df6368a6bfc04700863ada6bcc0af17662e2c2298b9299af335c79483651e9535866b090f29acf0abc13445fb896617ea6b0cf6306d2422a6acc5970b6d19760b694b682cb059477a45c58ee61972004d4db055e1dac00445c18b82171216ec24f0eb20b7269bc2b710ca5b420a2c145025130be69b9328893f127c617447790021c1423b4d49904e00fa617d257094130b661688a1185d30ee2418c3a9a87200c2f993e89a6f104410f4ce180ee256210ec21d1922086a655c7df0b711bf614286fd2d4d0e561a6938124de0e524edc6f119c24d224dbc4cf0ea247d205ec77301791f363e696c88caf162c40c8657090649dc65589b713b6210c508458d8d1e16345004d2f89d6300a375c42b0dd51ca639486229a331fec24d450d81da14342b44d0989ca138c02a80308a5f120c2974cfb86960f42394c8650e5133e6421884521f92e1e0708b8716bd33a619c8195142209cc369836d1315339e19c95f699c34d0467c4ccd8ff61fe45d44cb1904e0d345004ca78f165a32618c2b70325304644f8c02954311ec5504c0b8cae30e2145c28b21e92f26305860915212f068808fed071243025dfd1330f4a436a5dac811237a2dce3f08852967709fc18e4b1b8fae1f7c429445f94ee117a22ed81b22f61172581d32f179617ba2c9cb0f28dd0c062c9830120c9295e1ea900703c23e02462c08f11891eb601a93610f59291619f968092c700042308ce8918f00d40198e248f5f115cae247038332098c6ac4701810e01fc2c2465396e63a740e98e8c8c8f329c15e92728c7f0a84a7145fd8e061c0404545578aae1bd497b441b85aa231c42b425b84b6106a055c2c901550c86a7f83208b270c0469b4571a06a3ff40e9873a8a0713145e541cb839607042c941cba056072c74f4301860225447c681cf1f0d13be3a793a6881f2b3c32943d583aa076c7cc435199ce0b9c0139442860307040de8fec84db06fc0de8e8484b72c0c1f283eb1635082669d8e7a81532ed4adc80a9083e1122068cedb1fda071483240a9836a291412d8bbf257205d42a880d1015232c43d7840f06960adc1e7895b12b2463c9538209125e09b46288c8b18c6162c3fd96c118fe20ac40192f9167a0f52136c6b7113e49f2104c40f166a33ec230916b300a0f52054c25b0aa2082483080a90376089c48389a9120a26f48918169224a03442748bbf257205d431f863b060209b41a880af1ace17f42999119095245ec88e43518aa237743f9889d18a2302461f8bb30b162064269834b1402191a180c20920c2448c497883d12c6447c68c81b884db148c3cc857114ae447a054c25b041203445df855120c22cec2a8912302d21d946f083390f16435405492930336241408888dd02563d92068c25b0aa22efc0ba820901a232c43d7840f06960adc1e7924f143e09b49c7927e84db05d412d8bbf04120344168826d0602109c277426d93720b42068c551224a448c83091ad04a633840b4834b04da06ec1138907135203441a8857d223e24bc41e8c0a86a306ec1138909126e15443cc833921aa) (ReplayFast.packedGroup 6 0x142427f837c86032a444fd42118fb20e920ecc30103b20842384c1790f991bf665386f3891e4b7c92f46d78d1a4e32360c81b27d916462c895008d4730741e0469986924e52297c8230a5d0cfe19f91b68d2b488c92d469382024c32000c0011bdd19760008cee8013000400442e380020b8a328c0010cb919260008d42873f00041cf42df80020b7a30dc001300518360008cbe8487000412145d7800257d2177c00105dd172e0008d5a8b5f000452040a58002029218ac00106290c260008308813f000404f456d80021efa2b1c001100d065e00081968ac300043514557800221c229bc0012ff9146e00097168a1f000490c44f380025b1a25fc0012091123e000966c88fb00044df4471800256a220dc0010f55102600094b487bf000442643ab80020eaa1eac001140d0e9e00085d686fb00043a5437780021fba1aac45109110d0e014802f09c6288217dcde719f244da17bc3c118010bd64118c3a8413082478f42e5800203fc56342118602084452b89511f0d07660e78a56839707640e581db039e078c74941cb83b2072c80581d71d55076617282f503b2401a17ac1c3039a3a62172c1cb20c90b4e3ec8a7084d337841344299896a3252124d2db1605084e56d864880cb193c032421183860f520d7c34d2f95059e3c886fc827b542c23e40d78e12086a064cd411691029e25f889a8107104c4e7406586aa1d7a011c7e1049100664018c14802b0a74360401381e2106a008c48f11610006032865100020054038807500221834327801500de01d4009857f25da367a009c0150a6e0144580804d0026013c03a8693177200642b18017151e4abc21b8a7a803301d400a8bb915ad004600080150a6e014402686930d2a2f0c55b86d715b1000639887d50022304c00c87310faa008c43f80010106008c3f587430e62032417c86990d2611c41be801500021f7439c8893014e0dda064c1ab0021008e0d680118e621f54011887f0021029eac180af113a2ec2011c4070023004400cc001002a1f7439c88930191004600087dd0e721cc43ea88930022006443f8023002a1a4c34a85e10e1900660008019080e020e39887390f6a1f74449808280471ed404140198002004439c87dd11260ddc00a87eb0d261b4c4e880d7089a10441f98403080e006444e8d3c8033005405740118e721cc43ea87b9002221fc2038011802a1ce43ee8893125d00060008023002206b439887d510fe299411a8083068629644774011800231ac01188ed027a2c045b381af08920c14109801105f6059c204401191da1124182821318d6560c82d813d16022d9c00a8739034a143c00c80110422029c52296b7004a568447741af800200543ee8739087a101c44a80c9867224ba011c001002a1ce43f587310faa008c0d681ab18d646f4ac18a6510fe0ddc16987b3014e0e9a011c001035e0b4c635905b2b06008a00cc7e90fd6004c14c81270032032428d40119bca35a46e08d831a26352c0088167053a1eb2011c0150e721cc43d980a71ad237046c18d130022059c01142d3802a4c8447741af880e06bc00082e5002a1f7439c873105a610f45b442d3802a4c8417a415b8a8257e2000c0010e621f54169887e800323bc00a87dd0e721fa43f587e30e621f5400082d3159606840d5815b16aa13ca0adc7430e6206ac17c80150fd61a4c34a870d02b60df464685511a890b4e0d6800082b71fac3498699237a09ba041c015125d000622788ef0aae06bca9e80150e721a4c39887b50002285c0418d85010236942ef864f02b609ac5de83de80031cc439c87b51aa22c0400a800108c21d0c3498ba105ee32d45de81671a2636ac6c18e052a66332c02482d318e5155e00a88ef0fba1ce43f487eb0fc61a4c39886950faa1c345aa81af034e13ce3278a89163e1ee21d3c7390e621ecc4b180150002383466584f3272630b217acd0d1b32005400086930d2a341c38684bf0f320e9c5b382f51aba32bc6a7898285eb0004230801105ea499c66995548813000401c801119910f7e0008e0d1306332a17ac2f51a9e08b448489990ada347a17ac001007201ac664899d0ada357200ac06505ea1f7439c87430faa00545ca885280830fa402040158e621f54204887f08121d0c3f5801503420f7c2b082f5152606ac4b1800108c246f4635957f2b06298c53a8a4b07d248da17ac5cb0aae2b2c00a91d902e216bc08584c701161cc43e487dd0e861fac3ea861b10a60abc1be82f50aa2155c3ea87dd002a47640b885af0216131c0458853055e560c148883d1b5e359468045cb802a16bc3ee87d523b205c430d80150aae47640b885af0fba1cc43ea887f10a6172c63d45af80ca155c565801523b21f743ea856109da214a2b0c01503561a643a1873105f21a4c3f591bd04de15843ea887f0aa115863f591bd2afe258c00084611b3a34046b98cbb246e2d046d7455780ca10260d6801485332c04109815b1aa622ec6a6421384260a9414c8d868427370414b8d96802b00543f591bd042650542048015168510268ec860b04261f743ea885323b2132c53f8b50842700542274019800200e400c401580ca1f743ea86f31b260052041c00108c21f743f487e30d261a643ea8b910ac100660b38c2a802b476437986010fba1ce43a187eb0fc61a4c39887d510a61b4c00a9309112a)))) (q (q (ReplayFast.packedGroup 6 0x151a00ec40d00a2012c1f883f508422aac3c986730cf201cc02a807100ea06ec037801d086210240268a93156e2b045418179026e10b47c343f1881a10243e18051009601cc03a842d233a46641f88b570e2a1f44bc68ad709d6108c2398af4890308bc02d44738d763b742949134884744ac3cf913080ab108c02a44098822102402ac05516ae143a210caab00b619fc56d440988221f0c4348051009601cc03a805516ae1e5465692ff12160df43e888331052195415a82bd0e2a5e342048afb15ea2a7c5598abb15fe297436e88650906451c76f8525131110262088cad10520154028804b121610242108a9b11462a72210c41100aa1e544348b5706fa0af4656882910264edc3e180af08e610841f488a314b511ce4518af288431fcc20888a3151a296c209834d14861d2c10a8ac488132abc4518ab087e30144027804b07e10fd62a78aaa842b08bc0c3978e830b012c026822f0842061410a43f19d7242ec29490bc86bb5cb43c387c3009601cc19c842d26490aaea3c93690b6a17ac406819884531674435882d15dd03669ef84cb24020aac41b878f2dc61654bd0816f011603642ca97a102de4f7c30088370f1e5b8c26592010556022c90685770ae622649ed94c10dbe203426e84e101760ddc20483f100620d7411440d981b2153a004c4d5002e0c6c00443f190222ab41bb4009a5f600248b8434380a20d0c25043578efa133c2ad8530864b22141bb42df89be3134435973326be1c2c16f431b8186193c23d8d90862b4d7cb9984c1018651b4a8989910b8902860bc858b069a104c050887506350b2e815843f201508ce8168fef03a23b720c6c0a501c5062680e8fcd03a23b2a05dc75f0bca4dfa02dc7c504662cbc0c68b1d031202ecb018339166228f440187c105962ca43bf805b161a0ffc2ba844f0fc219f202dc339164e1e2c02d8b1706c630c458284030ece59c4b46848f062a1f24a3242cb90561bd44294233831202ec3ba9602831b062405d818d164e534cb01418d81761d94327818916622cbc02d8b17147a1a2c3fc8f7906722c1415b83e9031a2c4c22995df06de02bc2c4880313162e3456f9845161906360c480bb06721d9451e84252c064884bac880315da15e20c4d3b703122c3405d83ff237a1f84c13418980b62c5c589834d01761e1c4438799165e28f41f387fb031208cc0c6860f059613a425f82b50e16491c582863b138227d48888b2723f22292165c0bb05962c9c3b0899285972c4c0c686451baa165c59780bb0312016c58b878705962c14a6a91f9171a200c05742cbad1a2914bc28237064908ce51e875b0eba1d5458e8b05164e193c405418d965e02ec3fd805b162e0f9c5928339085a4c04a8486551bb6063459141898ff6016c58b83e710d2104419c9827241220cc32a86fd16462c143ae8189164a376c0c6c7bd148e2c720c4c05b162e21a437e8b05056e609c4188b290d1a20cc59188650c8a3754590878119d2275c4ab916513c6133431040bb965e2cac28a919d1b5102ae05d80aa80b74d3402d83f9230a08cc595889326f24d340c68a3d0312016c1fc918504662cac44994fd00624d5c3f687e10fb20d5c0c88b2b165e287444f88a316621ce492a8b110d2a495c2f8423380b64d34199876725920fc202dd385161a2c1402d8b13269a064411987c5165e0fac1658b2b25ae1f1459787390a290b2e9c28b0d0f8a2cbc3fd934d03222c94431818d02ea21b451e8ae105962c9c239849b163a193c2de8b230d0a162c6a483f5136a120459045bd907a21b43868b1114f911ce96b82d085971f145978b2529a64b9458e82d11a3108ce1f98b0500b62c4c9c28b0d269a06340c88189147a02bc2de82330c922c9c23982cb112911ce406803108e637aa324cb2f07d60ecc1a488f7149a1b4c1d68765131516f63e28da880b74d340c68a3d07e6016c39b82cb0b7a1924b01972d1b512256926960291272cbc211851490ff200c3049659162921c608e936290cf3354095484f82265f7a426d52f0f12549a420c6330d0d20fe1b39625161104be048812e82d305a425b8c2a900f15042b1464785e62b3c6bb86468c5703a431585428fdf13245e54465854a30120b0c16108c9159627a8565132e04aa3f5d4412c811fa629c93408fc700bc46847dd813e1d84a2247d590b2442c05747cd866248423e4c37f2f651efe72b823f23ae5baa3dcc4cb2fa2022a3d9cfdd1b6a3f823d6cff9220e0e2486245d1872221042e847ab826e1b02050c82701411d7e2049280800300042ae467d95be214a338d1e30bad188e2048154878f0f1c311465f9622453a2b6c21f05b34b5c057421f8f8a087c33e883d077e08bc49789f117d9087e32f856d107a19ec338867d10ca2b9c61f8c8b18c62ecc1a583e7045e24bc3af8c7f068a31dc3458755064a2dfc15b82d9049e5da451c963508220f3c10f8613107e21149be432588060c923afc83d125e322c40b874b16fe100cbf3474b8f021a3426988650eba0adc6a38d3729ba284c3098a388cbf20f433e865f125d15b633e83bf0fe61fdc2b68a3f30962ec22b6c7f50fee19f42b692fd175115b643387f5077e15b43b78c428e8706ec47a817e8e8334cca7f82ad2e351ce62118bef29d51cc60aa811f23791c3641688030b2a0dda385d15b0316605c1618cd88a13) (ReplayFast.packedGroup 6 0x2d6084816d1b5a373c348868d016a0de40268d8905220ac46f180a728b2277a05ac4b302da002c347868d098a12e46f18dcb014e277c4bb84891fb616fc6408ddc802b374c6e780f70376083c6ee85c318bd002e00a8d8901a6374c1c086910d1a36b414b827b123e25b400583251b8d002e6d680151b120a5c1c086910d1a09ec48f891319fe09546b893d501a6374c49389e7014e378c46e8b5d0c662fac46882cf005e571427480c3025632e400580b484ab1a44345836904a90e6e1588214864b1a3c34586a0802b36b41d0839b01a6374c1c08cff27aa0c944a589e1002a371c0538de32dce0edc6b840a78d1a1a2c42482a5096e1ba200ac0d307360e849ea832512f233fc01a8dad1ba63294348868f0d1a1a2c23084af08d225cc4b589751232239400a8d71047e0dfc5db880d06ee4a6c2cb804f014e02346e580490912121c45385c30a4604546ee8d3f040a1a0a192ccff1b5a374c652868f0d162374489896d002a35c411f837f101a0ddc02783250d42371a192c59519fe374c2d588cf1a7e31b404d81b885371a3c345846884830aa403a41ef8bc6372c02486330c9212acb1640d399fe0e0465286910d1a07bc6aa80d30b6216a41cf8dad27aa370c1208d0f06d235c414d827b0cfa3624b738de28537247c48e88dd1206572c69f95c91bba073c11340d39b8e034c9ea81ef1aaa33fc1c086910d1a1a2c6d6824105361f443ec880d064a36241d2827b123e23744b695cb0f6234fc6e585e309b50c961c0837f192e35c214dcdc701a609041c08ca50d221a3433c816f0c661a3c345891f123a25b44a487b108d20eec6e584b1107a178cb0a8de28483329414b82a5053a36246f18d7107360e8419240d383de35540b786330d1e1a2c09085d92d4606ec6d680d3052201a415084691b3625b423989051942373a069c5d902425a8c2d385990fbe1fb43eb81ef1aaa33fc01a86330d1e1a2c069846912da25d447295cb297234fc0028201117203a466e40d387021a4425684b1094a373c6f18dcb08ba58c43648cdd1b12187c0698d3e83df4f5467f83810c661a44345864d1bc6108c6cd81ef12ea11ac6e382411ae20a6c6d6836904aa60c48d941ef8c9a378c67f868b11ca246c33f8d3f03de371c1208d71002a36b20f7c11d03de52bc6e58c6d0b7e1a3c346846b094a16ca326c64d19fe19f46e3846b12d625d4472867f12ee34fc3248c6c8cff18cca1f467d87023294348868d0b6216a46d682a50cf309ec6c4839b07420dda326ccff0c661a2c48f892711ba244c4b6898108d6371c6d680151ae209046f1864918da50fc69f46498d1e1a342df85e31b9612ac24442418986108c4688beb055e00bc120843107865712235c16f0d1e1a2c234846b0d7e1ec425184b109d2373c6e58de302164dbc2f1842128dd18ee0f788708c6733fc0b18dac8c4f1a4434682788c471bd437b4621905a204496a46079de60d9477645fd9d620da473a45f38ab21e9a2f8c8ad2ae517ae32d98468b8b188c9bf94788b5f46742bfc5bd10de15fc5fd80af0b8a301c5fa86390b5e195cbee8c008b8b02bc6038bfb0fe61d5c2d78d2f00b6196c3de83e32fa916f63e28c068b5f54245fc4585a6fe05540a98a5f0b6e16d4016808726d515fe9db850109d24674697842d0672264c92a8b5f0e6a5804b2684008af30bcca32819d0c65125e52284c92d190a163c286f9050a4e4206cc49701b10b7e0b78472803b007416f4315803a0c522bbc01d0f7115ce00e867c86030074180455b803a37c22abc01d1b15151e00e86fa8a6300743034529803a2f2222fc01d08bd149600e8aa08a2b00742fe40a9803a02a2287c01d0af113b600e8cbc84e30074138413d803a04f2275c01d2d2d138600e8dc487f700741fd44dd803a373226bc01d0b5d12fe00e8cb2894300746b74231803a08c224dc01d15bd02f600e80bc88e7007452c4431803a56d2211c01d09d9108600e880e82f700740bd440d803a155a166c01d0599102600e9698880f007456143f1803a2ae21e8c01d15590bf600e82fc875f0074554435d803a2a9a10bc01d1549085600e923080cb00740324185803a2a42045c01d150d01d600e8a8480e3007453f406f803a29da028c01d09ad013e00e85f280630074018404d803a022a025c1c91d4d0076027840700e2221c0268ab7158219640378a83003a2a4c0c2805b0d0a04dc20c841f1fd900760378a83080e2adc038804f158219642c5801d07e20144568868d103e1f14571888710c2012c026817d082a0d3402d83c107a208bc5128a2302ea28048fd8957042e1fe496883c50d022b34551831b14a9013e0278a8300df10945ea404f80de01c42038ab7042a016c333801d07e2014456884092c02064454984170782288c4ab81750f8a0ebc027804b035e0ad43cb8b3880df01c42038ab7042a016c333801d081258040ba83f10f8a01440c88a93082e0ebc037807506ba1612204c06f00ea137c26c857e842b10ac10a43af95c62b4452a83af0781101e31383f187e201c44438d9e87eb193c9b843f1803a19344048407246a345a028c06f00a201d403c83f10f1e16121f8c051009e4e821aec2bd06661e2c94740bf8c725e6a039c68d187627ba038cae9003a01bc03a835d0b0e19348ce80bf15ad0156c0586892609007600e840d0f8a)) (q (ReplayFast.packedGroup 6 0x34fa008c00b00c600446e780151b361a34345803726c602044e48917014e378c15184b50f461b9a053c025005600b467f8dad09c20a8412a88d11ae10206031800b006e4d8c012802b005a020469f8cff11c2029c6f18dad09c22344ad38d70814f26ac031800b006e500c2df8cff006a00546cd80111b9e03e431982a303de374c42185fa806f00546cd86331aaa04ec03180111b9e002c347897d006e4dfc42e85bf0bc63774b028dca806f33fc6aa8035002a366c3198dd3014e372c01b8dac814f00446e78dd30966266404080151b36029c2df93410a462832053cdd319fe2a5469f40818016018c67f8035002a366c0088dcf01f218cc31d959b240e35546d68dd30b7e0a8425980b5135a26ac48c89c7110222fc12a80a71b96011c6b88de31b1208fcb0c4063802a366c0088dcf01f2002c31981bb00c618ec10082051aaa33746ee96dd11d5018e0dd80151b3600446e780f90c6634fc0318ddd03f2083c6aa8b3f19b9018e69f80111b9e018c6e984b3037600546cd80f9001618cc65280811b9612e422b80bb03ea337429588eb0a1a235446c84e9135226740cc856b101a1e8c2fc8de30b7e12743628650817734fc0408dcb0022373c0318dd30caa00546aa80bb041a33740b08cfe8177373c25981bb1b3603e4319822b120e26a42fc85bf2eda4d02040c0111b9e018c6e984b30c661a3c7ed85c322cd018e0408d3f00c633fa040c1bb0022373c005868f2b9204746d382011bba540c2df8cdd1b965814a5985f480c704540318d55037600546cd80111b9e03e4ac94063837600446e7800b0d221a3c346863b03ee07e40fa8d3f1b86377466e8a8b008602546e588eb2a06234c08882451151004600a8d9b0016329426080111ba6018c6aa8a6f0c760a4469f8081037607d466e80eb012a032c46a89151242189c6c482a71b5a034c6b840638022374c0058ca500c602062d880ba80c733fc0318dcb002a366c07a80111ba618cc0dd8225120a2374481897702de002c347868d2b26572c0888d3f02a2572410085bf1bba3374296848a80c700446e9816f0982002c65295030bc61684090811f28bd004600a8d9b0c66018c6aa80f5048a33fc6d682a10022142c01b8dcb0382571c6b884b70f5e378a01bc0f5009212a438c4011802a366c2608063048a00dc6d682a11aaa03d43198ca5010233740a38dcb009200442e188071bb9051e0408cdd00c6091401b8c690f51020665c80151b36018c12280371b5a0a846aa800b01ea18cc02183b702aa16fc0088dcb08ae50f46ee81cd00b50046347868d0952004201bc0811bc612dc00a8d9b054606ec01b80631aaa03d426082431b96115c0a38141009a040466e804302d1051e319963119ba010c615408180c6355400a8d9b001632940a382411b1202046e5824504860a846d64245806a33fa121c049037603d431988bf121226cc67f408188ae1b0ca4e808084830a541214147837600546cd80631aaa03d40058633194a01a42548dcb08ae1b0ca4e808104823622040d6190d920914975837c806f00546cd80631aaa03d431986910d1a02040428291006e06ec16f8de30fde051c6c442df837603d43198dad014e25ec5dd4243837603d431982418d221a340a3c2792dca08aa01bc0850102002c92d8036821b025445340638982002c0b68a6f0c76042c01bcdad19fe1a3434580371bc60abc3f78d71073e362201bccff1a7e029c4f088dd119d005600a84c11b5a00dc6aa816d14de085c14882ad1bc635c40318dd3014e278448980d384aa33fa031ca6f055a35c403195e719fe20f42af4037802a36b4005803719fe034c6e982df1b4e0a441568d3f028e35c2069c015001600dc11080d30bee04320e0c29d04aa50b4288410d815206e40da94792a5e34a495540d38bee36b428393c51bc621645d34037802a36b42608063006e374a031c10d02de0b7c10b837905220ab46f18d8901a635c201bc5bf006e02d425b80631bc502d631985f880c733fc00a8ca50d221a2c2548dcb00c635c41b4943080c7115c36186ad2b8a13fc12140378bee16fc31989ad134a26a448c89c712ee241c0538de3006e018c116403799fe088400a868f0d1a0704244806101de372c12a8cb908ae357c6b840159b5a02d401b80150b7e35546e78dd3096603dc0e0cdd31aaa18cc2fc89a90e2d005605a8d551b9e03dc31986910d1e33fc01a801519ba010c0e08111023a34fc04a81bf0481070600a8cdd0086002c67f8035016a35546e780371ba612cc07b8dad0c6605540dd8bbb0c66329435588bd1bc60a7414b8d710612362200ac00b19fe02d46aa8dcf006e374c25980f71b5a0c2c6e181c102aa00546e580e12681070601a811d060e34fc6c481c1008e0a5c67943b7815a58aa1d0c6910d1e05440a98111037609064538a78806f02d46aa8dad1b9e002c31986910d1e05bc26180371bc60ac46d0821519ba04140218cb90066023c1208151022217c467f42418d1e16fc2ef85e31bba372c2cf94b32c0900de0b780f7001618cc348868f054a12d401b8d71055a0134289810519ba32e40218033293e023c0f788a70222054201bc2a5001600dc0f78da71a7e33fc0a3c14704a902d66d6868d0d1602d46e984c300ea09041568d891ae233fc1cfc3691221034e01b868d0d1619240f788f312fd) (q (ReplayFast.packedGroup 6 0x34841228cff0226003c65c80450d1e1a4404788ab1192018c6aa8d7b2bb900de0078cb90016348467f8113048a004400a8dc7008a1a4434784572baa377401b95f30b7e00e466e808f03be49e201cc057002a371c22b800f19720044aea8ddd006e57cc2df800b1a42040499f84e9007206ec0ea86931a7d015e0078cb9002200546e384572baa377401b8ca501ca03bc07880e7267e35546cd8cdd09fe088c181841a807333fc0058d210c6627f402b88e905da2d746aa96092c9a34fa01bc00b1a4233fc089824500220114291853d19ba039c04781df0101003e0058d2119fe044c00a8dc7002213043198ca50a16041c01c85bf18ca34ac42685230fba02e43b3812b001e236c6f189770122372c0cc80370d650246347868d0956121a01cc011020e00546e3850b0016348467f8113098218cc652868f0d1a3194695884d0a461f7405c812b19e2003c46d806312ee355424581710e06372a007c011002a371ca1a82cf19fe002c6908ca511ae35c401c891711c2003c1b48dac807333fc348939f1b5900ce2df8032806f041c28584572682586c29d853505de027a019c011002a371c0058d210b8e17246ee87e91b9500466e780111aaa03dc0058d21006657bc67f4033806e374c00a8dc7006602540088d55001634840e38dc30616366c01c8cff0022355465c8dcf09ea03dc00a8dc7001634843198cdf120a24245ae88dd1332259405b800f05320b3c6b8836317d6378a01cc039012a373c0088d5501ee002c690804501f633fc04881c70392370c6ee83170616565c6c48d9b1b960a54253884e8123373c0088d5519fe002c69081130121025667f800b1a42044c0088d5519ba07146e7809181ee564a01cc011007218dc0da4039802a371c01b8dd3006716b46ec40118016348402286330d221a3c01c8d3f0232004465c80330122229c46d943f19fd004667f80151b8e00dc6e981ab1bb2130c21881030016348401c8d3f0232011431986910d1e00d409585f111b62394046896700d616fc0088ddd0b9a18446e584e9033203141e98262802300546e381ab098610c40088da5233a1412035c00b1a4201143198691023200d434785f1012a337409588db12ee02343468cf10b0206ec6ee97312c5e019e291848b1b9500e603580371ba600546e385ad1bb2002c6908cff022605c42618dcf008a18cc348868d01e61fac0958cdd11b603f448e804d052209e4a1b8d89096a140c6f140378016348401b811319fd00de01b8d55048a373c259800b1a420114348868f0072019c69f80a719ba02d44d288a7011e01aa053cdcf006e355401c80671a7e33fc319819d2c9a32e429180a703423762053c0f309661592033ccff09662a5201cc039006e35546e7800b1a42019c66e81d11a7e06846ec863319fe1fac035c19d197100e601b8d551b9e00e467f4067801634842e3806b1bb900e600a8dc70016348402280350226019c6ee80390b7e17240358dcb19ba4d0407685230102023c04a8cb9033a34fa040c6910d1e033201cc00b1a4212cc01c40678016348408984b30b8e2bdc4238dac806f373c259800b1a4203dc67f80371bba171c0e48066806f00d40408cb9006e002caf78d2080cf002c690803993fa019c4784037801634840dd81c5007233744c0941b006e15246e540818016348401a8081014e071466e806b00cd029e0058d21022600d402286330d221a3c112890311ce229c4fe808f00d63372040c633121a00e411240678c66019a035c0151b8e002c69085bf0b9256446e540378d1e1a342e48488802b00dc6e9868b0d1e00543504037802a1a3c345846900d6373c26380811aaa05c4085804d052233fc25884a5006e378c6e5891f0e3e244c6d682551ae102060358dcf0102018e00580631a4102066d68cff002a002c690868f0d1611a43d8943919e212c46e58381071216fc6f191c31b1101ae00a868f0d161afa031c1bd038a072469f8cdd12de377201cc00b1a42011431981c5038e33746e1830b1b3603d40358295062e362201bc00b1a421a3425784ad096212946e98dcf1bc6372c0b8810b0fde1c7c6c48dad0ffe35c200ac97511ca002c690945119fd00460058d21008a1a4434781f303fa34fc66e81190219002e67f800b002a18ec69f80111b8e00e4348868f022a018c0fa8cdd00860254453896b006d018e00580150c7634fc08a80111b8e18cc34694030b7e018c4bc8a2d1b96178c6e9947f0649018e00a80111b8e25b401bc32508d6374a00ac01500c634fc1028ddd040233740088dc7006e374c2578d550c660a6c4b689050a85018e0088dc7006e374c2578d5519fe0a6ca3895ca806f00546aa80111b8e00e4005863302de00dc6488d3f00c637741078cdd008603a404a83a080c705bc0058037192234fc6aa8cff02a2044400a81bb0022371c31980631b961c74291862b01c23372031c6330d16219a01bc015037635540088dc70d1e1a3434585bf0bbe178c6ee8dcb094a0d544bc896912da23544e2846709d200dc69f806319ba08346e18081111a19aa040cdcb0a46149c6438dce80c703a42b440378022371c252868d06aa25a400a8d550402080c66e8dc30a5a522200acd55001600546e9959b10ba34fc6ee81c300b500560058cff0022371c31984af053625b44ba89a711ca17e4ae585bf240e) (ReplayFast.packedGroup 6 0xcb20bbc4210f7505b63f195c4814b0b24052847d064505ae18e91c5063d05a615e82f90e66191a0b0c2af05f9055e1508297214d051e78f8d3b1cda072410440a78436029a09ec4b32c8d04ee20a86a282734bec23d876b242a147c2649484825f53fc0974135a5f200ca099c4d90a4a182c98b412f8da2590c367412d938624f49ec884507250466267852e819304643c589f1084a1bfc19c93c92eb2126c06487bb10b233d48cb889882331f04212952113e208c437e4113822603acb1e41139d7e03c470c410d87e603b2084c7d916e5040e4328cb081fb203432f40e38186038a07cc88717d901d6406807481ef1fdc09c40f5854e1efa079c787148903be06c94e881db111c024844881d30bcc5ce40a381460c72072c5311b91038e32784ec81a721ac09e40cd85c636e2065c6090c160132053c1cb00b5027e1e08c6e80930ce40248443013e029c9db920b1be5029e8ce809f80920424220809f0f8a029c05d882f0492504a05dc71117c5027e221920b125d02465f3857b17d102365e883e916a501d623c85152e9101ae10b847310b10126117806b0886110402482c707ba0ce49ba892f0342461a035c0a70882110c02487c5070201aca7e938500ea0f6c1ec935705fe510c698808d0342015c43c8bb080d718ec048404980ea0e0419880490f8a02bc04f855100d64b5ca01406b80d6110c22090eb02c634c47eb80bb022602348438baf02590126221920b107a08d40c28339066a01d403583810886042422080cd05f6130c3378473125e36a451b93012a12466442e87e10fbe10d48de81a10356191459b81270d061ad422f82390196034c02483b5026a3f32069d0f9108a44c2065c4430882032c8894049809200d422894a70be215fc0bb8c0c819b08d419c810908460e6c41e892f19564662062cc7f113e31f204fc443176a108c402407580ea0e042218441018a016c066809f1f95033609981dd1a620c1c76440c58702110c22080c5237a4d943f08cad16c1031606287c501970cc419c8443019624bc9ba855081970cc4221919d17124d44053c2d30fb21f84211885280eb01ac221807506ce029c9c293751766031620c805a814f110c035807506ce0cc405391990fc246f45c98413016b1f1412d40a787022d8203ac381088601d404fc63b2806486c04f4075888601ac0b1838707021104698805d060e02d474280bb1f4e0a7403a819d1c6607c44a7894d108a211c7f284231fbd01d67c281d700b501ae220838100ea18ec221822f26c6047c1ed9403013e11047a580a71e660a5c062844303ce01d41c0822f015e110431d844326c6047c1ed802b280616fc0358f4b018a34140b6853701963dbc42c816b13b2085c7b685fb135e0234a2940cb8f8a0424298833b0aa1029e1c0807502da042422082a906f2029c7a580c5015e08bca0193630c0a00ac42c8547051d029e1c080750c76110c22082ff07ba08bca01809faa122d8203ac3810882027c0658443014e02d405d80e501de20f403a82511ea501d604f82a900ea05c42398423098612f425180cd053e35b43cf80d31dda181c77c8efb0d3a114437689e1122625b412b846705ae13c470e81ab1e01034e3cf838701c63c947a68f4f0d3a03b43768f5713be03a46d88f072c3e034a077c0e501de3bcc77f80af0846211478240ef8702110404f80cb01c61202076c88d2bda149c2e689692ded03a60f9805a81cb17dc1c08441013e02d405d80cb0886029c17f822f00b6104c0718ef31dda348c1b282d307b22e4a071c38703ba034e1838e72819b3d441c38efc81970aa4221810908823d2c77b815d016a02ec0468f29053a03141de80af129e254c4e489af01963dbc42c8af9046a29cc7b540cb80ea05c423984230986128c7b68f75165a1e7c37640c5908a211c7ba84231edd02ee19894fe816b0aa4221844106ea30cc19c8331238249543b789e5125d029e7a48f5b070e3bd204fc38d013e3ccc1c48ef6813f0e1c1c28eee80af18b402b40958fb20f82048c3db06be4d8a046ccd7118502063e8821080d7552c9b140698e0a2162033c8272ccd018e5bf889f16f9015e85f862d1fd60e2487f4039905a4b5201bc4cb179500ce3b5880d08f653ec97d84d50c9e601428f9233020e132438a804d0c1616d2008c50b0982041c42687dd2a5d003e2ca82aa8017004467f800f1ba600cc01b80631aaa002c65c819d00d634fa005c00f1ba633fc008803700c6355408580390066002c6908113048a011431986910d1e1a34a2885f111b60234047897719ba1ea403380e2807306ec01bc00b1a4233fc089800f1ba600cc35c88e90016348467f801591ba5142007c011006e015c01c8cdd001e00546e38157190d00de02b803919ba00dc6e5800f197200546e380110982002c6908633194a5774b2685630a0e34fc0fe8dd9025e377202bc0110072337408080371b96002c6908cff002a371c26086910d1e1a3429185411bba1734245897f1302249447889fd18a607846aa8dc302e20c5c02697db1b1100e601b8dcb001e32e40058d2119fe044c1228011002a371c02286910d1e1a34073808f115e22a449289790072148c040848b0122121c03181371bc601a46aa827b02e2042c2818d8880731a3c348800b1a4233fc0898245008a003c65c808f1152234c4fb80110016))))) (q (q (q (ReplayFast.packedGroup 6 0x3d747b3849b055e32dc793809389d202da00ac3bb002a252a006c23706f620f408981a1045e05c40ce8175083e10fc0248221012606bc0f4815d04ea20fc7a18f371c520b5431f800d080909d614b82a1214907a68578f551cb2433407882d5052a0cac5e28934835f21e402d81af233a07a4210873f2e82090a0f4c05b0822090c13a8acf03d2031cbd94275920228ac2088243159e155c12a80c507820aa212acc79078209ea0d7c65504a2574400182ec8127044c63681a1045e067402480931fa23eb47de8e3110f20a5446280f105aa016c741842d065609444998fd316ba25bc4b28fce8127044c63681a1045e06740ba84110092088412a8ef11dde38745f98f01118a03c416a887900b6079447d832b0c7e255c49a8933001a024c490896104ee06bc1f64255907a08dc065829108d904c613a8b5907ce2d12089cc6d034208bc0b8819d083e10fc11b8049006e10b42128311062e0c6412a818f0316077c1bd810910d60f5430480cb086a10e414882a704fe347426e8ce305e60fc41fd868905c2148c3cc82430226016c0988fbf1f96017417892828263044c1798c25281e29b40ac813111b623846d8893728420cb472741df885a077a12ac425046e05c401b81a1083e08bc2ae825528de369426184bd051e10d49a24255883e08bc1cb842d05a21a1411b8171006e06840ce843f00920dec30480cb0bde0a9c21a82410aaa0952120c01b05e609020abd0cf1e8a3f1c86a90a702ae0d9c4ca437b82e210fc2bb8bb481eb05c401b837b01ea0a9c337437b82120dea234c68505a21482233c13708c7314444f82a283bf51bc02481de824b1b8c4b7812480a7014c1d6445f8e925cf222ac3390f16109414189d306da47dc3a3818c854b163c8f682a488a319143b14095900602541bb4449904e27ba223c2b70725110e2c584d10dad110616984cb02110f1e1e380ae84db333c1368de888672dfc63b8c2f181110c63228cc686830d0468144238ade118a20dccf726824d221c9c4150baa47721b9c82b0a8e214a152c24f138624f49ec916b07260dcc15284b1198501968ad818f00c9101e024859287cb0fa43a542638fc20fcc2194075846a08dc03a851504c6013212cc079100618043048498842b1c1c12c8d2680db08d411b8577046a01b411b97d104290f860a78153023e0a0ca0942fd85fa0aa21eecc5d1816312a13ccd2f04f10f6e3fd804082ef05dc64d41df961e0742025c1df009502963c5876101490f6696f854110810f4e1c68c38821f08bc22685ed1122085c158810f14e50f1e5d9889d058d0ede0248578818b1f1406243b58f8a2d2a031c7c500c502ee3e280ba875b1f1466d43a18f8a580a048c7c501210e7e3e28a3e84a71f14129439b8f8a522a1c6c7c5152d03e63e280f886f31f1435443758f8a1c421b2c7c523590b863e282e086bf1f141d6435b8f8a172a1acc7c51be50d563e28b3286771f1451b43258f8a573a18ac7c525c10c263e28bfc86071f1442d42ff8f8a4ae217ec7c525b10bee3e28b8e85df1f1463a42ed8f8a320a171c7c518c10b7e3e28bc685af1f145f342c78f8a2ec2155c7c518f90aa63e28c8a85471f14627429f8f8a309a14ec7c518790a6e3e28c5685331f14649427b8f8a328a13cc7c5181d09d63e28b6e84e31f145be425b8f8a2e120b2c86b0b461a5a0afc15f1fbe05647b1415f82be059212bc171006d09563c5842100e21ed2097c80d025d09463e28c8b048b1f143338c4e84871f142a842418f8a15441458b4c847f1cac1e341458302051211ec5af17e1088e3a4873d09ca138cb4d84071a1216941bb41e782de088a0ccc7e12379042e3439715227103ce3c3968d01e60cfc11a97d1021505fe1ff81e682671904099411b8c8a15841ad835904e1025e0c3960080bf20743bf824f0eb21ff434583e5056e0d2c43089d5231e22dc48798232bbe0f3c22a811b0c32025c0bf88f511f248ac4558939047a09d40cc892b138624f49ec839306e61b640b1805f23a5066616e819925c5008e01186cc84630d2c20b83ca84571a343bf8aea825f45c4b66812e844b270c5c0406190c601820eec83d03b907e63c181f884474dfc41785d68423536c58d420daf5e538414484948157060c06d80aa8413100c18a420383ba02ba0fec7c50ed107e615b84d310c253543e5924f144622220fbc41703eb05e467d41f3826e3c0a0f8d1912775077600b81dc83df120c24f8fe683bb1f143b488a317621fdc0ee81ef180e21941a593012a1210b49db8655189e2f6c92a8c7d0d1a07c461e84832f82275c4ee89ff131e162c3878c612222309a0f8c7c50ed24edc4d188a32a122f6c627930103de301c4328bb10fee1d5c3398a1d00c231820f7c7c52f221da20eec7c50ed25e440ee407389a6162c03941dd8f8a07741f1876903cf10b407641dd8f8a228c63a81dd0ed21e644668a0526020cc48cc86c708063de42be892283bb228c3e28bb1180e0d2c37087690aa22df447b83b3276e268a050c65b104e217c050887300c1075e0618403036d075604596b680db4e1c03685b482171324085804c80c30d34209858b2ef617ac2c596be80bf017c03083ba83a31f1449741cb8832105c5e741c98da630ba0e3c4130f55070e5bf80af16a6114c5ad41c19d9e39ec1b48eb2837b355c026419981e2) (ReplayFast.packedGroup 6 0x5ef401683270e6e0b1403d845701ad00b610e808723560a2424980d6802306ec1d68011166a1e5c90b854f0aa601bc144854480232f9400840298672012409f830103a218249d94013a602004c013c33903a1004e29496590ec500460e08be1159258fc8e58226801f081400885ff0b6a11d40074011840a0504008843d29de01c40e84011887a18040878858800b001ca84819f035a001c300822f00920014ba889cb2ca2577456a81d0800b001c300822f0742001c117843f0c0206b41f983ff035208dc0b885ff009a0044009800508060f8c01385e30bca2d3c5b080af0052105c12996b908a900a65d98b7f06ca31fc6048c6305520d2c3fb96b9102e1d2c61f40278bfe01345788b60800b08dc0b880070bfe01341488595033e06a40d68601045e16fc02480050bbe176c01383a10ca600a41ec8f0d1c7a3e2c80b902f206200d40b180f1070e129c03e40298dca074c3298fc51c6a3c047f983d901e2058c08a91fd1fed009e80f8fd103a60e82002c23702e2001c2ff804d033e06a40d68601142a08bc014802d006e00148868027203d00de0cf81ad009243940139016805b3dfc0138f0c805339ac71e802783b60e82002c163006a0a440788027126a237ca1f9451025614448088f8b000a0abc2f185cf1179009e07882910659004e008823702e2001c2ff804d0522067c0d483f3035a180450a843f07c608bc2df80490442004c014802721fe042c8148f711cc643640b183a10a46036408a803501e204ac39d88db11c2178c4bb8937225a0ec419784652252368c993913a805313a4b5c9715059644047b990db1cca04540b180f128825822013c35f06ca02bc12980270efe0a141da4027902a257c44e82e28027004411b8007033e06a41f981ad0c0210fc11780490bbe376cb5c83a10026095c1d1809100ae0d9400dc0f9015d004e3dd8541046629240c44011800e18040e84007846e08bc0098011003651bc02281ad07e6067c218850505a2001c3ed87e71bda09241d28b60800f08bc0088171003601140cf843105a206b4a378803046e0dcc22e85050352013414880130092079c0038567004e108401491011ee6436c732913d166e44bc0788b06805308bc1f98b60804f05c400d946f1006011411b8013045e079c2b38011033e10c416881ad06e6117428283ff07e6009c026804904d627cc01482af16c20222014c1090bde2c6c093843500520acc09180df09b900a63cb8508804f004c01381ad01d9009e0b88049046e006ca378177009a0044009822f008e014c168802713a60c7407a804507e600da013c22f0026006c11b8171009a51bc1f080270022011c02982d1009205dc4018af102ce1174016964d28365cc49a681b7005200941ff803706da13ac0478b1908d2016c38394d90ae20ee40e58364811f2efc5e08be2806f00dc15385211632022664783ac805b084c3cb854d2b5e00b42cd87490b760c7c4f58d62804f08dc0b8801b009a004c1178049004e0224b98827f058a5eea044c049046e004c00d817116760132029c8031b1e0fc498187350429011e0088013045e14140cf80ec8037004430481d10c12101a008c01b002608bc11b817128de01349d2882929021abc5f780ed276e05fc922819f0021006e00d819f008b004c076401b8986004c076822f035a09f2009c42d0019004640183d502ca19148ad94d908b50036006822f00260044bce82d08027003411784310d09004611b81df0196004c00690210092433c7ab8dbf087e43d40ef822f046e05c4044880303ce3f4ca2888e11196215c72d81ab00a610840bb8573086a54840084013846e077c1bd883d001a107c21f822f009205c4047804d10060a441b984310d0a0b440228421019205dca01878b2a421dd4bf197d3041606dc2d68013003603a45a9813108da07cc05a40138f320a44153826902ae08e400984051e72152c85b40139f1a38dc0098fe2808b08bc0068171011e10c41688685046e01340ef837b083e10fc208804900b6014c0d5864f04d609041578045008d014e11b81df06f60eb4117800d02e210c4168868510060dcc20f843f0d62014c69594850a16030c01985bb048608441454053846e077c00686b106f608bc02d8431083e1044023823703be0dec1d6822f05a21a1421f804908d2058402987a50501023e30481de808f312c1d68c85180607d462e4045800611a43228003198e11a2006c00d03bd005621681d0801b044c63681a1045e06740ba843f082208dc0248221107a003400588c7002a3efc7e58faf1dea38cc692805d198a0bc402380f111722bf495688dd129e0e0c1c58117077a0dac50088fd008a023c0f2805a808b38cc078804700ba22f446480b309d21ecc1358799250500560068113034205c40ba843f046e012400a90c91e9238e485580f1052a514421b88e10946232c026880306e6117487784a7094a12ac87890ed21ee126c1578cb70126420200ac049087e044c41e800d18da0bc402290a125e23cfc14b8014808b10fc636800d05e205c40ce81a1022620f411b82a1008a0eec1c48f311c9a253407892c7086e128c0268803055e0dcc85c845d095642d2022c43f033a0684006894b11ba0114a288e24808b252c46e8b5d129e011421f823702e22bf4251804d100651441b9845d1ebe129c25284ab1ec2)) (q (ReplayFast.packedGroup 6 0x10f4035807b075a16fc02f81b106160bac41e885900b2085c03e8c9d00fe01c203ec06b000210f402481b124b60e6420e85bf00be0c2c175883d008e4a64039c0730946022a03dc1430175011e156882d00d60124000843d037206c402f842d24b610741cc8073067a14c407288591bae18940234073a54a510c114855c80e33584ae4828a80df000421e804903620c2c02f806b05d6231c19c883d1cea3b2475b8163052e01bc1c080b080df35fc2df811d107a4a0492d86951daa021c90095132c8e12cc769406b800210f402481b1061606e402f805b085a139c31293ce800301ac19c842d075a0c2c082805f00b610f4024806f055a0b9ca218c9906a234e4298841f061a10943b5937f04da0004273406f861610f4024834f00e201bc039807b06d239d40df8f0880f73ac40df900e80e30d3c16083ef06d205340e28eb080df069404d843d0092192cae495b7141205bc08e841d0c0a0754ba6970080d70ce421683ad0616041402f805b087a012442c82b100de01ac043807d00f60694038407f89664a6203dc1b5290e01ea03ec339087a0b9ca218d39084a00ac4f2922302a901ee1a78c9d1ac225c425980730bfa010c0df8cd3201d01ce1fb901a80d7012421e842d00b6017c082830b10b20ac40378339075a20f4035804d094601a402c8d391b2a0d3c64e897119be241446e8d61253216fc0a9814f073a04446bf8cc900e6420414990aa80e7334c44b8f2680e34b5c054406f90b209b40d281731b1a02a202fc331083e090a02bc3af03222e0c166405387d62de2023c55d0d0a27642f38376801f003c0764045904601ca014c64f027100963538f92803302bcb9d839a8023221c05d973b0049003e2268009887a003c008801903760fcc029804500122d844178047066e0922004c01100520fcc6048011009210f4029926507fe0eb4201800f003206ec022802906520f8c4328c8500c6015c15b94d512b624b416d92e318ee27944008c7f00721a343bc868909f21e5c0048c2880af0d2c1548c8507b6018a029c011004d011e4178081074600e433840458fa600e46754029805210f4024926507e60092014c02906720cea014c029003200440078655087a012419483e3008e02bc9328045056e105ca46895b249e24b451592e30782014c06289e505dd014e12a89e50531011e014840304e100a621e80490052227c932840316f100a615b8019082e00440078655087a012419483e3113e02bc93283ff075a52344ad924f125a28ac97183c1005101161ff83ac805331e44f28c7080330ce400881d107fe016c1f980290032300c2018b79107a0044007865500920ca41f183ad008a31c44f28c79008e1c140c2813b017620bc96d40478a522162022c2b715a630bc97186d31252463c02f95df18f2519c05d401987e60044024889f0b7a0064310860100720eb442c88010da60bbc2018c2f00c500661f9889f0b7a0044007843d07c6100c151806307fe0adc1d680190cea061c14e8393023602ea00cc89f0b7a0d2c03182b70ea60ca417186810e8201143f887fd05de279400c8529018a0de4c04822b006a256ca6a4045913e0a8c171858b00c61d4c40f877b10c200dc17789e5018a1a34b6089ef13f201141158378808b200426a96cd08ee5ba424e86d30be6310201bc68b25c624c43e7402980b60044007804906520f8c1548c8507e6217c604856d08062dfc1ff82b717661fec1a5802918ee10cc97186d30f3624a44968b1b03f6064c8c78a1b18520f3c51c98330c2a318a014cc5113ca31fc0148019185100a6154885f190a19543de864318c619d41e94019826604d434040118022016c009883d087a0ce41989509195a4edc13183ff0032080c13c841300522de46258bad245e49bc3d5402988260a6c12d82df0f5649bca6a4019907a0d62009d19d015d00460088049080100468ce83f3001e19dc2018757087a49541f183ff040602bc13c8c7918720bb45bc8c5d175a205c3f9834b0e95003e9808339003200a421e83e300260fcc20183ff006e00440078307008a02040e88a61105e110430e404582a200ac0909443005a0eb45e680bb03a20c1c07f8049065201145bf82a9190a31443fd8827008e0cd4070830f00d60f4c2ab8b6b16f6014c3a58c6280a7567c1a18d0b14a1011e3fd82b729aa01044ad8637125a5abc0d94045875a10540448047113e01145bc404785460bf4a0b8354808b1fec44f80410d6e18dca3d40378026006421e80490432069c0e8887f0309004e00c8029087a012402d803703b2069c0094037829e054c9f7811f014e561c0e8401980320ce403f808501960742016cc09004b30442de40198672074421e804924ca2164012802d0032547441592da8033012421e80a701c25ea440088550fb6596442c80192f3a36dc352845908e100d62de82a9082a0b5a016c049002205ca012c2d32cb201240148025005a481c0b9402d90b2012421e926530122004b62951c804b012421e9265014e561c024805b087a0764053802902aa00ac01292430662280cc128b6105a20ffca21808880534b5c01340118402003e20183ff009210f4053811d0306061c0d181a7001e4c0419c8335066e00a410e8da7010e00b400894ff19321d041938b350f2214743ea91e902da0062016c21d010e544c2c3879709aa) (q (ReplayFast.packedGroup 6 0xb2008c3390021029605280108363556c008407580ea00420d7c259002106b61a08010814f029c00840f381e600420d4c7130021069e9328010834b188c00840c9819200420d0c7990759067624b801083375d1c0084199850a00420c8c7750021063619f801083131bf40084187a3ee0042029c79900a5060ebd5801082ff1bcc0084177994e00420b9c65d002105c6bf0801082db339c0084167970e00420b2c5150021058e522801082c3103c008415d8f3234b20abcad5002105562f0801082a7497400841518c1a00420a7d7410021053668a80108287143c0084141961e004209ed68b002104e63cc951282675ddc008413189360042097c345002104ae2998010824f5ec400841238e7e0042090d7ad002101e603c8010823f1c8c008411d9106004208dd8270021045ebf18010822b60140084113ace20042088c9930021043e4dc80108217146c0084109a4420042083d72d002104163cc978282075cac0084101aeba004207fd6f9002103eeb5c801081f3123c00840f5a5820042078c955002103be523801081d31f0400840e793160042072d2090021037e90f801081b31bbc00840cd8dea0042065c78b002103163c4801081831e1c00840bd8ece004205dc765002102de3b0801081670ccc00840b18f6e004202bc7bb002100a640181a10a2e001c2ad401180225e4405980290376015c30780110162604c5f182ed0142300a05ac00710a902ce62580b1aa120042011c7e10045023604682d68137026c982404b83c2012a053c3392581027655e81fe81270b940c640538d2a481a008cc8505da4e4c02983810052015c9e492d70022312c0fb8bac80a7014c443808b05d9014e01481bb17c6024c32780570c1e221c342866105da312c1fe813702fa200c601886d07e64ebc2e28bad0f9a014c7f140938052015c330888705da312c1fe8c230b1605f4c158c03275e2eb43fd869880b30d3422440298052016402d40898cf603ba03ec07d01d90166176843b011500a602d82ed0052308c6258059190a08bc04487fb075a0ffc03e805081130bb402b86390b16196496788b5145226d440f814b07c620e45f18093111e1c84081808881271054044d70f1805016617680570052308c31c8c4b0eae30e4189842f015e495432b8c788053015c625860f005231c402c875707ba0224b8e8c028113015c3ab8c3909a60bb43fc868b0b16022442f8313085e02bc92a881918f21e04c2489d723f6459411f89fe80b300a46388c4b045e5c3c601805917c6023e213800e80b3321402b865905da1fe4345858b020610544ac8a25078a0274be28b7880af317402c8057010f602c02d405780ae021c1c0808f18ba01648ad81bb240e312c09b86411baa53240498c0280b3015c053805918ba023c04383810c8a14042c2805b1896300c09b8093882630e40478c4b233210b43e8883103de31e202bc0570125016662e8057015e0bb4b93938880af3174058805700b102c602d970f00b1029e9228c5c80bf06442184059a33a00b464280870702029c58c808f1896016c3338087026e20841a6880318ba165c17684310c8a05d402f822100b211445d685f707ce08c44ac924f2fd626845158b790ba60f04112847f18f24d2463840a7814e020462e40a798ba0c4c053980d005a32140478087082a312c1d683d30c2e2de2053cc5d080601fa047cc5d0b3a023c3008450813b60d43c183d2811f023c049409b8c821674435881126e201941d3409387fa0bb2047c6452e3d022e96b83fc81130bb43aa84ef005231c2043cbe305da4edc6429393084a03b49d98085800a003a040c3ff00ff1914b844071905a200407688550d5e0004038407d8002113a03dc4290e59015e1f9805680e71204007405187fe03b2014c0290067193c8b8825d017a0f5a014d2fb006601444069171055e11ec03980290e7a193c2da8ced0196030428c8ae500f900a6019802880e700cc039805108f61dac67b807e806701448b892fb055e11ec3b584d50c9e00cc03d92150a3e0f5c3c78c990fca0eaa03fc1d110621e34097407d82020c82028c64f22e2097c97d82af08f61dac1eb85b50fca166c02784cb00a2485428f8107013a032c0268ced236a1c0203dc64f063604e2039c80d08f6193c66840718c0a1282037c8650b1607c201ec6f126925aa44ed934129fe00f2035c1750861017e20c9179232a23ec392967a80b34e142cb886b1022532c32283ff000e18bc2ba81990b7606e4aa5818f00ca0f441a9817b2a5e102c1fd8db30d121e5c48580cd01f60d6a023cc450335000619c842d03a2000421e8337066a032c4024043913e318a00dc68d18dd00062158000802b006c15440018672005402f8339107a10f40248001118e06c4185806b023a01642df8047209e3c4c7218ea502c6010c073830520820a5c03792810d2a216482f92012a2a04f482e406f80be10f40248059008e413c0358339085a00041d6834f060a410414b8e4303620c2c75280e700863c4c0b188c7107a0e0420e8143073201cc8e94059800210f402481b100d6047469496a32765011e1828339085a0124000843d075a20b40d8806b00be016c03781cd008e0e0434a89e506622ad495285e90515011e19c842d0092000421e83ad00d606c402f807b00b217dc023807080b3012421683390002) (ReplayFast.packedGroup 6 0x61c2718287081a00c41ae83f10252083c2184025819602ca007c2e305ae0b1c17d82ef0546003c410868b0ffa162ca9284fb06dd007e001864501f60152009c0030caa016c017866902c5003e00182a30caa0d5462682fc8013064c03d40038026073c0888869003e003c02d80032f220024012804b174a2fec0e3894312ae48bc5b8842d0311012e0129791039e0044007805b003e0344025868b0d1a2ffc0808c00809700940019791039e003c02d801f01a22e4c1a483b30b1600243f981110612004440c85bf027a1f3c03d894701de4fac341841101c9009600487f3039e041cbc88003001e016c00f881902222f445ee8b8b02f20f9c1a5858b0cb61ca4395872700dd000e0018009839e0444171800f00b6007cbc881070b7a034416b400386c6003c02d801f0b7e20f40e7811110be1fcc0018abf276e2f74008979107fe0024012813717f61cc45b8834d08260fa491782b700ce3bd4005805d02be3efc7ef895912ba0a545fb80990b8223fc07540038fe6003c02d801f103216fc41e81cf0b16196cbc881070012000c03d87bd25a20234b5f823c803f542400f40479022130464f401f803e20f41518ba30fe6073c0888c4705465e44083800f0012000c5fc8bd900b62db405f807a803f073c08887f7008e54246239791020e003c5fc8bd9179a016c1f3881b0766104c0bc938112b6256492792a7127a25144e68a1f14760dc436081b7049a056403d801f22e21b4c624884b0eaa01dc2c8869e808f073c1518833023500ae02781448007193c0e781110022047c01280ef28f2000a012c3ff039e00446d281410941007e0e780c10022045a007c1cf002208bc00f400987fe073c07940038d06037a000c017004a0084003800300b65fac03e83f300560024025848520ae00042ae820301ba051c41e8d670abe0b4469a4009840600ac00b80250042000c02d860b05a2001c007841100fa00241f997eb000617dc03181a1005a118ca6a8959249e26845158317084a067c0ea83750f42072c3ce9001141e60d499488990e0e319a015c00702de4dfc10186090601009601080030d090086101886b000e000c00b805f0b2e1914218818b00420f7c03e800f001200940ce802a804b001c0078425018e080c2cb8645000610c4010800700fa21ac007841107c6017c1ef834702ea05ec02d81d503da23ec4ab83cb005900861018529000e11341018529000610c40c7818b02ea21ac40181e70b2e017c00b800700b61044212802102ba011c344853f0a72056cb7580cf07aa204c03e83e3034604940eb80072fd6191400b860f0006330430d83fb04de00940d68ec30f420272012c0072fd6000c03181d5004906b647197eb045a24144de863d113e2ecc63f8b7f18121b5463b4021884a080c294886b1006079c001802100b500ae06782472bca0d843cb8689005500860ea8020833b001c0bfc425001d05de96b81c482db137c3368a9882c7313414e4155848a016a09ec85f0b16209c999982a823b19b462640939002587203dc29f012601ec02d822f023a004400f411f845e10bc1ff817e823b01ec02d80930626080a03dc07b0127024c61440a18196100c0988177023a0674a93407b823e2fc409e9509183201ec8ce8107015e03445e9407b9832080c03d80a117a504f60e88c1a823f024cbc88c2881270434049829f018b227c064857a81272fc414f81d9113e031409e80e9172e2f4c60b83e7082a00443c1815516c602f420180a718424b5c60c86632f6a0e4c5348a27056a1cac139898d035a047c065842b01f2024c22f4155882a0a7c3fd83e70eba577c01d861703f2493c31b8c19183628acb91939b00b504f62bd829e818b0a7c44e80af03b22fc414f889f018a2e5c5e983e70ff605b460f868b02622d8c15b95df00760dbc4ac86370b12200c11241318022031409e840302c604c40aa40cd9006191441580cd035e21420ecc29f01c615ea075c0eb03d5075e1398375005a0e540eac46706e9074e2378c6283a304440e7d19d0405043620f810c839b227c138419fa14e433c7e3838906e90536208800e80f30fcc20880ec805f0c54154402b858a092c22f967c804700bc015849d00465af202bc0cd00f214e402b40d18cb605e42c58819069a018409b841327ae250c4cf85d0816702ccbd9404b80960342088c42d023620cc41487d10c8a35640bf8111023620cc3e880c1001e165c00385b9033e0532088d111016e044208ccbf117ea2fe408c8c00829b456cb00873509c601240a64005800a03b20e5c3750f4a1eb20e0d2df02ad05ee32a82d12a8a1992025c17b00963a1c0e68f9881a3070406841c584061dc41fc80bd0196107c26b89ba83830ba464440298c9e030c41a84030c9e030c02483c303ae0afc1618028803b165c9aa818b003906fe0c0812883372dfc2bd827083070e7c1f3839a82ff0044225417b8096073c0f18e7e8163004421280b080eb004403a844482a71dcc061864f1ba235dc28f41398b2e532cbce9601086217740bd40b587fe532c32280b5000e35d2071c3ff016b204400b91bd03061f8496b80b4803b4d7cb9984c10806038c00e8139002102c615e886b01f2032c0a98151017a05fc058941b1336088c4ec819a8373165c22841b5b03a06d20dbc75b239d022e3cc808a836b1e64104402d8f32)))) (q (q (ReplayFast.packedGroup 6 0x562bd800c800b109440693c90eda0cc40b4962701720974027844b000a06ac2db400b8006003400580af002a227463b401580460052015c00303a62fea011c00307fe005c05b80e700da01f200ac003001a002c05787f30af62fa45d9810d18120f9c00a82cf080600cc0fe807b0eb621f402d8b610046256450c924910f60ad41b281510205008e1a483b3103624f44a280f706e20e4411d838e802b000c2bd8bb3021a302405780150386008c02d820300065f0c0e98be90692206c3f98003002204bc63f83e5187e10ac0b340238006302415b83e717d20ecc40d880d0fe64924bcd810512b218dc49e89cd01ee09340d8932d26d1005600180af021a35e40c1857b000604346bc80af0fe6314400a8b7f080600cc03d80212f8a30fcbfa807f18c500860018c5117d2209c604805b16c201840e38c631286255c0359380802b000c057810d1af22fa41d98c51104e30245e682030fe6217c167875d056e005402d802113ae120401581d30b16008c08a8365029a1c6a011c00318a22cd434080228057000c008980d012e30fc26687490e7a00ac1e48411063e09cca7f81950362036463f402b800600444ad96d5020231fa011c00317d20054240805b0fe6217ca3e81d30056162c3de8959279a008a015c00317d2005402d82b7104e1fcc1e4935d082205d410d979d01c2074c61f87bd07ca008e03d817118fd008615b80b70022255c49d83c91476104412680cb01ce04040849171252900560e3926f245d002e00680e3002a064444f800a8037165c010400b8006002c5f48bb30ff6006c62888270046318c015810d18120184be2805a8057000c00d8c510046318c5f48bb306921fec00581910e9e217c4ed8c3f2516011463f40238006006c6288bb30016100c3b68191100200ac03d802f13b630fcb14874518fe120c0868c0907ce008c88d8637093d00be435800b09be346a015cf790015006e0058191003606d400d800b0eda0644086800300f62ecc60480230c6e145a011c00307ce1fec3a7887b14360af401784f3130a02b44db8c3e8037000c5d987fb00161db40c8874f107a318c00d8f7900f613440bb8c0907ce21ec50d802f130a13f4a1d400ba5ae002a00dc00301fa0d92005c00303220dd40c8889f000606445d98b7f18a21fec1a483eb003600ac41586f126921234ae684930f1e53fcb7491eb00f6002c0118093012e0002011c003181201ec6288c6306ca32a43de804100b6120432a841101c25ea401180d68017000c1f9970f248a002c02d813d18c500ae001802b021a3022015c003032231fc5bf801b026a000c15b83bf0ef22ecc1a487fb18a21d3c42f807b0886318c01593f712b22864a6a8a3916c218dca73402b8b12505c010c02108a1006e0018c51104e2ecc1f583490ff606443a7885f187e1df400d872f0e6a1dac01e807b18fe5fd4267868d0906318c0868c09056e557c4f694dd02ea282a00dc003032230fc3be8c51104e2ecc1f583490ff61d3c42f841b18fe1a340868c0907ca0adc631801b29aa0f3c5b08175005628644608a39099a18dcaeb86310b125fca015c93d23c2065450883850da60f3200dc68d12b65ad4888807a802b000c071800d199a31dc5ef8821002a00ac00d805318b200d45ba8131186e160c2c592d7189100d60018c77006a0032029c00318ee00340288b75006b00ec0868bfe8037038c5ef802b002a2ea4006810d10ee00d400d8b7500a3042c050401b8006038c5d48bdf002a00ac086800d18ee2ffc43b80350c6e00441e2924f1456165c00d9175282e31340bd8057013d006e001800d01c62ea45ef802b00a201ec63b810d17fe0f144ad82b7002a21dc01a885f186e03343c1801b2d6901460018015021a003463b8bff10ee00d41f38637002202ec07780f5186e31bc30b813b0f8e312201ac003001a2ffc1f3801118ee316419280ef186e00a40fc8b748057000c63b889f001900560018c7700f210545ff400d85de000c01583ff27920054028807d00e208d411b800d006900560019385002900d625f885900d206f2017c40318a900ae001802b0406017416b82c70552218408685bd006a00bc215805b00c60e34334939b144e288c4c6895729aa07342018f7900f61d44267870f08fe4d2415582f500a5018e001802f0856016c02e810d006a16f4015820305520b5c410877b058e018c138824329aa257c92782e31456223c0aa816d00e1018e001802f0856016c08685bd0056080c16382a90eda100c15e84f305c607dc029c071054500be001802b0406017416382a9005e07343b68403057a099c198939d2c4e1b6c17c822f046a05ac6b5941b091a395a017c003021a00d42de820305ae0aa4410877b29aa493c515888f0caa01cc0dd866904a200bc1c6814922e6014c5cd405d8056080c02e842700562004c0480390001017602e80af1002017e07680853011017600182a9114200ae001805f2e7616f402e82e30552109407f82ab0efe01d421280cb019202bc40a880d2e7602dc008824312be016c0158323030e036c06a828705061024a9b8031009e04fc0df402b901a0b241629537005600c202fc0030322043400a405d8096064402ac003015e49141cf404b901a21ac05b8011084a02940258749057a0b14b00953706b9012e00180cb0b2e1914435837d0646) (q (ReplayFast.packedGroup 6 0xaa41f482b7000a1fe4003834d00020bfc345800d06ca003c1e48959231e28042c58c510266000c00b82030342200c4168b3c801f000c000800b001a0d9431b82a907d20adc00287550ff2001c1a68381077e0bfc345841108262d84240800f18a2162c02c8a01254e2564c1d81750c2a261c460813317661e6c9ec400f81561e5c07096930ada12440c08a2f14ce108c018804d030a2c2a006c00300160aa41f480050ff2001c1a6800105fe1a2c51c979b1432284c02d8a01231e162cc1d863518a1002e0018007069a0efc00082ff000a1a2c2298415104202bc071800b0ff20034121889f0022003cbdb801301de01ec31c814b00764b5c5b6401381c600143fc8803000e0d345cc8b6509760104a6a87df0c6e2e32007ca25144628044ab88b30c260f2a006c00b000e114c05780290045002e001800708a602bc07182c7104210541c0800105fe00140058403005201ec006829d06065edc5138a25131a00fc05083570b161c3c06382a308fe1bac34386bc801b001c22980af001600a403d88032f8a016c009817902fa4e6491e82a30c6e18049b4400b800e114c05780e3058e200c20a8381077e0004002869b04e2090c25d882d001d001e00382d700064f24163800105c60aa4212817f045e012424081f700160a8c155828d0145002e00182a9103a1dfc21293c9058e000417183bf000a1a6c0fb895f0546090c96b82030225001e003800b00062ecc9e48be8801715ec06280e31715001e003800b018a2f6444e82d88017000c003800118a22fa4631800b16fe003404580c8801b000c5f48425000607f41b180050d36044a005c3e7069600143aa82b7049e4b5c05797692c6a10449ae93bb02ea016c240821f2d9d001e00183e7069600143fc800105fe1a2c0038be918c6162c0058b7f056e003401b806f0652006a006c0051026206405788030976104402f400b80060004631858b0012208cb508c7e8013000c20183e706c600140008077143229ac1b28029018607f4013814f02a6048a003c007018a000c1f380050ff200045ee8b53029601ec0148090800f207c0028001018a2f74003858b19c1001e00194d507ce4d7415b881f069600143aa87f900020bfc3458bdd1502162c00e89ef14d6222c30a89e88003000c002800b077e00540068001000e00841b18243004a0adc01782d717d2165c3228803113e0894495895905ba5354056888b003e0022017c00b004a0adc00683bf00420d8c1218005000e165c3228803044a24ac4ac82dd26ba49240568175090206ca012c003001a002c1df8007000200541388b7f0c522db444f8011004a5ed45b285970c8a6034626817b00ae0f045bb40258006003400a8b6d16fe207c000800b077e18a45298a4f16a600841b18243069600143fe88650c1e28945118d490b1a255c2c783c927020aec15c817511561d0c21840218006001c000800d002a002c1df85970c8a038c1218b8b17662e8c1638b47082a111c01283c517320044927980d189a015c515817b1755001e0018001001a005400583bf000e35e41ff80b500ca46f2003c0030002015400583bf001a070c1f48005015e00541a5812d000607741a583e9056e24ac50c82dd14d602b4048801f076601ec27b893e8003000c006801500160efc00280010022032405793c90486001c1a5819b025a25649ae81752c0210c4093822f0391007612782b70eb20d2c50d8a19125a0a9403b40078006000406493c9078d0006101801503720004003808e8037016c240927a801b006c00b801b0806005400880bd26961914040800d07e1006e00e801b000a1a6c0288055084a044a00ec01b0806005400583bf000a1fe400e83e700a202bc01781bb0af6008401980072fd5007600d801d0142000c1e3403380060054218818b0c8a165c20180050d3602a4a79921328f20ea41db402f80fe016a00dc203002a100c03f801a802b5f0c00a402580060682011c89f0141005696b80030c8a002c1df8005015e005441d81970046090c01282a917662dfc3aa834b03ba0adc12780112ed258d420883cf02ea032cb0081c101a50096057857b00b6105c00282c72ed209c2011c00303fa02c200ac003015e047400583bf000a1a6c5b0801517d2008c6bc91f916fe100c0fe8027017a4f0cb13941b06fe0092011c0030016047400a8be9069a30fc00280550eaa0efc5b080af0fea19142ce886b0d361a2c40893710272026c30185ff02ea16ec6c7807b0e9a1184a6885dd099e008c0e183e90082351c10387770f021b4c3668c7e8047005c07c40158af60152005c003001602bc922839a801b000c05e82bd02e5002e08680030b7a302444f8003002a002c5e8800d000a302400880bb01de042c5fa8b5b010e00669cd8a27254e601c07340158006002c5e8800d1812001400a80110032016c5b088030b2e19140508b5b173e4e6c5fa811d189a05ec02b82f680330054008809728fa5f0cc06812702ae195406686d30ab2046200ac003005900360718b928017002c00180188017000cb9d8c090b7a227c0644005801a002c00280c9113e000c005800518ee2004064980900be00e42138000800b000c057801518ee00340828011020231fc40b80b700164f245d9973b18120d2c3f98425000a039c025975916fe059463180f107ca30fa002c4030009) (ReplayFast.packedGroup 4 0x2e001800100120b8c0038c631042016c7bc8b71078a227c927801101de28ac51a8c34801300347bc8003001a100c002800b05521d543fc80010d3601ec1b2800917660f9c43d8a1b0662261400797c5085630fc0898169015a26da007c003000a002c15487550ff200041b2800917660f9c43d8a13231e26c40038381077e016c5b087088013000c005800918a216540068403000a1a6c4088017002209840078235046e01b40268265008e06ac0b0400f801e0032004c003001a001400582a90ff2001c413858b00c200242408bb3001f005c0c6400d8006001400582a90eaa1fe4003834d00020bfc3458b7f056e0fa40068c3f09a6003c6288b350106209c2c587bd0e5212041f287cf29ba01ec0ba8c7f12821df4327812b130e02bc3658bb2801f000c0058b7f000e0e041df8005001e10442098b61090215b4bd397a900262ecc61786d30dee083494e40138006002c1df800707022dfc0078b61082612041ff8017021d003e00185950016003461f84d305520fa415b80050eaa1fe4003834d00020bfc34d868b00820f241b2895b2daa27a463f877d0242066400880bb034a06a405781432ed2180c1fa8bb2801b000c005800707020efc002800d1036209c41280af18a231fc071859527be02245d986d316c24ca2006c0030016))) (q (ReplayFast.packedGroup 3 0x2f5c04a400f8006001c00480c9021a2f440718b93181200340088005005202ec0778b5b00322fd2006c0090902016c21581a68017001c08685bc8013000c003810d005900060008007021a2fea003c0030002001434583bf000e0e040048c6305c600ac3fc80af00162dc415b83e900760f141b7863712b2038c2c48803044a2e92005c00b0002001c1c083bf001200ac05780a100060004004804305c5002e0008009001608bc00697eb16e100360018001000e0e041df8009005602bc00282e30eaa1fe463182ff056e0fa401d83c5113e18dc4ad80110176038c05380ef254e24b45d28c5b186a45ac16e96db2da9) (q (ReplayFast.packedGroup 1 0xc00080af000e0e6a000c00d000a002c3fc80090002001c34d868b107a038c40180c901d204345c98bd1179a003c03d813d17f216544168b110dee) (ReplayFast.packedGroup 0 0x21a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35878 : (runProg 6 (evenMask 217) (s35878,get4 s35878 0) p35878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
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
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h74 h78 h87 h92 h96 h106 h112
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z2974 121),Z7290,(R u1 Z4 1)⟩,⟨Z742,Z3837,Z742,Z742⟩,⟨(R u96 Z1539 96),(R (R Z5567 u48 48) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2271 106),Z6642,(R u106 Z2271 106),(R u106 Z2271 106)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3207 u128 128),(R Z7512 u92 92),(R u68 Z169 68)⟩,⟨Z945,(R (R Z4343 u48 48) u112 112),Z945,Z945⟩,⟨Z1770,(R (R Z5847 u48 48) u112 112),Z1770,Z1770⟩,⟨(R Z2448 u112 112),Z6905,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u68 Z367 68),Z3467,(R Z7702 u92 92),(R u68 Z367 68)⟩,⟨(R u87 Z1157 87),Z4905,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1952,(R Z6130 u74 74),Z1952,Z1952⟩,⟨Z2704,(R Z7049 u74 74),Z2704,Z2704⟩⟩,⟨⟨(R u78 Z626 78),Z3651,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1341,Z5186,Z1341,Z1341⟩,⟨Z2079,Z6390,Z2079,Z2079⟩,⟨(R u53 Z2818 53),Z7173,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z3012 57),(R Z7350 u92 92),(R u65 Z26 65)⟩,⟨Z758,Z3881,Z758,Z758⟩,⟨(R u96 Z1582 96),(R (R Z5688 u48 48) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2320,(R Z6734 u74 74),Z2320,Z2320⟩⟩,⟨⟨(R u65 Z212 65),(R u64 Z3269 64),Z7568,(R u65 Z212 65)⟩,⟨(R u4 Z987 4),(R (R Z4486 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5868,Z1817,Z1817⟩,⟨Z2582,Z6934,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z428 65),Z3501,Z7757,(R u65 Z428 65)⟩,⟨(R u87 Z1178 87),(R (R Z5005 u48 48) u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1976,Z6193,Z1976,Z1976⟩,⟨(R u53 Z2726 53),(R Z7080 u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z682 78),Z3719,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1387,Z5371,Z1387,Z1387⟩,⟨(R u121 Z2125 121),Z6466,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2877 64),Z7199,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨Z88,Z3068,Z7413,Z88⟩,⟨(R u65 Z843 65),Z4107,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1640 96),Z5740,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u106 Z2379 106),(R Z6782 u92 92),(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u78 Z269 78),Z3357,Z7602,(R u78 Z269 78)⟩,⟨(R u117 Z1058 117),(R (R Z4624 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),Z6002,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2639,Z6976,Z2639,Z2639⟩⟩,⟨⟨Z526,Z3570,Z7805,Z526⟩,⟨Z1224,Z5076,Z1224,Z1224⟩,⟨Z2012,Z6254,Z2012,Z2012⟩,⟨(R u117 Z2747 117),(R Z7112 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z708,Z3747,Z708,Z708⟩,⟨Z1448,Z5409,Z1448,Z1448⟩,⟨Z2190,(R Z6526 u92 92),Z2190,Z2190⟩,⟨(R u57 Z2918 57),Z7229,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R u57 (R u53 Z3116 53) 57),Z7450,(R u4 Z153 4)⟩,⟨Z901,Z4258,Z901,Z901⟩,⟨Z1712,(R (R Z5821 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2417,Z6845,Z2417,Z2417⟩⟩,⟨⟨(R u87 Z327 87),Z3417,Z7675,(R u87 Z327 87)⟩,⟨Z1108,(R (R Z4666 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u117 Z1913 117),Z6066,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2677,Z7024,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z557 4),Z3599,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1282,Z5114,Z1282,Z1282⟩,⟨Z2046,Z6333,Z2046,Z2046⟩,⟨(R u117 Z2780 117),(R Z7131 u74 74),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z724,Z3794,Z724,Z724⟩,⟨Z1499,(R (R Z5489 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2223,Z6560,Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z7253,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u106 Z2978 106) 121),Z7301,(R u1 Z11 1)⟩,⟨Z746,Z3854,Z746,Z746⟩,⟨(R u78 Z1543 78),(R (R Z5571 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u106 Z2282 106),Z6658,(R u106 Z2282 106),(R u106 Z2282 106)⟩⟩,⟨⟨(R u68 Z173 68),(R u64 Z3218 64),Z7525,(R u68 Z173 68)⟩,⟨(R u87 Z956 87),Z4352,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1789,(R (R Z5851 u48 48) u112 112),Z1789,Z1789⟩,⟨(R Z2452 u112 112),Z6910,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u68 Z377 68),Z3472,(R Z7721 u92 92),(R u68 Z377 68)⟩,⟨(R u87 Z1162 87),Z4920,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1962,(R Z6142 u74 74),Z1962,Z1962⟩,⟨Z2709,(R Z7058 u74 74),Z2709,Z2709⟩⟩,⟨⟨(R u78 Z631 78),Z3682,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1349,Z5192,Z1349,Z1349⟩,⟨Z2083,Z6409,Z2083,Z2083⟩,⟨(R u117 Z2835 117),Z7182,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z3026 121),Z7366,(R u65 Z30 65)⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z3885,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1586 96),(R (R Z5692 u48 48) u112 112),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2334,(R Z6744 u74 74),Z2334,Z2334⟩⟩,⟨⟨(R u65 Z219 65),Z3319,Z7576,(R u65 Z219 65)⟩,⟨(R u68 Z1002 68),(R (R Z4526 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R Z5958 u74 74),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2600,Z6940,Z2600,Z2600⟩⟩,⟨⟨(R Z461 u14 14),Z3527,Z7772,(R Z461 u14 14)⟩,⟨Z1182,(R (R Z5037 u48 48) u112 112),Z1182,Z1182⟩,⟨Z1984,Z6202,Z1984,Z1984⟩,⟨(R u53 Z2732 53),(R Z7086 u74 74),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3727,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1391 u92 92),(R (R Z5397 u48 48) u112 112),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u106 Z2164 106),Z6484,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2891,Z7209,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3072,Z7430,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z854 65),Z4127,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R Z5796 u48 48) u112 112),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R (R u96 (R Z1655 u92 92) 96) u128 128)⟩,⟨(R u78 Z2383 78),Z6791,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z290,Z3375,(R Z7633 u92 92),Z290⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4646,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1863 68),Z6020,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,(R Z6982 u92 92),Z2649,Z2649⟩⟩,⟨⟨Z535,Z3581,Z7827,Z535⟩,⟨(R u57 Z1239 57),Z5082,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2021,Z6282,Z2021,Z2021⟩,⟨(R u117 Z2751 117),(R (R Z7118 u74 74) u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z712,Z3763,Z712,Z712⟩,⟨Z1469,Z5415,Z1469,Z1469⟩,⟨Z2198,Z6538,Z2198,Z2198⟩,⟨(R u57 Z2926 57),Z7236,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R u121 (R u117 Z3142 117) 121),Z7462,(R u4 Z157 4)⟩,⟨Z911,(R (R Z4287 u48 48) u112 112),Z911,Z911⟩,⟨(R Z1736 u42 42),Z5831,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2421,Z6871,Z2421,Z2421⟩⟩,⟨⟨(R u4 Z339 4),Z3424,Z7685,(R u4 Z339 4)⟩,⟨Z1115,(R (R Z4672 u48 48) u112 112),Z1115,Z1115⟩,⟨Z1924,Z6082,Z1924,Z1924⟩,⟨Z2690,Z7034,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z564 4),Z3620,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1302,Z5143,Z1302,Z1302⟩,⟨(R Z2054 u48 48),Z6342,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 Z2784 117),(R Z7137 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z729,Z3800,Z729,Z729⟩,⟨Z1509,(R (R Z5493 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2233,Z6578,Z2233,Z2233⟩,⟨(R u121 Z2942 121),Z7259,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 (R u106 Z2982 106) 121),Z7316,(R u1 Z15 1)⟩,⟨Z750,Z3868,Z750,Z750⟩,⟨Z1553,Z5583,Z1553,Z1553⟩,⟨Z2299,Z6702,Z2299,Z2299⟩⟩,⟨⟨(R u1 Z180 1),Z3256,Z7536,(R u1 Z180 1)⟩,⟨Z970,(R (R Z4394 u48 48) u112 112),Z970,Z970⟩,⟨Z1802,Z5856,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6915,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z387,Z3488,(R Z7730 u92 92),Z387⟩,⟨(R u87 Z1166 87),Z4951,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1966,(R Z6158 u74 74),Z1966,Z1966⟩,⟨Z2715,(R (R Z7071 u74 74) u92 92),Z2715,Z2715⟩⟩,⟨⟨(R u78 Z635 78),Z3688,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1364,Z5329,Z1364,Z1364⟩,⟨(R u57 Z2100 57),Z6422,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7188,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z3036 121),Z7384,(R u65 Z34 65)⟩,⟨(R u96 Z790 96),Z4052,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u87 Z1593 87),(R (R Z5718 u48 48) u112 112),(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2345,(R Z6753 u92 92),Z2345,Z2345⟩⟩,⟨⟨(R Z249 u14 14),Z3327,(R Z7586 u92 92),(R Z249 u14 14)⟩,⟨(R u68 Z1015 68),Z4544,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z5974,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2607,Z6949,Z2607,Z2607⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3534,Z7780,(R (R Z466 u14 14) u42 42)⟩,⟨(R u96 (R u87 Z1210 87) 96),(R (R Z5041 u48 48) u112 112),(R u96 (R u87 Z1210 87) 96),(R u96 (R u87 Z1210 87) 96)⟩,⟨Z2001,Z6224,Z2001,Z2001⟩,⟨(R u117 Z2738 117),(R Z7097 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z3733,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1397,(R (R Z5401 u48 48) u112 112),Z1397,Z1397⟩,⟨(R u106 Z2176 106),(R Z6496 u92 92),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2904,Z7219,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3099 u128 128),(R Z7438 u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z885,(R (R Z4162 u48 48) u112 112),Z885,Z885⟩,⟨(R u1 Z1663 1),(R (R Z5801 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6823,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩⟩,⟨⟨(R Z306 u23 23),Z3382,(R Z7641 u92 92),(R Z306 u23 23)⟩,⟨Z1087,(R (R Z4656 u48 48) u112 112),Z1087,Z1087⟩,⟨(R u53 Z1879 53),Z6038,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2665,(R Z6990 u92 92),Z2665,Z2665⟩⟩,⟨⟨Z543,Z3586,Z543,Z543⟩,⟨(R u121 Z1268 121),Z5087,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2026,Z6302,Z2026,Z2026⟩,⟨(R u53 Z2756 53),(R (R Z7122 u74 74) u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z716,Z3782,Z716,Z716⟩,⟨Z1473,(R (R Z5424 u48 48) u112 112),Z1473,Z1473⟩,⟨Z2212,Z6546,Z2212,Z2212⟩,⟨(R u121 Z2930 121),(R Z7244 u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u64 Z3169 64),Z7476,(R u68 Z161 68)⟩,⟨Z916,Z4294,Z916,Z916⟩,⟨Z1744,(R (R Z5839 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2440,(R Z6889 u74 74),Z2440,Z2440⟩⟩,⟨⟨(R u4 Z346 4),Z3430,(R Z7691 u92 92),(R u4 Z346 4)⟩,⟨Z1122,Z4695,Z1122,Z1122⟩,⟨Z1935,(R Z6102 u74 74),Z1935,Z1935⟩,⟨Z2694,(R Z7041 u74 74),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z590 68),Z3637,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1311,(R (R Z5165 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2059,Z6361,Z2059,Z2059⟩,⟨(R u117 Z2788 117),(R Z7141 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z733,Z3806,Z733,Z733⟩,⟨(R u96 Z1528 96),(R (R Z5525 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2239,Z6602,Z2239,Z2239⟩,⟨Z2946,Z7269,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3002 57),Z7341,(R u65 Z22 65)⟩,⟨Z754,Z3876,Z754,Z754⟩,⟨Z1572,(R (R Z5673 u48 48) u112 112),Z1572,Z1572⟩,⟨Z2313,Z6721,Z2313,Z2313⟩⟩,⟨⟨(R u65 Z202 65),(R Z3261 u128 128),Z7554,(R u65 Z202 65)⟩,⟨(R u4 Z980 4),Z4407,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,Z5861,Z1813,Z1813⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6923,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3495,Z7745,(R u1 Z398 1)⟩,⟨(R u87 Z1173 87),Z4975,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z1972,Z6178,Z1972,Z1972⟩,⟨(R u53 Z2721 53),(R Z7076 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z641,Z3692,Z641,Z641⟩,⟨Z1379,(R (R Z5366 u48 48) u112 112),Z1379,Z1379⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6450 u92 92),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2859,Z7193,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 Z3040 121),(R Z7400 u92 92),(R u4 (R u1 Z39 1) 4)⟩,⟨Z811,Z4092,Z811,Z811⟩,⟨Z1598,(R (R Z5734 u48 48) u112 112),Z1598,Z1598⟩,⟨Z2356,(R Z6768 u92 92),Z2356,Z2356⟩⟩,⟨⟨(R u78 Z262 78),Z3351,Z7595,(R u78 Z262 78)⟩,⟨(R u53 Z1041 53),Z4598,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),Z5989,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z6962,Z2613,Z2613⟩⟩,⟨⟨Z514,Z3550,Z7791,Z514⟩,⟨(R u96 (R u87 Z1217 87) 96),Z5050,(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2008,Z6242,Z2008,Z2008⟩,⟨(R u117 Z2742 117),(R Z7104 u74 74),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z3739,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨Z1418,Z5405,Z1418,Z1418⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z6510 u92 92),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R Z2909 u128 128),Z7223,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z3103 u92 92) u128 128),(R Z7442 u92 92),(R u4 Z146 4)⟩,⟨Z894,Z4175,Z894,Z894⟩,⟨(R u65 Z1692 65),(R (R Z5817 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,(R Z6835 u92 92),Z2413,Z2413⟩⟩,⟨⟨(R u87 Z317 87),Z3390,Z7656,(R u87 Z317 87)⟩,⟨Z1098,(R (R Z4661 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u117 Z1905 117),Z6054,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2669,Z7003,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z548 4),Z3593,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1276 121),Z5106,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2030,Z6318,Z2030,Z2030⟩,⟨(R u53 Z2760 53),(R (R Z7126 u74 74) u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z720,Z3787,Z720,Z720⟩,⟨Z1495,(R (R Z5474 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2219,Z6553,Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z7249,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R u64 Z3174 64),Z7491,(R u68 Z165 68)⟩,⟨(R Z940 u23 23),Z4312,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u106 Z1752 106),(R (R Z5843 u48 48) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2444,(R Z6895 u74 74),Z2444,Z2444⟩⟩,⟨⟨(R u4 Z353 4),Z3447,(R Z7698 u92 92),(R u4 Z353 4)⟩,⟨Z1126,Z4708,Z1126,Z1126⟩,⟨Z1944,(R Z6118 u74 74),Z1944,Z1944⟩,⟨Z2699,(R Z7045 u74 74),Z2699,Z2699⟩⟩,⟨⟨Z615,Z3644,Z615,Z615⟩,⟨(R (R Z1337 u74 74) u92 92),(R (R Z5174 u48 48) u112 112),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨Z2068,Z6370,Z2068,Z2068⟩,⟨(R u53 Z2807 53),(R Z7155 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z738,Z3828,Z738,Z738⟩,⟨(R u78 Z1534 78),(R (R Z5552 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6618,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z2951 57),Z7280,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u106 Z2975 106) 121),Z7295,(R u1 Z8 1)⟩,⟨Z743,Z3839,Z743,Z743⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5568 u48 48) u112 112),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u106 Z2272 106),Z6644,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨(R u68 Z170 68),(R Z3208 u128 128),(R Z7513 u92 92),(R u68 Z170 68)⟩,⟨(R u87 Z948 87),(R (R Z4344 u48 48) u112 112),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1782,(R (R Z5848 u48 48) u112 112),Z1782,Z1782⟩,⟨(R Z2449 u112 112),(R Z6906 u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u68 Z371 68),Z3469,(R Z7703 u92 92),(R u68 Z371 68)⟩,⟨(R u87 Z1158 87),Z4907,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1954,(R Z6132 u74 74),Z1954,Z1954⟩,⟨Z2705,(R Z7050 u74 74),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z627 78),Z3671,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1343,Z5187,Z1343,Z1343⟩,⟨(R Z2080 u112 112),Z6394,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u53 Z2820 53),Z7176,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z3013 57),(R Z7351 u92 92),(R u65 Z27 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z3882,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 Z1583 96),(R (R Z5689 u48 48) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2321,(R Z6736 u74 74),Z2321,Z2321⟩⟩,⟨⟨(R u65 Z213 65),(R u64 Z3275 64),Z7572,(R u65 Z213 65)⟩,⟨(R u4 Z989 4),(R (R Z4488 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5871,Z1818,Z1818⟩,⟨Z2585,(R Z6935 u92 92),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z430 65),Z3503,Z7760,(R u65 Z430 65)⟩,⟨(R u87 Z1179 87),(R (R Z5022 u48 48) u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1977,Z6194,Z1977,Z1977⟩,⟨(R u53 Z2728 53),(R Z7083 u74 74),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3722,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1388 u92 92),(R (R Z5383 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u121 Z2126 121),Z6470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,Z7200,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3069 64),Z7417,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z845 65),Z4108,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1646 96),Z5741,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u106 Z2380 106),Z6783,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u78 Z274 78),Z3359,Z7603,(R u78 Z274 78)⟩,⟨(R u117 Z1059 117),Z4635,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),Z6006,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2645,Z6978,Z2645,Z2645⟩⟩,⟨⟨Z529,Z3574,Z7806,Z529⟩,⟨(R u96 Z1226 96),Z5077,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2014,Z6262,Z2014,Z2014⟩,⟨(R u117 Z2748 117),(R Z7114 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z709,Z3749,Z709,Z709⟩,⟨Z1458,Z5411,Z1458,Z1458⟩,⟨Z2194,Z6533,Z2194,Z2194⟩,⟨(R u57 Z2919 57),Z7232,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R u57 (R u53 Z3122 53) 57),Z7455,(R u4 Z154 4)⟩,⟨Z903,Z4268,Z903,Z903⟩,⟨Z1724,(R (R Z5822 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2418,Z6852,Z2418,Z2418⟩⟩,⟨⟨Z329,Z3418,Z7676,Z329⟩,⟨Z1110,(R (R Z4668 u48 48) u112 112),Z1110,Z1110⟩,⟨(R u117 Z1914 117),Z6070,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2678,Z7025,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z560 4),Z3606,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1288,(R (R Z5131 u48 48) u112 112),Z1288,Z1288⟩,⟨(R Z2051 u48 48),Z6334,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 Z2781 117),(R Z7132 u74 74),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z725,Z3795,Z725,Z725⟩,⟨Z1500,(R (R Z5490 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2224,Z6561,Z2224,Z2224⟩,⟨(R u121 Z2939 121),Z7254,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2979 121),Z7304,(R u1 Z12 1)⟩,⟨Z747,Z3860,Z747,Z747⟩,⟨Z1544,Z5572,Z1544,Z1544⟩,⟨(R u106 Z2284 106),Z6662,(R u106 Z2284 106),(R u106 Z2284 106)⟩⟩,⟨⟨(R u68 Z174 68),(R u64 Z3220 64),Z7526,(R u68 Z174 68)⟩,⟨Z958,Z4355,Z958,Z958⟩,⟨Z1791,(R (R Z5852 u48 48) u112 112),Z1791,Z1791⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6911,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3473,(R Z7724 u92 92),(R u68 Z378 68)⟩,⟨(R u87 Z1163 87),Z4938,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1963,(R Z6146 u74 74),Z1963,Z1963⟩,⟨Z2710,(R Z7062 u74 74),Z2710,Z2710⟩⟩,⟨⟨(R u78 Z632 78),Z3683,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1350,(R (R Z5320 u48 48) u112 112),Z1350,Z1350⟩,⟨(R u57 Z2095 57),Z6410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7184,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3027 121),Z7367,(R u65 Z31 65)⟩,⟨(R (R Z783 u32 32) u48 48),Z3886,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u96 (R u87 Z1587 87) 96),Z5702,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,⟨Z2336,(R Z6745 u74 74),Z2336,Z2336⟩⟩,⟨⟨Z225,Z3321,(R Z7578 u92 92),Z225⟩,⟨(R u68 Z1006 68),(R (R Z4528 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z5962,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2601,Z6943,Z2601,Z2601⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3530,Z7776,(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5038 u48 48) u112 112),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z1986,Z6206,Z1986,Z1986⟩,⟨(R u53 Z2735 53),(R Z7089 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z693 78),Z3729,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1392 u92 92),(R (R Z5398 u48 48) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 Z2167 106),Z6486,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2895,Z7212,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3076,Z7431,(R u68 (R u65 Z115 65) 68)⟩,⟨Z859,Z4128,Z859,Z859⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5798 u48 48) u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u78 Z2384 78),Z6803,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R Z302 u23 23),Z3376,(R Z7637 u92 92),(R Z302 u23 23)⟩,⟨(R u117 Z1067 117),(R (R Z4650 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),Z6022,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,(R Z6983 u92 92),Z2659,Z2659⟩⟩,⟨⟨Z538,Z3582,Z7837,Z538⟩,⟨(R u57 Z1242 57),Z5083,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2022,Z6286,Z2022,Z2022⟩,⟨(R u117 Z2752 117),(R (R Z7119 u74 74) u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z713,Z3775,Z713,Z713⟩,⟨Z1470,Z5416,Z1470,Z1470⟩,⟨Z2202,Z6541,Z2202,Z2202⟩,⟨(R u57 Z2927 57),(R Z7238 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u121 (R u117 Z3148 117) 121),Z7466,(R u4 Z158 4)⟩,⟨Z913,(R (R Z4288 u48 48) u112 112),Z913,Z913⟩,⟨(R Z1737 u42 42),Z5836,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2426 u48 48),Z6878,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨(R u4 Z340 4),Z3425,(R Z7688 u92 92),(R u4 Z340 4)⟩,⟨Z1116,Z4674,Z1116,Z1116⟩,⟨Z1929,Z6090,Z1929,Z1929⟩,⟨Z2691,(R Z7038 u74 74),Z2691,Z2691⟩⟩,⟨⟨(R u4 Z566 4),Z3632,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1304,Z5146,Z1304,Z1304⟩,⟨(R Z2055 u48 48),Z6350,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2785 117),(R Z7138 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z730,Z3801,Z730,Z730⟩,⟨Z1518,Z5494,Z1518,Z1518⟩,⟨Z2236,Z6590,Z2236,Z2236⟩,⟨(R u121 Z2943 121),Z7261,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2999,Z7334,(R u1 Z18 1)⟩,⟨Z751,Z3873,Z751,Z751⟩,⟨Z1565,Z5585,Z1565,Z1565⟩,⟨Z2302,Z6716,Z2302,Z2302⟩⟩,⟨⟨(R u1 Z181 1),(R Z3258 u128 128),Z7537,(R u1 Z181 1)⟩,⟨(R u4 Z973 4),(R (R Z4396 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z5858,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6917,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3489,Z7733,(R u1 Z389 1)⟩,⟨(R u87 Z1167 87),(R (R Z4959 u48 48) u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1968,(R Z6162 u74 74),Z1968,Z1968⟩,⟨Z2716,(R Z7072 u74 74),Z2716,Z2716⟩⟩,⟨⟨Z637,Z3689,Z637,Z637⟩,⟨Z1365,(R (R Z5333 u48 48) u112 112),Z1365,Z1365⟩,⟨(R u57 Z2102 57),Z6426,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2846 117),Z7190,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 Z3037 121),Z7386,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z792 96),Z4060,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u87 Z1594 87),Z5719,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2346,Z6754,Z2346,Z2346⟩⟩,⟨⟨(R Z250 u14 14),Z3331,Z7588,(R Z250 u14 14)⟩,⟨(R Z1018 u92 92),Z4548,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u4 Z1836 4),Z5978,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2608,Z6956,Z2608,Z2608⟩⟩,⟨⟨Z493,Z3546,Z7784,Z493⟩,⟨(R u87 Z1212 87),Z5042,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2003,Z6226,Z2003,Z2003⟩,⟨(R u117 Z2739 117),(R Z7098 u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z3735,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨Z1398,(R (R Z5402 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u106 Z2183 106),(R Z6498 u92 92),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2906 u128 128),Z7220,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z3100 u92 92) u128 128),(R Z7439 u92 92),(R u4 Z143 4)⟩,⟨Z887,(R (R Z4163 u48 48) u112 112),Z887,Z887⟩,⟨(R u1 Z1674 1),Z5804,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u78 Z2394 78),Z6826,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R Z307 u23 23),Z3384,Z7646,(R Z307 u23 23)⟩,⟨Z1088,(R (R Z4657 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z6042,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2666,Z6995,Z2666,Z2666⟩⟩,⟨⟨Z544,Z3587,Z544,Z544⟩,⟨(R u121 Z1270 121),(R (R Z5095 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2027,(R Z6306 u92 92),Z2027,Z2027⟩,⟨(R u53 Z2757 53),(R (R Z7123 u74 74) u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z717,Z3783,Z717,Z717⟩,⟨Z1476,(R (R Z5447 u48 48) u112 112),Z1476,Z1476⟩,⟨Z2214,Z6549,Z2214,Z2214⟩,⟨(R u121 Z2931 121),(R Z7245 u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u64 Z3170 64),Z7477,(R u68 Z162 68)⟩,⟨Z917,Z4299,Z917,Z917⟩,⟨(R u106 Z1746 106),(R (R Z5840 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2441,(R (R Z6890 u74 74) u92 92),Z2441,Z2441⟩⟩,⟨⟨(R u4 Z347 4),Z3441,(R Z7692 u92 92),(R u4 Z347 4)⟩,⟨Z1123,Z4696,Z1123,Z1123⟩,⟨Z1937,(R Z6106 u74 74),Z1937,Z1937⟩,⟨Z2696,(R (R Z7042 u74 74) u92 92),Z2696,Z2696⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z3639,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨Z1313,Z5170,Z1313,Z1313⟩,⟨Z2060,Z6362,Z2060,Z2060⟩,⟨(R u117 Z2789 117),(R Z7142 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z735,Z3808,Z735,Z735⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5530,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2240,Z6606,Z2240,Z2240⟩,⟨(R u57 Z2947 57),Z7274,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3003 57),(R Z7343 u92 92),(R u65 Z23 65)⟩,⟨Z755,Z3877,Z755,Z755⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R Z5680 u48 48) u112 112),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2316,Z6725,Z2316,Z2316⟩⟩,⟨⟨(R u65 Z206 65),Z3263,Z7555,(R u65 Z206 65)⟩,⟨(R u4 Z982 4),Z4408,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,Z5865,Z1814,Z1814⟩,⟨Z2560,Z6926,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z405 1),Z3496,Z7748,(R u1 Z405 1)⟩,⟨(R u87 Z1174 87),Z4977,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1973,Z6182,Z1973,Z1973⟩,⟨(R u53 Z2722 53),(R Z7077 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z651,Z3694,Z651,Z651⟩,⟨Z1381,Z5367,Z1381,Z1381⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6453,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u64 Z2864 64),Z7194,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 Z3041 121),Z7401,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u1 Z814 1),(R (R Z4094 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u87 Z1599 87),(R (R Z5735 u48 48) u112 112),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6770,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3352,Z7598,(R u78 Z263 78)⟩,⟨(R u53 Z1043 53),Z4616,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1851 68),Z5990,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2623,Z6964,Z2623,Z2623⟩⟩,⟨⟨Z515,Z3564,Z7792,Z515⟩,⟨(R u96 Z1219 96),Z5053,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2009,Z6246,Z2009,Z2009⟩,⟨(R u117 Z2743 117),(R Z7105 u74 74),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z705,Z3741,Z705,Z705⟩,⟨(R Z1419 u32 32),Z5406,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6514 u92 92),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R Z2910 u128 128),Z7224,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z3104 u92 92) u128 128),Z7444,(R u4 Z147 4)⟩,⟨Z895,Z4176,Z895,Z895⟩,⟨(R u65 Z1698 65),(R (R Z5818 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2414,(R Z6836 u92 92),Z2414,Z2414⟩⟩,⟨⟨(R u87 Z321 87),Z3412,Z7657,(R u87 Z321 87)⟩,⟨Z1100,(R (R Z4662 u48 48) u112 112),Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R Z6058 u92 92),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2670,Z7006,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z551 4),Z3594,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1277 121),(R (R Z5108 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2033,Z6322,Z2033,Z2033⟩,⟨(R u53 Z2761 53),(R Z7128 u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z721,Z3789,Z721,Z721⟩,⟨Z1496,Z5479,Z1496,Z1496⟩,⟨Z2220,Z6554,Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z7250,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3183,(R Z7501 u92 92),(R u68 Z166 68)⟩,⟨Z941,Z4328,Z941,Z941⟩,⟨(R u106 Z1755 106),(R (R Z5844 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2445,(R Z6898 u74 74),Z2445,Z2445⟩⟩,⟨⟨(R u68 Z361 68),Z3462,(R Z7699 u92 92),(R u68 Z361 68)⟩,⟨Z1127,Z4716,Z1127,Z1127⟩,⟨Z1948,(R Z6122 u74 74),Z1948,Z1948⟩,⟨Z2700,(R Z7046 u74 74),Z2700,Z2700⟩⟩,⟨⟨Z618,Z3645,Z618,Z618⟩,⟨(R (R Z1338 u74 74) u92 92),(R (R Z5175 u48 48) u112 112),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2072,Z6374,Z2072,Z2072⟩,⟨(R u53 Z2808 53),(R Z7160 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z739,Z3830,Z739,Z739⟩,⟨(R u78 Z1536 78),(R (R Z5559 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2267 u48 48),Z6622,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u57 Z2953 57),Z7281,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2976 121),Z7297,(R u1 Z9 1)⟩,⟨Z744,Z3840,Z744,Z744⟩,⟨(R u96 Z1541 96),(R (R Z5569 u48 48) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2276,Z6646,Z2276,Z2276⟩⟩,⟨⟨(R u68 Z171 68),Z3209,(R Z7516 u92 92),(R u68 Z171 68)⟩,⟨(R u87 Z950 87),Z4346,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1787,(R (R Z5849 u48 48) u112 112),Z1787,Z1787⟩,⟨(R Z2450 u112 112),Z6907,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z372 68),Z3470,(R Z7712 u92 92),(R u68 Z372 68)⟩,⟨(R u87 Z1160 87),(R (R Z4914 u48 48) u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1957,(R Z6136 u74 74),Z1957,Z1957⟩,⟨Z2706,(R Z7051 u74 74),Z2706,Z2706⟩⟩,⟨⟨(R u78 Z628 78),Z3675,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1346,Z5188,Z1346,Z1346⟩,⟨(R Z2081 u112 112),Z6402,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u117 Z2833 117),Z7178,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u57 Z3014 57),Z7362,(R u65 Z28 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z3883,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R (R Z5690 u48 48) u112 112),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨Z2325,(R Z6738 u74 74),Z2325,Z2325⟩⟩,⟨⟨(R u65 Z214 65),(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7574,(R u65 Z214 65)⟩,⟨(R u4 Z990 4),Z4520,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),Z5914,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,Z6936,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z431 65),Z3505,Z7763,(R u65 Z431 65)⟩,⟨(R u87 Z1180 87),(R (R Z5029 u48 48) u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1981,Z6195,Z1981,Z1981⟩,⟨(R u53 Z2729 53),(R (R Z7084 u74 74) u92 92),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3725,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1389 u92 92),(R (R Z5390 u48 48) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u121 Z2128 121),Z6478,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2879 64),(R Z7204 u92 92),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u64 Z3070 64),Z7421,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z849 65),Z4116,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R Z1653 u92 92) 96),Z5745,(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6785,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩⟩,⟨⟨Z277,Z3372,Z7620,Z277⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4636,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1860 68),Z6014,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2647,Z6979,Z2647,Z2647⟩⟩,⟨⟨Z531,Z3575,Z7812,Z531⟩,⟨(R u96 Z1228 96),Z5079,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2016,Z6266,Z2016,Z2016⟩,⟨(R u117 Z2749 117),(R Z7115 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z710,Z3753,Z710,Z710⟩,⟨Z1459,Z5412,Z1459,Z1459⟩,⟨Z2195,Z6534,Z2195,Z2195⟩,⟨(R u57 Z2920 57),Z7234,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u57 (R u53 Z3123 53) 57),Z7458,(R u4 Z155 4)⟩,⟨Z905,Z4272,Z905,Z905⟩,⟨(R Z1734 u42 42),Z5823,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2419,Z6853,Z2419,Z2419⟩⟩,⟨⟨Z334,Z3420,Z7682,Z334⟩,⟨Z1113,(R (R Z4670 u48 48) u112 112),Z1113,Z1113⟩,⟨(R u117 Z1917 117),Z6074,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2683,Z7031,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z561 4),Z3609,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1299,(R (R Z5141 u48 48) u112 112),Z1299,Z1299⟩,⟨(R Z2052 u48 48),Z6338,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2782 117),(R Z7134 u74 74),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z726,Z3797,Z726,Z726⟩,⟨Z1505,(R (R Z5491 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2225,Z6562,Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z7255,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u121 (R u106 Z2980 106) 121),Z7305,(R u1 Z13 1)⟩,⟨Z748,Z3861,Z748,Z748⟩,⟨(R u78 Z1545 78),Z5576,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2293 u112 112),Z6666,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨Z175,(R u64 Z3221 64),Z7528,Z175⟩,⟨(R u87 Z961 87),Z4356,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1797,Z5854,Z1797,Z1797⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6913,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z3475,(R Z7727 u92 92),(R u68 Z379 68)⟩,⟨(R u87 Z1164 87),(R (R Z4945 u48 48) u112 112),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z1964,(R Z6150 u74 74),Z1964,Z1964⟩,⟨Z2713,(R Z7064 u74 74),Z2713,Z2713⟩⟩,⟨⟨(R u78 Z633 78),Z3684,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1358,Z5322,Z1358,Z1358⟩,⟨(R u57 Z2097 57),Z6414,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2843 117),Z7185,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3028 121),Z7368,(R u65 Z32 65)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z3891,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z5703,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2342,Z6749,Z2342,Z2342⟩⟩,⟨⟨Z228,Z3323,(R Z7582 u92 92),Z228⟩,⟨(R u68 Z1008 68),Z4539,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5966,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,Z6944,Z2602,Z2602⟩⟩,⟨⟨(R Z464 u42 42),Z3531,Z7778,(R Z464 u42 42)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5039 u48 48) u112 112),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z1995,Z6210,Z1995,Z1995⟩,⟨(R u53 Z2736 53),(R Z7093 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3730,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1393,(R (R Z5399 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u106 Z2173 106),(R Z6493 u92 92),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2897,(R Z7216 u92 92),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3086,Z7432,(R u68 (R u65 Z116 65) 68)⟩,⟨Z864,Z4134,Z864,Z864⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5799 u48 48) u112 112),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u106 Z2391 106),Z6808,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨Z303,Z3378,(R Z7639 u92 92),Z303⟩,⟨(R u117 Z1069 117),(R (R Z4652 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R Z6030 u74 74),Z1871,Z1871⟩,⟨Z2660,(R Z6986 u92 92),Z2660,Z2660⟩⟩,⟨⟨Z540,Z3583,Z7840,Z540⟩,⟨(R u57 Z1248 57),Z5084,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2024,Z6294,Z2024,Z2024⟩,⟨Z2753,(R (R Z7120 u74 74) u92 92),Z2753,Z2753⟩⟩,⟨⟨Z714,Z3778,Z714,Z714⟩,⟨Z1471,Z5417,Z1471,Z1471⟩,⟨Z2207,Z6542,Z2207,Z2207⟩,⟨(R u57 Z2928 57),(R Z7239 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u121 (R u117 Z3149 117) 121),Z7468,(R u68 Z159 68)⟩,⟨Z914,Z4290,Z914,Z914⟩,⟨(R Z1738 u42 42),Z5837,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2438,(R Z6884 u74 74),Z2438,Z2438⟩⟩,⟨⟨(R u4 Z341 4),Z3427,(R Z7689 u92 92),(R u4 Z341 4)⟩,⟨Z1119,Z4686,Z1119,Z1119⟩,⟨Z1931,Z6092,Z1931,Z1931⟩,⟨Z2692,(R Z7039 u74 74),Z2692,Z2692⟩⟩,⟨⟨(R u68 Z577 68),Z3633,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1305,(R (R Z5158 u48 48) u112 112),Z1305,Z1305⟩,⟨(R Z2056 u48 48),Z6354,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2786 117),(R Z7139 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z731,Z3803,Z731,Z731⟩,⟨(R (R Z1524 u14 14) u32 32),Z5496,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2237,Z6592,Z2237,Z2237⟩,⟨(R u121 Z2944 121),Z7262,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z3000 57),Z7337,(R u65 Z20 65)⟩,⟨Z752,Z3874,Z752,Z752⟩,⟨Z1566,Z5586,Z1566,Z1566⟩,⟨Z2304,Z6717,Z2304,Z2304⟩⟩,⟨⟨(R u1 Z186 1),(R Z3259 u128 128),Z7546,(R u1 Z186 1)⟩,⟨(R u4 Z976 4),Z4398,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,Z5859,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6920,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3491,Z7737,(R u1 Z392 1)⟩,⟨(R u87 Z1169 87),Z4960,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1969,Z6170,Z1969,Z1969⟩,⟨Z2717,(R Z7074 u74 74),Z2717,Z2717⟩⟩,⟨⟨Z638,Z3690,Z638,Z638⟩,⟨Z1367,Z5339,Z1367,Z1367⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6438,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7191 u92 92),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 Z3038 121),Z7392,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4080,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u87 Z1596 87),(R (R Z5725 u48 48) u112 112),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2347,Z6760,Z2347,Z2347⟩⟩,⟨⟨(R Z253 u14 14),Z3337,Z7590,(R Z253 u14 14)⟩,⟨Z1023,(R (R Z4594 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z5982,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2610,Z6957,Z2610,Z2610⟩⟩,⟨⟨Z499,Z3547,Z7785,Z499⟩,⟨(R u96 (R u87 Z1213 87) 96),Z5044,(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2004,Z6234,Z2004,Z2004⟩,⟨(R u117 Z2740 117),(R Z7101 u74 74),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z3737,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨Z1404,Z5403,Z1404,Z1404⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6502 u92 92),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R Z2907 u128 128),Z7221,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z3101 u92 92) u128 128),(R Z7440 u92 92),(R u4 Z144 4)⟩,⟨Z888,(R (R Z4164 u48 48) u112 112),Z888,Z888⟩,⟨(R u1 Z1677 1),Z5811,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2401,Z6827,Z2401,Z2401⟩⟩,⟨⟨(R u87 Z315 87),Z3385,Z7649,(R u87 Z315 87)⟩,⟨Z1090,(R (R Z4658 u48 48) u112 112),Z1090,Z1090⟩,⟨(R u117 Z1900 117),Z6046,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2667,Z6996,Z2667,Z2667⟩⟩,⟨⟨Z545,Z3589,Z545,Z545⟩,⟨(R u121 Z1271 121),Z5100,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2028,Z6309,Z2028,Z2028⟩,⟨(R u53 Z2758 53),(R (R Z7124 u74 74) u92 92),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z718,Z3784,Z718,Z718⟩,⟨Z1481,Z5449,Z1481,Z1481⟩,⟨Z2215,Z6550,Z2215,Z2215⟩,⟨(R u121 Z2932 121),(R Z7246 u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R u64 Z3171 64),Z7484,(R u68 Z163 68)⟩,⟨Z921,Z4308,Z921,Z921⟩,⟨(R u106 Z1749 106),(R (R Z5841 u48 48) u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2442,(R Z6891 u74 74),Z2442,Z2442⟩⟩,⟨⟨(R u4 Z351 4),Z3445,(R Z7694 u92 92),(R u4 Z351 4)⟩,⟨Z1124,Z4704,Z1124,Z1124⟩,⟨Z1939,(R Z6110 u74 74),Z1939,Z1939⟩,⟨Z2697,(R Z7043 u74 74),Z2697,Z2697⟩⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,⟨(R (R Z1335 u74 74) u92 92),(R (R Z5172 u48 48) u112 112),(R (R Z1335 u74 74) u92 92),(R (R Z1335 u74 74) u92 92)⟩,⟨Z2062,Z6364,Z2062,Z2062⟩,⟨Z2805,(R Z7143 u74 74),Z2805,Z2805⟩⟩,⟨⟨Z736,Z3809,Z736,Z736⟩,⟨(R u96 Z1530 96),(R (R Z5535 u48 48) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2241,Z6610,Z2241,Z2241⟩,⟨(R u57 Z2948 57),Z7275,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u57 Z3010 57),(R Z7344 u92 92),(R u65 Z24 65)⟩,⟨Z756,Z3878,Z756,Z756⟩,⟨(R u96 Z1580 96),Z5685,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2318,(R Z6731 u74 74),Z2318,Z2318⟩⟩,⟨⟨(R u65 Z207 65),(R u64 Z3265 64),Z7561,(R u65 Z207 65)⟩,⟨(R u4 Z984 4),Z4412,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5866,Z1815,Z1815⟩,⟨Z2576,Z6928,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z424 65),Z3498,Z7751,(R u65 Z424 65)⟩,⟨(R u87 Z1176 87),(R (R Z4995 u48 48) u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1974,Z6186,Z1974,Z1974⟩,⟨(R u53 Z2724 53),(R Z7078 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3696,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1384,Z5368,Z1384,Z1384⟩,⟨(R u121 Z2121 121),Z6454,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2868 64),Z7196,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3052,Z7408,(R u68 (R u65 Z64 65) 68)⟩,⟨Z833,(R (R Z4096 u48 48) u112 112),Z833,Z833⟩,⟨(R u96 Z1634 96),(R (R Z5736 u48 48) u112 112),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6775,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩⟩,⟨⟨Z264,Z3353,Z7599,Z264⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4622 u48 48) u112 112),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1853 68),Z5994,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2634,Z6969,Z2634,Z2634⟩⟩,⟨⟨Z517,Z3566,Z7794,Z517⟩,⟨(R u96 Z1222 96),Z5055,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2010,(R Z6250 u92 92),Z2010,Z2010⟩,⟨(R u117 Z2744 117),(R (R Z7107 u74 74) u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z706,Z3743,Z706,Z706⟩,⟨(R Z1420 u32 32),Z5407,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z6522 u92 92),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R Z2911 u128 128),(R Z7227 u92 92),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3105,Z7447,(R u4 Z151 4)⟩,⟨Z897,Z4184,Z897,Z897⟩,⟨(R u65 Z1700 65),(R (R Z5819 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2415,(R Z6837 u92 92),Z2415,Z2415⟩⟩,⟨⟨Z322,Z3413,Z7661,Z322⟩,⟨Z1101,(R (R Z4663 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u117 Z1909 117),Z6061,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2671,Z7007,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z554 4),Z3595,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1279 121),Z5109,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2040,Z6326,Z2040,Z2040⟩,⟨(R u53 Z2762 53),(R Z7129 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z722,Z3791,Z722,Z722⟩,⟨Z1497,(R (R Z5481 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2221,Z6557,Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z7251,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z3205 u128 128),Z7502,(R u68 Z167 68)⟩,⟨(R Z942 u23 23),Z4338,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1761,(R (R Z5845 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2446,Z6901,Z2446,Z2446⟩⟩,⟨⟨(R u68 Z365 68),Z3463,(R Z7700 u92 92),(R u68 Z365 68)⟩,⟨Z1128,Z4719,Z1128,Z1128⟩,⟨Z1949,(R (R Z6126 u74 74) u92 92),Z1949,Z1949⟩,⟨Z2701,(R Z7047 u74 74),Z2701,Z2701⟩⟩,⟨⟨Z619,Z3647,Z619,Z619⟩,⟨(R Z1339 u74 74),(R (R Z5176 u48 48) u112 112),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R Z2077 u112 112),Z6378,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u53 Z2809 53),(R Z7161 u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z740,Z3833,Z740,Z740⟩,⟨(R u96 Z1537 96),Z5564,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6630,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u57 Z2955 57),Z7287,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z2977 121),Z7298,(R u1 Z10 1)⟩,⟨Z745,Z3841,Z745,Z745⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5570 u48 48) u112 112),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2278,Z6654,Z2278,Z2278⟩⟩,⟨⟨(R u68 Z172 68),Z3211,Z7522,(R u68 Z172 68)⟩,⟨(R u87 Z954 87),Z4350,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1788,(R (R Z5850 u48 48) u112 112),Z1788,Z1788⟩,⟨(R Z2451 u112 112),Z6908,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u68 Z373 68),Z3471,(R Z7720 u92 92),(R u68 Z373 68)⟩,⟨(R u87 Z1161 87),Z4919,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1961,(R Z6138 u74 74),Z1961,Z1961⟩,⟨Z2707,(R (R Z7057 u74 74) u92 92),Z2707,Z2707⟩⟩,⟨⟨(R u78 Z629 78),Z3677,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1347,Z5191,Z1347,Z1347⟩,⟨(R Z2082 u112 112),(R Z6406 u92 92),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u117 Z2834 117),Z7179,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z3015 57),Z7364,(R u65 Z29 65)⟩,⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z3884,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1585 96),(R (R Z5691 u48 48) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2330,(R Z6742 u74 74),Z2330,Z2330⟩⟩,⟨⟨(R u65 Z218 65),Z3317,Z7575,(R u65 Z218 65)⟩,⟨(R u68 Z999 68),Z4524,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5954,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2599,Z6937,Z2599,Z2599⟩⟩,⟨⟨(R Z436 u74 74),Z3506,Z7766,(R Z436 u74 74)⟩,⟨(R u87 Z1181 87),(R (R Z5036 u48 48) u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1982,Z6196,Z1982,Z1982⟩,⟨(R u53 Z2731 53),(R Z7085 u74 74),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3726,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1390 u92 92),Z5396,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2163 106),Z6482,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2882,Z7205,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u64 Z3071 64),Z7428,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z851 65),Z4126,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z5789 u48 48) u112 112),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨Z2382,Z6787,Z2382,Z2382⟩⟩,⟨⟨Z281,Z3373,Z7628,Z281⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4644,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1862 68),Z6018,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2648,Z6980,Z2648,Z2648⟩⟩,⟨⟨Z532,Z3579,Z7821,Z532⟩,⟨Z1235,(R (R Z5081 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2018,Z6270,Z2018,Z2018⟩,⟨(R u117 Z2750 117),(R Z7116 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z711,Z3756,Z711,Z711⟩,⟨Z1464,Z5413,Z1464,Z1464⟩,⟨Z2196,Z6537,Z2196,Z2196⟩,⟨(R u57 Z2922 57),Z7235,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u121 (R u117 Z3136 117) 121),Z7459,(R u4 Z156 4)⟩,⟨Z908,(R (R Z4286 u48 48) u112 112),Z908,Z908⟩,⟨Z1735,Z5827,Z1735,Z1735⟩,⟨Z2420,Z6860,Z2420,Z2420⟩⟩,⟨⟨(R u4 Z335 4),Z3422,Z7683,(R u4 Z335 4)⟩,⟨Z1114,(R (R Z4671 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1919,Z6078,Z1919,Z1919⟩,⟨Z2689,Z7032,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z563 4),Z3613,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1300,Z5142,Z1300,Z1300⟩,⟨Z2053,Z6340,Z2053,Z2053⟩,⟨(R u117 Z2783 117),(R Z7135 u74 74),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z728,Z3799,Z728,Z728⟩,⟨Z1507,(R (R Z5492 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2228,Z6570,Z2228,Z2228⟩,⟨(R u121 Z2941 121),Z7258,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u121 Z2981 121),Z7310,(R u1 Z14 1)⟩,⟨Z749,Z3866,Z749,Z749⟩,⟨(R u78 Z1546 78),Z5582,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2295,Z6682,Z2295,Z2295⟩⟩,⟨⟨(R u1 Z176 1),Z3237,Z7535,(R u1 Z176 1)⟩,⟨Z967,Z4366,Z967,Z967⟩,⟨Z1799,Z5855,Z1799,Z1799⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6914,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z384,Z3477,(R Z7728 u92 92),Z384⟩,⟨(R u87 Z1165 87),Z4950,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z1965,(R Z6154 u74 74),Z1965,Z1965⟩,⟨Z2714,(R Z7068 u74 74),Z2714,Z2714⟩⟩,⟨⟨(R u78 Z634 78),Z3686,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1363,Z5325,Z1363,Z1363⟩,⟨(R u57 Z2099 57),Z6418,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2844 117),Z7186,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3029 121),Z7379,(R u65 Z33 65)⟩,⟨(R u96 (R u78 Z787 78) 96),Z3959,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 Z1589 96),Z5705,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2344,Z6752,Z2344,Z2344⟩⟩,⟨⟨Z244,Z3325,(R Z7584 u92 92),Z244⟩,⟨(R u68 Z1012 68),Z4540,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5970,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2605,Z6947,Z2605,Z2605⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3533,Z7779,(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1208 u32 32),(R (R Z5040 u48 48) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1998,Z6222,Z1998,Z1998⟩,⟨(R u117 Z2737 117),(R (R Z7096 u74 74) u92 92),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3732,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1396,(R (R Z5400 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u106 Z2174 106),(R Z6494 u92 92),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2901,Z7217,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3092,(R Z7434 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨Z882,(R (R Z4161 u48 48) u112 112),Z882,Z882⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R Z5800 u48 48) u112 112),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6819,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩⟩,⟨⟨(R Z304 u23 23),Z3380,(R Z7640 u92 92),(R Z304 u23 23)⟩,⟨Z1076,(R (R Z4654 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u53 Z1874 53),Z6034,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2661,(R Z6989 u92 92),Z2661,Z2661⟩⟩,⟨⟨Z541,Z3585,Z7846,Z541⟩,⟨(R u121 Z1265 121),Z5086,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2025,Z6298,Z2025,Z2025⟩,⟨(R u53 Z2755 53),(R (R Z7121 u74 74) u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z715,Z3780,Z715,Z715⟩,⟨Z1472,Z5419,Z1472,Z1472⟩,⟨Z2210,Z6545,Z2210,Z2210⟩,⟨(R u57 Z2929 57),(R Z7242 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3158,Z7471,(R u68 Z160 68)⟩,⟨Z915,Z4292,Z915,Z915⟩,⟨(R u106 Z1743 106),(R (R Z5838 u48 48) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2439,(R Z6886 u74 74),Z2439,Z2439⟩⟩,⟨⟨(R u4 Z345 4),Z3428,(R Z7690 u92 92),(R u4 Z345 4)⟩,⟨Z1121,Z4688,Z1121,Z1121⟩,⟨Z1933,Z6094,Z1933,Z1933⟩,⟨Z2693,(R Z7040 u74 74),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z581 68),Z3635,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1310,Z5163,Z1310,Z1310⟩,⟨Z2057,(R Z6358 u92 92),Z2057,Z2057⟩,⟨(R u117 Z2787 117),(R Z7140 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z732,Z3805,Z732,Z732⟩,⟨(R u96 Z1527 96),Z5500,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2238,Z6594,Z2238,Z2238⟩,⟨(R u121 Z2945 121),Z7263,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3001 57),Z7339,(R u65 Z21 65)⟩,⟨Z753,Z3875,Z753,Z753⟩,⟨Z1569,(R (R Z5656 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2310,Z6719,Z2310,Z2310⟩⟩,⟨⟨(R u1 Z193 1),(R Z3260 u128 128),Z7549,(R u1 Z193 1)⟩,⟨(R u4 Z978 4),Z4400,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,Z5860,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6922,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3493,Z7739,(R u1 Z396 1)⟩,⟨(R u87 Z1172 87),(R (R Z4972 u48 48) u112 112),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1971,Z6174,Z1971,Z1971⟩,⟨Z2718,(R Z7075 u74 74),Z2718,Z2718⟩⟩,⟨⟨Z640,Z3691,Z640,Z640⟩,⟨Z1378,(R (R Z5356 u48 48) u112 112),Z1378,Z1378⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6442,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7192,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 Z3039 121),Z7393,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 (R u78 Z798 78) 96),Z4088,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u87 Z1597 87),(R (R Z5732 u48 48) u112 112),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2348,Z6761,Z2348,Z2348⟩⟩,⟨⟨(R Z254 u14 14),Z3341,Z7594,(R Z254 u14 14)⟩,⟨(R u53 Z1032 53),(R (R Z4596 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R Z5986 u92 92),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2611,Z6961,Z2611,Z2611⟩⟩,⟨⟨Z512,Z3548,Z7789,Z512⟩,⟨(R u96 (R u87 Z1216 87) 96),Z5046,(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2007,Z6238,Z2007,Z2007⟩,⟨(R u117 Z2741 117),(R Z7103 u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z3738,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R Z1415 u32 32),Z5404,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z6506 u92 92),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨Z2908,Z7222,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z3102 u92 92),(R Z7441 u92 92),(R u4 Z145 4)⟩,⟨Z890,Z4167,Z890,Z890⟩,⟨(R u65 Z1689 65),Z5812,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2412,(R Z6829 u92 92),Z2412,Z2412⟩⟩,⟨⟨Z316,Z3388,Z7650,Z316⟩,⟨Z1093,(R (R Z4660 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u117 Z1903 117),Z6050,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,Z6998,Z2668,Z2668⟩⟩,⟨⟨Z546,Z3591,Z546,Z546⟩,⟨(R u121 Z1274 121),Z5104,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2029,Z6310,Z2029,Z2029⟩,⟨(R u53 Z2759 53),(R (R Z7125 u74 74) u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z719,Z3786,Z719,Z719⟩,⟨Z1485,(R (R Z5457 u48 48) u112 112),Z1485,Z1485⟩,⟨Z2216,Z6552,Z2216,Z2216⟩,⟨(R u121 Z2933 121),Z7248,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R u64 Z3172 64),Z7486,(R u68 Z164 68)⟩,⟨(R Z938 u23 23),Z4310,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1750,(R (R Z5842 u48 48) u112 112),Z1750,Z1750⟩,⟨Z2443,(R Z6892 u74 74),Z2443,Z2443⟩⟩,⟨⟨(R u4 Z352 4),Z3446,(R Z7695 u92 92),(R u4 Z352 4)⟩,⟨Z1125,Z4706,Z1125,Z1125⟩,⟨Z1942,(R Z6114 u74 74),Z1942,Z1942⟩,⟨Z2698,(R Z7044 u74 74),Z2698,Z2698⟩⟩,⟨⟨Z613,Z3642,Z613,Z613⟩,⟨(R Z1336 u92 92),(R (R Z5173 u48 48) u112 112),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2066,Z6366,Z2066,Z2066⟩,⟨Z2806,(R Z7152 u74 74),Z2806,Z2806⟩⟩,⟨⟨Z737,Z3823,Z737,Z737⟩,⟨(R u78 Z1532 78),Z5536,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2242,Z6614,Z2242,Z2242⟩,⟨(R u57 Z2950 57),Z7279,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3011 57),(R Z7349 u92 92),(R u65 Z25 65)⟩,⟨Z757,Z3879,Z757,Z757⟩,⟨(R u96 (R u87 Z1581 87) 96),(R (R Z5687 u48 48) u112 112),(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨Z2319,(R Z6733 u74 74),Z2319,Z2319⟩⟩,⟨⟨(R u65 Z208 65),(R u64 Z3266 64),(R Z7567 u92 92),(R u65 Z208 65)⟩,⟨(R u4 Z986 4),Z4416,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z5867,Z1816,Z1816⟩,⟨Z2581,Z6929,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z427 65),Z3500,Z7756,(R u65 Z427 65)⟩,⟨(R u87 Z1177 87),Z5000,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1975,(R Z6190 u92 92),Z1975,Z1975⟩,⟨(R u53 Z2725 53),(R Z7079 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3718,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1386,Z5370,Z1386,Z1386⟩,⟨(R u121 Z2123 121),Z6462,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z2876 64),Z7198,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3057 64),(R Z7412 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z840 65),Z4100,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1635 96),(R (R Z5737 u48 48) u112 112),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6781,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3355,Z7601,(R u78 Z268 78)⟩,⟨(R u117 Z1056 117),(R (R Z4623 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),Z5998,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2635,Z6972,Z2635,Z2635⟩⟩,⟨⟨Z525,Z3568,Z7801,Z525⟩,⟨(R u96 Z1223 96),Z5056,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2011,Z6253,Z2011,Z2011⟩,⟨(R u117 Z2745 117),(R Z7108 u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z707,Z3746,Z707,Z707⟩,⟨Z1447,Z5408,Z1447,Z1447⟩,⟨Z2189,(R Z6524 u92 92),Z2189,Z2189⟩,⟨(R u57 Z2917 57),Z7228,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u57 (R u53 Z3110 53) 57),Z7448,(R u4 Z152 4)⟩,⟨Z899,Z4254,Z899,Z899⟩,⟨Z1706,(R (R Z5820 u48 48) u112 112),Z1706,Z1706⟩,⟨Z2416,Z6839,Z2416,Z2416⟩⟩,⟨⟨(R u87 Z323 87),Z3415,Z7667,(R u87 Z323 87)⟩,⟨Z1103,(R (R Z4664 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u117 Z1911 117),Z6062,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2672,Z7020,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z555 4),Z3596,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1280 121),Z5113,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,Z6330,Z2042,Z2042⟩,⟨(R u53 Z2763 53),(R Z7130 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z723,Z3793,Z723,Z723⟩,⟨Z1498,(R (R Z5488 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2222,Z6558,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z7252,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3206 u128 128),Z7509,(R u68 Z168 68)⟩,⟨(R u87 Z944 87),(R (R Z4342 u48 48) u112 112),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1765,(R (R Z5846 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2447,Z6902,Z2447,Z2447⟩⟩,⟨⟨(R u68 Z366 68),Z3465,(R Z7701 u92 92),(R u68 Z366 68)⟩,⟨(R u87 Z1156 87),Z4724,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1951,(R Z6129 u74 74),Z1951,Z1951⟩,⟨Z2703,(R Z7048 u74 74),Z2703,Z2703⟩⟩,⟨⟨(R Z621 u14 14),Z3649,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1340 u74 74) u92 92),(R (R Z5177 u48 48) u112 112),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨(R Z2078 u112 112),Z6386,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u53 Z2817 53),(R Z7167 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z741,Z3835,Z741,Z741⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5566 u48 48) u112 112),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R u106 Z2270 106),Z6634,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2973 121),Z7288,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35878 ok35878)
