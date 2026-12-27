import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s39337 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16980549861) (lf 6789140497428692369440) (lf 90119)) (node (lf 34636696870935) (lf 1035930177937129530) (lf 34636696870935) (lf 34636696870935)) (node (lf 3825639465) (lf 927843783457488954) (lf 3825639465) (lf 3825639465)) (node (lf 48934106488855) (lf 1022435875957178438) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1646761) (lf 3293453) (lf 8117396144929766834212) (lf 1646761)) (node (lf 125905692565667) (lf 774706002963824670) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228358177) (lf 1135026966689955918) (lf 4228358177) (lf 4228358177)) (node (lf 6376087631) (lf 8191291194421656813580) (lf 6376087631) (lf 6376087631))) (node (node (lf 11879456909) (lf 3195205) (lf 8117423179721670639676) (lf 11879456909)) (node (lf 33538124849165) (lf 7527082324569524437036) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466157489772093574) (lf 1022425976460066828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108474179749) (lf 7305793436785970806798) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14563877013) (lf 3449251) (lf 14563877013) (lf 14563877013)) (node (lf 11879702673) (lf 139649654358062) (lf 11879702673) (lf 11879702673)) (node (lf 8707854107422429315212) (lf 1022425977802244128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 8191048005539336503318) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 1597575) (lf 136905775456473) (lf 8191147090228696973344) (lf 1597575)) (node (lf 122606352326811) (lf 1026933973798649934) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178115550791936065562) (lf 1117010367815008314) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061571270) (lf 6493893502061884063756) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 1155085) (lf 3277079) (lf 8560262117887677497380) (lf 1155085)) (node (lf 10847144907794660253702) (lf 1135006072747491358) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 466977) (lf 136354743484500) (lf 466977) (lf 466977)) (node (lf 140202699579551) (lf 7231799294908138962958) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 12013756563) (lf 3408207) (lf 8117450202418946539582) (lf 12013756563)) (node (lf 103915460010125) (lf 918828887621337132) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012103) (lf 1022431474152505358) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288199) (lf 6789122476433113088020) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14698111123) (lf 1035914784774340638) (lf 14698111123) (lf 14698111123)) (node (lf 29140480991253) (lf 1144016572013559860) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858267791) (lf 1022438072698765348) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958119) (lf 8117360108436166410262) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1613957) (lf 2089211) (lf 7305766425083811184672) (lf 1613957)) (node (lf 122608365592719) (lf 1035945571099918422) (lf 122608365592719) (lf 122608365592719)) (node (lf 4094124077) (lf 139654621249594) (lf 4094124077) (lf 4094124077)) (node (lf 136354006106264) (lf 7010483400919983849484) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 43433863553039) (lf 3309861) (lf 7969840213335401267248) (lf 43433863553039)) (node (lf 7046832169) (lf 1117004868377739294) (lf 7046832169) (lf 7046832169)) (node (lf 55531042054213) (lf 1135032465053483098) (lf 55531042054213) (lf 55531042054213)) (node (lf 778273) (lf 6789122473134578204686) (lf 778273) (lf 778273))) (node (node (lf 10256524826167014998022) (lf 3277145) (lf 8560262135479863541828) (lf 10256524826167014998022)) (node (lf 91277957943850287122169870) (lf 8043744281021662281772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893198019) (lf 1022435872601735188) (lf 13893198019) (lf 13893198019)) (node (lf 128108608659625) (lf 8117306064141126238228) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14832328853) (lf 138550008913964) (lf 14832328853) (lf 14832328853)) (node (lf 134702591025317) (lf 981883680853753908) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 1022425978875985968) (lf 1712209) (lf 1712209)) (node (lf 130857723298000) (lf 8191291199919214952470) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 598057) (lf 3162371) (lf 8117540257918819696672) (lf 598057)) (node (lf 11208532131) (lf 138553767010404) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 1135026966555738188) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 6936768482219049484300) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1187857) (lf 3309873) (lf 7969840217733447778360) (lf 1187857)) (node (lf 3959808043) (lf 1135024764445442078) (lf 3959808043) (lf 3959808043)) (node (lf 56630151012419) (lf 139654890045542) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892579) (lf 6789194530728616263694) (lf 1892579) (lf 1892579))) (node (node (lf 1677910037) (lf 3506533) (lf 1677910037) (lf 1677910037)) (node (lf 8781505959783715651750) (lf 1135006073821233198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939107644646129676) (lf 1044959918186889238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133264657432618) (lf 7674728321559367811092) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 990895282853200020) (lf 136351522529332) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12416508055) (lf 1117018063993864244) (lf 12416508055) (lf 12416508055)) (node (lf 14430134467) (lf 882808889312575548) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 6936768489915630878746) (lf 2023635) (lf 2023635))))) (node (node (node (node (lf 286731) (lf 2023543) (lf 7969732118148251156512) (lf 286731)) (node (lf 52231030431771) (lf 138550948454458) (lf 52231030431771) (lf 52231030431771)) (node (lf 16711622837) (lf 1117005969768431674) (lf 16711622837) (lf 16711622837)) (node (lf 119311441748167) (lf 1022435876628267088) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 5033271307) (lf 3244303) (lf 7969840206738331500580) (lf 5033271307)) (node (lf 125906229502117) (lf 1135001674700914718) (lf 125906229502117) (lf 125906229502117)) (node (lf 516153) (lf 138555109785678) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 5534689832924518449166) (lf 6375989279) (lf 6375989279))) (node (node (lf 14027202705) (lf 3162439) (lf 7674737350748855124028) (lf 14027202705)) (node (lf 97318390292645) (lf 1116991675177533484) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416071) (lf 1022439170599796748) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 8560172033800502018062) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466419) (lf 1144034163797213230) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 1130524463487221792) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072813) (lf 6936696430122569564182) (lf 2072813) (lf 2072813)))) (node (node (node (lf 1335443) (lf 136905641238713) (lf 7674674284960909033504) (lf 1335443)) (node (lf 105014166282383) (lf 138552290631758) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559963) (lf 8486484160886587736122) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076798002144061472918) (lf 6051198665889813790732) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 81000834017446539126980612) (lf 3195163) (lf 8117360117232259432486) (lf 81000834017446539126980612)) (node (lf 15503515811) (lf 837756397747126302) (lf 15503515811) (lf 15503515811)) (node (lf 5033730115) (lf 17047683156) (lf 5033730115) (lf 5033730115)) (node (lf 1144036915530088606) (lf 8117243010447808053262) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 46732801122323) (lf 3178833) (lf 7969930293024530235454) (lf 46732801122323)) (node (lf 6936768500368374268044) (lf 1117004869317263404) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564335817) (lf 1044959917650018318) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 7674566191972782178324) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 102815008776339) (lf 138549069406238) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 8043699249423435006004) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609439695047) (lf 1022420480646676518) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718439) (lf 7010609507207108591638) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 319495) (lf 1139548161054703836) (lf 8191210140623480274976) (lf 319495)) (node (lf 8191210140627843104910) (lf 138552827502678) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685107381) (lf 963882476215369804) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357961242) (lf 8117288045344570212364) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 81605370651179753903570950) (lf 3260711) (lf 7231979457584931782704) (lf 81605370651179753903570950)) (node (lf 12416524455) (lf 8043708244528061857822) (lf 12416524455) (lf 12416524455)) (node (lf 97926681115941660810297348) (lf 1144040763819868250) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 761937) (lf 7305631307199385174030) (lf 761937) (lf 761937))) (node (node (lf 10256777031044682629126) (lf 3440987) (lf 8117540284307098763344) (lf 10256777031044682629126)) (node (lf 97318524510351) (lf 8486484153190006341676) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698504331) (lf 1022401787874983958) (lf 14698504331) (lf 14698504331)) (node (lf 16712016101) (lf 8117360107336654782484) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805747853) (lf 1026916381478387758) (lf 10805747853) (lf 10805747853)) (node (lf 6936804533563976614036) (lf 139650057011252) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027448525) (lf 1130525564072607792) (lf 14027448525) (lf 14027448525)) (node (lf 130857454665904) (lf 8191345243114743496726) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 1253511) (lf 3547567) (lf 8560280130087163756576) (lf 1253511)) (node (lf 12013854883) (lf 138553901228134) (lf 12013854883) (lf 12013854883)) (node (lf 12819325087) (lf 1144039663368699980) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 8560117989505461846028) (lf 1810525) (lf 1810525))) (node (node (lf 5435957263) (lf 3309881) (lf 7674728341350577111096) (lf 5435957263)) (node (lf 12550774955) (lf 1144034162723471390) (lf 12550774955) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 1022399588180606988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930430971941) (lf 8191147080333092323342) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 2214797333) (lf 3359083) (lf 2214797333) (lf 2214797333)) (node (lf 1450033) (lf 837765193840148526) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 1130504671874973722) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 7969885233938512265236) (lf 1941707) (lf 1941707))) (node (node (lf 1302559) (lf 139650057412660) (lf 1302559) (lf 1302559)) (node (lf 12819259543) (lf 138555109572660) (lf 12819259543) (lf 12819259543)) (node (lf 981902380672499858) (lf 1022438074309378108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056371) (lf 7969840201240773361690) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16712130775) (lf 7231871362397781671968) (lf 77978150488493595035746308)) (node (lf 52231030431759) (lf 136353133142092) (lf 52231030431759) (lf 52231030431759)) (node (lf 136901614280857) (lf 981886979388637242) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610110881943) (lf 990910671921840216) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 11476770955) (lf 3195157) (lf 7969849213937586257956) (lf 11476770955)) (node (lf 8412526040113556504708) (lf 1116988375703076894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094107697) (lf 1026938369496236116) (lf 4094107697) (lf 4094107697)) (node (lf 122610245099727) (lf 7231790287708884205582) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1812127763) (lf 3293511) (lf 8117504244514963456060) (lf 1812127763)) (node (lf 95119232770189) (lf 837764094328520748) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973286981) (lf 1022401787338113038) (lf 5973286981) (lf 5973286981)) (node (lf 9003074083391570215076) (lf 8191327224318187470862) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 50031738707979) (lf 810734803271188510) (lf 50031738707979) (lf 50031738707979)) (node (lf 12148170915) (lf 139654621151278) (lf 12148170915) (lf 12148170915)) (node (lf 100949364644900102929465358) (lf 1022408385884373028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 7969714098252183502870) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1089541) (lf 1121531563521933496) (lf 8560118000500578123808) (lf 1089541)) (node (lf 105014032031895) (lf 119855827861588) (lf 105014032031895) (lf 105014032031895)) (node (lf 105015911211163) (lf 8486529196882861523002) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691760790363645214744) (lf 6051207673089068548108) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13758472331) (lf 3473695) (lf 8117423167627042734118) (lf 13758472331)) (node (lf 2751782949) (lf 1116994972772941854) (lf 2751782949) (lf 2751782949)) (node (lf 13624729795) (lf 1144034166481567830) (lf 13624729795) (lf 13624729795)) (node (lf 6376104017) (lf 6936669404126758780942) (lf 6376104017) (lf 6376104017))) (node (node (lf 83418980840614172431630340) (lf 3473749) (lf 8191327250706466537534) (lf 83418980840614172431630340)) (node (lf 8707709974640019669132) (lf 1144027566593130540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 1022408384810631188) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 8560009907512451268628) (lf 1908841) (lf 1908841))) (node (node (lf 120409073868939) (lf 810742499852582956) (lf 120409073868939) (lf 120409073868939)) (node (lf 103916265447603) (lf 1144026467618357300) (lf 103916265447603) (lf 103916265447603)) (node (lf 131405532684431) (lf 1022435873809694758) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718383) (lf 8191201127926667378710) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1368199) (lf 9335178535360133824700) (lf 8117450185926272122912) (lf 1368199)) (node (lf 270367) (lf 136354072682586) (lf 270367) (lf 270367)) (node (lf 16980091067) (lf 138552155996236) (lf 16980091067) (lf 16980091067)) (node (lf 122610379350227) (lf 6936714439023520940044) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 113810124972175) (lf 3440941) (lf 8117450194722365145136) (lf 113810124972175)) (node (lf 15637749925) (lf 1144027565653606430) (lf 15637749925) (lf 15637749925)) (node (lf 918844288368394372) (lf 1117019166726733924) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 5973352481) (lf 8191075022739054264334) (lf 5973352481) (lf 5973352481))) (node (node (lf 10671562903) (lf 3318163) (lf 10671562903) (lf 10671562903)) (node (lf 131404458762415) (lf 1117018063456993324) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132458688581) (lf 1022420479572934678) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712016073) (lf 7010609506107596963860) (lf 16712016073) (lf 16712016073))) (node (node (lf 14832377997) (lf 139649654759470) (lf 14832377997) (lf 14832377997)) (node (lf 9002857884217955877012) (lf 1135024765921837108) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 1022421581366280248) (lf 14027432137) (lf 14027432137)) (node (lf 111830139851395718072385586) (lf 6936696432321592819738) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1253509) (lf 3227913) (lf 6789194542823244169252) (lf 1253509)) (node (lf 55528894275619) (lf 16913465479) (lf 55528894275619) (lf 55528894275619)) (node (lf 140200551866527) (lf 139654621397068) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820749) (lf 7969840193544191967244) (lf 6241820749) (lf 6241820749))) (node (node (lf 3288604689) (lf 3473723) (lf 8117504242315940200504) (lf 3288604689)) (node (lf 11745452171) (lf 1135033560538595358) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 738667312957390860) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280644) (lf 7010609502809062080526) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5972959257) (lf 3539307) (lf 5972959257) (lf 5972959257)) (node (lf 3288719377) (lf 1116994973846683694) (lf 3288719377) (lf 3288719377)) (node (lf 130306960662733) (lf 1022407286104293408) (lf 130306960662733) (lf 130306960662733)) (node (lf 1958091) (lf 8560262109091584475156) (lf 1958091) (lf 1958091))) (node (node (lf 52229017165851) (lf 927843786880041018) (lf 52229017165851) (lf 52229017165851)) (node (lf 16577257623) (lf 918836584202731578) (lf 16577257623) (lf 16577257623)) (node (lf 48933972254741) (lf 1130517868430622782) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 8117423161029972967450) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 1597573) (lf 2089207) (lf 7010555469509138186272) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 139651667558405) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94902964506261946789871642) (lf 138550948036666) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 122609976631495) (lf 1022439175968505948) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 13624270987) (lf 3326229) (lf 8117450188125295378468) (lf 13624270987)) (node (lf 56628003266595) (lf 810734799982854174) (lf 56628003266595) (lf 56628003266595)) (node (lf 499761) (lf 1026940568519524436) (lf 499761) (lf 499761)) (node (lf 122610245034143) (lf 6493929531958414721038) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 14161191059) (lf 3440973) (lf 8191345264005464424508) (lf 14161191059)) (node (lf 130304007577765) (lf 1116994973712465964) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047159881) (lf 1022413881966198798) (lf 7047159881) (lf 7047159881)) (node (lf 65427854647335) (lf 7969669061156398088212) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10671579275) (lf 86870478979102) (lf 10671579275) (lf 10671579275)) (node (lf 1466515) (lf 8043618184630142189620) (lf 1466515) (lf 1466515)) (node (lf 122609573945547) (lf 1022424878559035428) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906480301) (lf 7969732112650693017622) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 565253) (lf 1121530463204868280) (lf 7969840204539308245024) (lf 565253)) (node (lf 122608365592731) (lf 16912539732) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224218816401005428890) (lf 1117019163908161594) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311374549144) (lf 6051252709085342334988) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 7527046280383705464964) (lf 3424547) (lf 7010609521500759752752) (lf 7527046280383705464964)) (node (lf 3288670245) (lf 918821191039942686) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 139654621478998) (lf 1613893) (lf 1613893)) (node (lf 778329) (lf 7969687072256372719630) (lf 778329) (lf 778329))) (node (node (lf 12147925139) (lf 3424599) (lf 7969930296323065118788) (lf 12147925139)) (node (lf 26941189316623) (lf 1035922479140995116) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893214411) (lf 1130506870495608852) (lf 13893214411) (lf 13893214411)) (node (lf 1621353597059530792) (lf 7231862348601457147924) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 12684894363) (lf 94566926155820) (lf 12684894363) (lf 12684894363)) (node (lf 103915996995733) (lf 1117005969365778484) (lf 103915996995733) (lf 103915996995733)) (node (lf 8781587041621250719886) (lf 1022420481317765168) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040730801) (lf 8117450180428713984022) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 335889) (lf 1148555360443678910) (lf 8117459193125526880288) (lf 335889)) (node (lf 10805829777) (lf 139652607565914) (lf 10805829777) (lf 10805829777)) (node (lf 16980091053) (lf 1135024767532449868) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 7674584201973245181964) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 7600770206283894702214) (lf 3440943) (lf 8191327243009885143088) (lf 7600770206283894702214)) (node (lf 8560118009301034123428) (lf 138549068988446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026932878649892996) (lf 139654621593700) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 827491) (lf 7969732108252646506510) (lf 827491) (lf 827491))) (node (node (lf 14429642899) (lf 3514795) (lf 14429642899) (lf 14429642899)) (node (lf 105015105904783) (lf 138555109507116) (lf 105015105904783) (lf 105015105904783)) (node (lf 51132727140365) (lf 1022431474689376278) (lf 51132727140365) (lf 51132727140365)) (node (lf 893003) (lf 8117414150532183326740) (lf 893003) (lf 893003))) (node (node (lf 14832607381) (lf 927840488345157684) (lf 14832607381) (lf 14832607381)) (node (lf 12416606359) (lf 1117012566435643444) (lf 12416606359) (lf 12416606359)) (node (lf 5839167571) (lf 1130524465097834552) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 7969714100451206758426) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1384593) (lf 3178765) (lf 8117360116132747804708) (lf 1384593)) (node (lf 88255274378863047984037892) (lf 17047715973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551768223) (lf 1117010369157185614) (lf 140200551768223) (lf 140200551768223)) (node (lf 16980353229) (lf 7305793435686459179020) (lf 16980353229) (lf 16980353229))) (node (node (lf 10805715087) (lf 3375425) (lf 8191345261806441168952) (lf 10805715087)) (node (lf 1417261) (lf 139654889455646) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 1022420478901846028) (lf 127008023109831) (lf 127008023109831)) (node (lf 134706081112293) (lf 8191201123528620867598) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 12416393367) (lf 3391859) (lf 12416393367) (lf 12416393367)) (node (lf 97318524526761) (lf 1117004869451481134) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898132676) (lf 1022420480244023328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 7010456384819777716246) (lf 2056395) (lf 2056395))) (node (node (lf 34636831121423) (lf 981886982408585274) (lf 34636831121423) (lf 34636831121423)) (node (lf 1107986675349635222) (lf 8486421110491804434490) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 102762974726246480931749908) (lf 1022438074846249028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 8117540254620284813338) (lf 7852433461) (lf 7852433461)))))) (node (node (node (node (node (lf 155655) (lf 16980549813) (lf 6936714450018637217824) (lf 155655)) (node (lf 52228882915351) (lf 136351925182522) (lf 52228882915351) (lf 52228882915351)) (node (lf 3825639449) (lf 8043708259921224646714) (lf 3825639449) (lf 3825639449)) (node (lf 52232641372183) (lf 1022438074980466758) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 7379454317793767374980) (lf 3326221) (lf 8560118002699601379364) (lf 7379454317793767374980)) (node (lf 125906229436579) (lf 8043555122140730982430) (lf 125906229436579) (lf 125906229436579)) (node (lf 516157) (lf 1144034165944696910) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 8191327223218675843084) (lf 6376087583) (lf 6376087583))) (node (node (lf 14026940557) (lf 3227973) (lf 8191210156016643063868) (lf 14026940557)) (node (lf 90673421238059478307651620) (lf 810742496564248620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466157489704943750) (lf 1022431474018287628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079461) (lf 7674728318260832927758) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 12416458905) (lf 3187075) (lf 12416458905) (lf 12416458905)) (node (lf 11879686313) (lf 1135024765519183918) (lf 11879686313) (lf 11879686313)) (node (lf 8707854109071898083468) (lf 1022431475360464928) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 6051252714582900473878) (lf 7315693613) (lf 7315693613)))) (node (node (node (lf 1204363) (lf 136905775456441) (lf 6936804522011184791584) (lf 1204363)) (node (lf 88521357582479) (lf 136353267359822) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124557991190806554) (lf 1135024766324490298) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8191327264458147414166) (lf 7231763265011608305676) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 42334217707533) (lf 3293463) (lf 8191345250811324891172) (lf 42334217707533)) (node (lf 11745435815) (lf 1144013272002232350) (lf 11745435815) (lf 11745435815)) (node (lf 401441) (lf 139653278367828) (lf 401441) (lf 401441)) (node (lf 140202699514015) (lf 7305586271203111387150) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 14161240211) (lf 3440975) (lf 8191237178713918963774) (lf 14161240211)) (node (lf 130304812884133) (lf 8043699245025388494892) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399365) (lf 1022435872199081998) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288167) (lf 6936696429023057936404) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12550627467) (lf 136350046134302) (lf 12550627467) (lf 12550627467)) (node (lf 33538930286629) (lf 7600977391653600460852) (lf 33538930286629) (lf 33538930286629)) (node (lf 131406606508239) (lf 1044959919126413348) (lf 131406606508239) (lf 131406606508239)) (node (lf 2089199) (lf 8191147084731138834454) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1105927) (lf 2056411) (lf 7674701306558673305632) (lf 1105927)) (node (lf 7010483411371519295630) (lf 136353804230742) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064504365) (lf 139654889685050) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794139) (lf 7231844329804901122060) (lf 1794139) (lf 1794139))) (node (node (lf 43433863536651) (lf 3162407) (lf 8117414165925346115632) (lf 43433863536651)) (node (lf 7046897705) (lf 1135019266887221278) (lf 7046897705) (lf 7046897705)) (node (lf 55531042086981) (lf 1144039664308224090) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241853521) (lf 6936696425724523053070) (lf 6241853521) (lf 6241853521))) (node (node (lf 84023517438318590189256710) (lf 3342681) (lf 8191345268403510935620) (lf 84023517438318590189256710)) (node (lf 91277957943849737030778894) (lf 1117010366875484204) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698537163) (lf 1022438071625023508) (lf 14698537163) (lf 14698537163)) (node (lf 16712016103) (lf 8560027921910960783380) (lf 16712016103) (lf 16712016103))) (node (node (lf 12684845197) (lf 138550008930348) (lf 12684845197) (lf 12684845197)) (node (lf 134702591025301) (lf 1026919677798547508) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436465229) (lf 1022431476434206768) (lf 5436465229) (lf 5436465229)) (node (lf 130857723297968) (lf 8117540252421261557782) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 79791760605869320014184452) (lf 3195139) (lf 8191327234213792120864) (lf 79791760605869320014184452)) (node (lf 11476967587) (lf 138553767026788) (lf 11476967587) (lf 11476967587)) (node (lf 4228243487) (lf 1144034165810479180) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029609626) (lf 7231952416195958210572) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 1140973581) (lf 3375413) (lf 8117414170323392626744) (lf 1140973581)) (node (lf 3154468875) (lf 1144031963700183070) (lf 3154468875) (lf 3154468875)) (node (lf 56630687948871) (lf 17047716088) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 6936768483318561112078) (lf 1859779) (lf 1859779))) (node (node (lf 2214797335) (lf 3457383) (lf 2214797335) (lf 2214797335)) (node (lf 8781442908838841073806) (lf 1144013273075974190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114897932) (lf 1022405086678351898) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958125) (lf 7969876226739257507860) (lf 1958125) (lf 1958125))) (node (node (lf 990895282853200012) (lf 136351522545716) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 16577405095) (lf 1135032462503346228) (lf 16577405095) (lf 16577405095)) (node (lf 14430134419) (lf 1022425979681292348) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 8191147086930162090010) (lf 2023603) (lf 2023603))))) (node (node (node (node (lf 548875) (lf 7986798679) (lf 8117306070738196004896) (lf 548875)) (node (lf 34636696838159) (lf 139650460065850) (lf 34636696838159) (lf 34636696838159)) (node (lf 16711622825) (lf 1135020368277913658) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 1022438075651555408) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1812062219) (lf 3260687) (lf 8117414159328276348964) (lf 1812062219)) (node (lf 6641602578041397330052) (lf 1144008873955655710) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228259873) (lf 139654621413454) (lf 4228259873) (lf 4228259873)) (node (lf 52232909938767) (lf 5682263785514463297550) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1204243) (lf 3211591) (lf 8117459208518689669180) (lf 1204243)) (node (lf 103915728511147) (lf 1135006073687015468) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973286983) (lf 1044959917515800588) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 7969930266636251168782) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1269787) (lf 16912523271) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 1144039661355434030) (lf 3959857203) (lf 3959857203)) (node (lf 52232238784527) (lf 1022439171941974048) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941709) (lf 7010483406417541988374) (lf 1941709) (lf 1941709)))) (node (node (node (lf 1597587) (lf 136905641107641) (lf 7969822190140798730272) (lf 1597587)) (node (lf 122606352326799) (lf 139651802243150) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399648939) (lf 1117012566838296634) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 7231790286609372577804) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9887797121270128132100) (lf 3244315) (lf 7674692302657953431590) (lf 9887797121270128132100)) (node (lf 15503581351) (lf 8043618172535514284062) (lf 15503581351) (lf 15503581351)) (node (lf 13356277955) (lf 17047715924) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915530023070) (lf 8191029986742780477454) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 46732801155093) (lf 3211601) (lf 8117504245614475083838) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 1135019267826745388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638077641) (lf 1022399588717477908) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 7969714097152671875092) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 102815008776331) (lf 139648581017630) (lf 102815008776331) (lf 102815008776331)) (node (lf 93091568025198314593337380) (lf 8486421107193269551156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 113813078204559) (lf 1130506871703568422) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 7674692293861860409366) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 581639) (lf 1139548161054703804) (lf 8560145022098342395936) (lf 581639)) (node (lf 8191210140627843072142) (lf 139652339114070) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100906021045) (lf 981896874993287244) (lf 139100906021045) (lf 139100906021045)) (node (lf 104576584825608357357895706) (lf 8191075021639542636556) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 81605370723237347941498886) (lf 3309863) (lf 8117423173124600873008) (lf 81605370723237347941498886)) (node (lf 15637749927) (lf 8412643126002923978782) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115943860034904068) (lf 138555109883994) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6241787937) (lf 7674566188674247294990) (lf 6241787937) (lf 6241787937))) (node (node (lf 87421443301523) (lf 3473755) (lf 8191327260602071187536) (lf 87421443301523)) (node (lf 105015240155303) (lf 1117012565898772524) (lf 105015240155303) (lf 105015240155303)) (node (lf 8043708269824413548682) (lf 1022405086409916438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638241481) (lf 7674674278363839266836) (lf 15638241481) (lf 15638241481))) (node (node (lf 12684894357) (lf 136351119876142) (lf 12684894357) (lf 12684894357)) (node (lf 9002857885867424759972) (lf 8043744285419708792884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 114912858316945) (lf 1044959919931719728) (lf 114912858316945) (lf 114912858316945)) (node (lf 129757943038128) (lf 6051252716781923729434) (lf 129757943038128) (lf 129757943038128)))) (node (node (node (lf 1384583) (lf 3383707) (lf 6494001601647080685604) (lf 1384583)) (node (lf 8338730055520019054755) (lf 138553901244518) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 1117019165116121164) (lf 17114325179) (lf 17114325179)) (node (lf 6241869909) (lf 7010609501709550452748) (lf 6241869909) (lf 6241869909))) (node (node (lf 2214731789) (lf 3359035) (lf 8117450199120411656248) (lf 2214731789)) (node (lf 11611234443) (lf 1117018062517469214) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 1022401787203895308) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 6936804512115580141582) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3825410069) (lf 3391851) (lf 3825410069) (lf 3825410069)) (node (lf 3288719405) (lf 7896044228741662457902) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 1022420479841370138) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941675) (lf 7969930269934786052116) (lf 1941675) (lf 1941675))) (node (node (lf 18144022454295) (lf 139650057429044) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819161239) (lf 139654621200436) (lf 12819161239) (lf 12819161239)) (node (lf 46734814781461) (lf 1044959920737026108) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 8117414153830718210074) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 1138821) (lf 2040055) (lf 7969741125347505913888) (lf 1138821)) (node (lf 86441664369572614550798358) (lf 136353133158476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1116994424494424216) (lf 1026922976333430842) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135804250415303) (lf 1022438076188426328) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 13624254603) (lf 3227925) (lf 8191210142822503530532) (lf 13624254603)) (node (lf 8412526040113757855876) (lf 1135002774212558878) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4094107681) (lf 136353803845716) (lf 4094107681) (lf 4094107681)) (node (lf 140202699612375) (lf 8559955861018387841038) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 10134659219) (lf 3342663) (lf 8191291220809935880252) (lf 10134659219)) (node (lf 103915460059277) (lf 8043618180232095678508) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047028805) (lf 1022405085873045518) (lf 7047028805) (lf 7047028805)) (node (lf 1892455) (lf 8191345238716696985614) (lf 1892455) (lf 1892455))) (node (node (lf 10404224882845061103626) (lf 837756401035460638) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12148170899) (lf 139654889586734) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929432590) (lf 1022418281489170468) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 8117288050842128351254) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 106501) (lf 1121531563521802424) (lf 7010609512704666730528) (lf 106501)) (node (lf 122606218076311) (lf 16644087892) (lf 122606218076311) (lf 122606218076311)) (node (lf 9224227824150620029098) (lf 1117018064396517434) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 7231799293808627335180) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 11611021453) (lf 3490079) (lf 6936804530807277813808) (lf 11611021453)) (node (lf 3288670247) (lf 1135009371282423838) (lf 3288670247) (lf 3288670247)) (node (lf 14161600707) (lf 1117018066275565654) (lf 14161600707) (lf 14161600707)) (node (lf 778333) (lf 7010456380421731205134) (lf 778333) (lf 778333))) (node (node (lf 10182981059645284720644) (lf 3490133) (lf 8191345265104976052286) (lf 10182981059645284720644)) (node (lf 8707709976289488437388) (lf 963864884029325356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107537483) (lf 1022413882368851988) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 6125057704176870785044) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 8043618172539877081226) (lf 810742499986800684) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101716973740197) (lf 927840484922605620) (lf 101716973740197) (lf 101716973740197)) (node (lf 131406606491791) (lf 1022438072832983078) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040714415) (lf 7674701301061115166742) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1630343) (lf 140204310257855) (lf 8191237162221244547104) (lf 1630343)) (node (lf 270361) (lf 138553095921754) (lf 270361) (lf 270361)) (node (lf 12685058221) (lf 139651667624012) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350219) (lf 7010501415318493364236) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 113810124955787) (lf 3457325) (lf 8560172052492199690288) (lf 113810124955787)) (node (lf 12416589993) (lf 981871586225848350) (lf 12416589993) (lf 12416589993)) (node (lf 8412634141899923931268) (lf 1135033565236215908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 729121) (lf 6493992582353198022670) (lf 729121) (lf 729121))) (node (node (lf 14429659287) (lf 3375457) (lf 14429659287) (lf 14429659287)) (node (lf 131403519221903) (lf 1135032461966475308) (lf 131403519221903) (lf 131403519221903)) (node (lf 42336231399437) (lf 1130506870629826582) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016041) (lf 7231970434992514236436) (lf 16712016041) (lf 16712016041))) (node (node (lf 14832607393) (lf 139649654775854) (lf 14832607393) (lf 14832607393)) (node (lf 9002857885867424645268) (lf 1144031965176578100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432081) (lf 1130507972423172152) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 7010483408616565243930) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1384581) (lf 3260681) (lf 6936768495413189017636) (lf 1384581)) (node (lf 55528894308389) (lf 17047683205) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 139654889832524) (lf 12819226783) (lf 12819226783)) (node (lf 139103053766861) (lf 8191201122429109239820) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 5436088337) (lf 3506491) (lf 8191291218610912624696) (lf 5436088337)) (node (lf 12550758563) (lf 1144040759793336350) (lf 12550758563) (lf 12550758563)) (node (lf 118211393151171) (lf 1022408384273760268) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280612) (lf 7674692289463813898254) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5973155865) (lf 3285391) (lf 5973155865) (lf 5973155865)) (node (lf 3288703017) (lf 1135009372356165678) (lf 3288703017) (lf 3288703017)) (node (lf 121510062301325) (lf 1022408385615937568) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 5903651740395191353366) (lf 1958059) (lf 1958059))) (node (node (lf 18144022421519) (lf 102263507550266) (lf 18144022421519) (lf 18144022421519)) (node (lf 855785096216887446) (lf 7896125300132025040954) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 51132995510293) (lf 1022425980218163268) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 8191210137324945391642) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1138823) (lf 16577781975) (lf 7231916398394055458848) (lf 1138823)) (node (lf 88521357615255) (lf 139651668025420) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550665770) (lf 139650459664442) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631447) (lf 1044959922884509788) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 11476885643) (lf 3162391) (lf 8191237164420267802660) (lf 11476885643)) (node (lf 10846892702916925472774) (lf 8043591150937750011934) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 499745) (lf 136354072313940) (lf 499745) (lf 499745)) (node (lf 140202699612319) (lf 6789077437138304417806) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 10403111059) (lf 3457357) (lf 8560289152679581302844) (lf 10403111059)) (node (lf 103915728511117) (lf 1135009372221947948) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490512069) (lf 1022420479036063758) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 5903651739295679725588) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12550660251) (lf 981871589245796382) (lf 12550660251) (lf 12550660251)) (node (lf 12550824099) (lf 8412553066105004310580) (lf 12550824099) (lf 12550824099)) (node (lf 114912858300559) (lf 1022425978070679588) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 7969741119849947774998) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1155205) (lf 1007707) (lf 8117414157129253093408) (lf 1155205)) (node (lf 105014031999119) (lf 17046741076) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 1135033562417643578) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006220952) (lf 6125039685380314759180) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 1171471) (lf 3178789) (lf 7231970450385677025328) (lf 1171471)) (node (lf 3825541157) (lf 7896125284738862252062) (lf 3825541157) (lf 3825541157)) (node (lf 55531042021443) (lf 139654889914454) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376071201) (lf 8191048001141289992206) (lf 6376071201) (lf 6376071201))) (node (node (lf 12147957909) (lf 3473751) (lf 8117504248913009967172) (lf 12147957909)) (node (lf 34637904994319) (lf 136350985257004) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980291) (lf 1022424877485293588) (lf 13758980291) (lf 13758980291)) (node (lf 1621353596925313064) (lf 7305649324896429572116) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 14832378011) (lf 94563637493767) (lf 14832378011) (lf 14832378011)) (node (lf 103916265447589) (lf 1135020367875260468) (lf 103916265447589) (lf 103916265447589)) (node (lf 8781650092566125297806) (lf 1130506872374657072) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906709713) (lf 7969885235038023893014) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 598033) (lf 1148555360443547838) (lf 7969930276531855818784) (lf 598033)) (node (lf 88521290481808) (lf 1035953267547095140) (lf 88521290481808) (lf 88521290481808)) (node (lf 1135011022429913260) (lf 1144031966787190860) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245066907) (lf 7969732107153134878732) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 7600842263877932630150) (lf 3457327) (lf 8191345257408394657840) (lf 7600842263877932630150)) (node (lf 1400875) (lf 139648580616222) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 139654890029156) (lf 1630279) (lf 1630279)) (node (lf 843875) (lf 7305658328797149446158) (lf 843875) (lf 843875))) (node (node (lf 14429708439) (lf 3375461) (lf 14429708439) (lf 14429708439)) (node (lf 105015105872015) (lf 139654621134892) (lf 105015105872015) (lf 105015105872015)) (node (lf 51132458639373) (lf 1022435872735952918) (lf 51132458639373) (lf 51132458639373)) (node (lf 892971) (lf 8560136008302017871892) (lf 892971) (lf 892971))) (node (node (lf 14832607373) (lf 98964972666932) (lf 14832607373) (lf 14832607373)) (node (lf 12819308711) (lf 1135026964945125428) (lf 12819308711) (lf 12819308711)) (node (lf 6107603027) (lf 1044959920468590648) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 8117288053041151606810) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1646737) (lf 3195149) (lf 8560081973902582349860) (lf 1646737)) (node (lf 88255274414891845003001860) (lf 17047715975) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196232862) (lf 1144031966921408590) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 138553297944780) (lf 8117450174931155845132) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 11879456911) (lf 3473729) (lf 7231979464182001549372) (lf 11879456911)) (node (lf 33538393350181) (lf 6641611587432091074604) (lf 33538393350181) (lf 33538393350181)) (node (lf 7896134315035445444742) (lf 1022421578413490188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132901) (lf 7969849201842958352398) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14563877015) (lf 3424627) (lf 14563877015) (lf 14563877015)) (node (lf 97318524526737) (lf 1144026467215704110) (lf 97318524526737) (lf 97318524526737)) (node (lf 8117504253868195217548) (lf 1022421579755667488) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 7231817313704694988822) (lf 2056363) (lf 2056363))) (node (node (lf 52229017165839) (lf 1026922978548154426) (lf 52229017165839) (lf 52229017165839)) (node (lf 1107989974287171734) (lf 1117004870256787514) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1761367) (lf 1022439174357893188) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 8191327230915257237530) (lf 16980582645) (lf 16980582645)))))) (node (node (node (node (node (lf 548871) (lf 16443547829) (lf 7010501426313609642016) (lf 548871)) (node (lf 34636696870927) (lf 136351925198906) (lf 34636696870927) (lf 34636696870927)) (node (lf 1405154423310975000) (lf 8412643141396086767674) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103367511432038939215151174) (lf 1022439174492110918) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1006739467) (lf 3162383) (lf 7231970443788607258660) (lf 1006739467)) (node (lf 125905692598437) (lf 8412490003615593103390) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228325425) (lf 1117018065738694734) (lf 4228325425) (lf 4228325425)) (node (lf 6376054863) (lf 8560262104693537964044) (lf 6376054863) (lf 6376054863))) (node (node (lf 11879587985) (lf 3260741) (lf 7969876248729490063420) (lf 11879587985)) (node (lf 90673421238059478307651596) (lf 8043591158634331406380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 1022435872064864268) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 7969876223440722624526) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14563942553) (lf 3219847) (lf 14563942553) (lf 14563942553)) (node (lf 11879686289) (lf 1117012566032990254) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 1022435873407041568) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 6493974572352735019030) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 1335435) (lf 136905775325369) (lf 7231952427191074488352) (lf 1335435)) (node (lf 105014166282391) (lf 136353267376206) (lf 105014166282391) (lf 105014166282391)) (node (lf 105016045559987) (lf 1144031965579231290) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076798002144061571222) (lf 7969633027961332547596) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9887652990688889487364) (lf 3326231) (lf 6936768496512700645414) (lf 9887652990688889487364)) (node (lf 15503532199) (lf 7527109338470707314718) (lf 15503532199) (lf 15503532199)) (node (lf 11806195463340117327904) (lf 138553900974164) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1144036915530088654) (lf 7674521152677973508110) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 8560172060188781084734) (lf 7748434236364146507923)) (node (lf 130303739076749) (lf 8412634126500250615852) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270277) (lf 1022438071222370318) (lf 14564270277) (lf 14564270277)) (node (lf 128108608413863) (lf 7010483405318030360596) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14698111115) (lf 136350046150686) (lf 14698111115) (lf 14698111115)) (node (lf 33538930286613) (lf 918833285667848244) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609573945487) (lf 1022413883576811558) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958095) (lf 6936804516513626652694) (lf 1958095) (lf 1958095)))) (node (node (node (lf 122887) (lf 2056379) (lf 7969849211738563002400) (lf 122887)) (node (lf 8191075032088930599054) (lf 136353804247126) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4094074925) (lf 1117005970976391244) (lf 4094074925) (lf 4094074925)) (node (lf 52233044189211) (lf 7674566187574735667212) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 43433863667727) (lf 3211559) (lf 8191201142220318539824) (lf 43433863667727)) (node (lf 11342766245) (lf 1144026466141962270) (lf 11342766245) (lf 11342766245)) (node (lf 97926090784102505085681668) (lf 1117019166055645274) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 761945) (lf 7010483402019495477262) (lf 761945) (lf 761945))) (node (node (lf 10256777027746147745798) (lf 3359067) (lf 8560280149878373056580) (lf 10256777027746147745798)) (node (lf 97318524510375) (lf 1144031964639707180) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893197963) (lf 1044959918052671508) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 7969741118750436147220) (lf 15638257865) (lf 15638257865))) (node (node (lf 14832328845) (lf 139649520541740) (lf 14832328845) (lf 14832328845)) (node (lf 103915996881045) (lf 136351522127924) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523155985) (lf 1022435874480783408) (lf 44535523155985) (lf 44535523155985)) (node (lf 1071986469257216176) (lf 8191327228716233981974) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1106053) (lf 3227907) (lf 8560262115688654241824) (lf 1106053)) (node (lf 12013838499) (lf 139653278638180) (lf 12013838499) (lf 12013838499)) (node (lf 34638576082975) (lf 1117018065604477004) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224362949183415074970) (lf 7674674273965792755724) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 2214731791) (lf 3424565) (lf 8191201146618365050936) (lf 2214731791)) (node (lf 11745468587) (lf 8412697169198452523038) (lf 11745468587) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 1022395190134030348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 7231916388498450808846) (lf 1859747) (lf 1859747))) (node (node (lf 3825410071) (lf 3178857) (lf 3825410071) (lf 3825410071)) (node (lf 8781505959783715651726) (lf 7527109347266800336942) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 1022413882771505178) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 8117450179329202356244) (lf 1941731) (lf 1941731))) (node (node (lf 990895282450497676) (lf 138550545784884) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16577405079) (lf 1144039661758087220) (lf 16577405079) (lf 16577405079)) (node (lf 14698569923) (lf 1130512370738184252) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 7010609509406131847194) (lf 2056419) (lf 2056419))))) (node (node (node (node (lf 286739) (lf 17114800375) (lf 6494001599448057430048) (lf 286739)) (node (lf 52228882882575) (lf 139650460082234) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622809) (lf 1144027567532654650) (lf 16711622809) (lf 16711622809)) (node (lf 122610110881991) (lf 1130525566220091472) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 9597722763) (lf 3326223) (lf 7231979450987862016036) (lf 9597722763)) (node (lf 8412490009117514285188) (lf 7527055295275178770462) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516145) (lf 139654889848910) (lf 516145) (lf 516145)) (node (lf 52232909938719) (lf 5903624714399380570126) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1543675923) (lf 3227975) (lf 8191246184813662093372) (lf 1543675923)) (node (lf 97318390292621) (lf 1144013272941756460) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028807) (lf 1022398488803180558) (lf 7047028807) (lf 7047028807)) (node (lf 8707908163813707907236) (lf 8117504219226196017166) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 50031738740763) (lf 774706006252159006) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482931) (lf 1135033561612337198) (lf 1482931) (lf 1482931)) (node (lf 52232104501263) (lf 1130525562998865952) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941677) (lf 7231844335302459260950) (lf 1941677) (lf 1941677)))) (node (node (node (lf 1597603) (lf 136904835801273) (lf 8117396142730743578656) (lf 1597603)) (node (lf 122608365609119) (lf 139651802259534) (lf 122608365609119) (lf 122608365609119)) (node (lf 105015911276715) (lf 1135026965347778618) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 8191020978444014092300) (lf 1777753) (lf 1777753))) (node (node (lf 9887797121270329483268) (lf 3277083) (lf 8191201136722760400934) (lf 9887797121270329483268)) (node (lf 8486285992611741450374) (lf 8412553054010376405022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 8412697199984778100822) (lf 13624713411) (lf 13624713411)) (node (lf 1144036915261587614) (lf 5903651735997144842254) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 10182836929063844724740) (lf 3375445) (lf 8191291221909447508030) (lf 10182836929063844724740)) (node (lf 8707655931444491223180) (lf 1144026467081486380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638143177) (lf 1022405086275698708) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 8117288049742616723476) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 120409073901723) (lf 139648581034014) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593337364) (lf 1117004869854134324) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609439694991) (lf 1022424878693253158) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040911023) (lf 7969840199041750106134) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1171591) (lf 1139548161054572732) (lf 7674728328156437577760) (lf 1171591)) (node (lf 8191210140077751713934) (lf 139652339130454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685107373) (lf 1026932871938080844) (lf 12685107373) (lf 12685107373)) (node (lf 104576584816600607743361050) (lf 8560009903114404757516) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 81605370723245044590043142) (lf 3326247) (lf 7305793455477668479024) (lf 81605370723245044590043142)) (node (lf 11879653541) (lf 1117005967889383454) (lf 11879653541) (lf 11879653541)) (node (lf 125907840311491) (lf 139654621511770) (lf 125907840311491) (lf 125907840311491)) (node (lf 761889) (lf 7969714093854136991758) (lf 761889) (lf 761889))) (node (node (lf 10268893331) (lf 3490139) (lf 8191345275000580702288) (lf 10268893331)) (node (lf 97318524477583) (lf 1135026964408254508) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 1022407285433204758) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 7969822183543728963604) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14832378005) (lf 138550143131694) (lf 14832378005) (lf 14832378005)) (node (lf 9002857885867424759956) (lf 8412679166894570913844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027448521) (lf 1022420481854636088) (lf 14027448521) (lf 14027448521)) (node (lf 958515) (lf 6493974574551758274586) (lf 958515) (lf 958515)))) (node (node (node (lf 1646727) (lf 3178761) (lf 7010510435711887654948) (lf 1646727)) (node (lf 1351717) (lf 139653412872294) (lf 1351717) (lf 1351717)) (node (lf 105015911243935) (lf 1144040762880344140) (lf 105015911243935) (lf 105015911243935)) (node (lf 6241869901) (lf 7231970430594467725324) (lf 6241869901) (lf 6241869901))) (node (node (lf 3288473613) (lf 3391803) (lf 8560172056890246201400) (lf 3288473613)) (node (lf 11745452195) (lf 1135032461026951198) (lf 11745452195) (lf 11745452195)) (node (lf 118211393167559) (lf 1022405085738827788) (lf 118211393167559) (lf 118211393167559)) (node (lf 59930162274341) (lf 7231952417295469838350) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 5972893717) (lf 3457387) (lf 5972893717) (lf 5972893717)) (node (lf 26941189365777) (lf 8043618181331607306286) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323589) (lf 1022424877887946778) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 8117504222524730900500) (lf 1958115) (lf 1958115))) (node (node (lf 18144022454287) (lf 918836587491065914) (lf 18144022454287) (lf 18144022454287)) (node (lf 16577454247) (lf 139654889635892) (lf 16577454247) (lf 16577454247)) (node (lf 51133264076869) (lf 1130531062436134972) (lf 51133264076869) (lf 51133264076869)) (node (lf 1859763) (lf 8191201130125690634266) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 1204357) (lf 17114783975) (lf 6789194540624220913696) (lf 1204357)) (node (lf 86441664369572614550798350) (lf 138552156397644) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1531963) (lf 1035930175722389562) (lf 1531963) (lf 1531963)) (node (lf 119311441649815) (lf 1022439175700070488) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 10403045515) (lf 3277077) (lf 7305793448880598712356) (lf 10403045515)) (node (lf 1368103) (lf 1144009973467299870) (lf 1368103) (lf 1368103)) (node (lf 499769) (lf 138552827101268) (lf 499769) (lf 499769)) (node (lf 122610245099679) (lf 5682272792713718054926) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 10403094675) (lf 3375437) (lf 8117540273311982485564) (lf 10403094675)) (node (lf 103915728511141) (lf 8412553061706957799468) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973352521) (lf 1130491476929937422) (lf 5973352521) (lf 5973352521)) (node (lf 65427989127207) (lf 5682272796012252938260) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10404368998033136959498) (lf 918821194462494750) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1532083) (lf 7527109350565335220276) (lf 1532083) (lf 1532083)) (node (lf 100949364644899552838074382) (lf 1022420480512458788) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 8191075027137100775446) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 172037) (lf 9187586568371679461560) (lf 7231970441589584003104) (lf 172037)) (node (lf 105014032031887) (lf 16644104276) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 1135032462905999418) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043033) (lf 8191029985643268849676) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 13758505101) (lf 3522847) (lf 8117396151526836600880) (lf 13758505101)) (node (lf 3825541159) (lf 1144016570537164830) (lf 3825541159) (lf 3825541159)) (node (lf 14161633475) (lf 1144039664039788630) (lf 14161633475) (lf 14161633475)) (node (lf 6376103969) (lf 7231817309306648477710) (lf 6376103969) (lf 6376103969))) (node (node (lf 10268876947) (lf 3359063) (lf 8560289153779092930622) (lf 10268876947)) (node (lf 1433647) (lf 981879282807242796) (lf 1433647) (lf 1433647)) (node (lf 6107553867) (lf 1022418280415428628) (lf 6107553867) (lf 6107553867)) (node (lf 57731273498665) (lf 6936714443421567451156) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805797013) (lf 918828890909671468) (lf 10805797013) (lf 10805797013)) (node (lf 101716973740181) (lf 8043708256622689763380) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781650092566125297862) (lf 1044959919260631078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040927441) (lf 8117423158830949711894) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 335877) (lf 140203773386943) (lf 8560172043696106668064) (lf 335877)) (node (lf 270353) (lf 138553095938138) (lf 270353) (lf 270353)) (node (lf 139100905971885) (lf 8043744298613848326220) (lf 139100905971885) (lf 139100905971885)) (node (lf 122610379350171) (lf 7231862344203410636812) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 113811198828687) (lf 3359023) (lf 8117459201921619902512) (lf 113811198828687)) (node (lf 15637815465) (lf 1026907583170641950) (lf 15637815465) (lf 15637815465)) (node (lf 1026930679425286276) (lf 1144040764490956900) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 663585) (lf 7010501416418004992014) (lf 663585) (lf 663585))) (node (node (lf 10671546515) (lf 3473761) (lf 10671546515) (lf 10671546515)) (node (lf 105015105904807) (lf 1144039661221216300) (lf 105015105904807) (lf 105015105904807)) (node (lf 51132727140421) (lf 1022424877619511318) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150634525732254580904) (lf 7674692292762348781588) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12684796045) (lf 837768495663366196) (lf 12684796045) (lf 12684796045)) (node (lf 12819308723) (lf 8412697181293080428596) (lf 12819308723) (lf 12819308723)) (node (lf 941365585509941392) (lf 1022424879901212728) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2056437) (lf 7231844337501482516506) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1646725) (lf 3293449) (lf 7231916400593078714404) (lf 1646725)) (node (lf 55528894341157) (lf 17047683079) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 136353266958414) (lf 17114325167) (lf 17114325167)) (node (lf 14832853197) (lf 7231979437793722482700) (lf 14832853197) (lf 14832853197))) (node (node (lf 5436219409) (lf 3522875) (lf 8117540271112959230008) (lf 5436219409)) (node (lf 12550758539) (lf 138555109392414) (lf 12550758539) (lf 12550758539)) (node (lf 127007486173379) (lf 1022413881831981068) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678058756990325784612) (lf 7969840194643703595022) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10268893333) (lf 3482023) (lf 10268893333) (lf 10268893333)) (node (lf 3288702993) (lf 1144016571610906670) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323533) (lf 1022413883174158368) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 6493947550754970746902) (lf 1859787) (lf 1859787))) (node (node (lf 34636831121431) (lf 102263641767994) (lf 34636831121431) (lf 34636831121431)) (node (lf 1107989974287270054) (lf 8043699252721969889338) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 102762974726248130400632900) (lf 1022431477776384068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564565) (lf 7969930273233320935450) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1204359) (lf 2023655) (lf 7969786161343779700768) (lf 1204359)) (node (lf 88521357615247) (lf 139651667558407) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665754) (lf 8043744288718243676218) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653068487) (lf 5903597691702104670220) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 13624369291) (lf 3211543) (lf 8560172045895129923620) (lf 13624369291)) (node (lf 88859811084653856798556166) (lf 8412526032412612132894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 3825606689) (lf 138553095569492) (lf 3825606689) (lf 3825606689)) (node (lf 140202699579599) (lf 6936651389728249266190) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 12013723795) (lf 3490125) (lf 7674728344649111994430) (lf 12013723795)) (node (lf 130304812916909) (lf 1144016571476688940) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399367) (lf 1022424877082640398) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563297027211302) (lf 6051252713483388846100) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14698143899) (lf 1026907585385365534) (lf 14698143899) (lf 14698143899)) (node (lf 12550824083) (lf 1116994974249336884) (lf 12550824083) (lf 12550824083)) (node (lf 122609573945543) (lf 1022431475628900388) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927727) (lf 6789194535126662774806) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1220741) (lf 1007675) (lf 8191201133424225517600) (lf 1220741)) (node (lf 122606218043535) (lf 17046757460) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 1144040761672384570) (lf 1548349) (lf 1548349)) (node (lf 1117012018962432152) (lf 6493974566855176880140) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 25840603766799) (lf 3195173) (lf 7305757426680649449520) (lf 25840603766799)) (node (lf 7046766629) (lf 8043699237328807100446) (lf 7046766629) (lf 7046766629)) (node (lf 46734412161093) (lf 8486529214475047567450) (lf 46734412161093) (lf 46734412161093)) (node (lf 778321) (lf 6051252710184853962766) (lf 778321) (lf 778321))) (node (node (lf 810731505810817156) (lf 3178841) (lf 8191291225207982391364) (lf 810731505810817156)) (node (lf 34637770711055) (lf 138550008512556) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698520779) (lf 882786899080019988) (lf 14698520779) (lf 14698520779)) (node (lf 15638257893) (lf 7674584206371291693076) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403094669) (lf 981879285692973100) (lf 10403094669) (lf 10403094669)) (node (lf 103916265447573) (lf 1144027567130001460) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781650092566125265038) (lf 1130507971886301232) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906513073) (lf 7969930271034297679894) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 335897) (lf 1148555359906676926) (lf 8117504229121800667168) (lf 335897)) (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 1564735) (lf 8412697194487219961932) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 8560027917512914272268) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7600842271574581174406) (lf 3506479) (lf 7231970454783723536440) (lf 7600842271574581174406)) (node (lf 3154485291) (lf 8043744273325080887326) (lf 3154485291) (lf 3154485291)) (node (lf 56630151028807) (lf 138555109982310) (lf 56630151028807) (lf 56630151028807)) (node (lf 811043) (lf 7969741115451901263886) (lf 811043) (lf 811043))) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131403384938639) (lf 139654889570348) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 1022438071759241238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811051) (lf 7231979442191768993812) (lf 811051) (lf 811051))) (node (node (lf 846764701211852940) (lf 98965106884660) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819308695) (lf 1144034164199866420) (lf 12819308695) (lf 12819308695)) (node (lf 6107619411) (lf 1022421581634715708) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 8191075029336124031002) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1384601) (lf 3244301) (lf 7231952429390097743908) (lf 1384601)) (node (lf 99517145063587) (lf 6420241643651337650206) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228358201) (lf 8412697195586731589710) (lf 4228358201) (lf 4228358201)) (node (lf 1826911) (lf 8191237151226128269324) (lf 1826911) (lf 1826911))) (node (node (lf 14026940559) (lf 3547567) (lf 7674701321951836094524) (lf 14026940559)) (node (lf 26941055082509) (lf 1135002775152082988) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 1022424876948422668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644037) (lf 8117423154432903200782) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10805780629) (lf 3506547) (lf 10805780629) (lf 10805780629)) (node (lf 11879702701) (lf 1135020367472607278) (lf 11879702701) (lf 11879702701)) (node (lf 8707800064226900869260) (lf 1130507970812559392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 7674539171474529533974) (lf 1663147) (lf 1663147))) (node (node (lf 52231030448159) (lf 1026922978682372154) (lf 52231030448159) (lf 52231030448159)) (node (lf 1107989973884518550) (lf 1135019268766269498) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232775721031) (lf 1044959921273897028) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 8191345245313766752282) (lf 16712114405) (lf 16712114405)))))) (node (node (node (node (node (lf 155659) (lf 1135043461982748852) (lf 7231862355198526914592) (lf 155659)) (node (lf 52228882915343) (lf 138550948438074) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622745) (lf 8486430117691059191866) (lf 12416622745) (lf 12416622745)) (node (lf 122610110882003) (lf 1044959921408114758) (lf 122610110882003) (lf 122610110882003))) (node (node (lf 1812045835) (lf 3211535) (lf 7674692301558441803812) (lf 1812045835)) (node (lf 125906229469349) (lf 1116987276191432734) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228325409) (lf 1144039663502917710) (lf 4228325409) (lf 4228325409)) (node (lf 6376054815) (lf 8191345237617185357836) (lf 6376054815) (lf 6376054815))) (node (node (lf 14027071633) (lf 3342661) (lf 8117450201319434911804) (lf 14027071633)) (node (lf 90673421238057828838834188) (lf 8412526040109193527340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528773) (lf 1022438071088152588) (lf 4899528773) (lf 4899528773)) (node (lf 134705543946405) (lf 8117450176030667472910) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14564139161) (lf 3416479) (lf 14564139161) (lf 14564139161)) (node (lf 797232803100295312) (lf 1135026964542472238) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232238784583) (lf 1022438072430329888) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941733) (lf 6789122477532624715798) (lf 1941733) (lf 1941733)))) (node (node (node (lf 1597579) (lf 136905641238745) (lf 7305739403486046912544) (lf 1597579)) (node (lf 122606352326807) (lf 138552290615374) (lf 122606352326807) (lf 122606352326807)) (node (lf 105016045559979) (lf 8412697184591615311930) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076770979996205891734) (lf 8190993956846249820172) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 9887797105876965343236) (lf 3162395) (lf 7231916401692590342182) (lf 9887797105876965343236)) (node (lf 11745419427) (lf 7600896314765679738910) (lf 11745419427) (lf 11745419427)) (node (lf 4765294659) (lf 16913465428) (lf 4765294659) (lf 4765294659)) (node (lf 1004422578034032798) (lf 7969669057857863204878) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1220629) (lf 3490127) (lf 7969885257028256448574) (lf 1220629)) (node (lf 130304812884109) (lf 8486421102795223040044) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638012101) (lf 1022439170734014478) (lf 15638012101) (lf 15638012101)) (node (lf 131407143297191) (lf 7231844334202947633172) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14698373275) (lf 138549069389854) (lf 14698373275) (lf 14698373275)) (node (lf 31339638464533) (lf 7896125296833490157620) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967695) (lf 1022418281623388198) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958063) (lf 8191183113528157863958) (lf 1958063) (lf 1958063)))) (node (node (node (lf 188423) (lf 139104127525053) (lf 8117423164328507850784) (lf 188423)) (node (lf 8191210140627843104918) (lf 138552827486294) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665325) (lf 1144027568740614220) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825608357357961290) (lf 7969714092754625363980) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 81604190059559036492267526) (lf 3227943) (lf 8560136023695180660784) (lf 81604190059559036492267526)) (node (lf 11879653543) (lf 927828390294700062) (lf 11879653543) (lf 11879653543)) (node (lf 97926681079912863791333380) (lf 1135033564565127258) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241853473) (lf 7231844330904412749838) (lf 6241853473) (lf 6241853473))) (node (node (lf 10256777031044749778950) (lf 3391835) (lf 8117504250012521594950) (lf 10256777031044749778950)) (node (lf 105015240155307) (lf 8412697176895033917484) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698504387) (lf 1044916485665652756) (lf 14698504387) (lf 14698504387)) (node (lf 15638257833) (lf 6936768486617095995412) (lf 15638257833) (lf 15638257833))) (node (node (lf 14832607387) (lf 139649520558124) (lf 14832607387) (lf 14832607387)) (node (lf 134702322458773) (lf 138550545383476) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396576851988690042896) (lf 1022438073504071728) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 130857723101360) (lf 8560262110191096102934) (lf 130857723101360) (lf 130857723101360)))) (node (node (node (lf 1187975) (lf 3514795) (lf 8191345248612301635616) (lf 1187975)) (node (lf 11476983971) (lf 139653278654564) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 1135032464113958988) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956382669815962) (lf 8117396131735627300876) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 3288473615) (lf 3473717) (lf 7231979461982978293816) (lf 3288473615)) (node (lf 11611234467) (lf 1135026963468730398) (lf 11611234467) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 1022398488668962828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 8117360104038119899150) (lf 1876069) (lf 1876069))) (node (node (lf 5972893719) (lf 3309929) (lf 5972893719) (lf 5972893719)) (node (lf 8781505959233624260750) (lf 7600896323561772761134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301387) (lf 1130500273828397082) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 8560172037099036901396) (lf 2056429) (lf 2056429))) (node (node (lf 990895282853150860) (lf 138550545801268) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12819259559) (lf 1117019163505508404) (lf 12819259559) (lf 12819259559)) (node (lf 14698569875) (lf 1022435875286089788) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 7674692296060883664922) (lf 2056403) (lf 2056403))))) (node (node (node (node (lf 548899) (lf 16712130791) (lf 6789149504627947126816) (lf 548899)) (node (lf 52231030431767) (lf 963882479503720524) (lf 52231030431767) (lf 52231030431767)) (node (lf 136901614280873) (lf 963872580610719802) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653084887) (lf 1044959922079203408) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 10403029131) (lf 3178773) (lf 7674701308757696561188) (lf 10403029131)) (node (lf 8412526037914533249156) (lf 783713202218582046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 516129) (lf 981902372551442516) (lf 516129) (lf 516129)) (node (lf 52232909873183) (lf 6051198666989325418510) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1812111379) (lf 3260743) (lf 7969930291925018607676) (lf 1812111379)) (node (lf 103915460059301) (lf 7527109346167288709164) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436416069) (lf 1022399588314824718) (lf 5436416069) (lf 5436416069)) (node (lf 9003056068993060733092) (lf 8117540248023215046670) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 50031738707987) (lf 783713205506916382) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550840499) (lf 138555109523502) (lf 12550840499) (lf 12550840499)) (node (lf 100949364644900102929465414) (lf 1044959918857977888) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484325) (lf 7674566193072293806102) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 7158066364012550996100) (lf 1121531563521933528) (lf 8191183119025716002848) (lf 7158066364012550996100)) (node (lf 87421577519247) (lf 117656804573268) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911276699) (lf 1144034164602519610) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973401685) (lf 8559955859918876213260) (lf 5973401685) (lf 5973401685))) (node (node (lf 11610988683) (lf 3408159) (lf 7231979452087373643814) (lf 11610988683)) (node (lf 1384489) (lf 8486340030305348829214) (lf 1384489) (lf 1384489)) (node (lf 14161584323) (lf 1117012568717344854) (lf 14161584323) (lf 14161584323)) (node (lf 9371950412022486253726) (lf 6493947546356924235790) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 10182981044251920580612) (lf 3424597) (lf 8560226103384309628990) (lf 10182981044251920580612)) (node (lf 8707709976289488486540) (lf 1117005968828907564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 1022407285298987028) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 8191075026037589147668) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 120409073868947) (lf 783720902088310828) (lf 120409073868947) (lf 120409073868947)) (node (lf 93091568025196665124454420) (lf 1135019268363616308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609439662223) (lf 1022425978204897318) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114718415) (lf 8117414151631694954518) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1237127) (lf 1139548160517701820) (lf 7969876233336327274528) (lf 1237127)) (node (lf 1318945) (lf 136354072666202) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 136353132740684) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584825607806998102042) (lf 6125057699778824273932) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 81605370723245044522893318) (lf 3375405) (lf 7674728336952530599984) (lf 81605370723245044522893318)) (node (lf 12416524453) (lf 1135020366398865438) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 139654889947226) (lf 125907840344261) (lf 125907840344261)) (node (lf 729169) (lf 8117288046444081840142) (lf 729169) (lf 729169))) (node (node (lf 118207768879251) (lf 3539291) (lf 8191345279398627213400) (lf 118207768879251)) (node (lf 105015240155279) (lf 1144034163662995500) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388921925) (lf 1022413882503069718) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899561) (lf 8117396136133673811988) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12684894349) (lf 138550143148078) (lf 12684894349) (lf 12684894349)) (node (lf 9002839869819446395028) (lf 1117010367412355124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027448465) (lf 1130506872911527992) (lf 14027448465) (lf 14027448465)) (node (lf 679987) (lf 6789122479731647971354) (lf 679987) (lf 679987)))) (node (node (node (lf 1187973) (lf 3211529) (lf 7231871364596804927524) (lf 1187973)) (node (lf 29140078338083) (lf 16913465477) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551866543) (lf 138555109769292) (lf 140200551866543) (lf 140200551866543)) (node (lf 51133398294605) (lf 7674692288364302270476) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 5435957261) (lf 3440955) (lf 7969930289725995352120) (lf 5435957261)) (node (lf 12550791339) (lf 1144039660281692190) (lf 12550791339) (lf 12550791339)) (node (lf 127007486189767) (lf 1022407284762116108) (lf 127007486189767) (lf 127007486189767)) (node (lf 64328208785445) (lf 8191183109130111352846) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 3825475609) (lf 3506539) (lf 3825475609) (lf 3825475609)) (node (lf 3288719401) (lf 8412553062806469427246) (lf 3288719401) (lf 3288719401)) (node (lf 114912724033677) (lf 1022438072027676698) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 8191327227616722354196) (lf 2056431) (lf 2056431))) (node (node (lf 34636831121435) (lf 918836587625283642) (lf 34636831121435) (lf 34636831121435)) (node (lf 16577454231) (lf 7600977394952135344186) (lf 16577454231) (lf 16577454231)) (node (lf 51133264076821) (lf 1022424880303865918) (lf 51133264076821) (lf 51133264076821)) (node (lf 1728691) (lf 7969849208440028119066) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 1335429) (lf 17114783959) (lf 6936768493214165762080) (lf 1335429)) (node (lf 86441664369572614550765582) (lf 138552156414028) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 34638710399003) (lf 136351924781114) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804250415255) (lf 1044959922616074328) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 11476787339) (lf 3293461) (lf 7969876235535350530084) (lf 11476787339)) (node (lf 56628003282983) (lf 7527082316872943042590) (lf 56628003282983) (lf 56628003282983)) (node (lf 4094042145) (lf 139652338729044) (lf 4094042145) (lf 4094042145)) (node (lf 140202699612367) (lf 5903633721598635327502) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 12013707411) (lf 3391821) (lf 8191327249606954909756) (lf 12013707411)) (node (lf 97318390243469) (lf 8486340038001930223660) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 1022407284896333838) (lf 7047094345) (lf 7047094345)) (node (lf 57731273252903) (lf 5903633724897170210836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10671579283) (lf 927828393717252126) (lf 10671579283) (lf 10671579283)) (node (lf 1466531) (lf 837768492375031860) (lf 1466531) (lf 1466531)) (node (lf 114912858300615) (lf 1130506871569350692) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484269) (lf 7231862349700968775702) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 303109) (lf 1121531562716496056) (lf 7674692299359418548256) (lf 303109)) (node (lf 122606218076303) (lf 16912523348) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150619963546) (lf 1144039662160740410) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136354006221000) (lf 7231817308207136849932) (lf 136354006221000) (lf 136354006221000))) (node (node (lf 13758734477) (lf 3359011) (lf 8191183127821809025072) (lf 13758734477)) (node (lf 7046766631) (lf 7600977379558972555294) (lf 7046766631) (lf 7046766631)) (node (lf 8338874188302428700867) (lf 138555109851222) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376071249) (lf 7674539167076483022862) (lf 6376071249) (lf 6376071249))) (node (node (lf 99516071190675) (lf 3408215) (lf 8117459212916736180292) (lf 99516071190675)) (node (lf 34637904994343) (lf 1026915279752036396) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107521035) (lf 1022420479438716948) (lf 6107521035) (lf 6107521035)) (node (lf 1621353597059760168) (lf 7010501419716539875348) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10805797005) (lf 927836090298646572) (lf 10805797005) (lf 10805797005)) (node (lf 103915996995749) (lf 8412643138097551884340) (lf 103915996995749) (lf 103915996995749)) (node (lf 8191291231262545068174) (lf 1022418282294476848) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040927409) (lf 8191210135125922136086) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 204817) (lf 1148555360443678942) (lf 7969885240535582031904) (lf 204817)) (node (lf 10805829785) (lf 139652607549530) (lf 10805829785) (lf 10805829785)) (node (lf 16980091061) (lf 1117010369022967884) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 7305649320498383061004) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 6420178585566483398790) (lf 3408175) (lf 8560181059691454447664) (lf 6420178585566483398790)) (node (lf 15637881001) (lf 136350045732894) (lf 15637881001) (lf 15637881001)) (node (lf 1026932878448541828) (lf 138555109965924) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986931216839938277408) (lf 7231862345302922264590) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 118208171532435) (lf 3490145) (lf 118208171532435) (lf 118208171532435)) (node (lf 96218744414351) (lf 1117019162968637484) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 1022425977131155478) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007725) (lf 7969840197942238478356) (lf 1007725) (lf 1007725))) (node (node (lf 14832279693) (lf 918833288956182580) (lf 14832279693) (lf 14832279693)) (node (lf 12416606375) (lf 8486484157588052852788) (lf 12416606375) (lf 12416606375)) (node (lf 1728595) (lf 1022438074040942648) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 7674566195271317061658) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1253521) (lf 3326217) (lf 7305703376888051138596) (lf 1253521)) (node (lf 88253503491431971867082756) (lf 17047683207) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 138552290213966) (lf 17114325151) (lf 17114325151)) (node (lf 16980353243) (lf 8117423153333391573004) (lf 16980353243) (lf 16980353243))) (node (node (lf 9731956877) (lf 3350935) (lf 8191327247407931654200) (lf 9731956877)) (node (lf 6862972516324592599178) (lf 139654621020190) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 1022418279878557708) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 8117414147233648443406) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10805780631) (lf 3359091) (lf 10805780631) (lf 10805780631)) (node (lf 11215841098488869093392) (lf 918829987132964910) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121509793800333) (lf 1022418281220735008) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 6936669408524805292054) (lf 1859755) (lf 1859755))) (node (node (lf 52229017165847) (lf 981886982274367546) (lf 52229017165847) (lf 52229017165847)) (node (lf 1107989974287270038) (lf 8412634134196832010298) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 102762974726248130400632852) (lf 1022435875822960708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564533) (lf 8191291202118238208026) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1335431) (lf 2023639) (lf 8117360113933724549152) (lf 1335431)) (node (lf 105014166282395) (lf 139651668041804) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550600218) (lf 8486466146488078221370) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976533143) (lf 6051171644292049518604) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 7453250302387237781643) (lf 3227927) (lf 8117540260117842952228) (lf 7453250302387237781643)) (node (lf 10847144904496058220550) (lf 1116991674238009374) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 466993) (lf 139652607197268) (lf 466993) (lf 466993)) (node (lf 122609976598687) (lf 7010438366023221690382) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 14161207443) (lf 3359055) (lf 7969876249829001691198) (lf 14161207443)) (node (lf 130304007577741) (lf 7600977387255553949740) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270279) (lf 1022425976594284558) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777095) (lf 6493974571253223391252) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12550627475) (lf 1026907585519583262) (lf 12550627475) (lf 12550627475)) (node (lf 1482805) (lf 1135009372758818868) (lf 1482805) (lf 1482805)) (node (lf 131405666967751) (lf 1022435873675477028) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 6936768487716607623190) (lf 7449731119) (lf 7449731119)))) (node (node (node (lf 1351813) (lf 2072827) (lf 7231979448788838760480) (lf 1351813)) (node (lf 122608365592727) (lf 1026938371845161046) (lf 122608365592727) (lf 122608365592727)) (node (lf 4094124085) (lf 138555109621818) (lf 4094124085) (lf 4094124085)) (node (lf 1117012018962432152) (lf 6789122472035066576908) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 43432789811215) (lf 3260709) (lf 7674692308155511570480) (lf 43432789811215)) (node (lf 3825606697) (lf 8412634118803669221406) (lf 3825606697) (lf 3825606697)) (node (lf 55530505183301) (lf 1117018066544001114) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376005665) (lf 6493974567954688507918) (lf 6376005665) (lf 6376005665))) (node (node (lf 1237015) (lf 3211609) (lf 8117540277710028996676) (lf 1237015)) (node (lf 91277957943850287122169894) (lf 139649520140332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980235) (lf 1022425976996937748) (lf 13758980235) (lf 13758980235)) (node (lf 136904835916005) (lf 7969732111551181389844) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12684845205) (lf 1026915281966759980) (lf 12684845205) (lf 12684845205)) (node (lf 101716973625493) (lf 963869282075836468) (lf 101716973625493) (lf 101716973625493)) (node (lf 8781650092016033906830) (lf 1022424879364341808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15638077617) (lf 8117504223624242528278) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 598041) (lf 9408965512754617893054) (lf 8191291205416773091360) (lf 598041)) (node (lf 87650737709102135901454371) (lf 136354743771236) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228341807) (lf 1117012568046256204) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675210) (lf 6789194529629104635916) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 7600842271574514024582) (lf 3522863) (lf 7674692312553558081592) (lf 7600842271574514024582)) (node (lf 3959791659) (lf 1117010365935960094) (lf 3959791659) (lf 3959791659)) (node (lf 56630687899719) (lf 139654621610086) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876195) (lf 8117315068041846112270) (lf 1876195) (lf 1876195))) (node (node (lf 1253401) (lf 3457381) (lf 1253401) (lf 1253401)) (node (lf 131404458745999) (lf 1116991675311751214) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827939109294114947084) (lf 1022439171270885398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 614443) (lf 8560145015501272629268) (lf 614443) (lf 614443))) (node (node (lf 990879889287708812) (lf 981883683739484212) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16577454265) (lf 8486529193584326639668) (lf 16577454265) (lf 16577454265)) (node (lf 14698602707) (lf 1022424880169648188) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 7969732114849716273178) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1646745) (lf 3260685) (lf 7674674287159932289060) (lf 1646745)) (node (lf 99517413499043) (lf 7527046288075924013086) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228358193) (lf 1117012568180473934) (lf 4228358193) (lf 4228358193)) (node (lf 6376087639) (lf 7969930265536739541004) (lf 6376087639) (lf 6376087639))) (node (node (lf 10805715085) (lf 3178821) (lf 7969849227131725791292) (lf 10805715085)) (node (lf 33538393350157) (lf 1144009974406823980) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 882782501033508876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644005) (lf 8191210130727875624974) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12416393365) (lf 3252619) (lf 12416393365) (lf 12416393365)) (node (lf 11879702697) (lf 138550142730286) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 1022424878290599968) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 8117261029244364079126) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 17044242358287) (lf 1035930177802911802) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515577) (lf 1144026468021010490) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 1022431477910601798) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114357) (lf 6493992592248802672672) (lf 16712114357) (lf 16712114357)))))))
set_option maxRecDepth 524288 in
private def p39337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x102422d829317da09d46cb4305a4ba1d4c3df927b108229ec9398e0d0e8620b431683691b5649fc041863506091c6e405860512761c6a182c84119c232ec40588430d521a946678cab0bb619ac33e8a7b108a310c3bc876f1bb219ec6f885b909b613fc25586050afa24d405080b713122d7446782df08821e0c1824df190822114621824101aa37c4942c45f172549fe4208cab24f649743a98a7b24e62114621882d0f7e1d0c6d586e710861fa43ee877900ee04041c0863917264a1422f867b1be215f493f84d5250f00b41564e0d9082210c66787790ede3834340867f191a32ec2da85bb0c6a03ec8cd52859082210c66787790afe37643378c72925724ac941c98510f537666ec84a11b114a0611f83f8a4ff18d493f4e0d9c1a1b546c6527f810618e41c0847b24fb056c1fc5273830a49c608280829be337c436a8d7ca4c3013c02883f8a4bb49ec42087dd0ede1f543e187c1106249c416981091bca37b653d80829bcb210453c4daba4f61f943ee876f0faa497493992610e921f0c3e0870910621c2c16981090082020c8d1876f0fca1f743958053108a29ac5048dab088210fc4e1828913cd36ae6f68dab0e2e379293dc7dd0ede1f543a887c124f314a44175277820e020a93ac0b3065d49ce938874924c149c63ee87d5105e061c418526f82f60fda936c8bd10dd497692e9260a4d7102422d5269870a020a933c04d06cd49965328a67010549763f2876f108a1f543a4925d0f861c2c18a845aa4c703f404152619082336a92fc187010549763f287dd0ffe1d2441883bb0e15496e1be87a706c9496620f924f0c9d495e2ef84b309f548fe42186630cc21dc491f5255a46619943bf85e70bca0bac929c2e7005d45960cd844d22c949461ce839b23e111be42087b108dd493e47a88fd129d493642088150f522162925c10504b5488691088589273260449c52498f122fa2493c959124d491e0c382d3248b0424041524391fa23d24b1c97512c5476e3b091db11e1490627c8728a47f1f8442f523d8ece1d8c23b9150a477177433f8646a47320f40c686830c9548de230915e923f262448f471d8db61c7291ac0fb01b148ce3ba87eb0cc948c6271871aa45f1e24425522d85a6104a915c5c90b7148a629c8578a44f149c04151f7908a456421c915d07360e748fb48a79306229a439c87300c54566422877d05e60bd48ac48e992a223a2912c7250ea921ae43588cea4471e2c3e052218fc610ca90fc96d0ec148763d18856a4371e3490cc543240947ce42287ef07360e748f98666a42f0e548f0521585de1dfa909c0d50b7518ee0cd863aa41f1e64907521185d21134907c0b7065d25164c48944a41b114442287950cf2213a8bbc84522ed21763d1885c92af1e948d5486790ce255a8ecc845072a476231dc845072a11a421a46378c6e01fc31d520b81a20e1a904c2d5070d481e42281ad23d918a640f815b07f9188e31487e10c4548163d2877ea40715142a0802ea4031b843d584f910361cba8f4c53923d147fe40b885688df11bc42c51fd88ea21628fdc6e10dca0ab24b4c86b12d21d824a6c867129947e605b8330928f261c4a351f78a9247ca8fac09d035e47ce2a3802ea3e314fc29d802ea3df1b8c372802ea3db177c34a8666a3d725d448d51e98f3246aa8f3c5db0cde191a8f2c6df10021e3c38551e38dbe1e4c8d551e1903e056c1fb48df8fde18aa434c86911bd0cfe170833e8e3b138c38e51df831a3f7249dc96312ea24ea8eec7611296476e4ba896ca3b311a421951d78bb218128eac5df103e1a548e9c15b0c5547464a289891229473e4ba88daa39b044c09e487392e621ca8e5c3990fe2047c1fb43d3807e0b14130828e87930f243ed83d2a393177c33051c78232045c3f8405580b2015404380a4a38b0e3c21951c3903e05728e0c38d07ed455640e91548c1f181c30787f0a37f00f40bf80828e4f1b84393877ea37b20141e651bb84c20a328dcc3cd07921ffc40282d10ea946de02984b10a7213ea8dac5990ba946ce02882e505ce0ab28d8d1ab0efe210c0d951af84ce0bda8d6c51b0a3a15e28d5c84505d21dfa8d4c1870a5a468a8d3c5390efd469601d83250aea02e28d1c0510592020a8d0c65d0efd467e1728799233b14f43bf461d8c3a18643f8519b80a614840415199836a06e41e851978392073c1e848bd930a22f28cac18304b524264c189088433108c10c919391da261c457519188ca031410a518f85d20cc40e28438a31b20fc3c788011095462e2958082a31325ec4c088eea30f01dc31c496f923a1d84433896ea30b17643178604a3071ecc2df51638bbe210c8b186670a8e13f28c0c98911d5455e0ad824c8abf170c298855ea1fb455c33350fb89e600ba735d0fb1cd6155c87e517f81aa0d928b3c6d90fee1e0c8b3517d928a176c261886b125a17d28bdc83f0f2e11643fd884aa2f31b7c3845177886a10dc3ed876b10a145d61b48302a2e7210c29e8664a2e31494417516f9086177c34885430cbd45b642185df0d22150c333516b930e23b28b4c38b0835459e13a86f6a2cb0ba421b51638a86177c33351618956146c3fe84d4a2bf20ec0c6841ea2bb19943f78438a2b719c42fa51598cca455e2f285e7005d455637087ad05561cba8a9c4b10a05454640c885e8b1f1a1429884e30b1d) (ReplayFast.packedGroup 6 0x1bac008886512fe21f40558e579cd220ac74245c5a2820df4037803b002601940208e570ee21e943dc8a2701b615f478185c51429395e8a0837d0f820954037801300ca010481a8ec70616036c2cd877e9c9b00f40208e2f01d63cc2714c03b008203940718e430dd63932065d28f00823794530927b2516415453487ff13ca28dc3f987db0fa6262c018803f060a032c72b8299139a1e9c3e187c106fa3a3c095806310de261443d8e2924e2130c803848f213549c601d80310026019401f8a15014e172491a8e1ea13700fc0208ed7069e4232714c03d007600fc23983fd1c5208bc1a481dd0876116a747c03d00ca006401f80751d1e3ccc2d084fc85334a2c534927b0ffe279451b80411bca29844c58031066a3d6c84a812b0252018c436886f13062614430887b014a00ec018803f0082395472784bb0532004284ac06f007a004c032803f1d1e3ccc06d85b10b421f027adc33500de004c032803f00e60be41b583870f863b4c3d280da9caf279413a89c122820df48188e33939a27941388275131601bc01d8031002601940208f5b074e04ac094806310da21bc4c1898510c2226c43d8011014a12ec73a8e631c460f7406b8e3303d20502065d28f00823794530927b2516415453487ff13ca28dc4c5803b0062019400c803f00ea395c4e687a70f860df44e0827510e2032c063858509fa3ccc095806310de261443d907b0986029c1288e38a0f700fc020906f213a1c5c84a5077942a41ae3d285c90f813cc679386eb1e6140c622e8a791f2f1e8c42c4e57946e01046f28a6100e20054032803f1cae07a40628a270f4a1f0c3e085c9142a130c818900703e607ec3698f972136425c308815ca0630da40208de514c249ec94590550ffe27943f9846304a23d6c81f83a7206239e69388a789caf4a3c0208de514c249ec94590550ffe279451b87f3060a269c72b827509c2270422e845f22ca281a72bca69131600ec0188065003200fc03a88710192161427e8f330256018c437898510f639e40528e5d1cae1c5c7274e79866a01bc03982f9070e221601f836b20f641dc38b906a89c329a44c5803b0062019400c804100ea09d41388f5b025604a4031886d10de260c4c2888510c221ec0648011014a161427084bb09fa39e27adc2751382262c01e803b006200fc0208e2f014a21ec4c2886f00c6100c948833105d2281c21f8f530dd63d6a948c43d089a0eb450388e3107a0b844c488eb0835450601d803f0f8643b63b9832c9c5f00f401d80411c5e1bac715505594d21ffc4f28a37007a010439984c1251a3d9c82a83a721da20ac3699140a51f4a2c93d87d300ca005c0398305055a1e9c3e18dd91e73216453c4ed581ca038c71c4e299d7a123c76a4871807a00ec018803f00822224442897f130621c443c8063025638a479c84c3014d4a3601f80410e66130484e528ba4f61f4c18287a10e521f04945859d243a29e2945d27b0fa64a243d0872900ca006403a830509f629e490e924d0c1a0f6c41b52898f421caa943c6a1243940c6038806f007e01040f4825104b6400481886eb204949ee1828a79101a1e8c41887c310b20da423b89a704a249c622e83ff08d611d42048a07139a279441e82e1071610fc252841b24df460447c4f3b902620c2799c03d007e3d0c79d87171e65379636f8de4a4db0e541fa4de58ffa1d2438443059bca0c12935c97512bd49864208845069e11ea92ec97f10e2018a6f8c06324da09da6f6c179010537661a582ac9ba749cc6de8832927b24f46e4c983113536f60c1927092f3261c4bc87d0912326144484d89881a020a6bec063014a35a6941886e9a2b04340a149358cfe1a0463d476f99621a146414305a4ba1d0c3a9927b108621043f487dd0ede1f5418287c71afa20cc9308d151b12020c31a81851ad2172449a4d89820e174c6b4c8430cf637646b3cd690cd619b46284d158fba1f544198dbd108221146b3808301fa173c68a8d8908f5359e31a8d669b1319f43f487e70fba37240ad862b07f24a1c27e4d159b7a1dec3b7836308e634526b4cc610ce2327268ac67d0fba1f544198dbd108621043bc876f07d634542e785bf1ba6020c2798d67830a362268ac67d0fba1f5441988430fce21146e486350c56020c27e81070ba6009c015867b036634546ec8d67040e19145734d679ace127c6b44d89908637242e4867b0d821acc6c44d158d8234526e9c5cf010618d435484ff0b7d36f63ee87d5106637b46e9849f1b7937b63f487dd08ba37b46f8926f010537c622e877b0ede37c26bec76f060a1f1c92e875324f61dec6be845d1bda10340418df181fa0d944208845250a310a6f6c45d0fd21f746d5c04f00a20ff26bed25d0ea649ec6be840d1bd935f63b783050f8e03f40838dab10821dec4228d7d1be210241ed836318862fb45c98b5d087e0dac6dd4df19b5621149354daba4ba20b43b783050f8e1d0c3a98dab0dce49ec3bd840d1bda040c1978df1065937b64208deca4ff1fdc706c98112f61f426f8c84310821f9c3ee83bb051e00b400f8083020e173c6be84fd07ba189c6e489358d4a24d26c6c983110935f66de84a31af924d649a8d8c9b93210c4208ccf191a1a2c65d493589463722182d25d1b5649ec18287530fba1f5441986e7108221146218a7b081a020c1c28b5d0882)) (q (ReplayFast.packedGroup 6 0x304171887090f740c44068a7890e31b6439a89c10f060dac16e86f10682256c4c488d48e6b00f401d803f065a0ccc16d82e9087a281c41e841b07120e2c4f285c588120f3a171c5c10db201bc0098065008223ac478898912ea256c49286f10eb21e0450a85c9144e036c2c886c11d8d030604487bf0e6201046f28a610db201bc01d801300ca00fc18287d30ffe209c81889e504ea2704196833305b60ba421e8a07107a0e2c20d88eb1312256c3788781142a172406d8ec70da63c12044c0411bca298401e803b007e0c1404487d70fda1ddc06082e307a20cc44f289c1088a09d46ca42e38eea00ec02081d3037216049198a37142a359c2618df8818300fc04480c105c635c2060c0890fae1f7c418876d0f821f0c0208de514c203041be89c104ea10244f242e381121f5c3ef882f00e201d4182863914f2094494389a681831cd451b86e114d201cc0328017055a17144c582e301811cd6037807305f20e1a2e2c73509c30ac46da42e39c5200f401d803105c6130426186eb1a16363c6a281690ac50b8e01e803b0062010467e8d7f1a7637f404281690e6635f2065cd6900c503063708a6900de004c03280c109861bac50a8d290b92036a060c07300ca1b8400b82ad00de004c0208d1d1bfa36b406d87170b4237ca044d27b0fa6022406580c085330d241a7843a81971e9c038806f060a096c53c847310b1030618280411bca298493d87d30fe61ffc51b928b0196022414c89e505c62734060903109c1030601d803f008203a407180c11cb2395451384c310f513860398065002e0ab4534928d003201d427084c3142a1714799906b09f917164e6806f007e01cc09581290be617144e08387088a0dac83981d320f117164c5803100c621b44c1889b007600fc17c85c50ac6269c0a08e53044a38c2270c07300ca005c1568a69251a262c01d8019007e010403a8e5520f6021427e88710b0a171406442e3a51629a44e6879d00e6019400b82ad00823794530927b146e0c143e987f30ffe032c0448299251a279484a812b139a093c4c580311eb640c44e0914106da0da41a088d51312254c27084c30be217cc171856301de221636b8a790cfa48722b1c0631ad202b2171c06f0076004c032803f1c3e0b8c72944e180de004c032803f00823b5c171908c8533093c53489e504ea27048a0836906fa2734818879d06da13842e289a70ac60a641c58a0708d245922b1c275138245041be89cd06d203a407180c11c5e289c06187a511f61f044ba85c9123628543c084c30ce2158a270c24f00de00f40098065068223544c488f9018613843758f5f05c63a4a270c06f007a004c03280411d220b8c7ae436d807600fc16d82e108320cc214cc9e504ea27048a0824f14d20df44e6879d05320db42e289a709c21ccc2608041224a1ba623b8a788b8b01c4037840183d2096a1b6ce330e661304037801300ca01048928f0905c708a406b429984ea27048a0837d139a0da414c82e30682235446b8989130e23e44b5840101870e9c1d484a481134a2c93d87ff13ca28dc0208de514c200ec0328017007e01cc37480c3139a0ab42e280890716281c4428f5b06d91716037801300ca171472684c320ee036a061d27b0fa60c143d380aba3fa29e2044c6e9019602ac51b80411bca298401d803f139a02240618085144e39543d284c30f8221ee2e48a148113032c05589cd05c64a2c534879d00e6019400b82ad0dd201046f28a6124f641543ff89e5146e1fcc3e986d9131600ec018803f060a42540958f5b2062018c4e0886f228226141b4887b0682236446b8981130e25ec476896b0112130c2f580ad1cba393c67887150fa1022601f8041200e126c04446e9819602ac0208de514c249ec945905514d21ffc4f28a370fa60c1413a8e85138245041b4837d139a1e7481882e305320d0446a88d71312261c47c88ed12d610041d383a9094a09543ff89e508020ea451b812b074e09d44c5803b0062018c437898510f6022426185f10dd602b472b4089938200ec020808919fe39b420d8419889a281a044c9c10db200c40208089010e02b420c8781140e1d842268de088031b6401e8e2f0112100437586ed1a8e1d82200c6d9007a010469e8f670dd21d8214cc275138245041be89cd0076010406180850116289c71787a507521f042e48a15098619c47368e37038e39ea065d28b14d249ec3ff89e5146e01046f28a61007a00fc39a82731e8642742f890a11056100484140ab80823794530927b251641543ff89e50fb6004c0328305251e02ac065838b140e3a144428299139a1e9c17784671d1e1f0c3e0877f0876166c0cd9234910b00ec01f80bb1d1e22141b64e8f8f4e0bbc2338366910b0be40378073139a0e1c9458a6900ca006403a87c30f4a13f44424e8593ca0e2c503803b007e09d41b6c9c104e30ba42268330815728dc0208de514c201bc0098065015609c42e284c3142a39341b689c122820df483580da86db49ec3e9830505f20db473487a7069e3ce2734c06f00e60e1a726c271007600fc70f80eb1d790db6037801300ca00fc3e587c30b921e9c4e680db06da3b4a2e2c03b007e010480380eb1ca909c601d803f1da902ae93d87ff13ca28dc0208de514c2262c01d8031060a09d413889c11c5239341d381290752171426184bb0be2) (q (ReplayFast.packedGroup 6 0xdf4172832c81830db40208de514c2022439889cd01821cd44e087f7060a21ec01f8297043217141ff849f0c311cd63fb86d90f060dac16e84450de61c6618186e992ba260446845c5807600fc19683330e6a0ba421e88eb140e26241c588e30755086640980411bca29841cf89cd011200fc3ed8829146e17142618a150c32154410c836b138118667ff84a120e1171601f8041200e41d424e907c852f01046f28a61060a273443d80c100e601940448743002e0ab4534806f007600fc1b487bf070e0be42e28619052e23543ad87570eb21e0450a857d0b0614e429e877d0cd2289c5298331018a10f44d386e9110a0e241ca8a07083623d451b88fd0d02176c4a786468dd300fc41686e9200a4244368908e852f00fc020900720de128414b891b20f918664e6879d131600f401d8031007e1c64442882d0c3221c4374906d1e6e40147299091211e0a5c0b480eb0a22155c2b1487180de004c032803f134e035c1288ebc8c3301bc0098065007e01048468ed70dd2035a2e2c0890f7e1edc409804100e601943a18017055a273401f87db10520fe41fa86190176154480388fb0b89186651b808910521f6c0378073070e1efc1b488130082379453087f7073e0c1443d874314d21cc401f8219142a130c438900686db2794171c7ff05c503061b680411bca298406086ed007600fc2a882e313ca09d44e0861911aa226a476c7730f8d23562a8861905c6279418289cd10f602243a18a690f3a01cc0328017055a01046f28a610db200ec1b487b711aa22141c48395140e20f4170843f083623c44ba896d0a5f1d84297857d0efe285418585530a9e39ba46ac8131e721ba44d382511cf118664098305139a21ec044874314d21e740208de514c21b6401d803f0f6a1efc39a832d11e20b6c1748975140e25b441e87611e720ba44e686e9134e11ec062921d144e172434b8a150a66294a2a8c813139a01cc03280890e86005c15680411bca298401d87db105228dc1fa84c3142a34a446a857c86db03041b680411bca298401d803f05c6279413a89c10aa2186444dd0ed0f8d18662a880c106da0b8c4f28305139a21ec044874314d21e740398065002e0ab41b487b70e32221441686191cf2410c3679044910b204c4198cff07e91c661c48395140e20f4170843f08360d04377d1cf11e118664098251134e1ba479c45518082379453080c106da0b8c4f28275138209cc40986ef0dda0c144e6887b01121d0c534879d0db201bc01e803b0026019401f85c10f7e1cd4196833311d623c447782db05d226244ba8981140e254c46d896d12f620f41a083430ec20dc42518619106618b438c80db0b9228542a888848e333b041d38e8c8c330b8c4f28a070716270440989cd10f61d0c534898b007600c41ff882d2522186472090450aa605b428885628c33281c1c5883d00de004c03283d50fe2175c37487d101ae11ec4058719243a291c30c8ec886db01046f28a6101121f4c3ed87ff105228dc4f284c304ea28544e08219860a273443d807300ca02243a18017055a29a4020803b007e0fd41fc813f043215f42c1852f0efa14e429e8669065a289c52983691076176c37489a70d1e191c4a5897511b60db210cc9e5011200ec01f8041060a1efc19682db0efa0ba453c8581140e487423b8675107a0e2c33e89a714a6063410c40c1860a273443d807300ca02243a18017055a01046f28a61003201d4060889b11da351c3e3896b0f4a0ce451384fd219e16248664d47939a01bc0398369070e0b8c6a387f713c9351e17c873100820b8c4f282731a7a246c73c903e9a7b0b8c4f28813007a01044198d3d1eba0e9c8734d3d93ca1b6401d804119fe0e241ca8a07107a0b8421f841b11d626244ad86f10f0228542be8d298a72171267fc071002a01943f883f90c161ba40ae491b931620b448d80e5007a00ec0188041223a3d7473a911f02d2021405285150195246e374891a99e346243e848ed913601046f28a6105c627943fb88ec92d7404425190a691db01044e6807300ca02243a18017055a0c1443d87bf12d63794530827511da27024b5d0c9067242ba44dc0bb00e601940448743002e0ab44e680411bca29843e987db0fe61ffc41489e5113609d44e083f507f223b42e287a511f723ec48dc251134d23ee032801900ea056c11f84ff0b7923b6182887b01121cc40208de514c21b6401d803f0f7e0cb419982db05d210f4503883d0716106c475898912b61bc43c08a1511ab17242e2ca27018a29e423b89a68183030451b42e3807a00fc2e240c1860a21ec044874314d21cc40208de514c21fd406088ed05c62734037803b0026019401f80410f8e1dcc3d2832d01b627041b58ee485c700f401f82e313ca17161c685c485c701bc039838705f20da453489cd0f3a019401d8013008209cc1718a1511aa15f4763853901b52356534898b00de00f401d80310026019400c804100ea28542be8539144e13f406d8f011d22388c26e816901d6158a171c7f50db21e04378895b1312235417148ed8e621ffc41489e504ea270444d84a310e1226e01e80411e4e0e9c8124871939a1b64037803b00260194020836d11aa26244ad86f10f0228542be853901b61284776436d8f3a0b8e1b6834081830c144e6887b01121d0c534879d0e6201046f28a610f7e) (ReplayFast.packedGroup 6 0x32602280c8819f011406740cd808a033214ec04905390a7e024829e8537012414d4133806a04ca265c03909950a8602482a0825f00d409744e78096139a274c04b09d1139602584e489d7012c275490f930e245a43bc98910ed21d64c48874920b25cc48248c992e6232245fc973117d21fe4b9887e911725cc445490d92e6243a008c97f0021240e4bf8902918f25fc463489f92fe227a449c97f112523f64bf890c916b23f445a493392b224ca48ec959123922ce4ac88b2928725d490f425f9302097a472c98111c924be4c0892e920f26044ae48f791ee241a489c8f71285240647b891291c325444b348cb92a22382461c951119523064a888c090c7261443148b9930a2402454c985115121864c18860916f260c46147d192fa1f4243bc9770fa11d864b8876084bf22e412f4875916e097a031c87700c521be43a806290db21bc031486590da018a008c8650021218e43180108ac3130c3c087f50ac20284198826d0ded106e41e841a884720f4211441d907a1072210c83d0841192e41d864a8c9f20ec32746479076191a324c83b0c91193641d864c8de71b6437946f58db21bd237bc6d90ded12c602984b09afb014c6be4d47809a351a50ac78d14291bb642086ec9e6321047cb4f09809a48d2782c6e1251125ae2e4896a91b71e2c46d4f038f324842182c83f06093c0602992569ddb21148b24ee585ca496a42ec84110b93b5e41f922e9dab210490e4ed3908247fa764c04f23853b1e01e91cc9d27210c8f64e9190864722747c84523893a1616291ba9cf3040c8d242ad80a20ab227fc05309fd140e029850289fb014c27e44fb80a613ea280c0530a0139d6029915290b7210442d48599082216242bc84110ad217e420885e9cdb21048a8428d807e0a32331c8430cc5198642186608877211421d46679086199a32fc8430cbd19964218664909b20fc426426b8dca09aa25bc6e3096d036e02680da81bf013406f472f8dc21cba0aec04f02b9037602680dc81af013406b40d9809a036205cc03b017104f601e813c8e171b7c385470f8dbe1c3a396c6e10e591cae370872a8e531b84394428b807e0a2a149c03f05250a3e01f828e852300fc14844d38082134a268c04109a1135e02084d689ab010426a44d980821362219c845086510d64228434886f211421b4439908a10e2386c6df0e191c4636f871090a320fc428484f907e213a425c83f1095212641f88489bc301346f0491b807e246a6f2c7871bc908663c682189cbb210c9194e5780a247ea729c04122c1218643080109c9f035c04b8e4d81321dfa259c4ff0dc612cc3f84e418fe204947174e378eee0bd417987f11c6717842f1802e9c6338c481b86cf207138c636a86d3221d38be3bb8775013e47ba715d28107e938a67149023093e405a714c4a1094642ca711c02b0046152a70fc1e703c2023c05c4de181fa166c6a34d7d8b2e12c625884fc9ad31f5c3ef882e9a8f026406c4d3d85de119c1b24d29809a01441b1452f8dc20aac2974cff8ffa1d244174a698f0609d41814a53872a11a43144a4790221e943708743248128de250901e944f14c42e18590942b0e1446a495f881a257a4d3c40d02a60fe2384c7fd22e21c224c5c8110c4a1f644194839a0a21bac8054837906e1f4c41c497b8a8a034c04f496d82f605e4419496b8f4a14e42dd495f8816020a492c8130ea6102c418491b80d6007c14748fba0823b142c4904291eb3b1c7c681ff1fa923ae7ed8f9303fe3b3a46dc7a50b921f1a46ac7a50b9e1f1a0a8c813081a05441fb48d38f4a1d442e687c091373afc24f8ec0910b0ffc1d5487b8ace46d2435c86b11d521c63ec860b10651d6636c895b11c61bcc1d5873107fe20c23abc6e10a5d1cd630a86388ddb20347cb4619901a11ba304c8e70aa725d446945518f4a1f0a0c9c8a70325153e17091688a5f1d0c407928888330c2c3bf4297847206ca138c7430f421f0a061c46b1f2d02ae4ba8924811319540d940658c121fc2018c031060a01943ef876d0155019601887df01121d0c5348731008237945308305139a40c417189e500ca2704060c2750e6901964e6879d0eea1ddc398803b007e010419683310f7e10f42be8a1508321e043fb86d9107a0b841c5841b11d623c44c4897512b625b437887610aa6153c6814031852e030401880411bca29840448731139a1b64182887b05c6279439a89c10fee00ec01f8271140e20f4170838b087e106c475898912b61bcc3c08a1500ca0cb4199877d03a61602032c041011200ec01f87bf0afa160c3be81d3066100c617180411bca29844f2827513821fdc18289cd10f6022406087310db200ec01f8271140e20f4170838b087e106c475898912b600c419683330efa074c2c08a150f021bc42618a3680630c144e6887b140e20f417089e5087e0e2c20d88f112ea25b446d88eb131223e40208de514c209d44e082730fee02243a18a690f3a01cc0328017055a030412787310db200ec1b487b70f7e030c1a084a507fe100c0188d3d0dda14ba018c305139a21ec503883d05c2279421f838b083623ac4c4895b0082379453087f701121cc436c898b007a00ec01888270aa21bc47b18e2b1ec21e0428a80e30ac509c601d803f04e117161d5836d92be25d447340c181820a5e3d38305102602aa10cc03b007e)))) (q (q (ReplayFast.packedGroup 6 0xaac39553698ed21df419553678f2e15d6401885087f715a42ba877e87e70fec3f183f2a6cb05b4086860102894d8e3068638a6c3168406d535f916e0a72989c0f726254d7609087f0a6b704340975359871a1fc29abc265051d0f1e1688029238e0f1c9aac6ff051d220602f805b00c209dc46088971102001e096800701494d4e99f8276a6a317ec31c43d987ca0f643f8534f8e0213529a6c5a126814d2e2b584d0a693043c097534792e622749a2c891025d4d0e322932ea6831cf427e533f9182225a99ecdc902894cee2558dbd0e7e1352995c08526554ce69418886a5d304b49748142a66f0e9c096889510fe22fc053800904f54cd603b85d4a6670e640175331a60e2222995c0c92656221a997c111032a050c44f88aaa65b1bf426a532ba506029a994c087014a06544538878a64f023407b80d8a64b1fb43ef83f8a647150c34c8666a1f738cc980862102ae43ea990c2cd051d4b9e90192e6a63f0b3c146531d845a4c6e0829194a63307cc0b193090222222444f8142a44f010491353178e021362585cb9f08822c2a98ac445087e2c6a989c08d01714c463178ca0a61f1fd43fb8bc4a61b445c88786bf20714c2e678854ea613022c0645307913e0502982c2b30541498607d834f24c2261a39dc86f11c21cea981cbeb0ff232a2980ce330c490d0617083409b7b146c6de52ff84ba09da97ec31705194bee6a283a91b454be61a780fb070d4bde020803b0af94bd623282e12322464c20f52f3902621141c787ff08721ddc3f852dd872a4b72978c5d90bed4bbe07c80dca5db1eac154872ea5d704b4974c89111394b9e3d5877ea5cb07fc762491f923e2452965c39508d64b2c96652e38f024aaa970c87f11294b7e1c5843f08394b7623382ef087524f649e8630a5b720343fd882ea5b338dc21952d78f2e113c42552bb90264aea96ac39508ce4a92969c2ab07f924ae49580a8a5a3046c0ae52cf88c60b7494752a585de4a9487650a188124282966c81908d62162965c77308754b263cb884aa58f0e543f852c58d9e15728e2c62d23894aee3ff92baa5871eac40d84f90e511bce13a87f70de54b06408882ea1430e34850527b9006212a4c0d27b1302212a4bac8190f6225d295fc7fb10654af61cb82aca577102441952b9871a10241e552b785ca0cba95ac2e506c94ace40287f0815b03ac05652b1831a1082957c27507554a6e235839510324a6c42c52ad8bb61922955c4c30ded4a4e2249292a5530e3c71b8e8ea54f14d43cf8594a54b071c21d52a38a6648e2434d2030efd1d864348760a54338dc21c529f90361fc28fdc7ab23f54a764029178a5371dcc21d81c708654a66406885aa52f0234017529585121c2a949c38f086937663cf8dd8a5230bd421b528f818a1e7c1a0528da4ba2222945c08100fa1902944c0c50f3e289a943c77d065d164629a80c50f3e1642940c5390d4d26063b1876b130149ee3e987db10b21dcc2195271830a190492dc07b04b54966223832ea4af0e3c1e65141889a450292acfc503e63c42191c3230efd490614487930e2148ee29e91cca46b0b7c1c58420a4671e5c22c8850a463110416f841ea45f1ecc3bf522185d210ca90fc53d0cea199290ec38f0fe145de2289176a423025c06f51ff85d23a3a8fec183010547ee27c85b4a3f31fc48f6c4af09a1479e40a87a910ad47363cc80b70afd47263fc8e0ca38b1cc441751c3834e47da8ddc265051546d607e8364a34b12ac27d518f8f0218bc3fa85d90ce2462626185f50aba47ac498516982363b22031c8f700c545963c788011091458e4c385b88e131d343845161929a1f4284dc78f2135457626190aea2b7025406b51538ff63e342968832a2a3061c320514185d210e2892c449087143f643788c3053518163028939129143b61778432a1cf06347ec50cf84ea1d62864c09501bd4196809871720c93d0e3c08f42a15f19bc7af8916a14f130c31785d90fea456a850c7ff079942760a28dc910c9426e4009178a12b1e544245091812a3c22846c09501b1420e4068856a0fb1cc43168836a0f719b42998958a0ef19b47ea50758716108a838c6f120df17d44998960a0db1e5433988488b1f170c2c7506b81fa037282ac0ab1295410e3ca884aa0831ebc76950318cf21e54427501f8f2a404633c88489fab14cc3234f97859a0a4a7c6c7fb10613d9e2ed8f638a6a191a7afc5f51ebb24bc4a44f5b8bbe197a7a1c4c30de13ce617084229e6f2034799c7af10ad248e49189390c09393e07d80dc9bb30b744a145b78ee216da6dec4ab09fd245e29989168eb31fdc3ac45638066158a68ac84324a9269e41e9258931321148c74987809a393a38dc6db0e35261642190fc8e131b7c3844983901648c24c0c841244125fe029916292fb21148ae458f8f36163a4bbc811134d21c63f08870818721040614975908247f214cc8450531153e41e854e92e7011c68a497190824a1a4b3c0511bb125761698dbc92b320ec91d49518f3247e248bc83b23cd107e41e841e8de31b64378412d806a04b213cc03704f109ee01b827a84ef00dc13b44c78072131a262c0390989132601c84c8815300cc05440a580660292053c033014d02b601980ac828b011c0a24143808e050a0a4c0470291051e02381468283011c0a04131806a04c2063c045018d) (q (ReplayFast.packedGroup 6 0x50261629408a9a7162406454d183fe4c229c3c035270d533e01a816d0a2a4e1aa66c4a70e2e139aa65c23522b502a604285570151511e3c69446a6cf05ec9685041807603fc041492b8a1e03a42ab80851256171a2cdc59b0b4e1dfa2a7c43f08be153a2d8c69d208116ae22a936686a716ac2d8877e86930d241a9877ea993043c2f99372a98f17c4447812ea98b08cc96854c38c02050a2b4c1030ad2024c05c54c1821e0e9c09654bf8dfe0f4aa5ec17b0c220572437c0490a1a1c5c43794bb91860a7a30dc61b023e0572a5cc5af09f5461e03d9186a4b7061492d9370a96f0ac412e827aa96b0b5c167870aa96716bc84654b182c204341019346a95f1754a56c78b0b0152ae04b834901b5462e084918aa95300e42888872a94f148c9a554a58116031a6eec80310020a3a6e8c7970fae11644254d3f8902121c6ee4d319a621c5c69f4481892612046e854a3812a47baa4fc777293d52862049428a903013c02893249b2752046c98dcd075234d2a4fc33129120cbaa4ecd2d02da3612a4dc161293304340a054978fbe1fb4114822307f951fe29486409c1f51ec6fe850f1c1d1386a3f84e11b4552561d492fea92705c40b48d40a923023406b548f807e00ec198548d81d6522e04380a4a9131b7c3729320a90f0604320548581ea039c690548387522f0aa40d4811a6e0e8c6975481874a0e9c6ca547f857a0adc6c8547d807200dc6cc547b8a2e144c6fa4df184ba37c2a3cc585285d04ce099886ca8ef4974436887d000f22440034133912204caa3ac3bf285151ce04680da9b4b36946e582b31b69369616082b71b4950fe28f943ea8e3061c28f8640a8df22840a1546d9a7e1804695546b80f201dc209546980fe020420954679b920502a32c6df0dc20b5c3aa807f082550a636f86e52851518e8c088e2a8c3168427e545f8dd635faa2ec1630285516e48288a0a8b3061c20954578096011c6ab54558fbe1fac37086e30c4e18942ce84fca8a717cc5e140d181a216eaa20c7df0fda1b8437282ad08ea0fda704ce090da21b2c7094e099c161b1c704543ba8765102a28c6df0dca0b4414750718f02130c838544fa88a35faa26cd7f0be23612a25c5a5264d512669686d31a81511e1c287c6a88b1b546fa54438dbe1b8c26a54419b061b3c6c2543f8dc21b8c30684fea87b040c3e3437786720ddaa1dc6d30daa3822a1cc38305ae1f0aa10c03d284150de29184d4a86b364c3758dd4a863061c04182d3286150ce1e98360a8630b3c196542f82061752a16c7df0fda1b84372807d030e0ab41fc542b8ea21f0293cc7df0fae14ac93c5429859e0a3aa13c7f70dd60eaa702cd771ae20e9c6964db79b6e35dc24f8d749b6f12842518db69abf381470a86011abd50961be87c2a8470b1c1565421822a023c8f7541f8fae212220ec94f24861072a0ec5d50f8d506e22c941990022142a0bc1a5034200baa0ac7af0d4639b294ac805252948962909224927b24f40a249418a16129c2f884e90c6224344a054138f2645e2a08c17b0c2a147c31e522585964892a07c4ab09a9503638384d4a81722440964ec782ea3b1aa04c2610515501e1cd82f30865501638882d122f1500e3cc8330a8030404084857ca7ff069c33a91f6a7fb1ef43dc877ea7f7013c026824ca7f306b48f993f8a7ef4fdc21c53f9835a4fdc21d51f38fde47ca9fbc77d05e60bd44c253f589861bc29f9c53d0cbd4fc61678292a7df04243e053ed80520a3a9ebc75704e24fac16393d6a7d71e843a187c0915b222c456527b8f12112c93d47cb90260fda3e4c7cb0ec61f224c1c6db13054fa63fd8ed6a7cf05dc0ae53e5902e216a9f1c7fb20d947ce333854923e54f862ef8620a7bf196c8fb52c79026211496353dd859a0e1a9edc69f02b6188a9ecc393238e0f429ebc109070d4f561ca8432a7a715742e087c0a7a31cf43d087c0a79f1e8c76953cda4d6252a378c6f10aba4f2e48e8960a2e313642939170a7930b4414953c78a4e136238dc4e30e354f16420881926b14f0e16f841aa78320743f853bf830a4ef6083825aa7770e4c09c83cca773204c20491c0a76f060431c53b5834e4ece2ef921ea52b1e4c94a52a9908a4aa29d8d3a902f6057430583e9274d4ebe23b815ca75b2cf43358b4ca7571d4c0188082a753047408f93a7904e20843f853a58052008c0a79300a7470cf414d53a1874e09da9cfc11f023a1fc29cec4e5111b2404446539b81d2029c43e88fd0b1213929ccc5f1021a04c22c1c7630ee215f22bdc5830ed215ea9cbc39b05e610e29b9c507094e04bc9b984c4853b1c5c14e539581ee15bc2d085d4a7271c5c14f48cd8e2e0a7427589011199469e26a84d10f22469a9c8cdc9116e050414d81e9271f0cd406b538d806603bc432538b8e42184c27f538981d600cc023810d270f4d1443653858ed61df42bf5227830603e491353838f761ed43bf5381877e04f29bfc82d0a5a1d549bf871084e709cc264537f905a4df63c38754a6bf2014388414780c201742c4820b09ca051c465c901114916f62f884a7098916de2db85bc86ef21bc465837691774d7c45d4883898a23dc441537b80fa18fa9bcc5210a014dde3b187710afd4dd659d862f16854dce47b8898a6e3061431f536f83ae0cc29b6c50d24b9237e40f815b11be18a29b5c81d0f5a) (ReplayFast.packedGroup 6 0x38cc3f88829244a1bf485d953302160f947cf805d0bf6554c0a2427380aa41cc15890a507b642e41f182bd218e0e641f28f9f00c201740858db91b7642f41398829105a471c8608f470c0224f49b285f1113a42ec941874c84e7015483982bd218e09cc383c187078714b43204273a17a430408583e51f3e01743008145113a22e4448928300aa41cc15890a507b642e41f182bd218e0e641e1874d2176129c383806100ba4e642f882728e9b0f947cf8059005636e46dd852709aa134437e854d238e1fc47a381231fc208043a685ef218655562bb93d9aa5239821e1c05520e60ac485283e3057a431c1f28f9f00ba00ac6dc8dbb073e4f6440283c31e8e4e6485d892b8a4e135202ac3e51f3e0174085802b00aa20741f18813103e429415b90c707e2430438190bd0c02051444e8891117224ac1cf83bf1e8e4e64a2cd34f217524ae03082af00520a3c37387012176129c26485f10e0f3d1c0bf94f88e07148427f43f1830e24aa02ac39907ca3e7c02e82af021600a46dc8dbb07e201541d987f1051e1ff438390bb0e0617ec0a294592aa551c6a38862aaaa7555486047039b7636e41cc83f100aa1fc401482af07660a3c38390bb0dce1c0c3fe828b218e0adc85283db21720f947cf806100ba042c01186372182554c85e9557028a05042ff81e903ea082c86290171dc603e4aacc5af01b1555e01482af051e1c1c85d87fd2aab2274448805d021655547a385f1025d5556157817f0825554e2538601028a227445088b9121a132427485ed0be21c4c8618f472366075c1974055a18e0adc85283db21720f947cf805d055e042c01487d90232178c0918f471fc208040a0889d11220154860954d2a9255461459413051d55360c3953480ab01741f28f9f0216050444e889100aa55261cf812c80ab01741f28f9f0216050444e9283055e00a414582f90e9a17bc861954900aa0744730474d87ca3e7c085949887e31d341f854bf830e20b4495474d9b7236ec1e38f4700560e7c1d98409080e178c091934f1fc242ec3a690c1125714b431e474d87ca3e7c02e810b00564e644478dc9028a4d940a085ff217a07fc862852129723b8a1f8cdb91b760f1c7a3839907ca3e7c157810b00520a3c37f87010fe242ec2f181231fc20fc40c381832182405c2f881eb29310fc61f28f9f00c20174157810b0056104c39f882d0e9a430427f85f1217a180449e43e5855e36e46dd83f121660f841f290a5056e0ac4863954320e50fc64958db91b760ad415d82c3214a41cc86383f1297d4d1600e80150a4649da49fc631268a24faaa4c6d3202d52fea5f939eaa8f20ac9cf5515a816242a495c2af0226551c1e48029023a0f34402828d05f200aca8a90c7269e42ec85982b5214a1ffc1cf8f47029a0fac85c892b090e405a495c2b5214a489485e82af2a92007400a8083208203e40838e611dc642fc2c4892aaa8f54548639547055e36e46dd83e1103a4294aa182b120e5551eaa390c72a2b0adc1619514aa8f0e7c0898f4700c20174157810b1b7236ecaa6939f100a1ffcaa38754aa9f0364771554d82260474aa5c7d307ca0f32aa4c06100ba042caa3c5210a5614b429390bd217e430485d85f10262225448285bd0aaa155c8618e6103a255163689016aa87047c014939f07664d52aa0c1f303da3e7c08d8fe0aa7717c4a9bc4d1217554ce1c692b2aa2f12ac28d84d0915706144558f9f044e18448c3825a915742ec0c295331e8e22ac2f98161021a18e4294851f217e545c85e5533a17606140e481b51cc23f842ad8111010e54cc31c85050a52147c85f90bd2a56129c43e88791206229ca9d84c4aa67072473081b51fc2021c08890bb0ab617eca998ee3030a5502a99c0e3014e21f444f8148915754dc455887d021a05842fd8973113a224409785ef21820614a998ee32a8303e4a9ec22b04b554ce30690bd2a6654f47f081b71cc2038c05394d30192153485f953f8b0a53aaa9ed5332a7719ac0ca55398ade1752a9bc10d02c2224c44f812f028617bc2f985fb218242ec0c295358a4a18e2a99c08501163984a98c1b71fc154be07f8e6101f23b8c0428107217e06d4a958fe110f204440ff88a7032954ae0e6952b218554b60778557014d54ae0e481b51cc23f8407785592a53021c05355278d86430aa92c50909c9548e16b8082aa431b5480b551f8a5a14a43e4549982c25262a8ec5a11dc5546e35386a90f5e546640c8858aa2f15549b95515a166544e1f090a4aa23086c968550f8a4a020aa86c5850b4a3b8ca85c08501c60322a84c7490f0e1f0aa83c6cb218554169cf815caa070f7485c5499825e223c6e49498aa030fa41f787f0a9ff1bb431f54fd8b0a168485e84a70c061392a7dc113047605721efc3df07aa1fc24d6c9ad1356020aa7cc2d7082553de294863ea8f3039444481ed28f24c229b6c04b26d953d63ff838f0c1d53ce00a801d01050f06009801b01050ece1e083b30fe1001e9418006a9e301dc03d8640a9df011c0b088651b924d440a254eda73e52f2a75c529020e1752a74c599285d539e25684d2a9cb14a43ab84fca9c714a42ce860d09f553862bb84d0a9bf204440784fea9bb0b5c3aa43b5827a0ed41e187f0a9b707dca2e54d98f561caa049c09101261dfaa6bc52902f6184431c534f8a4e4d3aa6ac33d018d))) (q (ReplayFast.packedGroup 6 0x185c1f8471f8056012c02490bd214a0564290872509fd0f1e0259386855f00aca2c80611f3e007400a82af078e42fc295814d01050f1e0308f9f01e61b44860817b0a5a0f1a2cfcee32ab24312157cf4700c23e7c054807b00ee038415790bf078e12f636890c0878f3d1c0b480611f3e36e46dd93a9015204747a3803500aa00a4a08863d217a17ec30b861100964e7caa190c510ca4d548dc858712121c4c27542af81c201dc03d816900aa042c6dc8dbb01fa3b8c02293870be24304144d3a90c8102a60308f9f0a0a0f1c85e813721761444860817b0e6901867a380550216008c00a802b02c2018485e8521026e42ec05485110a1e430485f94e3218a09cc80b82af23361bec45188c305123b8c2d084fd01b61c4c392833505424292144c1610a22430400a810b0056143c85f94e3218a14841399017055e466c37d88a1111622749c5805b004600a46dc8dbb0512398473c84bd0b0a165c2cf94d10efe3f84188812302420a2c959828c897b1484014802b09fa1c7c9a085d5051a0c441fd4289810a0a22157c1f70a1e42fc02d816101fa040c7718e61010a0a24443889d01921a14a6d428980b64a0c44880a7097a04ba139c185020e53ca054c061217a04dc85d85211e8e0584023803500aa00740148273051201dc070886524ba372443e82af07da405c820810701f2398485f8ee301520be4145828d072646f2144c161008e00d402a810b002a00a4015919b0df62274450889110e60a24aa4828e8df7061480b83ed8a42042c01583ed218a183430ed4b91dc655040a043ed83ee0502144c185202e14841f6427380c242f409b90bb0a423d1c0b08047027e01540858023002a00a486085f104e61b9c37d8289051618743a6919b031204bc9c38895119624140db81d1016e132c861941b1ace15542f390bf0cca53a433048cb9cc20cbc07780e305ca42fc9b08ee28e9b17c40b0804700aa042c07093868c3b05840238055021618749c346ff80ee41040838e610aae42fa30ec521002a00ac070919b0306405c1f6c0f301ca42fc9a68ee2851309cc37f86e71e8e018485e8137217617c40b08047006a01540118015073e0e4c1449399079a22544828873099603842a6919b0172060c73080eb202d09ce03090bd026e42ec2908f4702c2011c09f803500aa042c014828f073e0e4c9cc888f112a372445b887301c20fb48dc83cd0e261c943ec90a5024a05140a082a10bfe07a405e827321890fb600a80e1233600a41478521005636e46dd81830822405c3aa80f301ca1c8485f8ee3076616842f184fa87cb03bc85f40bf8c02011c02a810b0046223c44a89091b9221cc27294c301c2161405f81e92a9d018603083c78a0e04dc85d40619e8e058401a8061218214b409b90bb055e0f1c31c81851c510f1e253852d008e0154085801d002a17ec0a28147113a228438988b9121a21cc27280e10b0a020c0c28635202e1d5407580f30dce398485f84c70a9a50ba157c52d008e01540858187105a53cc1f880e10bf642720a3c145119613a209bc02b269d0186014802b28b24d9444e889102c225049cc86e7073e0a3a02ac029055e01841f28f9f00aa42cc15d82c320e6431c09b85210a5a149c85e90c12176051c7a3874d073e0a3c3738940828f0f947cf805521660b0c86381370a4242f429690c10c02149c85d84a70a5642fc03d82bb20e60ad4852806100ba042c0118db91b760f1c1f68145217222840a3890d1dc613942c2858701b243141159544826f015485982c3218e0aec83982b5214a0f947cf806100ba0164157810b005200ac6dc8dbb0c3a045408c83c71fc21f4c391893d066a204c40f83ed0eaa13fc85c86e70df61c0485e82012176129c0a0889d114222e444584c7294a3b8c1ab89131cc20cbc2ab828b217e04dc07e94f29227007400a80f7026a020a30ec05521660b0c86382bb20e60ad485282af005200ac6dc8dbb1e8e4d3c85d93c1051e4d543738913055a0e6430e945b274e1fc440f8636a8b70cd402a90b3056a42941f28f9f00ba01640858db91b761f8409191cb1fc20d6c77181ff2662529230ec055216600a41cc82c3218e0f947cf80610046007400a802b1b7236ec8608941217a1c0c719881f0c3a18924a0c5f1094e4d94a2d84c8922700ac02a90b3057641cc16190c7269e42ec7a382b5214a0f947cf805d0e261c9485e8913218218044a049138056015485982bb20e60b0c863934f21760ad48528725217a129c01482af27820a3c39f87230e2618dc02a90b30586431c15d907300520abc14786fb26aa0a2c15a90a507ca3e7c030805d0216008c00e80151b7236ec2fd8e3309d2244c3f88901065e04844528fe1028607ac80b9515830a41029e0c02b00aa42cc15d90730586431c9a790bb1e8e0ad485283e51f3e018402e810b073e0e4c1e691b90ffe1c4c39290bd094e1d3486086370bf65454274493d80520ab41cc93c0922746cc39183990fe11d36300806100ba4e642f886319132244c31846f98da21aec85f90c50a3a167427d43e38da242fa139d4b31dc50156011801d002a00a40158db91b760e6402a907305620af485290c707c609cc392852109fa1c0c71987f11052489437c874d11aa46a23a6cdbb1b72015483982b1214a0f8c1cc80230052005400e802b057a431c13987250e06) (q (ReplayFast.packedGroup 6 0xa2404180e1030a00d408594ee8513042c29290bb0b8e03bc73082890b79171e28b803500aa042c9b6938710fa17cc86181d1037639847f080872a5916f60e893730be6430a2c5c3b31f3e011c03090c704e642fc28b8185055e015400e80150a3e41040418e6101c203e49c68ee31b1a021426590c5041a162c06444cb8a3e06149b143b3830a0ecc85e83ed8a3e1cd21d9c11b1fc201848638273217e06141578f47006a015400e801500560ecc85d85252082020c73080e1010e4db443e80a70a9a13421d9c04b02363f8428b803500aa0ecc730808701de032ca9643b382363f8414494c911950abe03090c71e8e00a40af805f02d205840b6816b202e3e7c86090b30236047c7f082af1cc2021c1f690bb080a42f425383b3217e09ce2948272880b36e46dd851f0c2a0ca4aa3863e87db36e46dd852506524e7c41581590c790ca64128328876736e46dd85572a5a21f448184c70dce1bac839828f0766209430b8636855f3d1c0b08f9f02d642cc0b690c102d2405c02b805f02be01848638023003a03fc820851f0a4a14a485e90bb217e02fc14482af121224a42e342afa99a544a144c555119502fe2c285870b124314771823d01b101867a3801d017e01840b4816d202e0abc8604061817e0a2403090c10a5a190400e82af030e38a2030c289017e3d1c02a810b00560fc4097888f112a22dc48280610a9a0fb485d85110b7a132c26290bd0dce003c29092250eaa4294389829e80c33d1c20280bf00560fc4085805500c242fca6780f3202e1b0e0e8952680c3018405f8f47080a00ac1f886c3004602e49b4810b025e225402a801d002a00a429594f30df642eca5487bb06561dcc17286fd10961c7c0e881c5202e039477194730b4a261433d471f804602e400e801521861c7c0db8d151acd1bf639086fd0e3d1c863ed87d902ee06dc092471fa02e0784072819722b63b8a37ec7db0fb2008c0e881c5202e0494072814b01ae3b8a37dc02b09a11b0e02a810b01c2040ca6790be87db15dc2b790c30d8642fa144c0bf1e8e00ac14483ed21820fc62f885ef2176430c29394e087db00741f64289817e007414490c107db0abc4168e2885130fb485d8527017e10147a38055021600ac14494cf217e15bc3a484d285130a2405f43ed9e8e042c0978895017e101402a94a905131b14861825503a2405a05fcf47080a398414480bf07e243040b6874d021604bc44a87d300aa00ac37d871f07da4e1ca6794a90a1642fc85d90bd0dfa13ec2e484d287db53cc86080eb01de038c80b90bf1dc605dc1f6872121791d3602a810b0a0a14ac1f293868e3f17ec730828902163d1c05f83f1218205b4097888f1b921beca79814f028a3e7a37dc10b02da04bc44a840500aa00ac07094cf295242fc85d86fd0ba6134a1f8c40500aa042c00e8015005614b4413932d21760fc47cf8161025e223c6e486fb010618fc07085fb270e141c28790bd217e183413990c529b6405a37dc16100aa061437d9017217a141c9c443f18a5a101402a810b003a00540bd808301c20fc49c38507217a1bfe30a863e87e3046c7f08087002a14b400e817b0106017c0b4816b202e42cc13986ff01f20fc485f8ee30bf6185485e84a7273502fe7a38db91b7602fc0b0816d02d63e7c86090b327521d349cf40bf9cc20a247a3810b003a0054015812f017e038407580ef01c6405c85f8ee30a5609cc04190c102ee1c8485e85a10e3e0fb2390cf9f111e37249b243ed8046007400a802b0b4213ec06c822b274902fe730828902163d1c202806120e6015401593870a0a02fc2a683ed0a2254da1f6cf4700c241cc7308289017e1534202810b00aa4e1c282812f111e372401590c12a6e14140158db91b76141c28790bd217e4e2c139939f202e0fb47cf44bf8a9a141437384bf09a642ea05fc405021601549c38505025e225445f887f0046007400a802b1b7236ec05380090016021c0428fe11dc6046c09181211f3e1fc405f90c1271642f49b98509217642fc13980fd202e020c0c390b3074e121c13d90b90dce08d426985c901b102fe0858055270e141409780350056533c05f90bf217a168438fc72109f90a26202806120e63d1c01a8055021600740158289218205b42f885ef2176430c29384d10a9a15ac85f80ef0a2a21cc4368895250604b405383a7010a42cc77192272a891016023871f1f3d0a2603090731e8e0154085802b1b7236ec2968289218617cc85d932d09aa13443738897275220b47cf90b302c2101244bc54d0a5a01848398f4700aa042c6dc8dbb112e3e7c0b083c3030a061c80b90b301d64cda44bc17b110f4e7c194c6170c790a262968db91b760ca47cf817b05110ca602a810b02c20ca441690b3080b0e9c0968333912e23a4202432982c214b401a810b0652405c0758333025a0e9c8a890b28667011c29680550056223c44a8dc910e6190437d90bd0a0e142485d934b217d0ca60c28640855f14b4a8a41378be254ec2bb90ba817f142c05f40a986521dac19940619e8e01847cf82af202e02a40bb802b1b7236ec9a790bb0be243049d483c281533d1c0308f9f110e1c7c157901702ee02a402a810b003a005409b938721760384041919b0a5642f485f937301de24f62aa8e611197074486148879b7236ec0b6816b218242cc9d495430e9b) (ReplayFast.packedGroup 6 0x141403d8061217e00040898f9f008e04547f08055004600ac0b38137217a146c85d803902960a742fd85ff218a0ecc137886c853b044c7cf816702160a260a18273913a09be941952a829707a410181ff0b3d04de00081131f3e059c03090bf0216180499e88792a550186000817d02263e7c00e801504e6041c9a290c1010642ec0b385050a56147486390bd0c02129c03088ff000a17b40e690c280c300040898f9f02164cf2002c0010052132437386eb20e604e4147400180aa042c00e80151e8e018486382af0512430428c861d026e052c0bb8001217e041c9a28083217614742f883c72179000630e814b02ee0a248608f47000217c485d80050096011485e8ee30a3603e4a7940059e8e187408d8fe102960a248608001026e01848638519055e00d402a802b10da4a0c002807b01fe54ec730814f8a9a54a2002cf470216008c30e811b1fc2052c14490c1000217c485d85ef21860abc03090c70a32015409b803510e62254096839f10da4a0c43288b71b1a05dc00e80150052020c0e8851b1cc242f404380a505f20a2c83983a704de42cca8180051dc6088c06b8335053a544a002c20529a5000630e814b02ee04dc03090c70512430428c82af1e8e0154085801d002a4e1c097804b008a00040028895217a3b8c43f890501f2020c28d90bb2a5a24f4262414b8512430480b83e30c3a046c0ee8f470c3a04dc03090c70512430428c82af00aa042c011801d002a040c0a790bb0be24e1c0258045217a3b8c28e85a10106052c06c414f9e8e0154085802b0a4615bca9d938700960114a17951d217904de30e828921823d1c015814f0be217bc85d90c307ca405c07980eb217e3984291813687cb05dc9a281d107c90d7607980e501d642fc77186fd1cc1053e0a790bd01c2187403090c70512430428c82af1e8e042c00e801506ba020c0bb901701e60394075893f217e3b8c73085fd0dfa43121aec28921820d7485f80f301de405c3618e6086bb01fc0a790bd01c2187403090c70512430428c82af1e8e042c01185232176129ca63890906ba13942c2815501b23b8c39bc0e504b6405a1aec0231e8e0abc14490c100c2431c28c861d02363f840a790bd094e0d7473080e10bfa431437e8ee301ca1c8680b822704b51bf611e944a86bb038407580e32692405c771888f0446036448485850b4a13942fe90c4829f038430e80230dfa053c0ab94f30a3a13b485f80d906b91c7e2f885ef2176430c28d9517026e15ac1f2c3e51cc11bf614490c100561bf480b86d101ca42fc771851d0b4213ea37ec02b0c3a18f486280e1051243040bb94f30a3a1adc85f463d8c3e0eca30ec061218e0a248608519055e3d1c02a810b00563e7c023861d217617c49c3863d0bf617fc30090c5217a0ece1d9851d217e03cc07780e9202e398477185af04564c9a31ec519127d18767cf8061218e0a248608519055e3d1c085863d0c3a405c37e812f0da2223c85f8dc90c2e25ca37ec6fd0a460f8a37ec5ef218600aca9d856b07c518f60238055021600ac2fd85ff0c02431485e851b076618bc9c3461d80c2431c14490c10a320abc7a3810b0c3a39840e890c30bde24fa30ec61d1f3e0184863828921820abc7a390bd0a36146402a810b005624fca9d863d0bde42fc37dc56b218518f6023933d271918767cf804700c2431c14490c10a320abc7a38055021600ac9b2889d1b92224409785ef21860744730938d217e148c2b5953a87db1b9c375828f20e50ece27d859d297242fc1aec0e91dc50a2603090c7076642fc28b8289202e03cc1ae90bd0a3e0abc7a3803500aa00ac1f684fb0b0a18747cf811b1fc218f477180452a824a34984461d81e642f401a8055021600ac02388651b921afc30e90c487db18341f6463da02e16bc1f6c6bf21890ece1ae90bd0a3e0a240308023003a005401594e3076603f42d0808309f613f406c80db02f6184c3d6872b06b6065c12343b39e8e0a2480b835d217a00ac28f82af00c2431c01a80550216007400a8ee3008a550407283b3010605ec7cf83ed0c6a13ec2c2858b2176144c2e3d46710c9162e268854d0ade4cac73043eda02e3b8c07280451e8e147c1f68fe1202e03940228f47006a015401581dd03c215cca7094792176144c92e43ed830e42cc0bd8f9f0242048c01594e3218a147c01a8055021636e46dd86370bf6184ca6d87f1113a22844488873025a144c1d390bb281a41ca1d9c3b31f3e040c730808501ca5504022802b29c6431428f803500aa042c1f6858509f613f42fd871329b6228c44e88a111c24a0c43980a7097e1cda1f6c0c91112227c8c385fb12e50ece03b83ec86bb0a2480b82af00c2431c7a3803500aa162c85f852906ba3e7c08d817b1fc253cc07080fd26da3b8c444954126121634a6b90c486bb008c7a38289202e162c85f8529055e018486380550216007400a80291b7236ec30b83b301c203ac07280831cc2050477181871146227485988c3112204b41cf83a720e639e414583110b3651cc19a87c306ba171a1d9c289202e162c85f86171e8e0184863850d00960abc01a80550765185e0f4802303ee55048628ee30b4a03f406c45c7a14a16f638b82a08b170a24a9043b390ca3724085814085130abc03090c71e8e015400e8015030a09cc85f851707663e7c023858b217a))))) (q (q (q (ReplayFast.packedGroup 6 0x1480b827300f2042c0a481e9232901860029017021604847a381151fc20184144814b800201e401181e903fe553a030c1211e8e001480b810b00c242ec0a58288829f0c443bf414b822a3f8400080790102008c0158db91b7607a40ff820304023b8c86290b901ae16cc1ac91a680c3052c0238055021601840a7414b82423d1c002901701de07247304121800a405c000807901020154085802b0296048407780e91cc23b8c993947303d20874115833502863f8486288a3113a22844618891121a0f1c85282a105361c4c00784fd217a161ca9241218296011c09088a1006a0154030887321760004040802b0a2e142486390bd09fa1d04495414b806a011c000805500560a7445f814b00c221cc85d8517218e0b2c16882d7214a41cc859825d074e09ec373892a8297001480b80ef1cc254c40748ee301de398402d829d121a23242c28005202e052c157822b218a1ac446543c780020b2416290b3298241ca157c10b028622744488585000a405c000807901020154011802b1b7236ec06b81d1066a1ecc09790c30be642ec8d38357214a0a6c004800f265e139432290bd0b5e43120a5c0e91dc6000403c8055004607a4100814b01ae42e485e833506b65494852800f05350a7645081218216051208bc1bb218606dc7308559010a029a002c04700aa042c0158163000a3f840918121022a3d1c01a8117217e03cc09b909c829f22840a24117800a3f8408a8f470242048c0b18047000201e4040810b004600ac30b945d113a22849418891025e053c14e90bb09a2045c2a6856f218a398407580a7010a3b8c11b80d8853b00d4000807d00f2020402a85f10be6430486185d50c8215cc3a98e61218e03ac2898872829f058c450890d0c2e00d4023800100fa020402a802b1b7236ec2c2814f1dc603942c588732176144428990c1218e4e9c320414f8b4a168486290bd022e42ec28383c6822f0004040802b09a215ac35a90c2800b058c08581eb28ba228448680051dc6045c85f829d00b60abc2c285a50b420f1c86290bd217613940a7800b2686430a157c0eb055e39821e3c5a529fa4312157c00100f202042ea85730d9a430a14ec117217e011c0b1810b03d6517445080051dc62274941800101020154015829d217600e443985070a2642f486385a10e8e13f214ec00100f202040a790c30d6a43142d285d50a9a15bc9ec414f80020204015934a822f011c0b1810b03d65174450889d250600040408055005603cc36590c300c242eca708e61029e1342030c0390a1e21ca002c0e526321614045810b03d65174450888b113a22e49418163008e000403c808100aa00ac99782af218a001485e84fb0c1a430436894a90d8e42fc85d90c30ad61752002c08b00f202041f190bf0baa15340538e610ade15cc85d90c3094e141c33584c480030154085802b000204540898fe11f3e011c030901703d6058c08b90bf000a3b8c072808b053a43041e381031cc200cc1f690bd097a5174997889d11424a0c43980a70a0e19b485d94a7218512f62fd918687db018480b8001022a3f8408b90bf053a43040c083ed000a3b8c0898f9f0056538c8629351055f022c072816303d64c64340932e853b0fb40309017000a3b8c0728117217e00040898f9f02c604547f081eb008e0154085802b053a42f436390c3294e42ec01c8511295221944508d8d055d0a760309017000a3b8c0728117217e00040898f9f02c604547f081eb008e015408594c30a16228443994a9006642ec730810305390fb60309017000a3b8c0728117217e00040898f9f02c604547f081eb008e0154085851d0a52148c85e90c12176530ca5488a0800b045c85f800101fa0a7485d83c7218214441f68e61097a227445c859f217a129c489852b03ae431c86185ed0009167e28e8912897b000408b90bf01fa0f1c86081131f3e018480b8163022a3f840f5810b0056050ca6185fb0bfe42f4862851d29710fb60008117217e0f1c860829d2176044c7cf8061202e058c08a8fe103d6011c02a810b005603aca5488a10286530c2fd86f921790f1e00e8015030214a4041429d822e42fc0008523026a53ca08bc061202e00040898f9f022a3f8408c811700aa042c0158137053a39841e3803921760fb407b84bd003a00540c0950e87db0004030901701e6044c7cf8163022a3f840f5810b1dc60fb485e933107c50fb61e38039217600ac28d84d1078e00e485d810b00aa000408a8fe102263e7c03090170056045c08c8137053a39842bb9506878f00040898f9f00c2405c0b180470056045c08c813701e601541e343e58a3e020a1f1c08b29a50f1e432810b000204547f081131f3e018480b816303d6519a09bc5050a2e1424863813721790a7601980f302c607ac02385c6826f36e46dd850f0a2a42ec1e390c080c3000408c8117003a00ac6dc8dbb02fa018485f813729e64104730829d0a2e143c28a8509218e42ec86090bd078f4cb49c587f0853b04547f0808700660a72157d309028616142fd84fa853b04547f081131f3e03e477181ff01c2011c02a81cd2a5654bc861887d10f2191492e8d8d218a059ca6990c1099642f209bc061217e00040148505026e4304296851f0a4a431c85e90bb094e04e40e681c92a56430c730887d0ab2240c1f684c684df209441591c6826f) (ReplayFast.packedGroup 6 0x2002c0bf00aa18bc00240558a16047485e4005817e01840028f9f02263d1c000807d00f201540858131217a012c2fe90c5270e0d74390413180c200147cf81131e8e01540858131026e3b8c0229386826f00ac0008081017e17ec27d85a1297242fc35b90c4826300ac0028f9f0c7a1ae486240bf80c200147cf81131e8e000408580bf217a047409b90c705a20b5c1949073216643041d383b30c6204c21d9c001026e431c16590a5009202fc85e83292182047403080051f3e044c7a3803502363f84040805500561c7c1f8953b10da39842a692832a5104de05f90bd023a01840028f9f02263d1c01a811b1fc200040408055021600ac09b90c1078e42ec1d982c5214a012449f871f2a7617bc436854d21864a0caaa43b3878e42ec09b90c1017e42f408e8061000a3e7c0898f47006a046c7f0800101020154015907307661c7ca9d85ef0a9a430c2bb8e612a5221f4449925d2982012485982c921490ece09b90c1017e42f408e8061000a3e7c08983b31e8d0f1e0028f9f026e43040898f470be202fc85e811d00c20ece085893e86671bac648429d874e2f3a09bc731017e42f40028f9f02263d1c000807d010200ac6dc8dbb080a1854859863f09f613fca6f87ab273e1cac72987fd0ffe0b1485d90730dd60e9c5e6411d800a3e7c000807d0102047486385190e6a430208ec02b000a3e7c08f811d026e42fc02d806102263d1c08d8fe1000201e402a810b00460b2c16882d7214a41cc85983a70652430414e8131112a21fc45f92ff296e0be425f95290a22398485d856f01710ca60028f9f023a047c000807d010236e46dd93a70dfd02fe0028f9f023a047c000807d010200ac6dc8dbb017e142c283850d218242ec86393a7265a221a05fc0051f3e044c7a38001017e429416490b3058a41cc1d3806102363f8402a833329810abe03e807904b502fe19490b300c200147cf81131e8e046c7f0800107660b4483994c100020ecc168907304ba02fc771807900460abc06b833500aa223c45b829a876702fc771800100f2008c15780d901ae0cd42c28055218e1c5c275891111860a82194c0bf1dc6008c0008079055e035c19a80d90b0a015416782d720e6431c12e88cc855f00147cf823d02ae088c8629017000201f404086390d76430205fc0051f3e046c7f0808b017e07a419480e5202e089c11290c52172163419e82af019e003c9ce432983d200147cf811b1fc2022c025806102263d1c01a805524ba222498494d50b1a42e411f90c4817f00147cf800100f2008c1948585017e163485f90c500c200147cf81131e8e047c08d800100f2020408585d5243e1a9c30890c1053a24fa194c0051f3e012c03081131e8e00d4000807d00f20154157800f09ca242439b8864855f012c03080051f3e044c7a3803502363f840008055055e13ac2728717094e431c85d82d105ae41cc85983a7065221cc44a94c0865301840028f9f02263d1c000807900aa042c01180e901c642fc730856f017204b417c9352855f00147cf811b1fc2022c025806102263d1c01a800101020154085802b121624244318865094e03a407190bb217e3984144c56f09a101860028f9f02263d1c08d8fe1000201f403c808100aa008c6dc8dbb00be015c0b6816b218242cc164840506520b3c16b90a5217a4e7c83990c70e2e0974415863f0bf6055c30890c500c23b8c103808b0b1a032444684ea80c3036406b8585066a2332002c00100fa02046dc8dbb000a17ec030816102ca059c7a390b3218209bc31f414b80fa020431c4061800a17ec000808100fa018431c90c0822f048c9ae4061800a17ec023800101020154015862d0c0217fc85e90c509f60ecca5c85850b3a3b8c85f851500c23f8408a8f47006a497443e8889022e03240428e61036e38c208bd541022e405a090c0850511018600285ff218a180485e802b000202042fd84fb29723b8c2c283b3021607fc9989308800b0484860816700c2001480b800100f202040858023055e3d1c08a81cd03923f848618e61010e052c0a1932f113a2284322928311164314a8685d50a9a0a24771822b01b1052e0ff820302963b8c2d290c4855f0484860816700c2042c14e812f267a223a14ec001010200ac2f885ef2a761bec85d4273867a16f2090c12121660594002901700c204fc000807d00f202040858023003a0054014802b04b6065c31c81e91fc238cc0a1889d11424a0c448888b04e60a7411590c5055e3984043932f0c8a430c0e68f47024a53043f190730c560b1432085a129c90abe86280230052005400e8e331fc201840029017027e000404081c903a23d1c09290c329621f8c2f9862b272a42ea14ecfe103d23b8c126808b0d3e53ac2a682891cc207442b788ab21850a2607180a684e707a4114822d1dc64314045932f0c8a430c0e88e6101c6029c064854d2a7d04860029017027e000403e80790102042c6dc8dbb024242e48ca821f045207a41168ee304e6050c0b08f4704de1902139c0230052005400e8001010201f431c8e331fc2022c862810b113a22a40ca8645218607340a4c3990249048600082c9214a0b3c839825d05ae431c030808100aa00ac09088a311860a7c9c993a30e2642f4a308ee28243042c0a2814902c208047a381151fc1018685f8061000205847a381652166)) (q (ReplayFast.packedGroup 6 0x36ac0d491eeaa27207c71b550f82f248b2a86d51722f1541e3ba87f0aa0720443ff838f1c6e4492a7ec369065553ee3d58728a9ef0e4c3f854f58bb23832a77c8130ffe102441a54e98dd6131aa72c03b007a077a892c38f2249538e3ec8664a9c3130c2b554df835a4d6aa6dc80f0e51535602880530e5d534e3be832ca99f1a3c7b3545d8bb65172a66c463251d532613083f8a5d70984156470d8f261c320a0d2eb028117e601a80390bf1531e40292a09c1b1b6c7065345872e4d12a61c18d2736530692792dea9730bc4176802ea5731ffc95c54b388e647824c1c963130552ae2f89060a95317d449987d0a94f1b6c3cd8942a94b493c20f549f8bbe1fc2a4cc79b12d14d7601684cd26b952562399326a8f313542bd4e65903a0aac1fc4e639cca15547315473a626077a706c80b1c194cde1c89336a8cf1494268539b8cde4e6aa2ec5350c994cde1739336a8b71da43be8330a6c34d840d95459836604540f3535f8f6211d47365277816a02c406b4dbb8bb6063433785331b76457a385d35f28b21c2a7a3cf47252a49dc25794598a4e1342a25c5390afd5066a0c8ab308be2a4aa1cc02b036550b608b81b2a8372acc2208a88a83311842318b72a1e322a43864e67a1e2155c733519d8f164672a0ac81b1e09503e03e8077070d503608080b8a80b40847e682031f09500e94793c311af251c46b53f78f0a250a9efc2d3070d4f667c8820d1d994f467618f89041a40f27d3cecf1f2608348334e9b9d363ec40fd8e9c9d3707dc0f98ef89cc339848178f87041a3b02730ce611f4e07ec74d51ff888e47fa9e1c5db0d1e14d432753c18d1e245a9d5c1fb1d314e961778436a7431f84333539b8bb64e6a9ced26b23d615829cdc5330c99437687085f121b94e663b187710af14e5629284d4a727079c0808e1ea71b252c48b538b850600ba1e3c467078d4d8e9ae936309a14d3e236934ea713060409e44f780a613dc0175381872a478452982c90559458e3b987770efa458a9bfc17b02b94b4e40e92d2896b12d42f44f0986c23c241b34723a8121c8c3855363a6ba0204293828b0e154d8601385e8a6bb1c44a02828aa6b70e54234843aa4271ecc909535585de11b421d53538f1a1f1a984c2ab26120ff41fa802b26a305e40ae534f85de3a3a9a6c1ad27ed4d26089815c8ec31e7c1b582dd0ec14d1617682a704d54cf699e94170cc2198c2f38549005d4d06154826aa67b17942a3865ea67714f405b87990b014cde13f826aa6630e3c8a047618a6a1d84947532f8f1a0ba4195532d8f123cc43e9884aa65711141b582dd14d14c8696687730df54c6617493d4a62f0b943c6877ea61345549b592ff8a4213ea4abc78d0a86255a97ec79928064c8419752ed8716110c9e148e1872a2382973c75127554b6637092e6a1f71a7c87d52a1908a4a82959c84525b139e63bc8e78927f05b449f486f856e21ba1dac17f076938de4228e368967014c25944bf83fe12fa94ec84529e909ce15b8272a5270b5c9bf528d8ca24f7a857c5db215d45763fa915c927b1e2449e463d809e18f2944c16b29810f8e07483e2a4ef1b7ca99525f82ce530a929c2b1292949063c694389a7f0ffc69f522781c64caa90ec2bb274146f6293933a8dbb1a24944425f8dba097a43ac6dd10e922ae2d288aa910f1484443470185a21c022e3c4570b8d46e61689354a34f0614a7b51a582ea53ea8c5c765293d43b611b94b2a18f05eca1650bd82fe4e024c1c79b130542ee3c393d0a167207497650a5859a4bf24b9c16112e525c640b897092cf0b1c4b350739032030a465c0f71195410628d940ea02f03dca394fe188ee50527cfc52528853d1e40292409ddf146c8d24d7d8a3a35f2182c76706093a1601f8e849dc71ecc06a83669cf3045c04e81b29cc307cc0fb8eee8df711ac9ea439387261bea729d1f124a2067c21c4dbb91e625343264d8d816e1b7c29e8d150b021dfc0d081a5099a494a4a0c37d256d16463478590927b11644274929901a3b5212bc25904ae020a489c53d0cea198a485d5170e51241633c91649207207439748ff85a6497a474c2cd051523862339141070d1ac621f86b0919b14742ce85009197023499387b301ad23263d9915a9187020403d831725fa009405c48ab847a41aa454c28b253a0a3244fc08100f61e9c1c34279856e1bac12e8278912f1ff4385489381f6036ca558e4c910f1c9427e487981fa169411b908c90c71da42dd47ad8f6616e23a6c527262d1c06380828e8e831e343e2473781f6456a39ac23910b11c8601084d48e3f1d8c3b9832a895b12b42684713902218aa37fc2d523151bf604e809b0efd1bee1c8802e8df304242ea46cb8b4a03f42ea46c38f4a14e43c5877e8d630e2c2a79463075918f60bb92768c63205c798461d908a487230bc7b108f221622e3c6790ae916f68a091ab0b3f068c0cf91ee8b171e2c29c896b0b0f0d242bbc0fb130d15ae298855c8a2f1f643f0883289d7188c40888710c41131628e84fc897f53440889330897b11a494944058f1e50621f8c6630cca177c35643eda4d61bda1e3c39521d90ece2ef86930cbd0d76175809e86531e8439441378fc21f6441741318cca088432f411d8d2a3d6a05fc69b10b50186086949880ab087c1168662800b05849ad4001800a430405f85fb0296) (q (ReplayFast.packedGroup 6 0x597e3c4965d8ff62122b2dc82b0c161fc2437c25d10dd596629c96578b9215e2836d1730fb241b28b0c83b20f617748b05573924e19dcab952518f164d543f69251242959560d3916ca45f0bbc91756538bba1a2c7b1565181965232b27c10d270d250e2998942aa1b4794a04872aa9d30e0ca86427b856209ea90ac84524294aae3fa92aaa6bb144ca7447918f224d728cec84323395586421929ea47719d491d52e38fea4b8aa8ac78b2ac14d063bb95149e871fd47a1497d872e4d02379c7830de5249e33b8451034e10e43ed892712f917163c186f304ea1712b26c78b0f852df65c18b8d09c62df2b25c7812c7d592640d95f6ac8f14a42ea4e6d90b639b43e98763109557f629e87950ce657f2b22c5c90b69590e3c191dcac830d2cac0553b8f1e54eab1fc4c32a8558f6435841aac7703548c1496f8a6225baaa1c5c30ad5249e3b4885091bb19c463943438f521cacaa1829509b60d0c2c9892711b958e64a29536ac6f067412252e9821a4ba2b1ac2e10835560e0ce9582ac3b206cb0e56338cee5692b18c37d0e8158be21f83aaac5b12ac269562b86fa1f12a12c78d0f4e5092b14c7a70f85589e3d285b8967b2cac3388b3c90d31e9443456258ee21602b11c8031dad1cb63d0872cac434c4ca0685450b752bf657e845316c1587e3d9961e91770b943d3837d06c109ee12e88bb04f5587e06a8362ac3b13e431555f58f4a57d2b0dc2e506c5586618483190efd1ca608a938889e31d1440d87a109e21ca2a54c6d9098652a2b0bc0b10a7e15faacdd59b2ae158561748386ac271e1c385c8050e1558462a1865ea53f1b8494f55fdabfa2122b07c7a110361cf4394560d8f4a55faa63c38f298d581600e9604a7431a5c2a193a12af9582e3c687c2ac1314aca1755cf8f42573ab03c7d90ed21992380c2e70e01560e33a958289ef13dc397560580d204f2b01c5d30f8d5806027804d04851c8e3e987228e5b1e1c39e872cabff1904313529f8bbe4a7aac6c53d0ce65634afec7d90cbd57ee3e98f30aa1b0b3c38f92408e5b543439655f98fa63b5aafbc7891002242aafac5c9244557ce0ce95a6ab9f1e1cae755f18a561752af7c18b243d4fde41e82df0a624fda225c80308964aa2af6c66922c957ae74283f8abd31ba453454fb903a53eaaf3d0410af156363ca958cabcb0e2c16f82750842518c1d7513f898644faaccc4512b3115d622b8574abc719dc8b255e19292191a7aec5f71eba191aaefd2130efa0d92aeec7892ba9576e3c4884eabb346044ad523f8cee1a6c91f55d78cee200c22b884cabab200c22b884aaba702ac3e385c10b21574622893209de307ec77855cf8e7a1f0aae6c7a710861e2ca5c55cb90b2216c3d786a6ab93206479855c7a2de06ec8b655c58ee60cba9f9c67527e5570e3c39178ab831e3419655bf854e0fd2adec7ef2666151c33355bb854e3c22adcc78d065d526636d9498a8e351c43124283900a0a0c1e74cf199e24bb299dc675267556de0d39140ab6b19dc49e55b3903e177c0ad86950c494cce1cb93328e971e4c17287a706fa1f1c3e1832f0e9650baad2c19d2b491156401879708aa212aad8c78d26be11d4172837d1dca1a5c34d9327065d566e3b8959aab5f1a4c9e755ad835a5692ad5c8170fe1569e2a195a6ab531e2442455a78d32198aad2c6951d21568e33b83b28e1754ec38555a1876e1fc291fc19d247d567e32f81c70ccd566633b884d0fb21f6cacc559da39e5332acdc5df0d26199a1d9c3b30ee255c2accc1a70cee10e43be8664ab2f00fc01e83d0ab2b4604976534982ea4d22967c36b259d242e3d0890a85070a1c14182aca2af11cc8ab490b8e7a242c8bc54c388c2530aac9c48f25d9563e3c084c30a661e8c3c48ed50cfa245c4a5926b23d6563c7a15591a78e136429187c0ab1f1cc49e9558d8ce62142ac5c4510c75562640e8f04a33f210c3d3919ea42b1e9c90a44bd833612f298bc7a7262d561e2908622ab0b1f643155583816e078aac0c2c7070d55fe2c588da8f6321043d8919eaafb1a5c79940bf903211dc05f45c78f2a171aabdc44927fd55e622e8f30aaef174426a55758fae212aab9c1a722b155c63498ed2aadf11dca8c556d903255ae23b8f30aad3066c96e556788a6557aab2c19d122552e629e8675243e39742f285e729721dfaa25c78b0b92512aab1d24f255955862e494038a7215f29e1d3c30d1e269ca01894f092e22d48c8555f86fa0b9490749a78a6a0634230868f134d55762e485392399556e23b8e6caab3148c26c555788ee1a84736444f889e4c620a0c10d02c205028f0c47723c155561ca846b089e4882aa9c1f31dc1553e22883c6aa93061412d554785d21beaa9bc66b2a6d55161c6813b080e0f32aa1c7a90e51550629284d892df25bc2b5553f90021e3c3884dbb85be11042308dbaaa77010401f8710a7171b7ca9d470ba7161c2aa9dc61d071e1784950870b03460a0c71955378d023d9aa99c68322bb176c8ae5151a8d24542a53c4c3184d47d629894a69a53019c0174a9588be2a5210ccf09054e47d20d7c2ef0f4e0df469482191086119c96e8361036206bc15391ef23ea4c5aa98c261065954be29e857eaa5705fc09e5527834e11240f155258db61e6c29a8942aa4305642f18124aa3b207c93e55158fbe0e54234935b0356) (ReplayFast.packedGroup 6 0x54dc5a28b3110221e949234489871625244a788e5248658bc244841aab7b1e245ad866d0b821af42e18b310f4a1f043a48b55180e2cfa48ccb5b0f1219b429995d5167e2c342ed87f92b7a157448c8915125e25142fa86b9122d56f625c84c31bca2d52502c7510ea6020a4fac589221927be50689ef13e927f640b85df2d3927e62a195bc93eb01a403689290c8123ae12888ea93df28144fe96a513e248ac4f796a513e219f4034806d0c5a18e44fa869122ba27e2915c7a500a6013429c922a940b5a944f8802100da28143a48de52bea1342b52c06900da1904b5287492d4a28248b2802100da426c33c84d0ad4b28242c2806d00ce5a942ea878b00d2404432056a5941227f450696a50ff61e24ad487a30f821cc44fa88050cf227bab52c06900da1902b51c7a9102a535284ac7fb2129484e3d287690b321f02905d21324155a8628f85290b695a7e909968f2c75536e3a194daa703056c34f846926b65a0c17a93811c665872b4ec04f00a618aab4dc81f072e1fc294fc0530bbe210c3f8929f0dc647bc03a84fcad330d244c3456f8d3e091a1f2c05307c912ae29c856f095616e2b4bc79710a125be16f896eac9719c4b2554a98fea19c4a54559d84a2418a883d1071eb217c488a486b8a9e21ac995464f88c21a3c4a3853505c206344d3864f092e56744a5569587ea08c41fc56939f0a127c7c345958a6a594c82a8594a523035c8ad9290ad2307b477f55bd8f5e16faab0d1d52ac23a4c2a495bcad1f147427f471d90161c72a7bc0c310861dd42a494f6aa0f210ca838666ad1b1f8432d8856a393176c8e4568b81621602b44c6e10dbe1d52b43d24d05595a16168828cad070e6c179843a9f4b14ec6184eeb9dd607cc7d2471d8f361c72b40c08f005d527e421949eacff0674332567d8c5e32e2b3dc0c3007e00f41e7567983364492882cf570be644124b7c6d912dd591629c96449be301246f8476188c61d82911c7a324453ce6232868904a2251e0c68535232222bc4a3916b0c9e1f3c79c52a7818a533c34792a6acef148427e50b38db242ca402c7811e8619c440249418f1a2502b36c57903b615f2b1fc5670f811be63e086f90f8557be3c587d70faa172436195150f8a099c049830d05ed579e07d834d2b0155e63c687c0a82b1a2464151d5ab66475428f897ea7870aa4a0a515588e6455261dc29518754bc63d285b48f5b1e2c29c80d50b92579c3d652c5860e03b418150b38f0637625acc4f30b6920169e5963e900718bc978411d8a7a19d408e47ff8d06301a30bd61d09f247ec8598159240511be8ae8bfa81871ffc401846f018630fa237c8030ffe11bc5c782e1107a2d6430b957919c6329c40286d90fb21f4cabe8ed5191219f43cf92c52bde31bc4b7c4c30f0219c44b752c584a20b848c892f5224f22c48e78499251d2d6640187ff1996185c8938c3f031a11bc5c782e1194e176cabc8b59278632225acc7ff1006449c61f8ccb0c2e55e465388050fe659dc65b868d031a176c335862f0c9245744a4894f18de24bc921966d246212e49628b58acef200c3ff85b119c5449e40187ff0187338c3e980c28c2f1ffc4018ce32ada2bd2237c8030ffe338c3e9846f0c2e2bd2237d57910061ffc6718ca708de30fc8938ccb031a176c341866b0c92253c45a924308ea0944918821516b202ec772512790061ffc67187d31daa1ffc40181e92af2338c65387db0fa61a5c3498c89196e18dc31784752612337412884e3208a449c280807b00fe096a237c8030ffe338c3e9846eaaf3200c3ff8ce30fa655e293bc5c90a721e944b585b524ee4104a8a56758ce259b2b39c4b92cd959c63aa87c8acdb1764b36566f833a487ab36c62f0be925be2e1896eacd718bc65b56678d463ccaa08c7a723394b4e2a18666a58b02dca8a5155a5a650448aa52a7929602ac9534c3d89e618aa61dc369067d064e0c9888e98731f1c295875498631e2c90a4c298c2218da402c80510061ffc66b4c1fa81e492a60acc3522ba2ff2276c4ed18752fe63fe8c1e94031d243e444ed89da597c61c44ed8cf219dc27649ff8b8614c48c744ed97f219a42768c1513fe28046148c071862200461c8c3d183f1e8c4069246980f245c4a591eb0a66130c3c092c522b92abe48b93cd25c513b62768aaf0d121a1c6039667183d59a633a916eabbf147c27f55238a861a5c32f542d902220d2923c7870e92542467f87090f82491c41852758f1a49d29edc6fd28594b869708004a647008c0ae53018a56548a276c4ed185230f461c8b178d3624a2276d30109da307c9918b170c5e3052991c66b18294c063c48c3a962f30e458b8bf9187640463fd9010962f2c5c3d18c3c962f13b460f907b129647ac2998c3b0ff6212c980932318621d246f2950923ca12e418a855d0f0a2c5a991c53309da307c8c78c14a60313b460f867f0b821f043a48c3122ba30528abc19d264518a623b885c89db25c461e424b84ce0fe204dc15b103e1a7c3d980d508e6455c12595df0c520a9c15188df26024f6c312809b09da1fbc1b2895d07ed237e0c280830a3e14a42db462988e61a7c46f86291dc613cc1789332abbf03543d98107020a577ab33c5b1187959962da85b901aa1aa2b31c7890f162ff26f8c2b11be1598604280c684df104c137813c8aef03ec2bb87a501b9)))) (q (q (ReplayFast.packedGroup 6 0x1f0c4168c3989462d8e3698dc49233019c03787df0fd61fb43f287d701f6042472081d90eda1d943e0882d1c11111e03d87770dbe1d94370946b29ba342c2238919070a496248cc7772d624492223c0790eda1b7c3b286e505f20a346d182fd27de372a205c91902aa362422382f927be102c5b1836b17252d8e3b686df0eca1b846e582d71871102e0aa82f927be362436f94a10812103420589d113a62e2c5b18a052d79102e0aa840d0816362436f836b2332372c3a89264a33305542048d890eca03041b589eb26b6372a223c1550eee1d948cc803f00e22714198832d088e00c491651998a4e4d048cc8251151546668cc933114f6167a8ccc44d231524663ef87ed08ce36acacb45278fbe1fb48cc846725ba0f1c6d581bf123206e40aa8d890eea1b7c3b286e11b1e33b469682d726b61d54293852d0a5635fc2be944d1b06155c629535b881a4b9a48cc76d0eca0e0448c80fd0f8d47666768d7505fa35c28ccd1d905f205543bb87ed26b610e40cf81a31a5246649ef8ced1af20bfc6ba5199833e068c69482f902aa36243f687d724c65194b6493d5233134a637286e300de34a29add1d902aa36243bb87ed08925b640dc843b26b60f74a32806f00ce5b52a32c2f924c6060c36f87652d920b5ca32875125ce49944f580c113a55b660aa8449285236246c78ced1ae2519417e882d1aea1efca1d51d982aa36243b687770fda1d948ec844d0892271c4e296b1268210ec54583dd2daa363c6a58d6328ca07fc2068a051a2603f407d87c6adab1f7c3f587ed0fca1f5c0e58e4101f246528ecd6d502aa060c3f68777087247643b296b124960cbab6ac7ed0eee10e40aa8d890eca363c9ea83312d63271c4e2859ea7ab1b7c370803f2942167c03694dc82ab4f540aa8db69a93352468881f31ac508ee16582ac82ab4f540aa823b1aee12546bc423b89365ac20aac23b089a05522dec52d2d11055611d85bd14f2055211dd6c50b7a52043ef87ed0fae5b5422d967b079e06fc09c81d51c5e5abcaf3823b07e95b5e1638e56adab5b54734940f2d8a4f54a408d890fbe1ddc3f686df0dc21f5cb6b843b2db60e1c97c807b020238bc0ac96d90eaa18e441956db85aa5b666c784a11bb55b5ea4087df0fda10a42cf83f500de5602b6ad4812b2f4b7453c859ea7ab16f437086e52b2e5b5416382ad06fa4f54b6b81b925b95b5e3f687d708b6072c1e753d5ab2e5b5437086e5058e0ab41be96c507d616f43bb87ed0fae0f2c9ea96c38dbe2d745f68c4308825b0c6ca56d5ab2e5b140bb87df0fda5a541fa56d396ba110462156cf8b3e10e2acbd4810fbe1db43f687650f8e041cb67959707f25aa60bb96a8ab2f1d943b687c30f8e14ac3ef86df0dc21f5cacb82cb030a20cc3aa56cfa9021f7c3f683f707ea05dcacbc76d0dbe1d9437087c70f8614ac08382cb25ce1d528d2c76d0eca1f1a2dec03f29021f7c3b687750fda1b7c3b286e52b2e5b14166828d06fa395c1fa91a502b616f423d56b189423732acbd6b10eda1d94b6482d12b2d5ac6b5887df0fae20c401f94810fbe1db436f87650dca1f5c3a887532d0a511c3e3808312da5b12b58d6d12d625b3ab68c7df0fae20cab67c7df0fae20c43df8db6ad6300fc29494810fbe1fb4083818501060b1416cd6b107e90a8e15182d8a4d31b7c372803f059a49a414656cd8dc21b8c30a84fead2b0414b5451a58dc21b944b396c529021f7c3f686df0fae5224b5690a5079a044c9a491a52d2a38ba0aad4810fbe1fb41be83830636395c0aa83f4ad971cc4b64c76d0eca1f0a952d2a508b55b1e3b687650f8249e4084895e9b131cc43ef876d0eca1f5c53d8a7919c61f043e18925106249e40848d88ad8b1f7c3f686e10dca0fdc4b39324847708ec23d545fa8be35c2b58d6a907f14586405916082ab1f7c3bb87ed0eca0cb4b62837d07060fe423d96b102aa08ec71756c58eee1d94196837d0706395aabac7652ae95b0e66d827516b95a2e3ba87652d155ad637286e32d6937fe6ff8df30aae3402b60cd330be236fab5fc7650fae073c0e88850ad7b09d46d156bb83a215e2b5cc2cb1cad5ade3ef87eb0fda1f943eb8225043e3902b3bc6e10dc659dab5ad4171cb95ace1288aeead631f7c3f686e10dca0ab41fa969508f55abe3ef87ed069e0d341fa56ad8dbe1b9418a96ab859a0a32b54c22504b558f616f838b093a121cb1e8a68ad4f0e2c3fb82df04ea29a430483aaad4b36843758df8aca335fc67e8d6d01d605a4b285423a8460fd2a51c11b294556f61d283a72115565e3e393818a565a22954d2a90daa1b4c8a452a9a0c21b3c82e4d3d8ed61dcc3e14a538186565c95449198f4e34f221aca53086a2462931c10527bd485e294926294a711a47768469242e294c164839503364d5421d93810ed64f5a9c0d3552d060ab2586c02d055213f2431c82b0c1d1d6e3b188628adf066c9ad4435833601c4037803b002e0064020807514a611a490b82c9072a056c9aa843508760ab42b7876b0ee61df417493df097a074c2098a47295e536c44387c48adf01bc009856f0eb524665298469242e0b2440f83951b56056c25e819b28d251ac9aa843b2702095c17a875b81b6090a244c7890ff6212c21e89c5138e2cfcaea8451161a2c743fc95bd12321d6c3c08b550e924794136848920f6) (q (ReplayFast.packedGroup 6 0x373214dc6df0dc237d428a8e0f1bee20b4a6e42738446096a02ecdad0fbe1db426f83dd10be0f746f788c50dbe1b8414d805d02d205b46bf8df70996089ca5e8df3004609cc6fe882d0a5a5372139c2730e2e347415080f9271d0a6e1ee8def118a00d436f86e5260a5114a3e8dfd2d7a5b5414d825d1b3200fca1482cf051a0eec8ff8ddf2746347407380e32d814e8e02786e10dc6528c6b6841709da1c5c6f985af0c3e140a14dd3a3053e0a6c68e8717066a08f406e85af1be551f698283dd1bde05e40278049118a0b5ca508d9904ba4e8c14d8d1d066a0cdc11e80d71b7e004c04683c119fa1414a3e886ca9430b5c36f86e5007e528404193810a0a37d443680ef01ea5b0667e90a51b7d511636f86e505620acc15b8d991b7e37f4b5690a50f7e511467e530582f2013c03d930505620acc6cc92691b7d4c16070807b07ba37bc02488c50dbe1b8443696bd1bfa5374a50882d1b3237dc12e8515274637d407e8d1c89bf36b402488c5113a00d43ef87ed0fca1b843eb8d5507fa0584086949b028a17eca658dbf05665b6c6fd96df2d8201ec07096c3096621b468e8df30672137c98256c183d25b0412d8d1d03e635fab6fc161021a05142fd87df0fda1f9437087d700fe061c2598df726ca37cab61c7df0fda1f9437087d700f6038407e84b32d8621b2b60c1e904b635fc07881eb10da35b443c8df521da5b02b6dc5fb0dc21b8c2ff86031bee577c6f954cb83d25b6c68e80fb069e532c6b681eb2dbb46546bf56db83d207cc98d8d7eadb30b4c1ed8e5707c20d346f78d551a3a082ca4d56d580920adc43656cf8092011c6d683e11aa951166ef80a10eca1f5c42594451afe060c08296cf285248b48c58d9906020ea44d992e6ad9f37d436f86e10812537429696cea8f71464a3d850d02120f946f942d9820a0ffc14a87df0fda0b641ff817726495b3e3678df6ad97074c425547d81de038c6fa8d1d009a1bfa87ec0491b3251f412e90fcad8737d4b60c5091be55af628285190a1a5aeeb668df2ad671fb43eb96ad079a5222b58c1cf1bbd59ee3ba87652d764c4aaecc1690259565e6e582f9014937362598df29a7f06648f7485f90be0552240c4811a7e3732a32c2cb27015136a2681eb03da343aa27c7df0fae20c441981811409499e3b687650f8e041c97341ab835601443b6877708da499c0d5c7ed035551366a581ff1a2550f601e86e50dc6025408a802e8eb346043ac4d319a623512a1acd811ae61c5c6c7542184720d9a28cc5130a3237da9f7c6e10dc613fc34884fca5ef37cc3758d9aa2a733f468285f119cd06ae0d593549c2b51346964dffa8be363a6e9c499093635d20d5c1a9035647ba6d8d6c11b8936763bb87ed2d9d30e611c843896f71b4c70a4b6384524652506cb631ae9274e6d886d31ae5111e37995d925d9055637286df02aa374422387d7124a0a343b2884b0fbe1db43ba8c3913a65204b629153106220cc0bd96cd28861efc5068a051ba6500408080fb070216e422b81550fbe454ca2187d710665b340bd86e50dbe3744492828d0dc22dec66a8be5190e31a46ff84e3196a056c0ac813d2d6638125bdc7df0fae20c43988d9d16f62ec45de8805179136763ef87d710621cc45968b31100a2cfa5bdc0c104ea36745bd4a0d8eea1fb436f8765007659ec53289c513d24bdc13a8d9d1435274e61c8155088e1f5c3b2884b13a6114420681550eca1db43e092790dbe1f5c492810924ca4fbc20483ff06d2212c21e8a0d2d8e282cb5389e8941b27acb538a0c93a7111c61c87d702aa1d9442588490f7e20b44e953ef8fae05544928dd10fbe27144e396c70f7e1d444168dd3287530e637286df02aa374422387d7124a0a343b2884910961db43e18d8903a619e433b8db7105a122461c91d889af27144e38a0489132d3c2448b2c888f05543b287d7088e212c42481d325f5111e22381550eca1f5c424867909ad4f56296919889af1b8c36f84d70eca05543eb88491096074c9ea8ca927de130c63853ef8dbe33629eacdfd0f7e513a97dc76d0eca1f0c3e38db724b30b5c9c0519985aa5a22223c155088e36263b287d71096076c424444782aa3744b658dcb1b121b7c3b286e30fae212c42495d5038e07640e9867917d6135c8cc922d02f201a4038844727bd466636f8e05094250d466c4e098eca1db43e04dcb8dbe1b94b554d9d9b3a33bc2ab8d989b4733f42ac8df49b1301ec37086df00f21d543b6876527de01ec37086df00f21d54b644a6d9aea0bec6bc49d383a650ea205c40919c505566718a7b081605543b6876513a64d6c080943c93a705542048bed2942102c6c4876d0eca29b497d89d31bd529b60aa840917da29ec2058d89284207543bb87ed1bd610e4526c43f1885274e3e1852782020c6c0e1845b25ba4f7a205c40b19c5111e3ef87eb0fda1f943eb8e41069a0d3c1fe440b88160554a508409088e149a4c1c27513d5149e0aa840b2942102429387770eca2d74196837d130629ec48c498382aa10246c487df0eda1dd43f587650dc220b49ad87bf009e013402989eb14da274c50685b90c4e153c5168a4d130623c248cc76500625b1a293c7770eca111c293832d16b9149e1c28b5c888f0be422d96c2881705546c4876d0eee1fb43b28527081601bc03384470b3e10e421d83dd1232) (ReplayFast.packedGroup 6 0x1f5c1d383a51b32377c01f96b3051e514448d829107a60c846df80811bfa0be46d68cfd01da0124a45887d24ba4db4b5e8df328c2390210ec0071baa03346bf821d074a06e46ef421d819a35fc00381270eea1fb43b286e50dc61f5c10e8cfd09be36641e783651bbe462c18089b3136206eca0b8df90b022c14581866f1601137e0668d7f043a001c09387770dbe1d9437296b309be0a440dc832e89bf001c3f681270fae0f341b2c0cd0a31087606681b71afd033600384a11ba9017616182bf09bd001e0038dbf00ba0332063c6cd1bf102b62c284e480bf0cb422d405d800e36fc02f80ad00ba4a0c3ba87eb0eca1f5c0dc81b70376377c67e85811bf2214417f80ed014a021468e8879012b197c6b3400780be017444886df0dca001c67e803b011e42940e18d991bbe0ea40db8d7f02d204b4085810d23de013c6aa400780be01749418919000e347404280a505f2372c6cc83011bbe146448c805d2506001c68e8085014a0be4056810905a6372c6cc8387066a1efc6fe82bd018e5b3c44880350eda1ddc0b4812d021a3554b5e925d10e6222445096612db20d941b340079232031c05687bf1bfa017c02e8891009a373404a8d99057a08746bf8169000e04b417c810b021a47bc6aa8e692d7a579c19a90fd1b59246602f80eb01c635fc68e821d8306087492540c780be0e7ca148d990752377c06380eb0a3306e46bf40c7815a017c02e92830fbe1db406380a5010a347443c829b90ae0552063c39f2852366405687bf1bfa0af4b67803504ea031c0af81870a321cea063c39f285236641d48ddf015a042416982f9070e1efc4ba82751bfa0af402f96cf006a1b7c0dc8d7f02d21cec532947a80bf02b402e92831ada0a6c67e80c71b7e24643df805f1bf924666f78d7f00ba4a0c6b6829b19fa031c6df8183021e02b4448876d0eea04b402b816d02c254a4a458df71aaa535c2a682f90a5253acb6685bf24c60354925405f80ba4a0c6b6829b19fa031c6df8def1afe060c056877700be015c0b681612a52522c6fb8d550a9a0be4a7583e107ba498c771924a818f03b4063948a80bf37bc6bf839f28523664398805f030635b414d8cfd2d9e01749418035245a36240718d1d009a4c146e88918a60b060caf394972495362615e948b04ea1cea02fc0ad1bde35fc0c18d6d053633f4087805d11224a0c36f805b00be522c6c4812d05f2031c6ef8dbf2d5a0b4c3df92631b3237f413a947b12ea29926f7cd6d053633f4056805d2506523417c80c71b7e0b4c084848d870e25d40aa429b9ada123414d44df9b7e1efc6fe448d891a36fc26f96b11b13043c02e8891025a0e7c1d494291b31137e0c180ad020600ec02e88bd02da05846fb8d550a52468c31e8dad059e36640e78ddf05f6494a246c0ad0076043c02e889105a61234096816d02c237dc6aa85290c79123637286df214a36641d496b0853735b4087805d112235fc0b4812d073e50a46cc83a91bbe03346df8d890a4d03362518d7e815b02b48d240c78dbe1b9417c82fd263e3662056c05d117a03346d6847f250602b468e80c719fa021414d8d7f014a0be46e5848d1b310a6e0568d1d018e33f4042805d117a03346d6847f00920a6c6fa9283006a05a4acb8d9902420ac492e888909be07e41b28dee89bf170c0644365a9960f746aa40c7815a3474169805d117a03346d6847f00920a6c01a86df0dca42940808d9905620d9418d81c3070e35b419a808b039e35fc0b481ed24ba222406343658dca1b7c8528d99015a03346d6805d117a22443b687771bbe0ea492982f906ca023c6b6810f025a05a40b08d7f1aaa498c1ee836686cb1dd43b2940d0af207140e88d6d1afe043caec40ad80ba22f40668dad08fe22440268dcd1b320d946bf8169015a00ec04691ef0216137c6ef8e0f875204b226fc7750eca0c6c0ed8579262502b601a80cd1b5a017445e847f1b9a3664158829b00920d946bf8169250633f426f8ddf1c1e0be4b2880ad2353368c876c1c71bf1383e6cc82b101f60b4c1c3833521f9373602682d300ba4a0c36f86e5007e50a414690a5073e0be467e8007291605846b694a31aa90d9602e88bd019a36b46cc836519fa12362468ddf09bf0c04929448d99fa017445e80cd1b5a11fc94181b903a635b46fc8da32a510d960e7967b06ca377a23fcdf50dbe1b9407a80e901de03cc6df8d1d19fa35fc0e790a52cf6377c6cc836585f2494a066c29b1bea0b2472b80cd01ea03a46df834d1a390a6e282829a819b03341f08d5502c20f6c6f796cf006a21cc45096d9091a36fa066c2c91cae0cd41ed8def07c2355436f86e506ca2284445847f1b7e0d3468e820b2cc2033467e85850b1242946f98d992cee0af46fe447f87b637bc36f82b91b320f4c1dd847f1bbd0d961ed8def07c235541648e570eda1ddcb6c949b1b7e0d9410781f504020ae41608dfb1afe35b46cc8dfd01f243b401f8df323524d946fb405d806a1db43bb889d00ba0b241f083db2db25b3c72b8d5509be37bc6df949b06ca0584086820f03ea08040a28dfb1afe35b42fd80f910f243b46fa8df301ea4d944368df7058252fc6fe44df9aaa1b8437185050536137c4628dfd0a1a37cc27e84ff0b3a16842fd8dfb1a3a08344b948c585ae20b49c044df8a0a1f7c3f687e50dc21f5c6fb850b28aa))) (q (ReplayFast.packedGroup 6 0x15c02d8d5e9b3323fcb6245a18b4235fa6c4c3a925d135fe37086e30989357e6af81429adb129c2724d5f914224342724d5b83ae0492693cd1f287e349a270c6df0dca369485284e09aaf34741f0945685931db43bb86e10dca0b2415691a307b604248da4d5599de51d467b4d3f82e2058c6ad4d3b86ce0f841214d1d809601246d743218642380a67ec76d0eea405c06b8ca5848216d24d9c7df0fda1b8437282ad06b60fda07bcd7109be35cc12e810b011a03dc69687eb0fda352c09281c3272235e44478e0e9343361c3628d8492330b5c8df48bd878a5142001c0032886148c37186df12563822453c185045a1a84a7f487f88a60a32439c85919c51b1e0b092e88d6b34042c68d088bfb08b442c4519832e34fa28ac87f014914260b0964e88ff041c10281ff19f65aa467443219c2618046ae42778eda1d948cc87c68447357c11185fd0bfe355a111ce010c06356a0bac1772a21025699c80a4800f31845fe818d1585000e0018d3b012a37dc00381cd0da635fa003c0031a76001c089817504ee0254063803d1bf25ad419040079aaa02546fb80071bf2000c69d8277018e088c1a6847e818f1f7c3f5804f00a6189a04ac5091afe09dc04a86111aaa001c063450984ee02543088d55000e37e40018d3b0eea1fac0da83778cca0d363ba87650fae0d32190c03d0eca47bc09e968b0aea359a15fcca50cd6331a13bc0031a7609dc9a48d55000e37e41908181057e088c1bb42bf812a0c84a1f8df3057e36b43eb80031a7609dc9a4932528ea1b849498dfd0e2e35540268067134234740f996dc8643000c69d8277269235540038df91bee0c8472e81b508ff1b1c6bf43778eea1d943eb86390a5215e44248d66857f000c69d82772692355404a805104460c840c082be8643000c69d8277269235540038df90eea1d943eb83211afe0d360e481cb06990c860018d3b04ee4d246aa800706ee37da003c0031a7607040034223800634ec01e86e50dc65ad4a0b8007839a35b46bf8223000d0afe9a487df0eda1aa415f83db10b10afe3ef87d72882020416588310c7d09de04a80031a7600f43ba87eb0eee1d943eb8277009e05d408994c5047a47bc04f80b103ae07546fc8665064109de6aa82bf04ee35b21bbc6c71bf10afe04a80031a7600f43ef87ed022a066411c8dab23dd09de13b80031a761dd43b287d7057e07340e481cb1bf20d362c0832190a2359a16cc04d252d0afe6bf81e9018e001e0b18111000634ec0ec81d71bbe33f4003948d260e21f213bc1e9000634ec321819d1ada397408881d9039a075c6ef8d7f19fa03ac0039328845f14a4a434223800634ec0f581f31ada033468e421d8eea1d94b2b40f38eca507a04acdfb01e637e40018d3b0eca1f5c04a821d10a102563ba876501e6088c2c08df90fd6025210ec1cb0439088e6fd80f31bf2000c69d81c9043b1ad46bf40f39bf6000c69d81cd0d8235fa066c04d2879017637086e32d1d001e17c830105fe36646e58dbe8007000c0038dd5024e0afc15d8dbf2d663662001c05d1bea001c6ea816b0006355408680f319fa087409680cd01ea5b146df421d800e375436f86e5073e0e9c1d28d991bbe0c8414840f380063554086805d1bea001c6ea816b024e03bc066812d074e3664b59849f1b7d033608680471bea001c6ea816b006a1b84371888f112a372443985050a1237cc27f85fb0289000e02e8df5000e37540b58035009e033410e889501e6000c68e804510da4a0c45e82231b320e9c944812d1ada042c0068277045e33f409083011b4643b46ef422f8dca1b8c01d9680844701746fa80f3006a03340038dd502d6000c68e804510da4a0c10e8895009e049c3f686e50dc61f5c01f8223073e0f34096810b021e00bc6b6808f19fa46a40904223800e049cb598dbf008a37540b580350dbe1b941e982911b5a0be41bb400380ba37d4079821d112a033402780071baa05ac01a86df0dca088c6df80031b3200fca518d6d021e04b41cf83a507a651441488ddf1b5a37f417c83212daa33f494183648007087444a82231b7e01746fa80f3019a013c0038dd502d600d41d39289025a35b4001800d294621b401d88bd19fa0bf413b4223800e375409396b31b324a246b6822f2d5e1cda079c0071baa038407a80e901de03cc6df8d1d19fa35fc16c808d044636b41a680d6843b01746fa88bf043a03d4074847f1b7e34746d684df858e0d3472b421d80ba37d406680071baa05ac01a876d0eca21cc0258049008a37cc6d68d1d043a02042908e57069a1f1210ec03500ba37d406680071baa05ac43980451a3a012c6f986e10dc613f4b6685af1bee1adc6fd40cd8a0a145428496bb1bed017600381270fda1f5c02e83cf2d6636fc24f8dd480bb01740668d7e80bb08746b6810f000e37540b5805d025a223c453876d0eea1b8437286e3020e137c16c8dad058e5b1415681772d5e096c68e81e9044e056caad808b032a37ecb4f893489bf14646cc821d1ada043c0038dd502d60174096889510fe36fc26f8cfd05fa0d9226fcdbf000e37540e784de8a3308746b6810f000e37540b5805d025a225443f81270dbe1b94b5982911b7e0be41b28cfd0642137e2488dde86cb021c07680a480bb08746b680071baa01740b58127006a1f7c3f587ed0fca1b7c37086e50dc6) (q (ReplayFast.packedGroup 6 0x7fc2f9934681471fac3ba81d10cca000cb5f8185019a015c36f86e51a1a3494688810d0be6028c8528d19290a14a46b386390a9a17ec9b994b11a4d028e00180cd03a234942f981cf1a365afc3f687d7232e0a7468b400d800a000c3f686df0dca1f5c00690a500b203bc07b81cf2d7e465c0518d231a1a346c68b85f1053b0ea45e340a38fda0014006805901de03dc0e781d10fae1b9436f90a5232e5afc00180e904f21efc0518e171a82367c6f38e130dd60ea4a2942798fd61dd4332800309721d942bc8d671c15028e37280050dbe4294001814300ba1efc0518d431a5e51b46a285ed0665028e00184b90dbe17c40518e071bc6366c97b94828147043405140f784aa015c0018d851a5a344c6b185f1021a03a4a26812f1b06223c0a1805d1b92497c6c040ef8dca1b7c852800309721f5c12a87ed036e070c6c28d2d1ae2344c6bc83d10be2033e1d480e91786360c3df8dfe80b31b9400286df214a095402b80590fd61fb40668125036e03da006c255001a35d46c28d2d01ce03d40868d131b0616846c080a38c02028a006c0050fd61fb40db96bf024a033400680cf1a46180407740cf8bf603a40738dc31b8a01743008dc0801b033c07780e901ce370c0a1800c81df346468f82792909033e3f587df09b6189c00680e71a1a04340518d22819b00ec37286e305b1028e02d80030be224fa006c003097236c464a400584aa015c00184b90eee1d9400280ed019e03bc0a1805d001a37046ba8d4f1b8a180406681cd03a634cc6d8832f021a4dcc0518b32819b000c25c87750eca16040668dc6801b5b14067800501c60954070800309721dd43bb87650fae003426f8d131a1e348c8ca81e9028e3434a3a81cb039a345c1988d1b0b02349442883011679051e2f88060801b5b1407787bf019e050c02e825500ae016c02c80e100060a741bb8d851ae650d46c084a70c0213a40a38911001a52ea1bbc7bf0fbe1fb43b28183232a35a491683fd2baa11dc671429dad8a0014071825501c21f7c3f68d4b06ee343a0a1c7df0fd6050c31340cf819e03be00280ef01da370c0718d2109be09546c180e10fbe1fb414e837796c60ff214ec00501de03b4b628dc2819f033c0708529030a096c3ef876d02aa229c42b40cf8a52001407680e304aa038400184b90dbe1b846898d75009a16843df84df286a5b1447f803f1bfe296a066c55b0bda3122002c0cd1a0209546768005019e50fc1158ce501d2340c13cc05d02871474a2a40cf800a07a40668d0100a633a412a8ced01c2000c3ef876d0eea1fac37086e50dc60a742fd86250286147c67384fd12e6161445188a11182222c1bb8ce50b76039c67a87bf1a1611fcb5b821f12ce01cc01f8ceb19e633bc0458279019e0be419a838688ff1f7c3b6885e86ef095467687df0eda11fa14ecd090fbe1fb43f286e10fae01742598d030a3e1adc682414384aa33b400184b90fbe1fac3f687d7036a541c0e6834d1a0d001612a8ced000612e43ba87eb000a07340da83771a0d00160668d010dc21b8c14e8d09000a01740a18502800b000c25c80cd1a020a74684943f22a6339c0028ce8828716bc68180e919c900162fd810d04aa33b402b800309721f7c3ba87ed0eca1f5c002888f1b92050c2648ceb037606e42c08d0710a2359c0d081a522de4a7a264c0e1040207fc67d8ce50b4216bc68180dd01ea0d3c67a429d819a3404674825519da016c07087df0fd619f414e95490c490a76673810d000612e43ef87ed0fca1b843eb84b30a3e454c68285ff127d033667480030fbe1fac26d84a7019a339c086829d0cfa180c31584c90d6a2264672820d0b1a357a44cc6030006129c02b805b01c242342c284e5120222940a246b58992180c33e8003094e1f7c3f587ed0fae33aca8382031abe1a0456e44c98c0619f400184a709b6095467687df0eda07a46af86b519ca11fe114885e853b09546768d09053a3394115847f1a0603d467a84c903065b12264c25519da038412d447f9a120954676829d19ca08ac066805700b6038423f854d2a9233a4673810d000612e48a9937288ff16946748ce7021a000c25c94eb22a63414300893e853b03346738003094e33a412a8ced00b6038425c87750eca03a40738d0319ea1efc68588b9053a11fc2c08d0709921bac6778dcb2d5a374412d8d67033a0792264c0030be6132447b889900090a763df8ce70fbe1fb43eb807f03060614a2a96b319ee0f3c41a829d19dd11fe12a8ced01d2340c0738cf519ce015c0dd81d319d633e423f92e9073e0ea4a448cee917303a4681825519da17ec3008d050803061432240cd99d20954676817d019a17ec30186011a1234142008ce501d2340c322c5290c71100612a8ced02fa0384a9e40cd819a340c12a8ced039a1b2468340cd84aa33b400184a719d2015c02d80cd19ca039c67a87bf1a1606d4675811108fe050c44e88b92d8a0ffc6aa86eb26ba073426486711a0d033612a8ced0006129c26d8ce901c21f7c3f587ed0fae033467581110802357c2c28cfd1a1218aca8381cd000612e43ba87650b02341ca7586451a0a17b46474cfd809a00f400184b90fbe1dd43f5822b039a52bcb5a85290c4e1a9a200c17d0801023616a808d00761f7c3f586e10dc60d3c06b8cfd04821c0c8cd81810c4936660288d989abf) (ReplayFast.packedGroup 6 0xab42288377087a1bc4038806f007a00540098a030ce61ea427d88490ec61e54aab825b0366016227dc6f10b6201cc03884130fb6478427d47a98de220640398071082600543d488490fb60fe49d783f48f531bc440c87630f2a216442b845d08ee19f44234673802e01cc06782ad0de220640388413002a0ecc05f815d07f21f6cad440198de21ea42288377249a11dc00c85b10ce50066378924d08ee20642288377087a23e4abe801891f3280c378924d08ba479c33e86a7108e00ec0209514908f27844d18a43149e28441c5818d0bba19b420e40198de2493423b87a908a20ddc00c8673aae213ee06789cb1406288c4d18f39149d00663c4806f0de2493423b91e70f522064067801900ea1a9c27d86730e5e17543e384592b010dde22886f12ada11644e2845d00e201bc12d8015002612940d994e50cf20ddc4ea89df13ae26444d88dbb13b50dde25280ef019e0ddc4c9898f131a21ac4ce44a58ff619dcad44377819e39a4038806f04b610f400a80130366539433488470cf223e41ff83770716129247cc6f1101a1fec038806f00ea20cc31c85b10f465072252c37712b2106c477918111ca23e407780cf04a2129448889af06d62722488c911137a26d43ff89b886ef0ddc4fb89ed0ffe27ca4e2c6ed0de126be3fb92ae92b3033c17082df135d1bc65398a3b0ff603bc53280cf13a200fc3788a570ce6286c33882e313d2256450592d7138a39a413a836b0cee41e24acc0ef14ca1bc452b82e313d2033c4e8886b138a1e5c33b965c8de31bc44808a1a8de3176c33580ef14ca1fd43fd8781098614cc56e907712b21cc483886b70de12566335853301de29943fd8add12b2292c4088a6d1456130c3c085db0fea20bc31685f512621e243d291eb27a52b7626185db0cd61fd44a5894924d624bc7a196750bea1cc4525862d258129b6b2591d12a6d296e3c487a30f8527ee337958e857f1e0c15f49dd8a6a4774a9b49bfa7fa15f24d5c7fb109525a6b1f86f88e4f1e843a182710eae536c9f5830b0e4e165c2b386f8924f1e84a6d4911938203bc4df49018f2a4042284c0470a1123ee4078743105d19ce3ca803b008214f4339858091ef28cc038803d007e010403a90851e6a17c432090889183130c13a909891730d2c1fc48a7808e4272452d42722cd228e36c927e914311840c68fd29137081c0ff8f9491333b441018e96911f226cb4981ff1f9e127c7e6485fa0020ea481148399fa64b947c540cf92ea033a35ac1c722d917fe128846111f516860c6841c8a371cc4223441d883a1922264d05129563cb2067ca7901de2994264851b13d228ec2d08a57019e271413a80ef14ca1fec01f80410f125974425867903a6286c2618aaf0d82401a2d0ca7901de299426487fb0a3627a451d803d007619dc91989c50b42282c2ff81df031606744d58461088e1cc43d3844105be0e2c13a8783084223c49358553255629a450d83692c9917fe0778a650ff619dc91989c504ea28ec038806f007a00fc020807504b658cc52586390c5e3cfc84b85f3213d168617789268a370b8c2644519907241a2264c97514e512ce0b78f4c88ff138c8eb437793f603bc5034333810a038c04a966085b30b7c53442bf8db225a44678a6885570674749429d8fea41c213cd36b055620b41f941a98de6110caf440f7903e030c1c6949e81eb130c8b340ef900254ea067c45905ca1e5ca4740cd80a201343be877106cd02b6252926f25bd028e9f6813c811b146cb16406183520e749aa405da43a4cfc944405b88c22dd202cc1df03c20c9c05c400d8f024fd2002c25500061fac3f686df0dca1f5c002800d1a9607440e481b7039e357469581251aa217cc0668d0f01ce01646a78d61214a35348cb86eb2905016600680e901ce35643df8d4e80af16746bf400d800a0954070800309721dd43bb87ed0dbe1d9437287d7001a07240de81d703aa358c6c388511af210e402c90a500ae360c2bc80e90aaa344c5fe8c67082e37fc0468d7a80af0954002800d03921b9436f8059214a06f46b181d50eca1f5c0eb88511b0e000c25c87bf1bfe016c689944d0116015c6b1944d0dbe1b843728aed19a6090c4b3943480af095402b805d1afe16742fd93431b15016e37286df214a000c25c81c90f7e37fc0ea87650fae075c42886e109be1684a1a8cd280b3001400681bd04aa07240ea87eb0eea075c3328d7501ce344c066813900b25144b6440598eca1f5c4288d870eee0cac6b88a6d27590036002803b04aa015c02d8003001a06dc0e181c51a5a361c08685f3025e223c48480591aea039c07a8d131b0601342d088790a3236046c59327094e180c056405984aa35e46968005000612e43f686df0dca1f5c85280591ae20f440678d12801b0034002803b04aa015c070800309721fac3f686df0dca049406680a31a5a344c6b1810d01d2039ca268d831aea14a485287bf1b3235c46ff8d7300c2076c6bc83a9025a4cfca5b406184aa34b40018d870be60182051c7eb0fda049400680050076015c07087750dbe1b943eb818503a2073cb5f8665014603a407382790a5218e42fd80ef214a1efc6cc919701ee350c6b78de91b4207fc6c440f7800612e437082bf1ace1534b4591ef00a634c40298003021a17cc9b989dd1bc60ea46cd40ef800635946e38d330222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2e16a82c71e09056640e87ab29aa480427c92c3055205643f38ce70a8a47ec2df809727050566961920105960aa427c881d0f56535430b86212c3a05640bd8add1ac216fa245c7f704ea286c4fe89bd091656544714d8d8a72500407d8dbd0b71362e33c80b52709250e41d89429b1314ec25b4d838e921f026bec80d106535ce3a492948bf300dc01a85f89adb1c248f648bfa38e4e223e7d3cb22cd18261d78609060d17e649788e50bf21f3c1d743658d2e3cda065c0ed0566032c1b242c9a4a60ea445f889507e9004e00982c89acb004ca274d618026485a0d5c0130355167e009859e9abf004c6ce4d5980265b1a6aac0132d6928160098a049a9f004ca7b42578026095a1f2c01307c9353600995609a8b004c8e146178026185a5fcc01317f1026e009809a9a67004c9234d318026494246fc01311bd34be009957290d3004c43444f7802613da695c01327f1349e00994c69a47004c999444b8026112a690c0132a25346e00995cc9a33004c9c54d17802652e268ac0132a053446009957a9a1f004c9a04d0d80264e4a685c01326793426009934c8c7b004c31e4d058026394a1c9c013072523fe00988fe9a07004c6c64d0180264ffa67ec013282d33ee009943099ef004c8f94cf580264a32679c01325b133be00990fa99d7004c9504ce980264aca673c0131c6533960098e36992b004c70f4c8f80263902633c0131c5d257e009895e980f004c939495d802625725c0c01322b12d8e0098d14967b004c8fb4add8026480a53cc01323e129ce00991ee930b004c4c24a6f8026468a017c013005d020e009808294cb06d40dc90a094c31f8c4194a5780d2096a529c2ff05f6396204ec09d0a95293e42095aa8fd3004c3f4839d07360ba44344a4b92ea5a1a521cddd109528ee1308317214a1e1c4544a33802614a49224a2b9022596a4fdc7f513f5211e0c1884694470e3c5294a1b888258f22cac68b0b29251e2328946942300dc6f84a0b8f0253823ffc66b0ffd281e3358c06938b1dec4e24a03908a48ba4fec4432d4d27e607c8b6293ef1b94b4d49f38d2a4752485c44312150fd60b083f493db141c6b649e98dc63e924f2c69713f12786071966093bf0e64a9049db818655124ebc0c324ad1876061861c93ab030c9dd49d181864f121e5c0c307950f4606183d0879b030c1e648078186201a4e6c69313f9272e06191b8939305fc0c08836868720541a149c58ed6458a3b0c83b0ec1270640e93088b171e942c549bd871658ba485c7f72bc91d7e3c3890a8ebb1dd473c4603802614b416a927287eb04340964091a81a15a404893fc801708340b0810d0c06002ca37411f87fa0fd408f935084331d7c3ae883b0bb64724af041b1802606c43b88543043126e67fc8f0f03fe3f0a4dac81b29a925664ac8a5493631fec0348053009e01b43e987d92bfd268e3b187690b71267653b8993acbe29ea4c8c7d30fb2189a4c7ce4920ba155c828471380a6013c2ef8712931b07e40fa8eaa92b319ac51c49118d9a1b2482f490d922e4f347a14703a0f641542c7421dabea236c2e4878b0a721e9437186e10fbe000c38184b90b6a16e4a8a9401043a52441a78f310cea1aa247cc3490aed23de00995f511b60b542e487a50a7225ac2da957f01f614848cd87d70fd61f7cb44863512da1892445d5f511b60b542e4878b0f4a14e4a258579020212e400191e9242a0e1a12ec3e90fe1017612e805c90f708fc0ae43cf81860f3a423d46b04b520d656b862f15bd186e0618ec682f305e430d83d88f531a0457444e580264c02064c0fb22b6036429c83488017222c48680c9001613921dfc2cf077e4fb485e47599afa4ff237fc81310691bc640f86210c4e056c35546b180261f84417851705ae47f2339c3f3257a0fda19dc33b067242c22e2cee71dbe0cdc77e44fb99460e2c0d4844305be328c13a87830e6232ac4358b8109f6239c2a9830306d21e24b1444fb8716328c3fb83ab19520ffc3fd8f3a83531fdc22182df03521714242844686ef18bc61042e38f2e02a41978263051d03be760900f06724052067c013010623fc16a883080eb004c08486ff11fe20c2039c7870e92225a038c3f712ce0fe2037c013009e37b202cd12b1cee155c8904031804e14fcb0b94370b01004e009803105c629ba020c77d0af900fe1d38ffe806300c400989e4807b2064235926c806300c40098a6e80770e2c2a794632c5d00c600980cf0082379453c89cd14c21bb4018878d138221ac2358a0680334bb413a8758802f1d5c3a188130dda0f6c4184015802a1b3c3698f28802b3dac36a8f2a8027005437880cf00e200ec01f804100e601d40098e690f124fa4b1187a31ba2516c425841323561fcc32080171396280c519843f003243743584019802a033c037801327d21e2400b8e691ba21bc43d1803b007e516c8d58a03087e23dc9968071007a12841d3847704b63c8a00bc01527d2588c4f04013802a00ec01f80a90de203bc41f80cf00e201bc01e8013002e01cc03a878927d21e8c3e38a5b265a213c9c0875523ce21ec3bf82f708e210c412d81dc802b115c1bb8451002a280c33b86f12ada005433c807506ee03bc03980190eaa1bc440c843d08b201643d785b11e66216433e845d108d01660678e6900de01d42ea87c8802b005c03980cf0032) (ReplayFast.packedGroup 6 0x3d240a08fa0811f023c05c424b85ee0e5c12540418ed6010286ec91d071a57aa7cfcf9f219d435e0e88582a1a7195433d50cf8eca1dd42bc50a98eca1dd42c04b15879a2c541e4433d867a42a2539c7ed0fd629ca866c2e7130942f603680690c7142c60c2822104b53f8e113924a9c3b011c70e4f758a4a12b220ccf7503ee07ac7f1431d863a106284ec08126f50cee19d85c4a1270094147508f8eca1ddc198507fa1424d5c838c3d307f10c7e186831f0efd41be4e8946aa01b1da49434f4b8ec65712791c51f0a010c8e18783228523098c1484f21a9e60f040d9432584ea2ca20a7c325029d3c763b494d290bf217c78e8f2107463c8a79ecf3d1e963d541d390869fff077c18d81e09f9b056c7c34f1f9f9a3c7c80a8fff00ba403201fcf1f007e405279ecf4b074a0e8c79e4f4ba0fe3d2c1d490de9db7012c02480451db53dee0128f7aa00755449ab90029c3b012c70e4f87804e50e277ec42f0fe120e677e88389ef700a40d94a73824a29ca284cf870a113ad675a81f31ef541a60fd8e948a134e1c284810f1ee53a5e2dd85b70a8213fa41cc8391d2e3ab41058f729eeb3dd40f88fa2a0ab07ac0fa81f71fe5412e0c394f8a08702cc0415029a052434c28390d6a053144c28690cca00b1bf40174def9bde0a44801c6e50fe13a2e1d3814096a72d4c80242c780a20b1c041485f90be0e941d39002935f1b044d74e899d123a2a099c035026512ce0b984b29f0f05ac0b481611f0d37ee0268dfa9d1b0f0405c4e899d1a07b40f58e889d1b3c5c0ff8e8c9dfb3a5c77e81f903ea3a5271ecadd230538867108ebf01c638f259bc813166d3ba60f981f71dd1408e75f8f85041a4082710c0eb01ca3882141c3f91d0a1cfc1414f1b893238a278ac38d079d05b60b4816c9d173a2c78d81f31e2939361788e4d06c540460f98f7c9d4701448084e1d808a3a8a073c0e701da387204ac0952a1505160868144a0230e4c017826107a1403e0f98e3482db05b40b08f909e33058c0b88f18a0031b943b287ed11520f3a139c17701f209ca7e8c78b2cb137263fe917892e7011c01a88651b9218e42fd89729f9f0c14420883f19c53e9634194148f531ea45684f899082210c35443ef87de3d349a4488d8eca1dd42be43e38b120f8c44689ec9e9b3b1c061825c9c7f0c5ca064e3b9c760ad471f4f438efe19749ed4f3b82f60f92690c3951a413ce640d86269e6b3b0c7e881ff1f113ca624f8fce9dfb3de47e981f31d653a5e77e820503de080474b4efd907207b40f58e9e84bb182c12e489b9132226c0f581f11d55002e2c6800a86b30d6490848999dfa226c44c4efd9d5a3dcc1068fdc9dbf021c0428eac814b4b840524ec1acbe074c9f44e598b1a39622fec5fd10ad37d63358df49d5f19b49514e7f8f361c6a302c5dd0c0a594a699c7fd1a6525ee407897a9cf3060c08384e49cef0b9436f87930efd39a606195a09ac301346b04e5981c6002a188c3111caf098c145417382da05c40b98f209cab19ec2f484b503ae12bc2be4e539c860bf48034e45806a51da720c1030a4654e271bd39f27cd24fe300810d127d38ce0c286389c5f118491c818d2981226e0f6889a9c3f3abc7e681f31ee925e6014802305ed1ba613a8a690dd24b8a3d9c7b32cc924de36d880b0c5e17642718979126e475a70bd04d0ab63912375d12f211e1bac88e4e0f8f0a37726fece7f0daa391a6fdc0fb010537e66fc902b0d9e40a26fcc6d50da643ba6fbc04f00a20fca6fac683031a558c9584df38c160fe26f8c7f522fa4e6a6f7c265052137761c58019888600623e7d64b09861f3a529ca531bb937b63b48763009a014c2df4de397ba19fc5e94ddf8fea1fe45f248a5888622924d7c6d50da6452a1b6c9af06da459a180c3010dd62a126eed08705fa39ba6eac27509cd13ee5e48b3f09f6306a574cae90d0e1a0c6584ae995d219fc57140379022561c4174033807200dc0198e549b9b373488986c1206d373635e86d5207931ee3c190ce914b0e2c22392ed0e6223c4477883724d623941ff88a496ab1a243438c7a926b2b443428ae28edf24d43b74b53a0961bac81f4b519f0207cc75d4b47a24644d437590928e771bac289873a91ef0d646f0877e843b23dc10e960c962b0e441464a85950a2d52527c5df149d2a165a89073162a2a145a94b37818610244184b258f6645fa583c38b087e106a542c4a5150a55b45aa4a85950a597c9f48b470cf2115c59b8b2529862c1a6a7c5471a9d259623586ec92c31fec821491d871a10241e741a9871606a239cc28d0795157627a84b689cf176c29984c325c62abc14f89610d6e24742ae429f898641bc971400f8e2e1ce44b28909116e139c007829e9b8b268c3e34dc3815e0bac30b48a38716228a6e0c73d2b85101622884049b7f4c3c5f087f9194136be1dd828a9b5b1e243d187c09b4b10e49cb87ed073a21a2441c67724650656a9685571105044608881ff032906c617792dd08ce03340d84da38dbe1ff43f84d9f921a47148ae48978f26225a6cec38d0795366e0c095349b3308b49254a1b859a0f2a4fec66b194d25ee3fd874304e24faca6a8f8d105e14a40c380748f57114433d4747a94a5172162c2c525d503462e780d08e4f024c05c42a5854a1d1cac44621907e1e24b2e93e90e4e4f5a30bc19912f5)) (q (ReplayFast.packedGroup 6 0x54dc4a789452486254c1dd838b0a9e13f43d387c70f86170439886d72b2643a227ecaff18f62e2a1ddcbb114da2f921dbcc2f17fe29b461b400b995625fc005433b91aa2812143c78b0e9228142e980b51f410a0e14282868333117cb1a400b801618d43198c8d10221e9434f828303321f0c3c68ded08b6020c061840f10610a0e068876911a9066653d8a048017161418288110c660eec33d8d6703321f24b2380fd00f2002c03987fd2a123794ae783b7050220c43d386ef055a0cec5c9400b80f206643e480fd02060eec2c294eb01ce34f418288110c665504141878d08a60cb4138935721b60a3c016802909fa4e24005882b24f9002e40888310c1e28ac0054283966e116a005c58d0946002a0ccc3bb060a07a431a88110c661cc4413882d0ea61d2453d8a0504ae0a0c3c68453016622fc0ef8199032e17dc3f88ce705ce0cb486d927c8bef29ec2fd9357065a0b9c0178fcd1e5a128c3bc4283887a310c2c288110c5a116c87482df19f6056c1c6828323821fc4093845d0bae106c3e685f7125a58e46674cfb91e62534a9b8cce877718d440886330c5a1e2c1dd845b016e466c3e48d3d0ba60cb467d828514f6020a67dc8110c6629ec86d8cfb10621f6c93e519b8e92466a1ddc0c3235201cc3a483bb106146a60618a7b23361f2441885d32347103c041519b94f61e2c50285d3016a1f1c7d085830cd212e48ccccdb0fea333c7afc5db1ebe54da8cbc7a511aa460e50287c29e3b18d43d2869f11aa1f0c3e38753140a3584027824492ff204431985df0d2a0474ad2819d0e26567c0ed8f751a9e379422d8f1d21b61d5c4bf91d2850720440ad8409166e0a0c9dc517f958629b4576517d8766071cacd51798f1645ceb2687c70ba628128b1c18d0e8d3b8618287fd0f0e0edca5a8ee09bbb1e0c6ee50e996622cb44028a84a017529c5fa4c15982a30b235ac6b522dd0ede03987fd1bca0edc8fc47218e921c8450244d78e621d4c3a48a0509ae49944f5844713dd3d2616683b68693351c1a44f2d9f263cb48058f4920593e86874857e8b8b1aac0ef8fa10b8a0fc24f0c121267227827ebc04d1fad424629c966c86f33ffca394299809a4244727837908b60e5414c513d830a492a877c6350c66033c1bc87db01864a92874c53b28f1437e2ef959ea0d31af482e4fa78bbe14f4acf4351868e0d443bf4ec5902218d403a4ea99f4e3aa47e481f31e253a4e1038ec496a359b433d489b9d2645b42a480da89d324242744899913622645a881f720d1436e742845307a53e8e0c68fa28d6b1ad433d50d59aaa359a83cc5df22e5412e69183f684bb205c420825c8fd31fb43f44031816200c208fc7ef023d353634a8d4c9d373a6c9e84fe382ee3f8a259c1690965226e0c5889a9be320eca92497b8cde37c2068c7a501a1251e3c4897a8bf31fe42fc49118d6624421abc68f128d025e04b8356828b05840a25029905a412a78cc1691e310a2629182889fe31e94b224daf859e36ba3a7c1772d290a163a782849a33112468c43438f3e0d0a03ac52900e9345e3d295ee84df01fc1374d038f26340a056c43f0159206e4218d1689ef206c27b4d058efa34127dacfb51fe2080c8994f9daaa63e72754c1f703f63aa27d2cfa50f511d763ae81de9fb7493c918405b88c6016a7d0c60722e61aaa721ce4316fd3d261d386c68ef342d47a49079074e437a1dcc827274e0ee445f47678ece1de42c046158d3e16dc30a82449eb3176c14e4ee18ffa1d3c4184287850e116a72fd1ed2a2e18aa199ce5f06663b82773c2430c220922740c7d32b090a0e239838d05062472731c5b700ca1dd43b685ba822319ac667400b9dce3d247d090db21aa40a4005408b81160442721c66b170d385e286800a931f240422d45558aaa4534743855722850d5e1ab91ae8ab740bc248903c86f70dec4c745599cc615642ad90e88aab385c73e85551d01385e2ac855b22790dee7218e1686f30dec1bc80829e9f066c0d386a89e830bec17f8e38912f0b3458a43a39eb23d3c1d18f40850b0a1444b4b15962a0a4a7bfcfdb21de07c40fb8f7e9fb73f6c7c9820320cd432619e86c911d541662968638a047302c21f8bba8b1b16348334f1b8fb60fe2388c2810e2138a678d8e28a02b23dc4c34fa38bb61072774c1870c713b3e11a90c89c433b3c81140e781ce3882767cee927563e8a2c6d0590b1a3b3a714d0151c511bbe8f683de86831bbc1a04419883250128adc5290af5390e2ac85551c8545663f8842f27b5454e4ba82ac8e0b395c382877e9dfb214c77e4eeb8942126c77550938f26424a8a5c65b26c144d61d8845aa25f14f4940501192ea0bda6a4c7d70fda1fac64740f1a89a3522073c0f101cd3ade0f081df016e116a752c7632c491c3618b870c867b0cf475281ed20213a9675b81eb1d49448e1ef8830a02b126c24a901496572cac3368b4ca23b21543bf50fd8ff621327f3cfab1de607fc7f350fb869e393a86ec101019d3e1603680690c7d3afe23b924c9d6b16b4b4c4ea1864646ea74cc7fb08ae22fa47ac8f51d6a07b40f58ea09c3f387c75f81ed03d63a6275fcebf03fe3e12865c0f92a913f5e07d80ce9d97102486e45c58ee20404393433d9f1e3b2c0ff8fd686770cec2e2833d219543be7fe81eb1f910ede1db91baa1db150c29c867aa1bf) (q (ReplayFast.packedGroup 6 0xe24b2f86690f121e8c42087fb27b63a6479890fb08ba10f43168ecb124a0f7c1f38387224624040ed80e102121cc4aa082c706760edc19e8e8911ea094428785091c763b7c0ca85570952312c7178ba4876f2a0454c8ab90ef22b5219dcbf118022aa42e1833c858f597c33487fb125219f4798845d058e0cec19e8e8911ea3e8c2f583b7053a170c63e43b796462ea42238c5c86770cec2ed83b711e62534a9b9077156d0edeb1a841b05be29f2163c3b7067a23d480582c717de27ec60242c79076533c2e1853512962fdc58790b316c9033e00588111e62001c31a89290c2219f43d1955708ba55c44208633087a135c1c28333058e27bc4ac80cf0712218c1fc40cf9472033c4d444d7801624a4303864e819f3e8c52a400b80161164005965f0cee033a1dbcaa5154e2014556433b957a2b945418e0f1535033e005965f019e001c0e98635102218cc316965f038e19a43c4836908ae1bbc4808ee106760edc19d847b09ae330c5a78b8910d62f7226bc5f712de0944450433b956a30bc5ff9533186d033e0058459001658cc00588110c661bbc003800b019e1e241b486350c660cec1dbc37f0702020c4e382df0106271c00f80210ff610f422b890113d64d8c50f86e924c90cee003800b019e597c0e98635102218cc3fd8fd7107e10f4310815b124a0e1c48081c702123b8430a8ee7048a19f4303860f22460e2439890e905be0edc22e841b249e0cea1dbc4fd19050cee48b9537188d033e40887fb06d218d431989ef163a033c1c08b7505ba115c58e8c1b087a2e844808ee117fe1ba461b400b8676001c31a86330c5a0edc655800b14f60cca005c81108b6030ca4f913508b6030c4088a7b15f2002c12886910ad619d41438830876f44f426b83b71955135e1c1837d070a0ccc6fd847b1e4226b40278838876f04446218ccf16ba2be42ed818d0d0611847ed86488677001c31a8633076e0cea212c37f0702020a1dbc8110d2a1c4c199800a867732ac00381110c6a2044319843d060a29ec6218ccf0666116c5ae80c305be3f5c76280cf020a0e045c9845f071a183c3f88e630c163234122818b0e8d0cce1c183850105002e2ef833b08b5001e0038451000e002c42088110f463cc449489712a1216c430c9571084a10a43038611253a4e9c3e187c92c9a1e349df906b0cf6359cb23954111d601e4149825d95b209745728a831536230455e425da2fe2b3a003c00b108218d440880070ff63b0412e87a31e623b544b8878914b6597c22e86110c1e071c3e3882d0ea60e246b08333050654243c487fb13322b543e68ab92baa1e0422c8a9900322a02199c2831551097600580072b46002c0038ec10ff616c44208635102218b43d18f311daa25c43c48a5b2a12097433e86070c1e1f1c8ac8731105a1d4c1c48d61076e0ccc14184d713362b943e6880515790cce3d187890f8e1704b2f86691daa19f4798845d087a3e8c447894f128a490c4a9963508361b5c16f84a30942076c199488f8bb654dc83b89970f9a2ada1dbca5b0ea61e8c3c487c71ac220b4a848ec10c5a27bc3e69541076e2aac80588f4876f0edc141c251111d001e00588410c6a2044141892d000e1e8c798892911aa181c30887c30f8e209c4168753277e35848ac8ad9193a3064128818d1e52387a496d17d0015001e141800b108218d4408843d0f463cc449485b108ba19f4303800711ab24a4303878d0c9f274422d40078c9e54243e187c70e624e9c1c48007190229546608a05100a174c63040078bb619ac7d1841d13522b3c5768a0514da174c003464faa1218b44f79179182916361c58fa28677353c86f428392e2002e19d84a519560cec252833b00160a0c57c858d0d6a0944316844d0ad731cc6468b5d0ce21a242e187850dae25548f5964b0ad6235466d458d86764ed4141c33b0bbe210c408858d04a2193c35a82828e431da43b887c6850718b46398c8d0ce21a242e186d712aa47ac0558a0b0dba336c5c980731bca368c3d382831cd23dd4750464f8b1a0cec46d878b0a7a18d4319843d1f4e19d49d9867d0316070c2bf85810ba61c841288c43191a4bd45c987a72c9916360058af88677002c31a863306761634228864f199d235625c8de48c9f18b457c868304a2193c64687a511b624b2327c1112a6e25144a986d70b82170c3e4919b18e5135e3c4899b232e2b221dbcaa522ba2ab219dc8110c660cec3778caa8677002c31a88110c66193c3c483b7067629648cb8c8286771e241db965f038e19a431689012baa11640e98ee10bee25bc128897f0f4a23543e1833b09ae11844f7497f8d56477c606496f958a457457745f79bbe1a0c5628aa3151617dc57743b78c5a0eda327c00b0c5a193c667862d191a2be43d288db0d0624b6639915d2a12336a327c43d1886044466785db0d0254dc4a2895315f2094432789a70dae2e4c16f85c10f4e4d4c5ae458d88a232aa005c435001658cc2c647cd8f1245ca3bcc7810031163600588110c661634377d65f08ae116433c8ee109f5163600586330c5a1634b2f86690f122044319845708b2071c0e986791dc23c746238ddf190e320c5de8b310bef1e146ea458d90220eda1ddc5670f8d0ede3c482712cbe19a43fd843d08ae116433c8ee1076e0eec27ec83d19922d3c6318cc30f3625ba1ddc5850d02) (ReplayFast.packedGroup 6 0x59f464b862f195115ae559843f154115a62f592a88a1f143c2b544d7a35a3c021ecc2ed282104de20891a28223135c2b584d72552338c1ec81110b3e17dc0ce81e303c215a4081817f0cca281409b45f78d5a17342e7895e8b7f2814417440f8ea6103c41b455b8ab6408226bc1111a8a135c28745198ba6174404144d78bd60f6408884d7033a078c0f08569020619943ec87e119c6167c41787511231135e25485eb0d5a506c2e485cd0b9e167464a8ce304a217ac2cf8927123205fc53785be890701fc99a43d982220f6459e8957035a1ab42b5811107b2255c59e81ad0d5a143a1ecc3d908560f6408884d7090615ac11c86990bee1dc429e92a90f1a078c720942f0a561f0c18b870d0936146466d456b8ad61ae436090608c0f0af439d45f7833a078c0f080b30cca338c3f087d90a2e20bca748751237d135e1ec8111090611ec8cf87a706fa0b944a0942526a6135cb0444838936120c82345a385ce00ba1ecc1111086143c1ec86ad0a864c5c23d94190d9a1b1482243d98b46143c088819d03c2078c67185eb0d3250bc2958e410f1a167c6e483bf07b21ee438f43d98bd61a643c6884316c619641ec45eb8d921b34362905a87b31e34a17859f0ea214743e1942507b2249c449824307b61b342dfc6c520ae419467043d99d8e030c1ec86fe8b47143c08888430b46560c35645a38b921b0ca258773061a4d4a2cfce290f7e20da287c6b30a1d135e421921a8223167c26b8111108a17ac67192a90ad61aa435285a30b7e173c7a78c9503c6171405c876b0f76008cb3c89c9027917ae31d8ae88b8b040c39345bf908a0ba43c687e91b4a08e4910459f89ae0444445876f0d4a15ae8a786d320cd135e26b84a88a1f1b14366906289af135c66744fda66208e48ff44d78cda135c0888c7311161a94362849b20c50446621811109fa10aa26bc4d7197514264098cfe89fb10fc67192bb17d904460888caa89af19fc66744a98d8a1b3481c442ba22a1b4c81d42878ea20a1a20dced104163e521f8c78d24090a663d285c90532236a1e0c6c120d10ee65c8879d19bd0ede3d0951f2ce10e061c08c9b0cda313a1c0c66b0ce2317a13bc76d0eca09dc3e0437f800612e405b90a886f311cc1f9411b9ef63e1c08d9004869f14b429487c4867b1e942df433b8a521b2a12ec52522b506ce00185130a0e381a005c7df0eda1d9442c834f0f85001e003800b03660cec4e6867704b90cee005800701e6204400387eb03665a7433e804d009e002c36f862d03a6071c33c80f1067626544cd899922ba267a19dc0070366002c0e381d31ba201ac033960106fe11cc1c342b18cee35520d9c00b000e03cc00580070eda1fac3f687e50eca1f5c0ec81c70cf2076c1bc8635102218cc2d889290df218443a981b3191d002e003800b0596055212ec99d1aa906ce7eb8d610f8d002e0d980070fd6002c22688110dbe1f943eb84491bde000c31a8633067a0974027804d00a2014c03389592c0a0014aa48da11b6634946c38d5d1c06350c158816303e6141c4b9425d801606cc19e80070fd6113440886df0fca1f5c2248def0c66510c31a859f06f224a42d8861107820cec7eb913d1ace03c412e433d838e4b2c1db41b3800e343c005c381000e0de449486110016013400d801d00ce06ccaa483b880170cf41c080070fae18d41e0913d1d8a002c1f7ce0b0daa361a1e0c76d0eca1f0c41692671b6d0cf61bc89290c220e0400381d3038e0cf402683b981e226a21dbc633000e510c3f588110cf6076c19e95150d565a721c0c97106f10dfe3b687650f8620b4a40437982aa001a19ec633000e510c3b687750eca1f5c31a867b16a2174c7629182867742a4b4581d514e50b2e34989288533161c2dc4195809a014c2db40cf855200ba005c635102218cc4ac8d670666116c0618ec521ba1e2c9bb82870f81001e00384510015001e408800b019e177c42280070c6611349da81a70d6a0a6489e81950d260b2c1f887690ee217141dc86f88597033c00593b50d6a065432981a705321a4c6558611089a001c40882cb0676013407d8e4f21f643ba19dd13d108a18b441c842727fa0cf436a856a8597002c06781a7276a1ad414c81950d262be20cac00b034e177c42286330e263a440ca90de8533177c42286330d2a56b49038713032b33dc3b48771274e25a2067c00b12ca033a070c5db1eb9033e005844d0892001c319881101c2033c0ca8ee11ace1eac1ca913d108a18b46558ccf0bee25bc14c82c70c22218c1fb42c784a2419a14cc395089a211440884290532184443183f92bce23aa14cd0671ffa3dfc0f683ef06f23c4a0cac8452c1a181c16340cf800e038489e80cf19561aac0888af904a2419c3418cce819f002c1ca800710221eac96a81c70f1606540678dab08765a0c690882b2845033e0058427108a07640e389df03b61eac3348007089218cc31a80e105320e5489e844d19561aac408862d15f22264027860b07d6368c3c58f97019e12e41358a79137d0b1e42286c32bea10ac9d341958c6a204416587a1136a28cc9f540e1886a002a067d1991919002e00386351022002c79889291b32033c22c884112521fec30787a32aae1e24ab888110b623cc487d86110c1a387430386350c6603841bf838106a2020c1e080211202152a070cf4900e6)))) (q (q (ReplayFast.packedGroup 6 0x420c3b78b7a81cf1a9c23886a4813f1f7c3eb882f287649e47558a0d2892076c74e87750fd61ddc3f6867b2a0e4fbc3658d571a3e027c07383e1028629cc0928a0f1b0a36043008d4a87c3000c01c804f07c228fc63382b300be042c436839f2815049693c87ed0fae1fac3ef95070d96049453980f11a5239448ab8d3f133136c63ef87e5028635242d282410d5934fe00184b90fbe1f5c41787bf1a7d35062f685f31a8134fe2518db0947f1ddc3f683dd087528be3df8d6880bf1ddc3b2942900bd283e00186df141e28bc2618a3e9a3f37ec0014b0ba62a2c2a0b8cd7902e2379a508cd95142236a20b3cd3f02cd011602580451a3d3aae36f86e528a2114cb424ea18fbe1f9402884df07c2352274ed4932939385600184b91c29334e00184b90dbe1b84a1a8dff19a51afe70c8e0b0d7e361a180cd711af233b41808d8e9b231db43b2962a8e6b1a9c39a86a482cf36140b38d4a85670ae41598d909d330c5c9ee463faa3e18fa748c6370221290638b8a409ca31db43b287c32be21f1a700c06d00d65a2237cc7a31c0116b63df81090df202041c345878b5a1e942d285870f8d31e67c48e5087771e2c1dd877e9897312c63c4e7790864682734c6ab20f21ab2731c84508624472147cf4b015240348f1828e9ca31aa490c86ac9c971e943bf85990f8d38fe2d2906a9c7757ecad44e27804a006c01182eb10d13896671869314ad387e28e8e069c3b538c4244e0f9eee07cc7584e078ae650ba700c7c926fa1f1a6fdc5070a2238026fbd1e521360a2c01684d09bdb150c2414dd58f1654ba6e4d5771661369635386310d553626a8a85391b7a0a626c1c7a30f4a1aaa6b0c81f07f1353e82094028e0302a4380832e935f462c05489af01ae424c4c344f989f23ce2358c8110c46184c3128053006e1ac26a2cd3d2b8134c63ec86f085c7463417149ab90221fec4d58c39800e20ca219cc39086534ae58686ba9a1f204428b862691db1dac476475b8f4a1d6c3e346d184ce54c235dc72504750c9e98686bb0da105b678c816c86270c4c193877e987b0e740924a7d805e339c61e46138fa61f6431244b3a2923db42f8913a80cb184c032416d82da29f40b38f1682e70434453416b896605cc815816b02de3caa0acc6e102b1342631a863301051cfe39f8dc899f713342c14cf799ee438235dc6bb0d6e40da67bcf57074e4222525d5f91da909a640c83f307ee09a45254aff8d4a2bfa664cc4108be2e42030c1ad00c1320e0358069082637da23fc80b08fd318616f883d2931251e3d08946989718bc63a46d1a2261b4481e4c479702537a5d0c46917411e463fe8790982b14b45624bef8f0e360a19ec04d00a60cf2537c3fd07ee51a45374bd1a4121f025c5c6db0f3a250a27fc02d09fd13d64058cde819f2074a7d94d909ea033a2cac68b10761e6c2ca4963835a33dc68447458186258a277c74509dd258e09b88328b2b138c36d85dd1ec616545e8894b01760b6c4b18b8b06cd140641e838b0ff24c2a0d5d1ad0a0103360d5846d1862033469847198f0609d4afa88db0e620da438c86f297a314d48ee965280c306ac030846d242a5a0c5dec5490a8e03340174ba1835a4fec6954b8b852a1c72277c4ef29f52e26177961496a32c542bc43b7876e1f1a59ec7a706fa4d4a124c24907ba09122adc1690c0d124e249855a946f127c51b4b318a7a52b258ece510aae421258ac7690ee21f0257fc76f22311f8e3f18830958b1f643f088308953484cb1341eb895207ac82444938926439424e90c4954f228c7e9820f1ee512fe07184be95471b547854a8b8f12498253ecf1902da3caa53cc2631395003e15b800e8f7b0c743de8351070d223600184b91119295eb358ca68247048c8a54a2b9bee0fdc82587ef1b110b3e167828a9417019c52b49ef978a18bc5e749eba74a4a42456c8ad13d5266e4cd897f04023aaa4d7ce7705ca50ca456c9af115927ae4d790630d7a416a4dfc2d1162926d613196aa8fd31fa44da9044895b148c25649b58fd23f641028ecc933f2f845ec8bc5121a2eb24cecde10f7a1ee42c3499b840a25fa4cbc10723292656ad48ce28e1b502438644a983d612a24bfceff1fe607fc7db49739ffa3f241008fb492df44c47e282011ff522e651c8671142d1f2e3e58813117125a63a1823a919316d446485b6928b204c377492d90263c6c41948e9871a0f3246ec35108f5124e24b8493216d235646a81ef2d2123567f981f91d7507ae0f590551f0207f47bc48239052208c3f847419e961d02456c6cf0d72417a451c20304123e2a450c6cf1f1d225e1cf885f112738fc18b802511d1223e3178c4e91172f1c3178bd083d707bc0f58fb683db07b40f58e9c8117022c45694d090c7210c2a190cd07e11c9e080831f0e4d1fa63f48fef03da3bea3f4c1ef03f23ae204ac08501291f36725900f1c4d1e4e77f8fb703e641223a3c747220d1de641b88330ffa4f1a388c7930e211d1e88285ed0bde3d4a39dc317112d1c4e1d4814089533f741008f9481d703ac0728e24885712a42154673902619ca386ce5706c51bbe06193588d6b2374655427d84fa0f2a327cfc303e63c3a310cc6f0ce2329a30cc37f1acd04460aa81108c2b1b4c7094611907a228a2fbc38d08124ae440995ea8bd72aa455684c315490446aed81108b3f) (q (ReplayFast.packedGroup 6 0x4cc85881e487c70754009813300be1d94b2e816f009a013c03686df039206dc72e8e3312b217ec6f48d6f1aba34946a181ff0d8e0e7c1d4891b1b410ace099805f0eca597400983e308e206d402f8e5d03aa05bc029804d009e01b400980031c662564159447180be07540b7806700da004c3ef87eb03ca38cc858969c87c7017c00184b9219e07540b7806700a6006c026804f00da004c0db80b91cba186471982b39ade380c6ae8d251c1617ec0ff83e282670754003816f00da38cc009405f82de52043f6801300be07540b7806900da1f7c3f588c52d9238ccb4e8d991b55017e3b287d70266212c09987ed002646940b781cd00be0f34b598d9313cd017e02f81d582de004c00184b90eee1fb43b281d52cba0bec854837f039e07240db843905650bee0638053009e283c45c832083ab1f7c3eb882f00261ddc3f6876503a606ec0e681d1109610e40ea87bf065e0ace3f6816f00d61b9436f828d07a2013c009800314162c2c0f48de71a6e051c6a841d5802606ec3f681d30eca1f5c42581d10fd605bc3ef88330eda1dd43e3888d0cf6199c98e8daa80bb37a46e38dd71b6636846a18d6f05f601720b7c01302de1f7c3eb81d5030a01d42388013056607540c287df0eca1f5c4259267106111c6009816f020e1db43b2818309ca11c4294895d0f8511c6009818302de041c2728d6882df05bc00991a50c0638221f7cde91bae12446e343e180061b7c5e38baf09862f8a196ce1306031b3c70542b3802607540c280070c8a0aca0bfc7df0fca05fa159ce0903aa001c009852d1c6507566b4801302de1f7c3eb8e79106505be3ef87d702de20ca0bfc22b044e35220b7d1a500261f5c08287df030616fa0b3cd41000504ce0e98012816302c416182b71b4d02c66ed82b51b6901262408d7b1aee11f46bc4013802652040b787df0fae004c41887bf009214b40b381330162000c25c90cf0eca1f5c42582b282671fb41e683cb030249a2058c16f0fbe1f5c00988310f7e059c3b2884b0092000c25c8775026650042be8d6525ce05ec05881c514e504ce0b78013009205fc0b787df0fae004c41880490a5a059c3b2884b0fda109486e96b9057218e47638d608197591c2c28003217a17ec45c89ed1c05004e00987d7009205bc0c387df019601d42049604802710240b387650fae0124425816f05a620b40c3800309721dd4a4481330602500486783e50a52004c0378cd3000a0b4c0c383e51aae522436681d4860304cc0b781671a1a04cc0b7948902ce1d943eb804910960b4c41681870fbe423c08083e51aae032c294801300ea01bc669800511720752099c13302de059c3b282d3000612e43ba94010602462c24643018eca0124416876d0ae61f02099c16f0092059c3b287d7109620b4180832d03ba04cc704432da81a006c6ac4301a9121d943eb884b05a6061c00184b90dbe423c05983e51aae0cb46968d791bfe0c046b8432d800600e412a849b1a6e36542ad8dea86030ea45f1416f8eca1db40b787c285731b94371867b19fa07720b7c049105a36da0b3c16f02ce012400387df0fae0ae47cf87bf106214a477442b982ce05bc02480070fbe1d943eb965d217a0c04418818700ea35546b382b88603059c0248007217a1d94b2e816f0f7e0ace6aa8d6707dd075600180391b42350c2ad8e1a82df1db43b287c302ce000c25c816f0566075485442b382de22f40b387652cba0acc3bb81d5065a0c0459586cd23b10c060b381bf1cb905be024816702de14a400390bd0c7205ec1808003097242a40e1968b14e50c06024800702ce42f43b2965d21aa0ace0b382b28573059c1f742b39b0e128c6e3416783b2059a0b8c00309721f7c3f587e50dbe1b943eb887f2005059e3ef87d702ce20c4024816f000e1d4c0ed81c70a5218e40b8817b13664c920b7c1670fbe1f5c159883082d305a40b78d348567012400391a502ce14b431c817f82f65b120b8c7df0fca18e485e817b1a91059e02480cb0a5204e60038ee88197012402fc82d1c11012602496d0808b011426f8d1c8093027c02f81c1013e017ca1d81d728ea076484787770fda10e40bf87df0eca1f5c417927910961efc0098a0d0286274c024817102722c2a024c049000600e4027805302ce347c24b8d6319da3d04065417189ca03f46334143800600e46f38d6b02e233e46ca8db91b52144417e80490195049684780030dbe0c0202fc09f024a50ec3ef87d7105e1efc02f81c71ba635e2099c7750dca1b8c33d90d319fa0cf403680670ba904963ef87d7105e50ec3df805f038e0494506405f80be027e4d086cd0c29017e3b287d700be212c02f8dd128763a7400187df0dca1f5c0ed8daf105e51243df809f141a04cc6c28d631c2a47646b88511021e26ec15c9386826750ec3ef87d7105e1efc2518a0c80bf50ec02f81dd0ae619ec517943b02061fb43eb87eb0fbe541c321943b105e49e450682d72be21b2c0378585000a04946b18d130116352a092c49701db1b4c6f3405fa87628bc02f409f84aa35d40768cec80bf076ca1d8e9d00061f7c3f587d7105e49e4a248a0d05ae3aac04f854d243e174c46d806f1afe00140a1805f1ac638546c0810f26e5017e6bf8d1f1aae1f7c3eb882f05ae1db437086e5024a1a9c352885922a611c4159805f073e34fc09941258eda) (ReplayFast.packedGroup 6 0x204c83f404982323952022c5cb1b19010e3fa84e6807319d468140378d161812009c50b127d003e309803680171fd414f40058a1a003a001c013007201b4034864100720014005800309721dd43b287d70092010c42896bf039606e42c081671cba01143368a30808700e4024800b000a000c25c82fb12b242a40db8e5c8073001401c8185002651fc7048005008600e600580f3009600e40b3809e8097002c6aa8039000a000c25c834c807300e40058133000a061400987df0eda1d9407987c119c617f49de4043830a004c1e14039800a002c00184b90072433c85481c9036e073c02b80428073002c70980050072012c0be800b000a1f7c3b687650d721f0c70c8d990195012e0058e130006350c2f8801301e6329a01cc00b1c26001401c81cb0602002c00987bf24b20fba01cc00b1c26000c6a185f10096341c0098003001600e4627404b800a06dc0e7804b00af002c00987bf24b24e04a3282d100b9012e005832c8087002c70980031a8617c470d84b92152004c3b686df0dca593485296a5194100e62ab8e0b0f7e49646e3849f1bad0016009800309721b7c37086e5009601ac02880531c020014a1a8d8f14ba517c1468dd114d50016366804b0026012400285fb1f0900160098e0100a606cc027800500a2010c0058003007235746d98e031c36058c15b84a70e2e13a4432404b8016004c00184b90dbe1d9437280570096017c867852906fe521c031928b0c8234b406388a9030e17cc6c7900128be38145e140638d9a012a02fc04b00fa017a025c00b1b0e095402b8013000612e431b94f1251617ec06380ed01060f942948e031c161afc02584a7185235740b180b1219e018a058c04b0006002c70d8513007212e42e1855713da341c484886505820af42708dc714763682031c0030016386c2898d8704aa12e43b686df0eca1b943e280631152230c07882f91b22341ca3a96d70162158a031c0030a26002c01c84b92d4a368426382bd00c503c600586df02e2230c0f340ed8006002c0638e1b0a2600e40af8181030e05ec6a18dd71aba043416188a6818f004c2de409f8026329a03ec01305620e0202fc00b21a9015e005809e8093031c0098e0100a60144027800b0dc2386c6d98e0306422902022c0131425002e00580450eca1f5cb65400b808a004c0058e0100d21f7c3b6876514f6215c42c8d990f850116005801300d6011403487652baa104ca4040458016004c034806d0c821f7c3b68013001629ec42c804d009e01140e080f108ee2bd2022c0492876002c06380450fbe1db402b81dd0caa434c915873480af002c022806d0ae6381c33d869714f50126005804d009e071c07880130fbe1db46718af508ee2162022c01300a6013c3ef87eb2d3a3e141118a448017002c3b687df0535002e03e816f001607340e981bb03a205fc98d96b3211e1fb41e78d5f0eca1f5c4258057008a04243df800300723f8c12d8b0b000a057c0a1400b801601f40b787bf00261fb43b287d7009208bc0eb81d90382357c425805f1b960f2c0928b0b01d9017e3b287d71096004c3ef876d231627546338ce306fa21641208e3e8093002c03e96b30fda0f3c0b78057008a1efc00180390eca1f5c0248d5f1096017c8478125161609540b481439b2a181c6f5405f801601f4024816f0ae65acc3b287d71096364c3f683cf07c10126005816f00fa004c3ef87eb0fda1f943eb81db038e01246e8867908a2017c19d81d480bf1f7c3b6805f019721640aa405f8f7e5acc02b800309721b8437289670196274c02f8143066a09447028d711bfe50d413d414380be004cb5987ed079e1db43b2847b0b5a16c41288d851c0a27ba024c01300fa002cb5987ed079e012422d929b19c5012600987df0eda21cc03e838306fa05bc02490c7146501260ed81c7019601f41be83830091032e3ef87eb0fda1f943eb8241047e323a024c07d02de002c0e381db2d8a22ac633814d0a3219ec02f82510285002e03e816f0212002caba804928ea075c847833c809301f40b7800b05a6042402482b90196101c28c40cba3160cf2024c07d02de09dc74e800b0f7e015c0d98109038a012419e400b82de01f40ec81db038e032c22b800a8197004c3ef876d0016114c065887280173a8413b87bf00261f7c3f687e52a1e0ff46a48db10b4a002c120906a82df0d3c0e881cd00fa06ec0bf810502de096a1a7c07d1c12004c9ea943a84ef042413b433d80264f7c159c97519c509de29488fe83ab30a46474143802638946c2407d80fa0764aba807d039a01f4009876d0eca050c1a79486828701f40ea8d5f2d921ddc3b281d7065e070400987ed0dbe1b94b4291a524b251941e58b0b028507560ec807c8267004c296928b2d1101f63b687650f861d94009876d0f8e4e0403c807d026606ec0e8817f04b504ce00992fa81970b4c3ef87eb0fda1f943eb83dd25f2323a024c7ed0dbe1b9485283d100261b8417c80af14e6543c6c981330092259c065416f802601fc13b4133892a126c6bb40cb9af20954508405f8026000c36f8ac115ae130c575401380be004c09981b51cba1dd40b78067000612e40ea82b300da0f8ca5785850eca1604b2e804f000a014c02680cb12b223f46b78d5d1a4a2224a6841338eea05bc00184b90566017c033806d03aa004c1f194af067a))) (q (ReplayFast.packedGroup 6 0x6049a481131d8e3b24305851283ef148435d872509fd03263648fc080971fac22693970336160c1f08d0110a21fac01282e9089a4e5c0cd87ed0f32160c0fb80b71a020f8428794071e06012c3a781e70ace03220a0d0f7074a3dba064c0b7089a3c0c3a781e70cf2066c3cc88452a8e338c3e082b11159012e2268d011e061fac9cb819b0f3200942c183e1009602dc174895105021fb40fb850f049e050433c81bb10a21e6422687eb272e066c0128f03108a032474d8261092a3982127cf03016e11342b387bf03ce4c6c9df893d106e201c127426593fa332a127c8372a8e2652025c44d1a021fac2c183e1004a0ba49cb819b0fda1e640fb850f1e0602dc02585670f7e079c98d93bf127a20dc57a404b889a34043f5858307c20ba49cb819b0f32143c4a882811e0602dc025814183ce3e8403f924a8097012c22687eb272e066c680858307c2143c0dd824f07c2551c35587a91e5e40bc6e68f95074a0502127c799089a1fac9cb819b004a06ec17487ed0b0607dc68083e104c9012e2268d010fd6160c1f0802505d24e5c0cd87ed0f3207dc28780b7049e079c2b3804b04cb099442888ac84cb40a458a42619e0611342c187992a8e338ca15838512bd012e2268d010fd6160c1f0802505d24e5c0cd87ed0f3207dc287824f016e079c781895104c20a0413282cd00962162431c6d521e521662b3824f07c211349908d610d5618dc456450f889a4e5c0cd87ed036a07049c4850f10a3551c35547f19c921b1472345838ee211343f59397033621141748951050200b468080b70fe247342c181bb272a1e8c1a488238d5622b23f8c7b91e051fb61ce819f22811fae3ac80b7089a0ba497e8d0523c63c0c0cf81a3005e1ee467d47e5963a421a3efc95f02a6343a3ebca1f147a29644868a668f6f1edc18f47c582023a623dec00728591ec6289838d1be51dfe36a8f908eef1dc432990828eeb1ebc9d0968d2a451db65cd8b99172e27ec5ca476592da144222fd5171cbe18cc31143418fde1f6c4208ed327ca1d8c17d89aa8333117c1a081988eb30e548a04735a66e09849b78ea28e4f2cdc85092bb0ea24eda38bc181058a2472232c9130cea39a2170c2e108ca46448c99074880f204420341ad835a311a13cc15b1a9a56cc4f987db04f24552382c4512319033ea7d8053019d08ce11993b881bf037c0618c590dfb115c76b40df98b2037c334965f18ad037e5d38c5701be2aecab68c5a81bf037c5f986ef88a24fa206fc43f0716037c2528c5481bf11843418fa318910266908809901bd1b961c692bb166e054482c46e385be0e2c2218df48dc31e847828c3b0f851b7e3d0873d2a190e463c1827511e21cc42a9917514b509fe1c8827e865f0ccc3c682e9089a4cbc19782d12085168e17585a28acb15b42b281f08d9714b458a96a08d8f1e942dd46c3927611fa0f5c813018614442fb411f8f4a3a5a04fc1eb023e027a01bc4e3006d1afe174844d22820714adc46b38f1a07ea345cadd16b200ba13fc27f0795199e6b68da28c3b11244eb433b9022339c19d4099813207c230cc2750015185687f848f2071183e835835f0959000e0018e768b0f000c2c346078006398a302c0031c4d0eee00183ba8c03000c6c445fd800631e22e5c0031c95019600180648627000c18945c580062a2a2dec0030e4d16e600188628b5b000c3de45a58006208a2cdc0032a01162e00188dc8aef000c4ce4563800625121ecc00307b1156e00194108533000c14c431f80060c7a2abc0030b890fc600183f08a27000c377411b8006046a1a8c00306a1144600195048a1b000c80a431d80060c72285c0031d6913a6001870489cf000c837414f8006053a191c003064513860018f4c89bf000c7a144c780063932256c00311ed12a60018e36894f000c5274491800622fa0bcc00302f1032600180c8891b000c3ac4481800623e2048c003012111f60018a0288e3000c61844138006586207bc00301ed101e001949e84df000c13743fb800615da1f7c00327b50f8e001886887c3000c8f443df800648521e0c003233d0ed600186fc86ff000c3d84353800646721a7c003262d0d3600189568693000c361433d8006162a19dc0030c390cb6001929c8127000c04943218006166a184c00329d9045e00181168603000c1a942fb80060f7a161c00307690af600189d08573000c96342b780064ea2158c00327610a7e00193828537000c9d3427b80060fea12ac003130d08fe00191c6845f000c8e542238006183a0fdc003235507de00191b083e3000c3bf41d580061fc20d9c8110e8906ae3c593ea82df000c3d2876b0efa05ba0bfc76b0ee61f020b8c7a72c6105be2c385b882d3000c4208efc82cf1e1c3e24163871a0fe20aace890be223d205dc0bb2569050e727800301f60d22099c13327b207ec0fb8ea682674954831412587d6586c23d409f83d6027c55390551ef1047e0fe8aa6821b043408f820903fa0844756411f821a23547ee82051da10436086811f1d263f4a08fc1f103f63aca086c8d5209103ce3ed8a6081e3148478040ed895216da065ce750355031e0c5899a816319ac7af40438cd6010a01cc8430071027e0f888a2812b038c04a407d8d660f02007c633001d018e3f0811e80bf1594256405d861226d200cc7830031015e0618d188097) (q (ReplayFast.packedGroup 6 0x2104033806b0f461bb4039950906a2104c1c3419580da0084268890114f50226027802100da4d2c0448a3d14f619dc4808a59143e37943c4917b14ce57544e387811306010a044d56d032a134c3948669032a013c03386430cf6159c2b888410f4607c430386ed125202242b9806904b60774028d605101a0142303c2db0dda117421e8427135228e451491631411022630380888e53190c3944195809e019c00e802100da19dc48085d50b6242f42f4819489a7014c02684d313ca1ca6915867a89a7013c033806d0baa19d452a419590821fec39482fb0dd9058e027806700da1e8c2ea96a3108201ac49e91652cbe576c71d95a90c0a1d544d8964d09fe0e1c23c912e809f058c0348067009a013c035806d09a61e24aea819519064fa4b2e81d3038e090c41c89ac89a7572453d41958dda065210ac6d90db629720b1c16314ee29c40cac789003e1d3a0b1c16314f606542c2804d009e1e2448093e90dde597c3cc84d3003e071c0e986770f921e9c398847b048a19f43eb4163832a16143d18bef02c6134c5314163901a065410a805180a2013c0b142158b0a1e8c26989e720e60852269c7890f321f1a10ac7a317de246c0348067004201ac03687a90e6236b491187c11412134c50b878d042a3a344e1845b04ea1f923d4c7a90f121e3450481a913851ea63d18053124e16143e383690f3229ac504879b071608540d489c3167a273c0cc956f018a26a23ccc30500ce006c010806b1202597c8bd8677070e152c1a841958f32065451687a317de288451487892baa1bbc8bd8dad13b227c44db8731035116de16e8b8a832b16dc3cc804d00a603b439887490f4a3714b1385430f5229ec02680530f4a3714b13854324560654034869d1b3201a4036867b0c7215a23d4d22b00ce01ac8bd838712ea1f5a3ccc5b700a6013451280ed134648acb1387310a8629c400f87d70e9f01ac03696a30eaa36b22dbc053009a19f42db8a250cfa24a4516401fabaa007c010918d22ca200422c867926c5022600e801b01111d2e3178a4482c710240b1465f8d56480435442ff8a86197c0dd92d2851f0bfc8a7828f0e950bfe3a78c5b192e19ac17f8cb08e9f19c464b474b984a32ec8a786770cf232c464b80df22ba245c65a894f24861d2c22b845903a62f4c5a2959320c51d2e8c68cba85ff57f465d428f851e114465d428f851e18ec571428f83d22b8c3a5911704a2418c15781cd03a206ec741939705fe2f4c2228141168a4c6c14742ffa22e4cc44eb8b4526360bfc86c474b83a6567239fc6811ec51ca640692be8e4b177c42188111b451c2e0f1872903cd1a3e5648ab7158e3d645654235a62608a411a81dc85630084013802b005a0bdc158437786ee305a302c8570fa6407a2dcc0c30726075213ec025072604dc13e456b8ff253d210ac43f13cd02fe10a843f0b7215ac05f8bec8b7316e4ad783a48b731814811868904a2085423081e9087e2f1c4f38b0b087a222c2dc86ad0f461c2c5d7868f07820d4c0c58b6105b6449c8c8470b8d1219c42e186d712aa02ac36e95b116c116e610a843f0b722fb2384c7a306a5181610a843f17da1a5c2dcc92917d116b63c688430c0a16e22b2c543033a1a644c243a5949a2fb210acb9f149a1c2c10a86931da908561d28c23042a2ff46058a09187e2fe461a837f93fe306210acb0b074a1c242b58c0b0d120944504843d10864cec05b923b0d1e0dfc2d6856503162dcca0c82db018a085445891cf09325332385c80d187d0e96384856b173e1c2c62183a50ee91c5e8c39548874b30643d7869704a2150c50481c1037616c461186870c5e3cbc83183a50c6e461cb50895f205d1c2e5cf93a114991c26621869b125230fa347c6750a7a1e6405b923b0b5a2d8a346c6992ac9186e3a583d28b5b1ee47a544c785f620ca257cf2326f220ba1d9c4af173a2fa42c18a9f0b5a2f845e28beb076619dc33c8bd9175a06344bd8a6d13de16c45dc43b397d62fa49248bc50b062a7c2578b9d109e24f421e8b0905be11841d98bd9031a176c8af84c711e62534335864887672fa4924884f10921f6421e8beb0b5a2f145f08583153e12bc5ce83b30eea2f3c5dc82510d0e27fc5d68975243e2d7c0c592f482df20fc33c8fd10692172410e904102dd16b65f4918d22ca160c54f84af173a19dc33c8459178a2f645d68dbb1611160e2d68bd90b062fa42d68bd90a6a14cc5dc8bad203e1f4cb338bea8b5b2fa49248bc50cee58cc0ce91651c3a569c5e78be10a7a2ee44ff8bac8b07160c3148bea8b072f1433585db0cfa191c4a4893917d61a843518bcf13de2ee423f8ebf17cd14862ed85332311131e347868d177216c45e744af97d649244f18be91a5e11449068bd9231a212c5e28bad17c21f4c4fd41eb8412080c7d441198186449469093310892276c25e884503d6102422490a1108a158c08c92b91026276c0618395224a349c3b582f50a221c2c1fc84af0e7e0b12253d24f1d5d03fe0f081e501fe096a1f1c099098e03621a0c7fb094e1a4c1a042b1907e1e241f1413990264fa43c4874919fe1c2409c8f8c8447030c40688410dda24a4204838d166e4aec3a882b104460fe438b86388a1f08b450544ff8f7216b2270c3a907e90f86a788007230d0a0658a92f084c3186c0ee424f83024d9c8b484e08227) (ReplayFast.packedGroup 6 0x10fc0a792ad129649ac0ac8aaf0dea17c40294159955a30149538b6e829f2fd4613880518050536a6e80af061a0714449897d029a05246d286a707b613da06bc07908b24b243ec879720624634ac884552bb645ec41f935305c617540e2814901ae4da4195855d0b45035e53c8189029d02a603c80d7015101e622a845900f20e1405982e281af116496487db0fa6576c33b918d08aa45ec3cb907313121d6435f832f07a60b440dd87bf07f21d540bd865f115902a63cb883f015207c422c92c90fb2576c33b918d206211548bd80d703120ccc0ac81d7038a05320c4d3530656165c1e982d112061d520a6c3830666224c3aa897d09a605340a440d78f2e20fc05481f108b2576c33b9031231a4b2422a873122f6351caf887c7167a0ccc0ac81d703a2115422c9031112619dc96487f30fb61f4c33480d70312054c0bd8835114d06268c683f7031211ec316863706821a3c0cb95370162253c2f59243153e3cf42a785c3151905663ed87d30662056483840d784a207440eb8897076502a622c92c90fe61f6c3ec87d32bb619dc334879720624634ac884550e6245ec41f877d05d20b9417582e714f2035c05483830f7e1edc199875502b20fe41fb922508f6271425b8a4b005e19f435381351e72277c31692710316098423f887284c311748c681970bb64ab44a4894f125e490c2fa826108ff3bac19fc85f076509862f592df153d065e8c681970d1e2af44028ae4832f3bac42f8bd882b305dc08d8260815311649648a792bb602a40e88e28817756d4ac5956d22f611646668ca9188205646459537129e490c0cb881f0176171caaf85830a9e2e4205dcca92a6e253c921894b01561a0441f8c7114da3364afb8f4719be160c3cd854f144e02ec5c84197999a32a46459537129224e4340866b0c6e167c65c86a508fe453c66f8679103a31c4afb8a6d19b10566ab6917b195219ac22c88ab18e214cc0ac859f197219fc8ae918d19b105668bd958b117233245c888ab18e2370c3d28c41195211643cb883f103e056c34f8159032e0ee41f885410aea160c2a788f1239e4e7419f8cd922a251a4a38880109a247b4388457588b21e5c41f8575117e178c39a821481771e9c1be84730175065e0ad881f1b861df4173885909a2065c4ef96a1290d0cfe45c83f10a821e64a8e8295058a53f419f48bf903e144a45ec6772be522e6172837d116311cc59248ab8cf25572454c38b2951229e45390e1094240e2453c495093640aa407c477247d143649c847e88c705dc9de40fd81fa143200ccc530f46229c629881911522ddc231880f174a41cc5f88c51189e0e2c3f293e90ff6313400c84591641203e62981e91152203c1118c4e915325d4629480f901e313a453d56f1571203e4a38c508c1b249c4078743018623ec418860d0296461c20883e49143327464f8c9b11423044ab68ad308c220343fd88a711522cd422b8bc11bba1f9464c48a988b2229e64e93e91935228e476886d1a7922868398c9e911b11a4776488b84aa036c11e85b491131dcc3b580fd04a921fe0bd884890e757741a045b9847e54aa1a0ca9910e62b5c2d88341158e2b4c340834115a616c456387fb10821bb43c485b9135623cc17d894d0bae3d8a439cad70cd242541a08ab90cda2b4a2dcd07312ea2aa42a78a8e8037006c2dc427d803609f22d6c01b0b59159600d85648233006c08c47df80361f7a025c01b009506b600d81ac84f3006c13c45a38036168a345c01b0d150cee00d833a865f006c1974277803609da0d9c01b03651d1600d874490db006c73c486980363a42433c01b1a11216600d8a7c90af006c4b145bf803616fa09bc01b026d044600d81108a33006c28c411b8036046a212c01b08490a1e00d82868667006c1994851803638f2425c01b1a65212600d8a328c07006c3014075803601d2272c01b09c9206e00d89188fff006c9ad47eb8036281212bc01b04ad026e00d809a8fcb006c5fc47d78036237a3d4c01b2c251e6600d8d228897006c225477f803634823a7c01b1a35015e00d80568e97006c40d472980363452303c01b1a2115ce00d8d0a8727006c1c94571803623fa01cc01b007115b600d8cfc8a43006c511450f803633d2269c01b19e5134600d8cee896b006c6754297803633a210ac01b19cd082e00d8ce4832b006c4af41638036301a090c01b12b9022600d8b808107006c5b1406d80362612035c01b237d00be00d802e80d3006c04140678f160d4c25a81f080a737f40908aa31d99014602886d3114101463bf8fbc809f082c7c0404dacbe071c9f44021837a56e200ec8670dad006e00d801d14ed007e3c08520803b007402785c914e219e40b1401d80da013c0338053009a17542d889e51fc2007433d8789003e28d45288a13134a1ffc52f401d803a4594538401d804201b426880690c8228d43a58a5f142619c489f401b809e019c029804d00da0224035801b0baa3794b2f899313ca3cdc33e8a3914c629545038a16803701ac044890114f6240402788412d461e8c37689291bca172400d827b016e0b6c2878a29003a29544e6869b217a014c5358a39149226a4271862f04a2415a00ec215107614d45358a3914c6270c3cd96432a6d006e49486ed166241cc287801d0036014414b81de80d7013c010806d09a2135402f856d032a))))) (q (q (q (ReplayFast.packedGroup 6 0x53e63986ef18e105360a68135195505360a68b5d0dde2d6a0a6c781003e09d4021400d801a32ac00686e7028f04d400a84fa801b003400f8c7118e600543778b2d03522ffa006c5db003e1fdc299866f121a0a7435b800c803f2f240a38bb10dce377c337915d0d7a007a0a3c6b91792281c5d840f585be0e2c26180f50dd20db44ad84852b2905162ed82df0716242c21088f111e649ac4a691670be619320a0c4b922cd036e126824701f2036a09ac6ef20e632a208dc53908f9035e494956d02361a5c06b8c2c823725d4605956d15661e8c059811b17fa035c616957106a6308c16d8c190f3e24a433e880d1e62117431785d9026a1cc43a1871b09d904d606287a32c9a488c1b485c1251e0d0c46c850d09d9046e3f28c350236308c1bf8c0a823724a43f286930235035e494883b0c8619f43f28c35101a3cc422e87a31566035c1288c0b0d4e14d44ba80b3026a031460c811b2a6e19ac5fe96631296253c95380ab216622d426d85911636085c2e09447070604fc91188670ffe343a06bc9750b621e8c420814117fa598c06b41418b62308c3f28c3520f6252449790a7183104d655980b30c86161460c811b2a6e598cae9894a82671d240b3412d8e8a01fc2df411b981630b461a8a6d1831042e3c485c501fa1f1a05dc6770ee902ce5b88b7501762d9c2d887e516de02ec5b389290d4602cc5b68b6b0cfe1ebc4208b690c5e45745b2878b01af14e414c85c911b657d48de81ab008a0b54a8a831f070d02ee0598b6d16d21f945b78a6d16ca24045b940b385962dac494869716ce1f945b78b6913fe2d949f18b72815b105402d8a94815317bc792409d87b6367204ad2ad0c9614cc00c4071a8b2078a037ca070d72007a019c7db0fa63994038401588b21e5c8bd80bb002a1e8c3d2806f1e961c7c01982d10f6a576c8c683b70cee0744411406f8f4a1e8c8bd84590f72576c22a86771f4a1aac037950f00a6373424a8863205d01be3d287a308b2576c33b86ab25921f6c3e987b907061e843d3917b0f2e01bc31b88ad03a24c6c05483f880df1f643e987a50f421e9c04a86250c560ab428f8b0c80671e943d087a70f461dcc8bd84591e961c7c46582c5006601bc40f80952466220c0e286ab0eb211ec1fe83f30fde51c204ac81f0f4e1e8c3ec87db1ac20ff4a38847b2b32360a037d17b08b21e5c2fe806f0b565a5c43488470fa63c6a019c4591e96232c05987a70f461dcc8bd8797006617f4037886902ee096a037c63708b219dc0e881c515d21d6423d812d021a20d488b849721b100ce22c8f4b01661dcc907893d0cee00cc3e44051842a22fa019c7a50f46591c70f8d312591005622c95db002a582c33b8679017600cc00a805100de118c0a9917b08b21e5c41f838310fe0ccc22a92c90a3a1734763950f0fb21bc4aaa811b03ba224c45386d3067d01be3cb87c080a300543cb80510f81014e0bb924a80a300cc05d934922f611643cb883f00a201bc525809515d2118c43486790906014c968815d03ba388ca1785bd28d2124a04ac6772b1a21a403cc483277901beada86a680a300cc05d9349002a45ec22c8797107e22ac2e6807900a21664359806f2b6a296c08d85bd03b901be354867710d1014601985cd0b9e0144920806e80a3116405d803326920054474805080f30abc31e405188b2292c9a4917b0c6e576cb0586772a1e2ba41d9859f0282445a019c015017645ec22c8797107e576c22a92c920621f04b058079284a19dc3e987db0aee00cc7989319028a0fdc241915101ae0144a8d8ae9025a051c41a849b0c290146309859d132100ce22c92c90fb61f643e995db0cee01e43cb87c120624634ac8845522f620fc22e80511496555401996470baa1a9c28e89908067582c1c183690f8215dc17c85850b621734909859d0c6e01a40f884130b7a53ec25b815f05ce46cc01985a300e204d40a483ff232a062c04a86d301d602b4099809d1ce2042c77a41339ee23d1479f886f1ed102b67e38fbb1f3621bc7cc409d813a3b640858e5a813b0b2438981f31db9025631b80951e56404c7c890390592402204ac9ef015a0dda028d60b070620fc3cb87c10aee116496487db0fb21f4caed8677284a40c48c6959108aa45ec17c847b05d21d643598989037607140e08a4307a600b41fc9589013a454424685852426189c5748051012a167c0994095906a02520a3c6d3026505163e987db14dd04b6824906300b620d204ac0951e21042e0f9809481af4c6c4cb87c8815346cc162833080a70e3406193492a961442028ce7d1d0638b43e681471c69005605d80150a5a14ac22c807900fe096c8bd845528d238c424a8df8802b01e422c95db0cee463422a917b0152211c8a882d71036537403780d70f7e22b400a9073089e0f6c32f4015a2f61154054884722a211648c682d700f2206ca6e806f01ae1efc4568e31107e1e5c1be83fb25921fcc3ec87d32bb619dc33490310e6205340ee818b1ef63e1c1da89cb005e0cc408582db00a213e4a8d845d002a22b4354867d00a6006445085330c96253c9218c17160e267a029c053025a10fc1d9412d8eda0ddc55583a90259014e029890d07660ea421f8377155a04b6128900880a7267c21f8bfa80a322b433e805102da1a9c00a85fb1e72051426d889d2506224409784e1025a) (ReplayFast.packedGroup 6 0x68c960829f0fd6173c2a540758a324fa4010838f00ea24a40b38109171210e4532834282cf102403a89290a324fa401089d702ce041c0818111068208fc42b867a847f00849a485f70e9253ba0b3c02102271fac41b4075871e030c422811300d2148c2e68de501ce143c0ea880d0d5a4d3c21984fd070e0bcc03a873882270e3c06188450b9e0424073850f03aa01d440683cb0d5a10cc27e877305e6542414640e78d4a039c3764075871e030c42281d50b4a203469e84330d59008601090a1071e00841e6818728fd00860c0947f102606040618075071e044c8a082e90041044e25e8845071e044c061823f03aa0cec0c08529075244940d18645065a01942f081670ba61ea42fb43a98a5210c41d4433b830214a4747940705ea0cec31c43a9830219043948638874f0b4c50d43938fd61f221bfc33326a50dd622e951886e717642c784e30c5e248a104c3972b7d02b65c980c51919011e023820f0422082474a405b80b602b455a436d8caa360c1dd434bab7a42041d490e2868704440d3867a86830ba4adc433f8f1614942968b50866f1e2c2be4331801a31a2009d14909663efc8a380131ed90c9e16988e086431e34198430f872e0752002c58900090c1e87f85ef1ea10c063e0878d24c50bbe199960a85c7460463d42d98a761e62168d34925a20772165d2bb0a1207ca164c72f25fe1caa036c65100d90b1e42d86a32b950b162e4955885834f1caac87c884ab03743d28254857746cc175879907f10ac685590bf06723bca150c2a1225a1ae489442a18d9e1af489842998bca12da149c10309c909f63ed87e2825b030c09640a7aace029a137c81108bd093e40f87b081f716cc07d42318462093a130d00d135d097e6e48dd481f703ec285424189d20a4a111c08104dd083610686cd0d9240da106d03b0daa4442103c1a3005d080e0ee90d303cd07ce66d8041199d07ae3c58578837701045774197832e3ec47f682012205065e0f58fe5041e3dda0c8c5a7095a2224190418f902230e20c4c393079d05be0ef83bd03c505b60ff89e082cf219c4088e810c5612442f0827d0429058e1a58967058a00a404e938882bf098c187968482af0b340b14147910e00b435d414592fe011e023820704063a7a023ceb3041a3de2004c04705760e9c72283f5110222540048514812f005c111406f99b2459467140418dce0034037804102de190c373800d00de010404b85c90a720514335878b028e19f47f8904124525454b3681d1074a37320a3caf9074a176c621818d17da0e2c230841c814f02dc45d83d302b1025e29c878b108a0f7c93b86a9053221141a482f505e608542e4878b208213cc30f92292a2a00bc0eb81c518790106006806f0b920514335878b0dce025c020804b014e051ca0184b90bb61b9c6ef8bed02ae17d43178cba82af24c4935916716b9051e006806f0082012c3c5853907be02d4068c5c90f4a1e2c5e888da814f21141a482f305ea066c2e487a50f161a7c10a8ff10d1641041ce81572452356ca8a40418dce00340378147012e0e9429c80a70d3e0344020886711b60b54afa40a78dce00340a2806f028e025c1d2815f17da310c2e4878b0bb61b9c36c8b9319764a14435850116ba202c05b8ce10e86029a0afc6e7001a01bc04b85c90a72190c3d990412a2a02dc5f683a518862d7416f8718808317243d285390f1616ec7f88fcf0602410402092292cda0744193414799c6025e2e487a50a721e2c41f80150cf20d24018965f0f5a3f446c590411fe2589c4458237048245dc158809709aa51a41f9406f828a19ac00686e71bbe15340a3815f0cf2597c0b3958b17d609d42ed844519161cfc4a5894902da154c2fc8a75188201bc16c416d84ea252447289bd1881059e00a8b5a82bf32340a38535028a19ac2ed86e7001a1b6441d8bed0e7e252c4a7926b2486057c5ae87830de637643988b930f4e059a066c19b0199059e9b5847319c216546f88cbb05be10d4621415f97da012c05b8c430a9e05345c9415986fa0b94ae0414d86fa0b9423995c107a622ea0a3c14d191a05340a2866b0c863e9400681471ecd053600686792cbe2bdc00686792cbe00540a2866b0c861aac7d28b5b058e1b9c1578293214609d41d941479296154c5f68af9191a14d47178c4300962d74995801f172504a641d89dc814f353ca7d406f86ea0dcc0d48783090a100c976812911e213041f6401f88e227a417792dd0f4e119c29f819f2b7600ba006c145003e003405387f70cde01ba0a2c6e70021029e00a8c728023051c655400d801a007c3fb86e70db220ec0a684fb0bb6056450e8a19165a2ffc3c182750716110c16f815f02ce29a49628307058204a40a280a7025621f41d7890b118e239c471818f24d6460443b86f725da12ec0088875066e06220b3c443071609d42ed87310fee23444728611075620241ff8c711f1a31ca094c2df08860e2c13a87830bb61fdc92e886510fa22dc0b3812902da0c1c46888cf120e18448c08421032221ac0c486f704be12ec43041898e2a0a820b6c145014d059e16f8443071609d43c187f7121618240c880a682bf1ccc6388c6d128e31ca0a2c443010e14dc0a241598dce053427d801f0fee05740ac414f800e20ba0a6c14d029d057613a80438f02010a0acc66d167e01be03786bd140d)) (q (ReplayFast.packedGroup 6 0x2a145ef8b9b24861c0c1538bb71fc22a721a1c3af0df908c61358191002a08c400c813520f6253c92195dd16062e5c153c44105be48da118c2311792097e654845727d108c6ab695dd1531064612f8191046209ae1d7901e84630074480823e8323064411895dd076508c60c882a704be3b043fd8015003a20fc3c48947009a1bb449495dd049e2f5c33e8bd517522284405837309862ed47f082311536161c47a4191854e097c00a801d047e1fec40689470dde597c376866908ba22840c88bf51646377462e41918bb218bc00e823f101a1fec0c8883d071609ac2ec862f002a00745428b49101652a2153c25f003a57745ee823f003a318c00e8015169e11141cf8cc30dde30bc07a84fa84bf0074153839f04be0e9c666425f84be0a9c482839f074e0074450838b073e20f400a8b4b0f46018c662856b11de0bce1ba92ec854f1e3caea83a70765097e3c7801d2baa463422883a71855064eb398fd0825f043c0c9812e83231bbc00a801d1626186461341418f0a16da05dc1910c1d01be2998e2e80cb11842d0405d887e163200ec01d0cee0674836867700ba02ec032965f1915019600e96330cee0174af1965f18e2170c298806480c720043c7836c80bb203c00e40258d0a202c1b9401d803a009433b853d0f2a566400a87092062459470e81c30062097c0169010804b0074480801d0176119429e87950cee566400a95d7004a0ecc818806f16b6070c179858112b6050200ec6772b320054aeb8063004a02ecb2f82a7003a32a4b2f834316b6111402e42f3a3024bb4620405d85e62fec02e8c0885e731c407a806e803b19dcb2f82510f12566400a80bb0f4656bcad491652bb6093c08a87d30fe610f476a867d072200746228b2917f6037c632883d07160edc223886b18d61cc49b58b78803b19c4179801d16862a144ff8b2e803b19c407a92ed190a32cc47985c3262200721c8cca11676305c22382df07224bb2153c6772cbe0f2a135cddd0751018e25283cb00c60054acc8677150e2ac471d916515d611d44358a9080c7129457b405b950e4bb4558402580b6009425283ba80b7117433b8e3a804b1144012867704d50096acc80250caa43f422e932d07750096031845d017656641f6805b0cee15cc4278025054e0bb43b18f0887db018c22e8e6c80c71174031885d08a2016a031c06326be11441dd406388ba02ec41f87fb2532114402d881307da0fd4acf805b08ba02ec3f785df00c6270414a83fb08c230321fdc461183613b461284e310161c745aa893b23090fd63fd883f08ba4a6422888130176016c1f68adb2b3e2b443f785df00c62704571829515e61a1431783f38d861c721f6c77d0ee215242a395bb0f322ef42f381d4865b05ec19640bb8cee597c05d40cf839e23aa05dc0bb0a861e2433b8e1d117a566406783bb87762bda067c1a1034a062c33b916f2bae566400a83cb16b64c0c65c8c41195220f41c592310bb223bc7068cdf103a1b7c067851b19b10f2eaeb83b2877711846204309904e0c221dbc685126d0ed622988e8812f030cab680968763030c04b43af81861fec1d943ab8db645821d4c09512021bbc17ac80d1daa1f94b2f89470cfa2fdc2768785018e19dc36d879d05ba304c61389432719025617c839f082a02544c78960812b0b7c406965f0cd23b5437687e50cfa1174583867711e62534ab68415073e0bd404a818d157e245c56a41298db61e6c09442c1858237ba1d3d65f0cf20e3e00a93e90e9237942848007029614946fb436d8dbe1c8c3964343900226521a0c81d0dbd0c3e0d2865b061e0bda11fc23f18565744666423f847e32fc435833b970a25d4666423f802a2d2a081c077020608fa10cc21911de2c1a197c7fb1026367a196c8130a210bd657281c183822f52179cc171632230461942c38ab2399c87542c1a7e24f24562426b909a581c427424fab22136444f82c0847f4b449a481de828b0514264904f0bde3c9a118c81307ba1d94438859a838332fc0e08c2708c20e2c41e839f05f20b7c97688f111de4fa44a3898f197a31744508785198615ac4948cad0d3a47d463e41c1802a2a120dec4191d9e38820d1c80b006d066e40984c682e72b342d88ade82cf1c140064145899217b42f98f2a818f25d4059404f818e05140278eba82c7182c45f413b81860ec40ea4109837e042208ad3c91f2e1f0a088c115058501b60208cd8801b003466c4065995233648c78cb880bb1f3c619404980321b8c62f4035806a05ca010c02100ba01244768e8f071e10e4476927b108a11a42b488ad06da434a02ec04900ba0e3c01087c900ca1c1c1e6406583020f0a02ec049257600844768e8f071e10e43e487511402211441689d702760cbc11885f6809304440368065071e0e9c93d8021108a058c21c93970ed61dcc3be82f5171205fc5f7810100ba0f2c2d2804903c5058e088806d00ca066c09d81bd05a2058c3a88749065e17da0b1cb3700d901d68a686d520cd0196408852101860e3c42292bb00ca249c0b18409049d01b68398074809301b40244111a0e60e3c1e6927b0815008693d9073004104260e08110813b211445f838f08723a3c04e826b03460852010c02119c501d693d8ce280430084208813b13ad0086010840f00420e3c061884500ea204410584b5080e07542f08519108a) (q (ReplayFast.packedGroup 6 0x14d41d98441102e007409a88a1002a3cc44b8845d15ae0e44af68e2e80830074450844105be240400c86ed12e2117443984a722bd0036020890100190106020800d006e19e42e383b30086015c3718e3b00921174a9b924f25d9015e33c87a322ca48343028c3318421a7435086d90f0630245588761018d012671d847702e5010e00685c70cf201048b2806c808300342e3801d0766241411f400d8082003401b95dd07660074657801d047e46342288c2b003a012447891eb18be1e141c080430972550c63f85b11999010e00e8049047e54fc13680428093153c19d404385be1fe422288f111de154c4728303093e26f2020c00d006e1bbc00e87892baa00541c7824f27d23b04020804315362f2c4b88bdc808710f43fd8043009203d40d480df0e6220440a74049803a025466140438ff6005400e883f17ea307461384c31022001c13a82c1212e1b4c8034041803a1e24aea8015071e093c76093e90ff620fc12881c1008209d40218bf5183a130c40882c1200d010e21e846101ea229400380de80830074b2f87892baa0e3c0e0825103d2005412793e903b607640268ec10ff620fc5d48b991796130c2308811000e26ac81f82c1209e0f7472986cf02aa406c2bb904c801b0034377800d2b16114401b8041008611ac4c040438c6e00742cf8ae90d520a3a020c00d08a20124020846b00860e7c0b34043903e11441ca83b3075e015c1058cd900860272020c81f072a112c14b8801008241cc1dd404182ba41cc66c400dabba016c02487850a6600dc0208c4119720b7c6dd8af70136003401b96491971026e1d9883b19be1b6c0948c8b01362e441dc91db0a9d010602d95dd0082030409c8c368183204c3fd805b2bba01040248785006e0b7c6dd80c10272251c9f4965f037633540c7800703a604a420685bf190e173c34f88ac8183010409c8cb4810f235c967405b809200dc02d88192bba04e44fd826b010d016e40c8049006e016c6108dbb2ad62b7a02dc0490cda14cc2ed93cf0cfa191c4a5894f239e490c40c80151e6257744b885b108ba0ecc976805b18124b3c063404384da010a043c80d13f61bbc1d38bcd05ea25c46dd8a9c80c700748c687ab22c9015e3c780568093021c03180490bb60304aee8b94818300dc06f85b108820b7caee89711746269c54b4087809257745d8406380921bbc93d83b280930124377907318e101261cf803701be0124371806318e24fa400385090661018e1c58445102e3cc44b8845d15824bb43fd82e30751012601b80df17f601241d48bfe80932fec40887fb073e4fa4003882f0e6203040598975008100de00a883f0bf60644118839f0f12012437380630f4604540c980870ff6203476089470dde01349f4965f0dda07640ed866908ba04bc13a8ddd09da202c10c80190c5e55b401b810b154a1d941288e891f063f2c71c8ebd025612fa10cd07b0742252a097c0870dde251c0c882310092018c0c987f7002a04bc00c8b3906862c42097c23100c6021c376845d2cbe19a43778947032201240c985dd0cfe00541978b27161e202c1c586110431021e0c882310092018c0c9867f0bf600540438b3b26ea457459440878bf608c403186370f460e7c3c4801500921b9c08a844504ea021c22881350c5e4222043c1910462012413a844500c60bcc2fd863703261e8c1cf8789002a1b9c08a867f025e18bc84481d9038e076c0e98086825f1e8c00a83750721021e13a8fdf1cb63cfc804808704a60944245846f025d0bce00e8193070217ec31b87a3073e1e2400a86e7022a19fc71d884f08ba10f422883910c5e4574192909e83271e8c1cf8789002a1b9c08a867f0bf619e4480920d206238ec31b843d08ba0e44317866b213e09d458c838b1f4655b4543406380920e7c020819080930e7c0c880630092064c63483a718e1064e0c8806300920e7c33c965f19b21014620838b05e613d466f86db0bba20ec9818ca90fa20edc33589330326322a179c39f002a0d02024c39f002a0bcc1d48049102a1b7c6508c65241a30cc371956d15d501262fd839f05e60ea431b85dd1076012433c901f241a459471d87f3186632849888cd108ba0e2c3358e11101633c2024c39f05e60ea400e8c65111e31ac1c0918d1016114401b8bfb188a01247f08ac085e700545428801074e407c5944063873e064400a854d05e62a141d3918d08a22cec0318b190ff22d5c1a1c38b07550bce0c8907b129e490c4a5854d088a0d0c3d1836d06e6463422882f307431e1427685b7018d0dce2a6866d20f62524497894f24860db42fd83a90c6e1e8c3c2894b0f120e7c41d8015022a32846df931119a2200c2b585b707160e84063845121110db61d4839f002a4934031845d25da41cc6194343873e00541a1881d128e1b7c66c4343832220ec83d87851292252c1cf85dd06860e9c66f85b71722553c620838b260638321a1ccd919aa1bbc61b838b0ad6328a135c01507522a12118c26b075e08c41a183b306e60644335862f0bf6005441f8789128e1bbc02683a71d820eec494836d1756202c01b8ba31fc2161c469832d152e18e47748975281e0a0a1b9c343076608c41358191002a251c377804d074e3b041b983bb80822f921b9c66b0c5e0db45d58b95101600dc5d18fe1152e0944873436d8c5e19fc83d915d129e) (ReplayFast.packedGroup 6 0xe7639e93c283db3cd40f68e0e866b461c19a4393a5763b1a054d0450152411a1c8cfc9226607d48334075922201d21c7d517103e188c2928e5e870b0e1493a4381834e04a21bfc3dd1d51036699180d886eb38fc2b4433582960e1a190d64d2c8d0086224802085031a0c7ea421f83aa504c8dd870e83934cc42248a65004104f63fe87490dfd010e8c3804282631e8c1bf40438c6e010c3768e33080206d4aa48043039204f4098824d0dca3b1a09ec51f0a5a03b2098c13d1c6614b420081cd2a921a945628b150261072609e81cd1b3607240da9549045638cc28f852d080215ec0aa8375050205b63b78554827b38cc6cd81cb1bca0c141df92b90445028e3b7855502a9010e0e58d9b2a9208b411481cd0392010c3018381014618dc200814b0fae01c410f8229045a5aa41c38335027a2c5402a408b8b12022a09ec57b05b21dbc7fe8e871f923c4c2aa816c8147052caa48043070208b411480a302fa07240e680690fae0e1c12e846d027a0cc4014857305b22bfa051c60302fa07246cd833307060e3c19080411bca028a1c7c52902fd0e0602186032a9208b423c87a3125242748d39579070d010eaa48229045a010c0a587d6808705f40e681c91b36010c752964706e5010e0be8373234e010ca7543758cc218dc60a8e3286e70e4c31f436d830221221b1c52d030e01a20b7c8290b7104ee4b88040815b06740b740659086549c03283bd0276196c0ef400d801a02b2165c00d059507ce00681f28407003410140d7801a035a1b0c00d074902fe00680be86ab00348764265801a09921a5c00d25090d0e0068a5686830034310433b801a1ad2198c00d16150cbe0068e42864b00348114307801a3ada181c00d2da50bd6006852685e700345be42e3801a2bf216fc00d28310b660068d6685ab003466d42bf801a2e1a159c00d17190a8e0068b60852f00345704293801a2e0a147c00d159d09ee0068bba84d70034549425f801a335a129c00d18dd093e0068c88847f003465b4237801a2bd2118c00d187d08660068cca842b0034573420b801a331a0f1c00d195507860068ad8838300345bf41bb801a2aca0d9c00d15e106a60068cdc832700345c74191801a2e4a0b9c00d1885059e0068ce082bb00346464155801a31ca0a7c00d16b905360068c808273003422d4135801a2fb2097c00d154104ae0068bda8253003433d4115801a2b0a088c00d175d042e0068b4c81ff003454440fd801a330206fc00d15d903460068be2819b003465340cb801a2f1a063c00d18ed03060068806805f0e7401740b583c2060c07f40a7860e440204ec22d2329026e0068cba812f17343634095928250941498b3c80e310241da8071078a1c9a038c40908a63672037c397299101b61a583a280cb078c0f381230221018e364805b8d9e4452019cfd1003e00ca026c7a70fd610943e140338f4e1e2c0199567016e2cf41be81590ece01346f280a7029a0f4c07e961a809b00341594033801a25d4671800d00b625d47e8878b0a5e032c026876f0d4a00cc95d845b1616445c3628afe8067379402d87a70f16052c03180c3104e20ac08a87c30f824d1443f803280c71e9c3c5806300ca20b413b87c080cb1e2c6f28031102620c414387bf02f615e416c87ca80c71e2c6f2803112ea3f4429780cb009a1a9440983050f4e1f0c3e38287297e10040bd8a2b08e603f400c83ef1131016e00689750f4e018c671852f001a338c6f2805b0ba2174c27d80c3036624944334063801a25d467189751fa21e9c3c583051bca14bc018805b0ba2174c0ca806303e20d4c13d853b09621e64a5986ab09d6001caa4807080c700343d3852f00b6174c2e881950f163794018830505da085445f845b16160454031863510ce10943f582a280c70c143c58de500620bb410a88bf0f4e14bc02d85d30ba2065440f88370e8e03cc1438ec712ee0d541fb405b9fa21e2c3e085790af61f1ca1582d5050e12c405a88670fbd015e11b9420803f033400f404d8f4e1e2c3a5853d07b20a642b6404986c652541b04045801a1a1c65d40438fd65932020c00d19c500563c587a5002900760068cce8033003457c401591b60114068401192ea025a006c041003200440068015003a171c02185b112e248341d98b4b165e2a1c59d8b190a6a19ac7174043920201060088019008216c47608817001a005400e883f0f121e8c9e78f312cbe1bbc9f4804d0fca25c4aee89ab0cfa19a41ee8007150a093c08592db0e62010c0248b23163e2c3c53f85351c5d01260068015003a01244508b1100de2a02024c0110032205c0068015003a27ec26188f51505010e00a801d16022c0c4868b048083003400a8b290022006440b800d002a007402080432bba0ecc5a58a8713f6530c54280631631010e0088971003101060068015167500de34180648033003400a8037003a2d040088b33168620343f28901150a27ec06f4011801a00545ad800d002a0074b2f867909110036006801904be003400c8011074e32a200cc00d006e04d400c8c0f19261fec40687e50dda5774648845d1bba2efa00cc00d0b620074450883b026a006460b8c010ff614d406382dd06d61e7c02086fd172d010622282bf0751006600e88a1008231d43fd901f003214cc33695dd176638bc4b8887280830104aee801d1142)))) (q (q (ReplayFast.packedGroup 6 0x4d5c38080b301ae00fc2508046807f03bc97a849f007e09ea0b4c41f01ad02ce059883d084623bc0e082b3052615ac171402f8f4655c431b83650dda461cb23816912ea00ba101c017017e04e410181dc82d31d0c3ab93eb0f921e34b20402f8f4655c48c3863706ca2c5c06e96470fca550400b95490dda24a44208f23043e00bca8f837326a61f24774817b104e083c14d8169076202fc1cb81390ada07b20b4c1690505083eb468651219100be3d195710c6e2c5c8c39549101a24a40a58841070e1e343e081070fd608944138181041e1acc2a48659005e0a6a107c2bb09be07c43298ffe840323ac36688eb0d8a07e476681ff1fb1065e0cb902b0d8a40b20cbc6cd0da643d208cc0f90272343207cc31d063e079a079c139192903ae0ef8fff2819016e02d80630d8a443a051c769014609e2071c0eb1c8e038c766404789463e72007c017013e003c02340c99b7a16d47f894e6801f03e400b885d01924efc00781d3039a07448ca8041055e27ac0cb80f3106e04641e687bf04360cc2007c01701924efc07c885d001e25bc3628972801f4efc8ca80410d62003a064d0cb0192005c150820f04023fdc3678ffa8193217407c8017050203240e989eb032e0a3c7db86bd1f650a3e20b81728193005c14780c912e50a3e42e80f92a924654020898b0a2e013a140cf810d7a3df213ec8191da909e66f08720801f19f428b8ae905fe003a027c67d15d258440074047808e013a130c01715d21aa4130879284eb219c9b3427380820ba422686fa84d73b348098339203909864c6841a84bb04a416c8f7e813f027c123801684b342fc1588f3d14a62bea11bc319082621542c541fd8f7602ea08dc683003904663ea81fc8223074480640d18b961aaa044c1a7108619d423280890691007e0d38607023100663c5811b003d005e00b80188197034408880cb22ba41f4486402f873600ba083c8210611040e083810281eb110c07a4119a5ba0462108c635042105862398278806b058401a412f8f4a1b2a030c061025d08ae3368280844f14a419f422585ae0d8a10fc5470531086e7a58260842b1e2c3004165843e400a004c1650011019e3f38066842301fc3ef414382860f8a101d32703d907f63ee883283f33e4c3628f9083eb07f40fa8ef903f2440a0fed0331d86084481e41f583fa3bc202dc05b2221078638586750405073e82091b70af906de0c083e483570714a018128830b08ac977416390264ee495d81630ec904ee0b992dd032104867d8910303ea40f2082c395087503ee652962681d30b540a782750269036e16a814f026a05540ae87cf03c5028e07d814280fb1ff40f9407580fa01d204bcae9001e150c464408184fa0f3a007cb551269001600281070a52065400780050a5204ec9b8400fa77e00160078185000a492c3e44005801e0014040863302421f22040c13b000b55b402080812ada055400787c9020a15c40028763060255a43c6882b0a4a570cab6830305aa05cc0f1814f01ea102409a408b87ae0752002c00f0f9204142b88525010255b4002942b11a61e9c44f8eed02aa025c04581d303a2027473586e5017d022e00787c9033a55b40aa80051dda04142b88525030a0b4c1f28b15008659fc33187ef044e08ac04581cf0676016404ec34b02e5022e32181e5062e0f4405f833b2222442c7f58faf1dee03a404540978ede1a940948555039e06dc05781ab01b5020600787c90f1604142b8942b0a4a025a007c82d297e00143188040800b06140028041001e0f0c02ac7a30f921f04925931d2479003e00280410f46086c083886d04ee0c82002c1e1042a0274b548081001e00147d886bd00aa3eaa04bd0d72731003e10a96a9013a003c0ca4005842a001402ac5290329001605180430102061410a825b013a20b40f089f90f922c542b880970a0a147c1ed80551df2444c88d910d000a42b202ac76f00aa074435e8ef31cde442472c8f548147061410a847704b5020610a81d3039e001c0c2825b013a20b441289f9044a0204294852504ba1f5c58a8ed500aa028a112c195042b20b410a41b3820e06ca10dc5b11fc2496a0f0c1e104361024020421b843602740c2862904b5086e12c81e1081249c20f0d02903c2085608381050f9107860c2825b087a18ec23b8360826f030c09688310a5204da0d5c273044e05dc12c87eb044a086c0bf8437253207a40ad8b3706c24a643f58b150d8e1dbc8898ef903c207440948e730a9a1e2c0d5857d244e36f44fa41e18d922bfa0ddc48f0376078424d90b883c3128c0ddd019093240ca0d9c10501f21d6a0d8c6dd123e157a053c1b9036a029a097c1b107bd0456861849f21c5042651b902d094642d207fc1b50211037e4bb8d2b0fbd005e11b82df042a078414b85dd07421a9c1cf81bb10761f94008897501be04bc135838b0fee153c43588ef11e603fc706894d0f1a06cc83d8757002e1d0c9f58115058a345a0f0c23703c2004409741e187421a74147839f03760b7c10a81e12a6e253c921854f12ea09aa1d0c929046d0e7e4b2823685bf08dc4b295af052e07843d1839f06a60b6c3c581bb107a25d413582df074204bc1c58b07046e23c4477880d06ca473c2b5828f03661e7c3a186e087430ec411b439f8f460e7cab88296873f045411b87e506ca037c14789ff03c1) (q (ReplayFast.packedGroup 6 0x4c36789b8801324a434e87af108200243a1801b016e085200dc01704a20004406884102520b648168109092a1efc81d8569063a0c6c41384910eb900263c688d3125200043d78841242657d4177960b0252272407c4001801209f434d801b263600043498175055e09a4004827d0d36006c98d800103721a4c0da80230caa197432d802f10820af405f8975183e08dc01487bf00b500a641b834319ee0eca00dc00104fa196c15e8023017e09f434d80010cb6002400d81b90caa00bc08a86c521c2127c860401b9082265c8ca84e70dda1f2441482fa8013008c13e80010caa197432d86970d2600bc3d18841034a00a421e80090dda1f94406801b02721e341a7831d2c16000c138875305ce0ab40cd87db10520fe409f827d0d36005c12887a304fa00043c6800305b61a6c376845d0316005c33e8213115e45ac0b440098f465464017827d000219542b480290d26196c01186970f4621044298009298a144c2cd8483027200e4060400984fa000401786550ad221e4349869b002e0d0c00486cd0c9d0026000802f04fa1a4c32d8655004600a40e1856910f206fc1a180e303421e8c42081f90fe23b3404282bd1e561954830865d0cb604e417c878d064602940019009028a19c42d1800904a613340cb80c105f500a613e80010cb60af4017827d0002195401180bf0855006e061860d025a006c41784af00ee12dc14391708047069c000d0730f46546413e86970d2601540178031004620dc3a1937910a620cc06180bf0ea21de43f2804700d600a403f806b00aa09f434d80170d2600bc000866501061c8436486c500a63fd47de81ff1e15000600b81d3039a0744045817700a64f9c1f58975026200044df82590d9e127c870408b9fce1b3c7f48fad03fe3bd2041c0170cca1c84029924b137205f4367801280ff25d40c24029817e09f434d802f0f46210401480a3011501ae13e86970d36210403c81fd0051008e13e869b002e1a5c349802f0686094c1288023049e0d042e1906100f24522011c27d0ca619a4129869306861a6c00b86970cfa1e8c4208251047e093c03585c30f0e1b5c0f8895506b202ac011858f00f242ec0d4404784fa214c4ba804680d7094c12780cd13fe097a023c055005e145c13e86510fb21a5c34d86931082011c1ba8022808f005c1a184a9030a0d044dc403184fa1a4c02a869b005e1e8c420878b0e1214f402386750e96487c04187d90fde1f8428b8023055e307c25483f90496099c01895cf055901568398975005e015495d88410f4609f434d88192a320f5403f80bf04fa1a5c34d802f0f462104035802880ff265c98d93530f9204e40b785a50ca202d2035c185014638fc04540558f4654641ed8975103209f434b869b005e015401180dd1c7e083c273405584fa1a5c34d87a30306265c98d9195055e015403d84e70df203c439740478d2e1a6c3d188410f161d3c04c403da636228a014c27d0d36005c34b8693005e1e8c42080230dda1f940148757257625944ba80bf008e01ac32887770116556446684b700fe07b40ec803d027101fe3f287570dda0e4c1ee88370ea201fa045ce3102720c749a9407fa6f2005c4208483053e1efca1793af05a2057c4bc82f904a23c7c03f849f01dd01fe24f82f3204d01ae00b85690402120c08183dd0225011e05f878b0a7a19d40418139085500a601186ed07d6008c3f286ed04fa1a6c00b8697005e1e8c42082010ca21ddc014896512ea0f6c05f88370cea07b49e381470272076425b803d8f1a024a014c80d1082030c0458d7c804709f434d8017005e008c01e883910a608043288653005220e43d1884108ea0af41f380bf03aa07b40608139063a0c4c19187871a8a1b44ae7823a807b008c13e869b002e1a4c01783eb02f1008e13e86970d262104011802b0bca151c332803d038221ec2cd807f00ee04dc33a85d4807b008c2a385e504fa1a6c00b86970f462104014921f057a02fc0f68139063a1e343e387c3090653e4141402384fa1a6c00b802f0f462104011883910a600a401e82010ca20af201ec0bf03da04e43c6803d0f320fe4a359469248201ac03480930efa194c02390c88127020c0f886510292168a01ec54901260d72014c46b1071008e0e0897508d609f4349869b03820fa41ee88530d2e1e8c0838503007a4d2400b802f108202f432886530cea075424180c1275e1e1c014802303e20bdc0c9834304a202cc45340bd8a06077c144825102d63b6c0a2834320ae40ac8098f2b1d9a3f6482782b5021e141c9c380bd05e5070613e869b0d26005c017817986861fa201ec27d0d36005c34b8693005e210409b8179007a07042cd820f8ca215a20e0c7e9189617fc1bb413781821e1c061827d0d361a4c9a4802f0f4621042b487c70ca619d42de92cd03ba0c7409c4107902a0b22059c30b04d5011e1a98ded03e100fe44d8244805f1e8c42095710c6e052c8c389290dda2c5c4069549005e1c2429e803f2c9a488c1a3836d09fe0e1c09b830d03c100fe01787090f4655c431b880d0dda24a44208827007e109c216850f03a900fe3d195710c6e052c58b91872a9200bc4948841020e089441387eb030225d43a183650dda1c241ac82db0a7a1e2c00b845d0cfa20343f283b1017e19d4183818b2d1a0c3c14d82f9267602dc8d980f90712) (ReplayFast.packedGroup 6 0x1e944228021069a187472b81f08017153431b8035002e0114aa082d50986012c023834d0ce218b401a801705aa01142a695410986011c0d3871704a24144829809b0ca2176401180e90015012e2a68637006a005c0228717000a130c02385430ce205cc2618843009600d400b804508c2013c2509053207e194423d834f0ac602fc09c9034809f005c12890248097005c1289050808f04a416c86a9228500160028636801f075408b85e8800b52fc0c380470c8a1f241698b1502fe0014412882b060a55346f291871dd20f9402780530252087c007804b27be102411182c102724d142b681dc809752fc0c380470c8a05fc58a830507e21f24aa68ee900a601dc01a81e31bca20ac334862d00960bec2eb82d50f021fd426185f5126247ac03b954302b9012ea5f81870c8a1f240bf9187009e55342048305284a379401a82d310562094002804b02ca027416a8b530daa1baa025d4bf030e011c32287c902fe461c0278b152a9a3ba40298129284a379401a82d307ca087c00780050cae19440258315013a0b545a386c116a5003e3e4817f009e061c16983e5006a0c144158825162a00140e281d703b6017c02a878d284a02bc80b879903aa1944124832d0b16003a02ac8c3009e0c14415931327be227c02a87ef07ae0bec1b34055860a20ac0c3800507a20154196820280a71e2c19b942b016e227a023c187008e18dc13b94bf162a0174029807702fe2094182954d006a019c774807b0a3e013c03480650cc6025c2aa406580d209dc029800500ca17f41118763023101a600280ad033a088c0ef4067aa9a0c1413b94bf162a01740bf81870c7200d413b805300ee01ec28f806707e21ecc9ef40678d4a05b202ed4bf04ee05fc0808637009e017202fcb1502fe0fc498980ec809f00840d3804e80bb09dc00280750c6e52fc08082d3006a0c140c38069044e2c54204822302320bd43d2820d017e1a9202ac7a7012a11cc9898d3a809f0c9c082404b9dd20c1400281dd0812088a01ac6ed000311dc0004033829e0dac0c8402180961c5c0258033004200d49b380170dda21143548ae9043a0e0416c8390806b012c019803d108a00d41ca937f08760adc96e83351a7900d637686a9013d00ce23480350042013c2e485cf0b9a00cc00b803d00aa18e416c818102f63dfc2148c9480ab008402785c90251013e01087a5007a21145f7803512520874097807715d2013c02a81290aa901563d293132c421d6a027c7a5011a249c0644033806a00840d995488043012c00b80210dda1abc8c38717009e4d9c0bd80d902190086025814b230e008413a817b11c2011a010c04b0e2e00848c380e7007a211402e819f08524e240198129192900ce025801701ce1c5c8c3884500ba42342148e9b033e10c4217803d00660cd424c81bc80671e2c42287a708e2019c14d87c100be0154019405d802e097444c878b01ba0d7c1ad8142809f027c8468260809700f4ab484690ade0e5419a918702a21fac69e403d85d211341c282730fda1e34422805d111a0e541e389650096450412a809305b20e04051804f2a92029443386330ea60e0c56285510baa00f2052c0170bfa4dfc754404f8f1a0e1428b80a5009e17f424a90f881471e3413982e9089a0e144468395228221141e3825500ba012c4b29319032a103446980a2814b20dc3f5875102a6084406f898b0b520fc2049c093014a1e3413982e9089a0e144468395228201740258965108a0b641c091191b0603442fe86ab03f60ccc2d48210814b1e34139844d111a0e548a0805d0096259446982d907021aac88c40a3802e0b641c0825b0d560dfa04cc6671bc9024e446801704e6259408d408b8a861a4486f4085908a119c96e8209045e081a03fc07f25d901f6061807c810745b434881a510b101fe0f7923480ef0554000956d02a901ae3d2950880c706744f9405d839209ca02dc135088a053a02ac78b0ace07c2029c78b0afd01461998740808f547c31c403d85361f2201cc843069d00d6a8d846b0d5100c63bd82eb05ce0142017c239046500a6204838d00e209fca5989692a39008e22492f28037032c09540158236005a009c7a706fa04947724009896600247b585f3227100262f785ed1ec10006009800920e608c400085b110320b1c22e83430c6e41cc7998015002e0944420818d00360af40918fd904ca3fe409481d3039a0d2401e88e880371a0c13283b300ba033200ac8192afa0862009c0090002086400b8251002600244ba824f06ae064a009d073001208c2008c1d302210026004800112521a9c2fd86ed08ba19f43f287a3002e00444ba896501ae094400a801300460c9400d402384a214d41ab8e2f0545006e063858d04f500560a688a1057e04ac07e80c50f3e0e2c21f87f90a9e21ac0cc88f111de23cc0858369093e0dbc1b880ab11ca22cc3c6935304e20eb410b85c1041600d426e859280270cbc3358357018d0026494869d12ca25d4008801704a2002409c83310026006c3c593d70029006e000812905b240ea009c96500220024198813912521a744ba8c1f11b6000438b812905b2018c08a8997222100264b2801112521a744ba87e50dda000442080170f1a28544698587032a002438b82af2d52096c41b892d02fa1d0c4b491b303ee00b47bd83f1069224ac2cc835505b2))) (q (ReplayFast.packedGroup 6 0x10d43bf8045002e006c00c8349009e011c04395368037008c0268015009610d400b802b00f60ae42f0803d008a207c00e85db00ee08ac4a5801b010a013c0198141008e291c024401b80460134015801500960e54422881f081200bc3c38098802b0074011804d005619ac03d85db082a0054021802f00ca1fe41c58de500e61d2401b84b904da005c0ad801b00ee09bc33e9077215e252431688e5110a50b200dc02b002a00bc039826d0e92379402187f900f6008c02684cf003602dc1428027027a1ef431a851900a1009e1ff840d007614640b8804e80370054017802b1bca133c021807304da1fe400d83ff081a00ec020804e8037008c0268415002a0194015801d0bb619ac021838b006e005c0ad802f1bca12e403987f9103e006c09e82cd0c5a236c0588046802b0074011804d005619ac2ed803100ee009c20a801d002e0054128818d08c219244a788b52486084c153813f008a4ee4ab3805480630074011804d005619ac2998039002e3abc6dd894b008a49ac8f580310f1a35cc229856100ad00e6011804d004e00aa019c0872781008e00e80330cd618bc2fd87f30ff21fd4021802b00ae1024409813d0016011c01181a3009100ce00e866b0cfe18bc2fd80330c6e00148c3814b102601ec00580470a6a068c0708049024e249c0118f3b007200ba019c06700550006000803280f7000403e405b8002016a00ac001002901d6000808880e3000404e406f800204ea036c00101d101ae00080da80d3000407f400d80020032033c00105950196000836080bf000419d405d80020c0a02cc0010d59015e00082d480ab000423d40538002078a027c00103210136000809a809700040b940498002059a023c00102b90116000814e803b000400e4043800204d2020c78b0f4e1094b01804c807323a41c68f1521b60fe201ac2a90ead00be00081f2800700043c687a705ca07a41ad83eb005e071c0dc8ea900061aaa017c00103d200bc0e988990d56194c01c402f83d223ac03c8b3c802700041be87a703d20b949938049002600bc0ed81c3019d00be3c6837d05ca186c195402d9086204c3fe85df0e4a27dc2cd8399010500ae00080408053000400b96552b8e1a44045916d08f640cc0fa87370375009e0ad80c308122cdc0c78749005217da011c73d1b823bbc19440018f460004a8c4021a5da081491a401b80de0a2a007c63711b600d43548045008d002e00287a50016003c2a186992aca455c0ce96a10fc216b431c8e33030205ec123963701a608d42b28ba1027201bc78a400f8c6e1e9400795090c6e006c01a807103e5006e00786370016008c16c812900ee00848c3814b006a001400d809d00d6550416a84c321d64344890849d20a208a411687d68037003c31b800b004604a40a580350f4a035400d80271bca01cc09994672a2e366c3868401005600b4428802f03bd009e0a782d9025201dcaa0802705aa130c73d90d105fa4262013c28d1d0a0bb4b0f401b801e18dc0058023230e02e417888b0801f18dc0058023230e052c01a8043001e0df401380b910fe3cec2a287b2801f18dc02187c5066a0c6c186800b1b861e3401a802300e2006c40981290f4a234c18287c10c7238cc0f88827030215040758799001d006e03982d90252052c002836d00da378c00d40278046461c01a837d0172023c0138545009659043ab95df0f660c14048404b81aa093412184cb08021eca021c6370016008c0948021230e052c02583870086379403985251eea519ca8b8d9b02ae009cb1d80f3005e03aa021c6370016461c0a5804b070e014c0028043068a0de2021c04f0c6e002c0118129230e052c025838700a600840028ee31d0a010c200836d0f7e0204079404380163b8c74286170c6e008caa080d505b204a403b8021230e052c01a8005058601640218055090e0dea02ac2210fad010e06a8005049a090c02184cb03ca1ecc09c85410311014e06a9187029605ec43f8f3b0fd603b2027c637230e052c005804b070e0d1c30b804f10fe18dc8c3800b009659043ab814b070e0d1c011954101aa0b640948077006a013c200836d0f7e03ac1828239091a014c26182d480a73c1c7b28fb920a2451489b914301ca385a027d1872c821d5c0a58387068e035401181290f4a013c31c8e33023e060402b80ea809f461c0a5838701aa1d4428f80ec8097008c01a87a50f1a012c294942a809704a402586391c6606040f3845303e5012e6f280730e924a542928157062a1c2a011c7a50b922fbc29c88db0b921e2c0a587a500463fc44b596a1241602dc0e740238296461c011853911b617243c5802103d2001402584cb0b5e41040db83e503d60cdc84881ab0e7602dc1e48243281e0cc41a88d391aa6365c7458dce8097052c8c380230a72172401a87a5000a249c07d87b30ce5008e29c85c91e763fc411e9626801718dc01a800b00ee236c02280470d52008a023c5390b921e2c3d288430cea37542408fd109564e52022c5c90f4a2fba011cfcf0679002e31b8717002e052c01a80050a9a002c3c38de500e614947ba94671b3618e40bd8023008a04a416c86a91f0e3dfa022c0050c6e052c005878700e615346f28f751b36008c292863902f647b401a8017008a1c5c3d2884303e2158c4218017017e0c44120834f064611ec0f081208047) (q (ReplayFast.packedGroup 5 0x4005804300b60b7437480570f0e01cc09e81f104c60b3a003c02b1026000c3d2800500ee012c004804d001618bc003880b0092212c27787570a5e1d0c02b84d900e220dc26183db223d002602580150006150c07b80bf0556005407b80430006022cae3802b0a86001403b8843002e09442309033005200b41a7805701ea0112003c02b000a017c03b85d90c5e001c3988749053a015a003c83d0056204c001800500ee17ec2ec862f001620bca7787fd008622a402b4003800a01dc0238003009a27fc0128057009220743af87fd0055000e023800500ee005440f80f700be000c035800d000e005c00880490012003c01540098f361b6c34480450f0a170c021853100960cc463093f712a623c400440118f0e0a94b07873d073a545c87840078f0e1a540ad8063071e0a9439e839d21e1000e00a8003002e0aac34a815b033a018cad9877d02c20a942788257007e0f841c240038f1a000c0028077008e00542e1805f01ee207c42181e90d120064027837d069e004c01592b70ca600442a382510a5e001c9f084c520bd00660238689000a01dc2e1805f103e1b7449080ab121e2554b258057001a094436b400d8c5a33fc0154003800a01dc02380150b86017c07b95a5002e000c05093270032004c027800d03623c343c08e4100ae37940154013802e06bc0094019802a569400193270142005c0028077008e170c02f80f70086210c022806b0f0a1e1c0d8855f009e24543d380612302155c025833100423c32004c07f0dad000e00480152b4a005c0028077008e170c02f80f7108600ac128905d001e012c05f84612076411c09c80550f1a1e9c1be80bb0006586a007c01501ee00140074009802a56940028077008e170c07b802b00f20024007c3952b6e1c940354009ab4a005c02f804b017e1184888912b000e04e40e58055001205643a68170800b00ac00a8813001e0474b37868d2aca01343ec85d70fde011c33e862f0032249c0248e7f07e61cc414a882f000a38aa00cc68d2cde14f433a878b09ad003e00a80190096204c33a8843002e118400783c10e9e156c1ec804500ba062c2b9856d2462196c478851324d604e43c88043008a015c03682911216459c2f9908a801f005c12880150032012c29e8675009e003c07b93b32cd23d6c021818b008e19f4170400f802a006402a804b002e1184128867500361f6406193f3243e019402c800f014e01a4054401b809a013c00a8019009620f440986750036010c1c5854f11de15ac0248743006a20bc2b9800b00b1006e00a801900aa210c0b140198cea06b403a4015803a008c026802b00f600540258845007a) (ReplayFast.packedGroup 1 0x2980151086001403b80030f4a150c0158007082a0e54adb81a72caa4b7400f806f008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39337 : (runProg 6 (evenMask 217) (s39337,get4 s39337 0) p39337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h91 h96 h106 h112 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u48 (R u32 Z3274 32) 48) 64)
  have u62 := (R u64 (R u48 (R u32 Z3280 32) 48) 64)
  have u60 := (R u64 (R u48 (R u32 Z3283 32) 48) 64)
  have good : Claims4 f s39337 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z2977 121),Z7400,(R u1 Z8 1)⟩,⟨Z717,Z4404,Z717,Z717⟩,⟨(R u32 Z1405 32),(R Z5532 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2198,Z6634,Z2198,Z2198⟩⟩,⟨⟨(R u68 Z173 68),Z3378,Z7518,(R u68 Z173 68)⟩,⟨Z897,(R Z4911 u106 106),Z897,Z897⟩,⟨(R u32 Z1609 32),(R Z5730 u62 62),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u48 Z2403 48),Z6871,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R u68 Z372 68),Z3633,Z7737,(R u68 Z372 68)⟩,⟨Z1093,Z5076,Z1093,Z1093⟩,⟨Z1816,Z6002,Z1816,Z1816⟩,⟨Z2602,Z7009,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z587 68),Z3861,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u120 Z1218 120),(R (R Z5276 u63 63) u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z1975,Z6322,Z1975,Z1975⟩,⟨(R u53 Z2759 53),Z7185,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3086,Z7431,(R u65 Z27 65)⟩,⟨Z735,Z4532,Z735,Z735⟩,⟨Z1472,(R Z5556 u60 60),Z1472,Z1472⟩,⟨Z2236,Z6719,Z2236,Z2236⟩⟩,⟨⟨Z228,Z3427,Z7559,Z228⟩,⟨(R Z942 u27 27),(R Z4950 u62 62),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R (R Z5776 u60 60) u106 106),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2446,Z6909,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z430 65),Z3682,Z7772,(R u65 Z430 65)⟩,⟨Z1119,(R Z5128 u106 106),Z1119,Z1119⟩,⟨(R u68 Z1854 68),Z6078,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,Z7071,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z632 78),Z4104,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1296,(R Z5339 u63 63),Z1296,Z1296⟩,⟨Z2010,Z6386,Z2010,Z2010⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7234,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u121 (R u117 Z3142 117) 121),Z7454,(R u68 (R u65 Z65 65) 68)⟩,⟨Z751,Z4604,Z751,Z751⟩,⟨(R u32 Z1502 32),(R (R Z5585 u60 60) u63 63),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6784,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨Z291,Z3495,Z7647,Z291⟩,⟨(R u4 Z989 4),(R Z4999 u60 60),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1726,(R Z5826 u62 62),Z1726,Z1726⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6935,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R Z514 u27 27),Z3729,Z7810,(R Z514 u27 27)⟩,⟨Z1153,Z5157,Z1153,Z1153⟩,⟨(R u117 Z1909 117),Z6150,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2696,Z7091,Z2696,Z2696⟩⟩,⟨⟨(R u78 Z685 78),(R Z4182 u62 62),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1329,(R Z5374 u106 106),Z1329,Z1329⟩,⟨Z2030,Z6466,Z2030,Z2030⟩,⟨(R (R u120 Z2906 120) u128 128),Z7280,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3317,Z7479,(R u4 Z157 4)⟩,⟨(R u65 Z840 65),(R Z4686 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1556 32),(R Z5685 u62 62),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2344,Z6819,Z2344,Z2344⟩⟩,⟨⟨Z334,Z3550,Z7692,Z334⟩,⟨(R u53 Z1038 53),(R Z5027 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1777,(R (R Z5868 u62 62) u63 63),Z1777,Z1777⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6971,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z3782,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1177,(R Z5206 u62 62),Z1177,Z1177⟩,⟨Z1949,Z6226,Z1949,Z1949⟩,⟨(R u53 Z2736 53),Z7146,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4302 u60 60),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1375 91),(R Z5405 u60 60),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2123 121),Z6539,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2937 121),Z7333,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2999,Z7406,(R u1 Z13 1)⟩,⟨Z721,(R Z4416 u62 62),Z721,Z721⟩,⟨(R u91 Z1424 91),(R Z5539 u60 60),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2217,Z6654,Z2217,Z2217⟩⟩,⟨⟨(R u1 Z182 1),Z3385,Z7526,(R u1 Z182 1)⟩,⟨Z908,(R Z4919 u62 62),Z908,Z908⟩,⟨(R u64 (R u32 Z1613 32) 64),(R (R Z5750 u60 60) u62 62),(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u48 Z2410 48),Z6884,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R u68 Z379 68),Z3642,Z7748,(R u68 Z379 68)⟩,⟨Z1103,(R Z5085 u60 60),Z1103,Z1103⟩,⟨(R u4 Z1825 4),Z6018,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,Z7014,Z2607,Z2607⟩⟩,⟨⟨Z595,Z3881,Z595,Z595⟩,⟨Z1235,(R Z5291 u63 63),Z1235,Z1235⟩,⟨Z1984,Z6336,Z1984,Z1984⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7192,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3093,Z7438,(R u65 Z31 65)⟩,⟨Z739,(R Z4548 u62 62),Z739,Z739⟩,⟨Z1476,Z5561,Z1476,Z1476⟩,⟨Z2240,Z6734,Z2240,Z2240⟩⟩,⟨⟨Z251,Z3443,Z7574,Z251⟩,⟨(R u91 Z958 91),(R Z4969 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u1 Z1666 1),(R (R (R Z5787 u60 60) u63 63) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2450 u112 112),Z6913,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨Z450,Z3689,Z7782,Z450⟩,⟨Z1123,(R Z5135 u60 60),Z1123,Z1123⟩,⟨(R u68 Z1862 68),Z6094,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,Z7076,Z2660,Z2660⟩⟩,⟨⟨Z637,(R Z4116 u62 62),Z637,Z637⟩,⟨Z1305,Z5355,Z1305,Z1305⟩,⟨Z2014,Z6410,Z2014,Z2014⟩,⟨(R u117 Z2843 117),Z7248,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3205 u128 128),Z7458,(R u4 (R u1 Z91 1) 4)⟩,⟨Z755,(R Z4616 u62 62),Z755,Z755⟩,⟨(R u78 Z1532 78),(R Z5663 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2318,Z6789,Z2318,Z2318⟩⟩,⟨⟨Z303,Z3503,Z7652,Z303⟩,⟨(R u68 Z1004 68),Z5004,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1736,(R Z5831 u63 63),Z1736,Z1736⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6939,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R Z519 u27 27),Z3737,Z7833,(R Z519 u27 27)⟩,⟨Z1158,Z5167,Z1158,Z1158⟩,⟨(R u117 Z1917 117),Z6170,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2703 120),Z7114,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u78 Z689 78),Z4230,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1335,(R (R Z5381 u63 63) u106 106),Z1335,Z1335⟩,⟨(R u120 Z2059 120),Z6484,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u120 Z2910 120) u128 128),Z7287,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3339,Z7484,(R u68 Z161 68)⟩,⟨(R u65 Z851 65),(R Z4702 u62 62),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u91 Z1591 91),(R Z5697 u63 63),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2348,Z6837,Z2348,Z2348⟩⟩,⟨⟨(R u4 Z341 4),Z3586,Z7706,(R u4 Z341 4)⟩,⟨(R u117 Z1058 117),(R Z5035 u63 63),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1789,Z5962,Z1789,Z1789⟩,⟨Z2573,Z6979,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z557 4),Z3801,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1182,(R Z5225 u106 106),Z1182,Z1182⟩,⟨Z1954,Z6252,Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z7153,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z705,(R Z4310 u63 63),Z705,Z705⟩,⟨(R u91 Z1379 91),(R (R Z5415 u60 60) u62 62),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2131 u106 106),Z6554,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2941 121),Z7357,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 Z3028 121),Z7415,(R u1 Z18 1)⟩,⟨Z725,(R Z4502 u60 60),Z725,Z725⟩,⟨Z1436,(R Z5543 u106 106),Z1436,Z1436⟩,⟨Z2222,Z6673,Z2222,Z2222⟩⟩,⟨⟨(R u65 Z207 65),Z3413,Z7534,(R u65 Z207 65)⟩,⟨Z915,(R Z4934 u60 60),Z915,Z915⟩,⟨(R u32 Z1617 32),(R Z5755 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2438,Z6893,Z2438,Z2438⟩⟩,⟨⟨(R u1 Z398 1),Z3649,Z7755,(R u1 Z398 1)⟩,⟨Z1108,(R Z5105 u106 106),Z1108,Z1108⟩,⟨(R u4 Z1833 4),Z6038,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2611,Z7028,Z2611,Z2611⟩⟩,⟨⟨Z619,Z4058,Z619,Z619⟩,⟨(R u121 Z1270 121),(R (R Z5311 u60 60) u63 63),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2001,Z6350,Z2001,Z2001⟩,⟨(R u117 Z2785 117),Z7197,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨Z35,(R Z3100 u128 128),Z7442,Z35⟩,⟨Z743,(R Z4560 u106 106),Z743,Z743⟩,⟨Z1487,Z5572,Z1487,Z1487⟩,⟨(R Z2266 u60 60),Z6750,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u78 Z263 78),Z3464,Z7601,(R u78 Z263 78)⟩,⟨(R u4 Z973 4),(R Z4976 u60 60),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),(R Z5795 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 Z2456 48),Z6922,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z464,Z3712,Z7788,Z464⟩,⟨Z1127,(R Z5147 u63 63),Z1127,Z1127⟩,⟨(R u53 Z1874 53),Z6118,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2666,Z7080,Z2666,Z2666⟩⟩,⟨⟨Z645,Z4126,Z645,Z645⟩,⟨Z1315,(R Z5362 u63 63),Z1315,Z1315⟩,⟨Z2022,Z6430,Z2022,Z2022⟩,⟨(R u117 Z2847 117),Z7254,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3209,Z7464,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u48 (R u32 Z768 32) 48),(R Z4640 u60 60),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u78 Z1536 78),(R (R Z5670 u62 62) u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2322,Z6796,Z2322,Z2322⟩⟩,⟨⟨Z316,Z3530,Z7663,Z316⟩,⟨(R u68 Z1012 68),(R Z5011 u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1760 u106 106),(R Z5854 u60 60),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u48 Z2472 48),Z6943,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u91 Z525 91),Z3756,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1164,(R Z5180 u60 60),Z1164,Z1164⟩,⟨Z1929,Z6194,Z1929,Z1929⟩,⟨(R u120 Z2709 120),Z7128,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4250 u63 63),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1339,(R Z5388 u62 62),Z1339,Z1339⟩,⟨(R u120 Z2068 120),Z6498,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2929 57),Z7297,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3353,Z7501,(R u68 Z165 68)⟩,⟨Z873,(R (R Z4724 u60 60) u62 62),Z873,Z873⟩,⟨Z1595,(R (R Z5706 u60 60) u63 63),Z1595,Z1595⟩,⟨(R u48 Z2359 48),Z6843,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3594,Z7719,(R u4 Z351 4)⟩,⟨(R u117 Z1065 117),(R Z5049 u62 62),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1799,Z5975,Z1799,Z1799⟩,⟨Z2581,Z6992,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z564 4),Z3809,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1190 32),(R Z5232 u60 60),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1964,Z6294,Z1964,Z1964⟩,⟨(R u117 Z2744 117),Z7165,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z709,Z4380,Z709,Z709⟩,⟨(R u91 Z1387 91),(R Z5522 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2151,Z6580,Z2151,Z2151⟩,⟨(R u121 Z2945 121),Z7366,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u91 Z3038 91) 121),Z7425,(R u65 Z23 65)⟩,⟨Z731,(R Z4509 u63 63),Z731,Z731⟩,⟨Z1468,(R (R Z5549 u62 62) u106 106),Z1468,Z1468⟩,⟨Z2226,Z6690,Z2226,Z2226⟩⟩,⟨⟨(R u65 Z214 65),Z3420,Z7542,(R u65 Z214 65)⟩,⟨Z930,(R Z4942 u106 106),Z930,Z930⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z5762 u106 106),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2442,Z6905,Z2442,Z2442⟩⟩,⟨⟨(R u65 Z422 65),Z3674,Z7763,(R u65 Z422 65)⟩,⟨Z1115,(R Z5112 u60 60),Z1115,Z1115⟩,⟨(R u4 Z1838 4),Z6054,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2633,Z7048,Z2633,Z2633⟩⟩,⟨⟨(R u78 Z627 78),(R Z4084 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5332,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2005,Z6370,Z2005,Z2005⟩,⟨(R u117 Z2789 117),Z7210,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3104 u128 128),Z7448,(R u4 (R u1 Z39 1) 4)⟩,⟨Z747,(R (R Z4584 u62 62) u106 106),Z747,Z747⟩,⟨Z1498,(R Z5578 u60 60),Z1498,Z1498⟩,⟨(R (R Z2290 u106 106) u112 112),Z6779,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨Z277,Z3481,Z7643,Z277⟩,⟨(R u4 Z982 4),(R Z4992 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1712,(R (R Z5815 u60 60) u63 63),Z1712,Z1712⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6927,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u78 Z472 78),Z3719,Z7803,(R u78 Z472 78)⟩,⟨Z1135,(R Z5152 u106 106),Z1135,Z1135⟩,⟨(R u117 Z1900 117),Z6132,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7087,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4150 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1320,(R Z5370 u60 60),Z1320,Z1320⟩,⟨Z2026,Z6454,Z2026,Z2026⟩,⟨(R u120 Z2895 120),Z7268,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3259 u128 128),Z7470,(R u4 Z153 4)⟩,⟨(R u78 Z786 78),(R Z4648 u63 63),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1546 78),(R Z5678 u62 62),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2332,Z6800,Z2332,Z2332⟩⟩,⟨⟨Z329,Z3539,Z7679,Z329⟩,⟨Z1018,(R (R Z5019 u62 62) u106 106),Z1018,Z1018⟩,⟨(R Z1764 u106 106),(R (R Z5861 u60 60) u63 63),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6954,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z3763,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1169,(R (R Z5190 u60 60) u62 62),Z1169,Z1169⟩,⟨Z1939,Z6210,Z1939,Z1939⟩,⟨(R u53 Z2724 53),Z7133,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z697 78),Z4272,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u91 Z1370 91),(R Z5394 u60 60),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2086 57),Z6520,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),Z7302,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3372,Z7508,(R u68 Z169 68)⟩,⟨Z887,(R (R Z4730 u62 62) u63 63),Z887,Z887⟩,⟨Z1599,(R Z5722 u60 60),Z1599,Z1599⟩,⟨(R u78 Z2394 78),Z6856,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u68 Z365 68),Z3614,Z7727,(R u68 Z365 68)⟩,⟨Z1076,(R (R Z5056 u62 62) u63 63),Z1076,Z1076⟩,⟨Z1808,Z5990,Z1808,Z1808⟩,⟨Z2597,Z6998,Z2597,Z2597⟩⟩,⟨⟨(R u68 Z580 68),Z3835,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1209,(R Z5255 u60 60),Z1209,Z1209⟩,⟨Z1971,Z6310,Z1971,Z1971⟩,⟨(R u117 Z2749 117),Z7179,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z713,Z4392,Z713,Z713⟩,⟨(R u91 Z1391 91),Z5527,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2161,Z6614,Z2161,Z2161⟩,⟨(R u57 Z2956 57),Z7388,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2979 121),Z7401,(R u1 Z9 1)⟩,⟨Z718,(R Z4410 u60 60),Z718,Z718⟩,⟨(R u32 Z1406 32),Z5534,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2207,Z6638,Z2207,Z2207⟩⟩,⟨⟨(R u68 Z174 68),Z3380,Z7520,(R u68 Z174 68)⟩,⟨Z899,Z4913,Z899,Z899⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5731 u63 63),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u48 Z2405 48),Z6875,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R u68 Z373 68),Z3635,Z7738,(R u68 Z373 68)⟩,⟨Z1098,(R Z5078 u106 106),Z1098,Z1098⟩,⟨Z1817,Z6006,Z1817,Z1817⟩,⟨Z2604,Z7010,Z2604,Z2604⟩⟩,⟨⟨(R u68 Z589 68),Z3866,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u120 Z1221 120),(R Z5283 u62 62),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1976,Z6326,Z1976,Z1976⟩,⟨(R u53 Z2760 53),Z7188,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3087,Z7434,(R u65 Z28 65)⟩,⟨Z736,(R Z4542 u60 60),Z736,Z736⟩,⟨Z1473,(R Z5557 u62 62),Z1473,Z1473⟩,⟨Z2237,Z6723,Z2237,Z2237⟩⟩,⟨⟨Z244,Z3428,Z7561,Z244⟩,⟨(R u91 Z948 91),(R Z4951 u63 63),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R (R Z5778 u63 63) u106 106),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2447,Z6910,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z431 65),Z3683,Z7773,(R u65 Z431 65)⟩,⟨Z1120,Z5130,Z1120,Z1120⟩,⟨(R u68 Z1857 68),Z6082,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2648,Z7072,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z633 78),(R Z4110 u60 60),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1299,Z5352,Z1299,Z1299⟩,⟨Z2011,Z6394,Z2011,Z2011⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7235,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩⟩,⟨⟨⟨Z88,(R u121 (R u117 Z3148 117) 121),Z7455,Z88⟩,⟨Z752,(R Z4610 u60 60),Z752,Z752⟩,⟨Z1505,(R (R Z5586 u62 62) u63 63),Z1505,Z1505⟩,⟨Z2295,Z6785,Z2295,Z2295⟩⟩,⟨⟨Z297,Z3498,Z7648,Z297⟩,⟨(R u4 Z990 4),(R Z5000 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1729,(R Z5827 u63 63),Z1729,Z1729⟩,⟨(R u48 Z2465 48),Z6936,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z515,Z3732,Z7812,Z515⟩,⟨Z1155,(R Z5162 u60 60),Z1155,Z1155⟩,⟨(R u117 Z1911 117),Z6154,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2697 120),Z7093,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4184 u62 62),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1330,(R Z5376 u106 106),Z1330,Z1330⟩,⟨(R u48 Z2032 48),Z6470,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u120 Z2907 120) u128 128),Z7283,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3319,Z7480,(R u4 Z158 4)⟩,⟨(R u65 Z843 65),(R Z4688 u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1561 32),(R Z5686 u63 63),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2345,Z6831,Z2345,Z2345⟩⟩,⟨⟨(R u4 Z335 4),Z3563,Z7693,(R u4 Z335 4)⟩,⟨(R u53 Z1039 53),(R Z5028 u63 63),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1782,(R (R (R Z5872 u60 60) u62 62) u63 63),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6972,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z3789,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1178,(R Z5207 u63 63),Z1178,Z1178⟩,⟨Z1950,Z6234,Z1950,Z1950⟩,⟨(R u117 Z2737 117),Z7147,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4304 u60 60),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1376 91),(R Z5406 u62 62),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 Z2125 121),Z6542,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2938 121),Z7340,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z3013 57),Z7407,(R u1 Z14 1)⟩,⟨Z722,(R Z4418 u63 63),Z722,Z722⟩,⟨(R u91 Z1429 91),(R Z5540 u62 62),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2219,Z6658,Z2219,Z2219⟩⟩,⟨⟨(R u1 Z186 1),Z3386,Z7527,(R u1 Z186 1)⟩,⟨Z911,(R Z4920 u63 63),Z911,Z911⟩,⟨(R u32 Z1614 32),(R (R Z5751 u60 60) u63 63),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2412,Z6885,Z2412,Z2412⟩⟩,⟨⟨Z387,Z3644,Z7750,Z387⟩,⟨Z1104,(R Z5086 u62 62),Z1104,Z1104⟩,⟨(R u4 Z1827 4),Z6022,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,Z7022,Z2608,Z2608⟩⟩,⟨⟨Z599,(R Z3967 u62 62),Z599,Z599⟩,⟨(R u57 Z1242 57),(R Z5302 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1986,Z6338,Z1986,Z1986⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7193,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3094,Z7439,(R u65 Z32 65)⟩,⟨Z740,(R Z4550 u63 63),Z740,Z740⟩,⟨Z1478,(R Z5563 u60 60),Z1478,Z1478⟩,⟨Z2241,Z6740,Z2241,Z2241⟩⟩,⟨⟨(R Z253 u14 14),Z3445,Z7591,(R Z253 u14 14)⟩,⟨(R u91 Z961 91),Z4971,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1689 65),(R (R (R Z5788 u62 62) u63 63) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2451 u112 112),Z6914,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨Z456,Z3690,Z7783,Z456⟩,⟨Z1124,(R Z5136 u62 62),Z1124,Z1124⟩,⟨(R u68 Z1863 68),Z6102,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z7077,Z2661,Z2661⟩⟩,⟨⟨Z639,(R Z4118 u63 63),Z639,Z639⟩,⟨Z1310,Z5358,Z1310,Z1310⟩,⟨Z2016,Z6412,Z2016,Z2016⟩,⟨(R u117 Z2844 117),Z7251,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3206 u128 128),Z7459,(R u4 (R u1 Z92 1) 4)⟩,⟨Z756,(R Z4618 u63 63),Z756,Z756⟩,⟨Z1533,(R Z5664 u106 106),Z1533,Z1533⟩,⟨Z2319,Z6790,Z2319,Z2319⟩⟩,⟨⟨Z304,Z3505,Z7656,Z304⟩,⟨(R u68 Z1006 68),Z5006,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1738,(R (R Z5835 u60 60) u62 62),Z1738,Z1738⟩,⟨(R u48 Z2469 48),Z6940,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z520,Z3738,Z7834,Z520⟩,⟨Z1160,(R Z5169 u60 60),Z1160,Z1160⟩,⟨Z1919,Z6174,Z1919,Z1919⟩,⟨(R u120 Z2704 120),Z7122,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4242 u60 60),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1336,Z5382,Z1336,Z1336⟩,⟨Z2060,Z6486,Z2060,Z2060⟩,⟨(R (R u120 Z2911 120) u128 128),Z7293,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3341,Z7489,(R u68 Z162 68)⟩,⟨Z859,(R Z4704 u62 62),Z859,Z859⟩,⟨(R u91 Z1592 91),(R Z5699 u60 60),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u48 Z2349 48),Z6839,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R u4 Z345 4),Z3589,Z7708,(R u4 Z345 4)⟩,⟨(R u117 Z1059 117),(R Z5044 u60 60),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1790,Z5966,Z1790,Z1790⟩,⟨Z2576,Z6982,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z560 4),Z3803,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1184 32),Z5226,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1961,Z6254,Z1961,Z1961⟩,⟨(R u117 Z2741 117),Z7158,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z706,(R Z4312 u63 63),Z706,Z706⟩,⟨(R u91 Z1384 91),(R (R Z5416 u60 60) u63 63),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2145,Z6562,Z2145,Z2145⟩,⟨(R u121 Z2942 121),Z7358,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u91 Z3029 91) 121),Z7418,(R u65 Z20 65)⟩,⟨Z728,(R Z4504 u60 60),Z728,Z728⟩,⟨(R Z1446 u96 96),(R Z5545 u106 106),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2223,Z6674,Z2223,Z2223⟩⟩,⟨⟨(R u65 Z208 65),Z3415,Z7536,(R u65 Z208 65)⟩,⟨Z916,(R Z4935 u62 62),Z916,Z916⟩,⟨(R u32 Z1618 32),(R (R Z5758 u60 60) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2439,Z6899,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z415 65),Z3651,Z7756,(R u65 Z415 65)⟩,⟨Z1110,Z5107,Z1110,Z1110⟩,⟨(R u4 Z1834 4),Z6042,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2613,Z7031,Z2613,Z2613⟩⟩,⟨⟨(R Z620 u14 14),Z4066,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u121 Z1271 121),(R (R Z5312 u62 62) u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2002,Z6358,Z2002,Z2002⟩,⟨(R u117 Z2786 117),Z7198,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3101 u128 128),Z7444,(R u4 (R u1 Z36 1) 4)⟩,⟨Z744,(R (R Z4578 u60 60) u106 106),Z744,Z744⟩,⟨Z1495,(R Z5574 u60 60),Z1495,Z1495⟩,⟨Z2276,Z6756,Z2276,Z2276⟩⟩,⟨⟨(R u78 Z268 78),Z3465,Z7633,(R u78 Z268 78)⟩,⟨(R u4 Z976 4),(R Z4977 u62 62),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),(R Z5804 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6923,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R Z466 u14 14),Z3713,Z7791,(R Z466 u14 14)⟩,⟨Z1128,(R Z5148 u106 106),Z1128,Z1128⟩,⟨(R u53 Z1879 53),Z6122,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,Z7082,Z2669,Z2669⟩⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,⟨Z1316,(R Z5363 u106 106),Z1316,Z1316⟩,⟨Z2023,Z6434,Z2023,Z2023⟩,⟨(R u117 Z2848 117),Z7259,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3256,Z7465,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u48 (R u32 Z777 32) 48),(R Z4642 u62 62),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u78 Z1543 78),(R (R Z5671 u63 63) u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2323,Z6797,Z2323,Z2323⟩⟩,⟨⟨Z322,Z3531,Z7665,Z322⟩,⟨(R u68 Z1013 68),(R Z5013 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1761,(R Z5855 u62 62),Z1761,Z1761⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6947,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨(R u91 Z529 91),Z3758,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1165,(R Z5181 u62 62),Z1165,Z1165⟩,⟨Z1931,Z6196,Z1931,Z1931⟩,⟨(R u120 Z2710 120),Z7129,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4252 u63 63),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1340,(R Z5389 u63 63),Z1340,Z1340⟩,⟨(R u120 Z2072 120),Z6500,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2930 121),Z7298,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3355,Z7502,(R u68 Z166 68)⟩,⟨Z879,(R (R Z4726 u60 60) u63 63),Z879,Z879⟩,⟨(R u91 Z1596 91),(R (R Z5707 u62 62) u63 63),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2382,Z6845,Z2382,Z2382⟩⟩,⟨⟨(R u4 Z352 4),Z3595,Z7720,(R u4 Z352 4)⟩,⟨(R u117 Z1067 117),(R Z5050 u63 63),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1802,Z5978,Z1802,Z1802⟩,⟨Z2582,Z6995,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z566 4),Z3823,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1193 32),(R Z5233 u62 62),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1965,Z6298,Z1965,Z1965⟩,⟨(R u117 Z2745 117),Z7173,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z710,(R Z4382 u106 106),Z710,Z710⟩,⟨(R u91 Z1388 91),Z5523,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2154,Z6602,Z2154,Z2154⟩,⟨Z2946,Z7367,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 Z3039 121),Z7426,(R u65 Z24 65)⟩,⟨Z732,(R Z4510 u63 63),Z732,Z732⟩,⟨Z1469,(R (R Z5550 u63 63) u106 106),Z1469,Z1469⟩,⟨Z2228,Z6694,Z2228,Z2228⟩⟩,⟨⟨(R u65 Z218 65),Z3422,Z7543,(R u65 Z218 65)⟩,⟨(R Z938 u27 27),Z4944,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u64 (R u32 Z1622 32) 64),(R (R Z5765 u60 60) u106 106),(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2443,Z6906,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z424 65),Z3675,Z7766,(R u65 Z424 65)⟩,⟨Z1116,(R Z5113 u62 62),Z1116,Z1116⟩,⟨(R u68 Z1848 68),Z6062,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z7053,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z628 78),Z4092,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u121 Z1279 121),Z5334,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2007,Z6374,Z2007,Z2007⟩,⟨(R u53 Z2818 53),Z7222,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u57 (R u53 Z3122 53) 57),Z7449,(R u68 (R u65 Z62 65) 68)⟩,⟨Z748,(R (R Z4586 u63 63) u106 106),Z748,Z748⟩,⟨Z1499,(R Z5579 u62 62),Z1499,Z1499⟩,⟨(R (R Z2291 u106 106) u112 112),Z6780,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩⟩,⟨⟨Z281,Z3488,Z7644,Z281⟩,⟨(R u4 Z984 4),Z4993,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1720,(R (R Z5816 u62 62) u63 63),Z1720,Z1720⟩,⟨(R u48 Z2461 48),Z6929,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u78 Z478 78),Z3721,Z7804,(R u78 Z478 78)⟩,⟨Z1137,(R (R Z5154 u60 60) u106 106),Z1137,Z1137⟩,⟨(R u117 Z1903 117),Z6138,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7088,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4151 u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1325,(R Z5371 u62 62),Z1325,Z1325⟩,⟨Z2027,Z6456,Z2027,Z2027⟩,⟨(R u120 Z2897 120),Z7273,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3260 u128 128),Z7474,(R u4 Z154 4)⟩,⟨(R (R Z809 u96 96) u112 112),Z4674,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1548 u96 96),(R Z5679 u63 63),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2334,Z6801,Z2334,Z2334⟩⟩,⟨⟨Z330,Z3540,Z7682,Z330⟩,⟨Z1023,(R (R Z5020 u63 63) u106 106),Z1023,Z1023⟩,⟨Z1765,(R (R Z5862 u62 62) u63 63),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6964,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u91 Z538 91),Z3775,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1172,(R (R Z5191 u60 60) u63 63),Z1172,Z1172⟩,⟨Z1942,Z6214,Z1942,Z1942⟩,⟨(R u53 Z2725 53),Z7135,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4274 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1372 91),(R Z5395 u62 62),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2089 57),Z6526,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),Z7303,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3373,Z7510,(R u68 Z170 68)⟩,⟨Z888,(R (R Z4732 u62 62) u63 63),Z888,Z888⟩,⟨(R Z1603 u96 96),(R Z5724 u63 63),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6859,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨(R u68 Z366 68),Z3617,Z7733,(R u68 Z366 68)⟩,⟨Z1087,Z5057,Z1087,Z1087⟩,⟨Z1813,Z5994,Z1813,Z1813⟩,⟨Z2599,Z7004,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z581 68),Z3837,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1211,(R Z5257 u63 63),Z1211,Z1211⟩,⟨Z1972,Z6314,Z1972,Z1972⟩,⟨(R u117 Z2750 117),Z7180,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z714,Z4398,Z714,Z714⟩,⟨(R u91 Z1392 91),(R Z5529 u60 60),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2189,Z6618,Z2189,Z2189⟩,⟨(R u121 Z2973 121),Z7389,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2981 121),Z7402,(R u1 Z11 1)⟩,⟨Z719,(R Z4412 u60 60),Z719,Z719⟩,⟨(R (R Z1418 u27 27) u60 60),Z5536,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2210,Z6642,Z2210,Z2210⟩⟩,⟨⟨(R u1 Z176 1),Z3382,Z7523,(R u1 Z176 1)⟩,⟨Z903,Z4915,Z903,Z903⟩,⟨(R u32 Z1611 32),(R Z5740 u60 60),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u48 Z2406 48),Z6876,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R u68 Z377 68),Z3637,Z7743,(R u68 Z377 68)⟩,⟨Z1100,Z5080,Z1100,Z1100⟩,⟨Z1818,Z6010,Z1818,Z1818⟩,⟨Z2605,Z7011,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z590 68),Z3868,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u120 Z1224 120),(R Z5289 u60 60),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1977,Z6330,Z1977,Z1977⟩,⟨(R u53 Z2763 53),Z7190,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3088,Z7436,(R u65 Z29 65)⟩,⟨Z737,(R Z4544 u60 60),Z737,Z737⟩,⟨Z1474,(R Z5558 u63 63),Z1474,Z1474⟩,⟨Z2238,Z6726,Z2238,Z2238⟩⟩,⟨⟨(R Z249 u14 14),Z3430,Z7568,(R Z249 u14 14)⟩,⟨(R u91 Z952 91),Z4967,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u32 Z1627 32),(R (R Z5781 u62 62) u106 106),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2448 u112 112),Z6911,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨Z436,Z3684,Z7774,Z436⟩,⟨Z1121,Z5132,Z1121,Z1121⟩,⟨(R u68 Z1859 68),Z6086,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2649,Z7073,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z634 78),(R Z4112 u60 60),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1300,(R Z5353 u106 106),Z1300,Z1300⟩,⟨Z2012,Z6402,Z2012,Z2012⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7238,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u121 (R u117 Z3149 117) 121),Z7456,(R u4 (R u1 Z89 1) 4)⟩,⟨Z753,(R Z4612 u60 60),Z753,Z753⟩,⟨(R u32 Z1511 32),(R Z5660 u60 60),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2299,Z6787,Z2299,Z2299⟩⟩,⟨⟨Z301,Z3500,Z7649,Z301⟩,⟨(R u68 Z999 68),(R Z5001 u63 63),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1734,(R Z5829 u60 60),Z1734,Z1734⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6937,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R Z517 u27 27),Z3733,Z7813,(R Z517 u27 27)⟩,⟨Z1156,(R Z5164 u63 63),Z1156,Z1156⟩,⟨(R u117 Z1913 117),Z6162,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2698 120),Z7102,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4186 u63 63),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1331,(R (R Z5379 u60 60) u106 106),Z1331,Z1331⟩,⟨Z2034,Z6474,Z2034,Z2034⟩,⟨(R u120 Z2908 120),Z7284,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3321,Z7481,(R u68 Z159 68)⟩,⟨(R u65 Z845 65),(R Z4690 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1567,(R Z5695 u60 60),Z1567,Z1567⟩,⟨Z2346,Z6833,Z2346,Z2346⟩⟩,⟨⟨(R u4 Z339 4),Z3566,Z7694,(R u4 Z339 4)⟩,⟨(R u117 Z1053 117),Z5030,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1787,Z5954,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6974,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z3793,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1179,Z5223,Z1179,Z1179⟩,⟨Z1951,Z6246,Z1951,Z1951⟩,⟨(R u117 Z2738 117),Z7148,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4306 u62 62),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1377 91),(R Z5407 u63 63),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u121 Z2126 121),Z6544,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2939 121),Z7353,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z3026 121),Z7411,(R u1 Z15 1)⟩,⟨Z723,(R Z4420 u63 63),Z723,Z723⟩,⟨(R u91 Z1430 91),(R Z5541 u63 63),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2220,Z6664,Z2220,Z2220⟩⟩,⟨⟨(R u65 Z202 65),Z3390,Z7531,(R u65 Z202 65)⟩,⟨Z913,Z4925,Z913,Z913⟩,⟨(R u64 (R u32 Z1615 32) 64),(R (R Z5752 u62 62) u63 63),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2414,Z6886,Z2414,Z2414⟩⟩,⟨⟨(R u1 Z389 1),Z3645,Z7751,(R u1 Z389 1)⟩,⟨Z1105,(R Z5087 u63 63),Z1105,Z1105⟩,⟨(R u4 Z1828 4),Z6030,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2609,Z7023,Z2609,Z2609⟩⟩,⟨⟨Z615,Z4050,Z615,Z615⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5305 u62 62),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1995,Z6340,Z1995,Z1995⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7194,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3098,Z7440,(R u65 Z33 65)⟩,⟨Z741,(R Z4552 u63 63),Z741,Z741⟩,⟨Z1484,(R Z5564 u62 62),Z1484,Z1484⟩,⟨Z2242,Z6745,Z2242,Z2242⟩⟩,⟨⟨(R Z254 u14 14),Z3446,Z7594,(R Z254 u14 14)⟩,⟨Z966,Z4973,Z966,Z966⟩,⟨(R u65 Z1692 65),Z5790,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u112 112),Z6917,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R Z461 u14 14),Z3707,Z7784,(R Z461 u14 14)⟩,⟨Z1125,(R Z5137 u63 63),Z1125,Z1125⟩,⟨(R u68 Z1864 68),Z6110,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,Z7078,Z2662,Z2662⟩⟩,⟨⟨Z641,(R Z4120 u63 63),Z641,Z641⟩,⟨Z1311,(R Z5360 u60 60),Z1311,Z1311⟩,⟨Z2018,Z6418,Z2018,Z2018⟩,⟨(R u117 Z2845 117),Z7252,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3207 u128 128),Z7462,(R u68 (R u65 Z115 65) 68)⟩,⟨Z757,(R Z4620 u63 63),Z757,Z757⟩,⟨(R u78 Z1534 78),(R Z5666 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2320,Z6791,Z2320,Z2320⟩⟩,⟨⟨Z306,Z3506,Z7660,Z306⟩,⟨(R u68 Z1008 68),(R Z5009 u60 60),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1744,(R (R Z5836 u60 60) u63 63),Z1744,Z1744⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6941,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R u91 Z522 91),Z3739,Z7837,(R u91 Z522 91)⟩,⟨Z1161,(R Z5170 u62 62),Z1161,Z1161⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨Z2706,Z7123,Z2706,Z2706⟩⟩,⟨⟨(R u78 Z691 78),(R Z4246 u62 62),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1337,Z5384,Z1337,Z1337⟩,⟨(R u120 Z2062 120),Z6494,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2918 57),Z7295,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3351,Z7492,(R u68 Z163 68)⟩,⟨Z864,(R Z4708 u63 63),Z864,Z864⟩,⟨Z1593,(R Z5701 u63 63),Z1593,Z1593⟩,⟨(R u48 Z2350 48),Z6840,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3591,Z7710,(R u4 Z346 4)⟩,⟨(R u117 Z1062 117),(R Z5045 u62 62),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1796,Z5970,Z1796,Z1796⟩,⟨Z2579,Z6984,Z2579,Z2579⟩⟩,⟨⟨(R u4 Z561 4),Z3806,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1185,Z5227,Z1185,Z1185⟩,⟨Z1962,Z6262,Z1962,Z1962⟩,⟨(R u117 Z2742 117),Z7159,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z707,Z4374,Z707,Z707⟩,⟨(R u91 Z1385 91),(R (R Z5417 u62 62) u63 63),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2147,Z6564,Z2147,Z2147⟩,⟨(R u121 Z2943 121),Z7359,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3036 121),Z7423,(R u65 Z21 65)⟩,⟨Z729,(R Z4506 u62 62),Z729,Z729⟩,⟨Z1447,(R Z5546 u106 106),Z1447,Z1447⟩,⟨Z2224,Z6678,Z2224,Z2224⟩⟩,⟨⟨(R u65 Z212 65),Z3417,Z7539,(R u65 Z212 65)⟩,⟨Z917,(R Z4936 u63 63),Z917,Z917⟩,⟨(R u64 (R u32 Z1619 32) 64),(R (R Z5759 u62 62) u106 106),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2440,Z6901,Z2440,Z2440⟩⟩,⟨⟨(R u65 Z418 65),Z3671,Z7759,(R u65 Z418 65)⟩,⟨Z1113,Z5109,Z1113,Z1113⟩,⟨(R u4 Z1836 4),Z6044,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2622,Z7037,Z2622,Z2622⟩⟩,⟨⟨(R Z621 u14 14),Z4076,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5328,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2003,Z6362,Z2003,Z2003⟩,⟨(R u117 Z2787 117),Z7199,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3102,Z7445,(R u4 (R u1 Z37 1) 4)⟩,⟨Z745,(R (R Z4580 u60 60) u106 106),Z745,Z745⟩,⟨Z1496,(R Z5575 u62 62),Z1496,Z1496⟩,⟨Z2278,Z6761,Z2278,Z2278⟩⟩,⟨⟨(R u78 Z269 78),Z3467,Z7639,(R u78 Z269 78)⟩,⟨(R u4 Z978 4),(R Z4978 u63 63),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1703 65),(R Z5806 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u48 Z2458 48),Z6924,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u78 Z467 78),Z3716,Z7794,(R u78 Z467 78)⟩,⟨Z1129,(R Z5149 u106 106),Z1129,Z1129⟩,⟨(R u53 Z1885 53),Z6126,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2670,Z7085,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z679 78),Z4142,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1317,Z5365,Z1317,Z1317⟩,⟨Z2024,Z6442,Z2024,Z2024⟩,⟨(R u120 Z2891 120),Z7261,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3257,Z7466,(R u4 Z150 4)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4644 u62 62),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1544,Z5672,Z1544,Z1544⟩,⟨Z2325,Z6798,Z2325,Z2325⟩⟩,⟨⟨Z327,Z3536,Z7669,Z327⟩,⟨(R u68 Z1015 68),(R Z5015 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1762 u106 106),(R Z5856 u63 63),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6950,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u91 Z531 91),Z3761,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1166,(R Z5182 u63 63),Z1166,Z1166⟩,⟨Z1935,Z6202,Z1935,Z1935⟩,⟨Z2716,Z7131,Z2716,Z2716⟩⟩,⟨⟨(R u78 Z695 78),Z4258,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1368 91),Z5391,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2078 u112 112),Z6502,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2931 121),Z7299,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3357,Z7504,(R u68 Z167 68)⟩,⟨Z882,(R (R Z4727 u60 60) u63 63),Z882,Z882⟩,⟨(R u91 Z1597 91),(R (R Z5714 u60 60) u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u78 Z2383 78),Z6848,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u4 Z353 4),Z3596,Z7723,(R u4 Z353 4)⟩,⟨(R u117 Z1069 117),(R (R Z5054 u60 60) u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1803,Z5982,Z1803,Z1803⟩,⟨Z2584,Z6996,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z574 68),Z3830,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1196 32),(R Z5234 u63 63),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1966,Z6302,Z1966,Z1966⟩,⟨(R u117 Z2747 117),Z7176,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z711,(R Z4384 u106 106),Z711,Z711⟩,⟨(R u91 Z1389 91),Z5524,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2157,Z6606,Z2157,Z2157⟩,⟨(R u57 Z2954 57),Z7383,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 (R u91 Z3040 91) 121),Z7429,(R u65 Z25 65)⟩,⟨Z733,(R Z4511 u63 63),Z733,Z733⟩,⟨Z1470,Z5551,Z1470,Z1470⟩,⟨Z2232,Z6716,Z2232,Z2232⟩⟩,⟨⟨(R u65 Z219 65),Z3424,Z7544,(R u65 Z219 65)⟩,⟨Z940,Z4946,Z940,Z940⟩,⟨(R u32 Z1623 32),(R (R Z5766 u62 62) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2444,Z6907,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z427 65),Z3677,Z7770,(R u65 Z427 65)⟩,⟨Z1117,(R Z5114 u63 63),Z1117,Z1117⟩,⟨(R u68 Z1851 68),Z6070,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2639,Z7068,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z629 78),Z4098,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u121 Z1280 121),(R Z5337 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2008,Z6378,Z2008,Z2008⟩,⟨(R u53 Z2819 53),Z7227,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u57 (R u53 Z3123 53) 57),Z7450,(R u68 (R u65 Z63 65) 68)⟩,⟨Z749,(R (R Z4588 u63 63) u106 106),Z749,Z749⟩,⟨Z1500,(R Z5580 u63 63),Z1500,Z1500⟩,⟨(R Z2292 u106 106),Z6781,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨Z289,Z3489,Z7645,Z289⟩,⟨(R u4 Z986 4),Z4994,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1723,Z5823,Z1723,Z1723⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6932,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R Z490 u106 106),Z3725,Z7805,(R Z490 u106 106)⟩,⟨Z1146,(R (R Z5155 u62 62) u106 106),Z1146,Z1146⟩,⟨(R u117 Z1905 117),Z6139,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2693 120),Z7089,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u78 Z683 78),Z4158,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1326,(R Z5372 u63 63),Z1326,Z1326⟩,⟨Z2028,Z6460,Z2028,Z2028⟩,⟨(R u120 Z2901 120),Z7278,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3261 u128 128),Z7475,(R u4 Z155 4)⟩,⟨(R u1 Z814 1),Z4676,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1553,Z5681,Z1553,Z1553⟩,⟨Z2336,Z6804,Z2336,Z2336⟩⟩,⟨⟨Z332,Z3542,Z7689,Z332⟩,⟨(R u53 Z1027 53),Z5021,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1771,(R (R Z5866 u60 60) u62 62),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6966,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z541,Z3778,Z541,Z541⟩,⟨Z1174,(R (R Z5192 u62 62) u63 63),Z1174,Z1174⟩,⟨Z1945,Z6218,Z1945,Z1945⟩,⟨(R u53 Z2732 53),Z7137,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4276 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1373 91),(R Z5396 u63 63),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2095 57),Z6534,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z7304,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3375,Z7514,(R u68 Z171 68)⟩,⟨Z892,Z4904,Z892,Z892⟩,⟨(R u32 Z1607 32),Z5726,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2401,Z6860,Z2401,Z2401⟩⟩,⟨⟨(R u68 Z367 68),Z3620,Z7735,(R u68 Z367 68)⟩,⟨Z1088,(R Z5071 u62 62),Z1088,Z1088⟩,⟨Z1814,Z5998,Z1814,Z1814⟩,⟨Z2600,Z7005,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z583 68),Z3840,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u120 Z1212 120),(R Z5266 u62 62),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z1973,Z6316,Z1973,Z1973⟩,⟨(R u117 Z2751 117),Z7182,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z715,Z4400,Z715,Z715⟩,⟨(R u91 Z1393 91),(R Z5530 u62 62),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2194,Z6622,Z2194,Z2194⟩,⟨(R u121 Z2974 121),Z7392,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z2998 u106 106),Z7403,(R u1 Z12 1)⟩,⟨Z720,(R Z4414 u62 62),Z720,Z720⟩,⟨(R u91 Z1423 91),Z5537,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2216,Z6646,Z2216,Z2216⟩⟩,⟨⟨(R u1 Z180 1),Z3384,Z7525,(R u1 Z180 1)⟩,⟨Z905,(R Z4918 u60 60),Z905,Z905⟩,⟨(R u32 Z1612 32),(R Z5742 u63 63),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u48 Z2408 48),Z6878,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R u68 Z378 68),Z3641,Z7744,(R u68 Z378 68)⟩,⟨Z1101,Z5082,Z1101,Z1101⟩,⟨(R u4 Z1822 4),Z6014,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2606,Z7012,Z2606,Z2606⟩⟩,⟨⟨(R u68 Z592 68),Z3875,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1229 u96 96),(R Z5290 u62 62),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1982,Z6334,Z1982,Z1982⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7191,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3092,Z7437,(R u65 Z30 65)⟩,⟨Z738,(R Z4546 u62 62),Z738,Z738⟩,⟨Z1475,Z5560,Z1475,Z1475⟩,⟨Z2239,Z6728,Z2239,Z2239⟩⟩,⟨⟨(R Z250 u14 14),Z3441,Z7570,(R Z250 u14 14)⟩,⟨(R u91 Z954 91),Z4968,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u1 Z1663 1),(R (R (R Z5786 u60 60) u62 62) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2449 u112 112),Z6912,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z440,Z3686,Z7777,Z440⟩,⟨Z1122,Z5133,Z1122,Z1122⟩,⟨(R u68 Z1860 68),Z6090,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2658,Z7074,Z2658,Z2658⟩⟩,⟨⟨(R u78 Z635 78),(R Z4114 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1302,Z5354,Z1302,Z1302⟩,⟨Z2013,Z6406,Z2013,Z2013⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7245,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3204,Z7457,(R u4 (R u1 Z90 1) 4)⟩,⟨Z754,(R Z4614 u62 62),Z754,Z754⟩,⟨Z1531,(R Z5662 u63 63),Z1531,Z1531⟩,⟨Z2316,Z6788,Z2316,Z2316⟩⟩,⟨⟨Z302,Z3501,Z7650,Z302⟩,⟨(R u68 Z1002 68),(R Z5002 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1735,(R Z5830 u62 62),Z1735,Z1735⟩,⟨(R u48 Z2467 48),Z6938,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z518 u27 27),Z3735,Z7819,(R Z518 u27 27)⟩,⟨Z1157,Z5166,Z1157,Z1157⟩,⟨(R u117 Z1914 117),Z6163,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2699 120),Z7108,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4188 u63 63),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1334,(R (R Z5380 u62 62) u106 106),Z1334,Z1334⟩,⟨(R Z2053 u56 56),Z6478,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u120 Z2909 120) u128 128),Z7285,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3337,Z7483,(R u68 Z160 68)⟩,⟨(R u65 Z849 65),(R Z4692 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1590 91),(R Z5696 u62 62),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2347,Z6835,Z2347,Z2347⟩⟩,⟨⟨(R u4 Z340 4),Z3568,Z7697,(R u4 Z340 4)⟩,⟨(R u117 Z1056 117),(R Z5034 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1788,Z5958,Z1788,Z1788⟩,⟨Z2560,Z6978,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z555 4),Z3799,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1181,Z5224,Z1181,Z1181⟩,⟨Z1952,Z6248,Z1952,Z1952⟩,⟨(R u117 Z2739 117),Z7150,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4308 u62 62),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1378 91),(R Z5409 u60 60),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2128 121),Z6550,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2940 121),Z7356,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z3027 121),Z7412,(R u1 Z17 1)⟩,⟨Z724,Z4480,Z724,Z724⟩,⟨Z1435,(R Z5542 u106 106),Z1435,Z1435⟩,⟨Z2221,Z6666,Z2221,Z2221⟩⟩,⟨⟨(R u65 Z206 65),Z3412,Z7533,(R u65 Z206 65)⟩,⟨Z914,(R Z4927 u106 106),Z914,Z914⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5753 u106 106),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2416,Z6887,Z2416,Z2416⟩⟩,⟨⟨(R u1 Z392 1),Z3647,Z7754,(R u1 Z392 1)⟩,⟨Z1107,Z5103,Z1107,Z1107⟩,⟨(R u4 Z1831 4),Z6034,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2610,Z7027,Z2610,Z2610⟩⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,⟨(R u121 Z1268 121),(R (R Z5310 u60 60) u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1998,Z6342,Z1998,Z1998⟩,⟨(R u117 Z2784 117),Z7196,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3099 u128 128),Z7441,(R u65 Z34 65)⟩,⟨Z742,(R Z4556 u106 106),Z742,Z742⟩,⟨Z1485,(R Z5565 u63 63),Z1485,Z1485⟩,⟨(R u48 Z2243 48),Z6746,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩,⟨⟨(R u78 Z262 78),Z3462,Z7597,(R u78 Z262 78)⟩,⟨Z970,Z4974,Z970,Z970⟩,⟨(R u65 Z1694 65),(R Z5793 u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2453,Z6920,Z2453,Z2453⟩⟩,⟨⟨(R Z462 u14 14),Z3710,Z7785,(R Z462 u14 14)⟩,⟨Z1126,(R Z5145 u60 60),Z1126,Z1126⟩,⟨Z1871,Z6114,Z1871,Z1871⟩,⟨Z2665,Z7079,Z2665,Z2665⟩⟩,⟨⟨Z644,Z4122,Z644,Z644⟩,⟨Z1313,(R Z5361 u62 62),Z1313,Z1313⟩,⟨Z2021,Z6422,Z2021,Z2021⟩,⟨(R u117 Z2846 117),Z7253,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3208 u128 128),Z7463,(R u68 (R u65 Z116 65) 68)⟩,⟨Z758,(R Z4638 u60 60),Z758,Z758⟩,⟨Z1535,(R (R Z5669 u60 60) u106 106),Z1535,Z1535⟩,⟨Z2321,Z6793,Z2321,Z2321⟩⟩,⟨⟨Z307,Z3527,Z7661,Z307⟩,⟨(R u68 Z1010 68),(R Z5010 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1750,(R (R Z5837 u62 62) u63 63),Z1750,Z1750⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6942,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z523,Z3741,Z7843,Z523⟩,⟨Z1163,(R Z5171 u63 63),Z1163,Z1163⟩,⟨Z1925,Z6186,Z1925,Z1925⟩,⟨Z2707,Z7124,Z2707,Z2707⟩⟩,⟨⟨(R u78 Z692 78),(R Z4248 u62 62),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1338,(R Z5387 u60 60),Z1338,Z1338⟩,⟨(R u120 Z2066 120),Z6496,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2928 57),Z7296,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3352,Z7493,(R u68 Z164 68)⟩,⟨Z869,(R (R Z4722 u60 60) u62 62),Z869,Z869⟩,⟨Z1594,(R (R Z5705 u60 60) u62 62),Z1594,Z1594⟩,⟨Z2353,Z6842,Z2353,Z2353⟩⟩,⟨⟨(R u4 Z347 4),Z3593,Z7718,(R u4 Z347 4)⟩,⟨(R u117 Z1064 117),(R Z5046 u63 63),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1797,Z5974,Z1797,Z1797⟩,⟨Z2580,Z6989,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z563 4),Z3808,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1187 32),Z5229,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1963,Z6278,Z1963,Z1963⟩,⟨(R u117 Z2743 117),Z7164,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z708,Z4376,Z708,Z708⟩,⟨(R u91 Z1386 91),Z5521,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2149,Z6570,Z2149,Z2149⟩,⟨(R u121 Z2944 121),Z7365,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3037 121),Z7424,(R u65 Z22 65)⟩,⟨Z730,(R Z4508 u62 62),Z730,Z730⟩,⟨Z1450,(R (R Z5548 u60 60) u106 106),Z1450,Z1450⟩,⟨Z2225,Z6682,Z2225,Z2225⟩⟩,⟨⟨(R u65 Z213 65),Z3418,Z7541,(R u65 Z213 65)⟩,⟨Z924,Z4940,Z924,Z924⟩,⟨(R u32 Z1620 32),(R (R Z5760 u63 63) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2441,Z6902,Z2441,Z2441⟩⟩,⟨⟨(R u65 Z421 65),Z3672,Z7760,(R u65 Z421 65)⟩,⟨Z1114,Z5110,Z1114,Z1114⟩,⟨(R u4 Z1837 4),Z6046,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2623,Z7038,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z626 78),Z4080,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5330 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2004,Z6364,Z2004,Z2004⟩,⟨(R u117 Z2788 117),Z7207,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3103 u128 128),Z7447,(R u4 (R u1 Z38 1) 4)⟩,⟨Z746,(R (R Z4582 u62 62) u106 106),Z746,Z746⟩,⟨Z1497,(R Z5576 u63 63),Z1497,Z1497⟩,⟨(R (R Z2289 u106 106) u112 112),Z6771,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3477,Z7640,(R u78 Z274 78)⟩,⟨(R u4 Z980 4),Z4991,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1706,(R (R Z5814 u60 60) u62 62),Z1706,Z1706⟩,⟨(R u48 Z2459 48),Z6926,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z469,Z3718,Z7799,Z469⟩,⟨Z1134,(R Z5151 u106 106),Z1134,Z1134⟩,⟨(R u53 Z1891 53),Z6130,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2688 u56 56) u60 60),Z7086,(R (R Z2688 u56 56) u60 60),(R (R Z2688 u56 56) u60 60)⟩⟩,⟨⟨(R u78 Z680 78),Z4148,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1319,Z5367,Z1319,Z1319⟩,⟨Z2025,Z6450,Z2025,Z2025⟩,⟨(R u120 Z2892 120),Z7262,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3258 u128 128),Z7469,(R u4 Z152 4)⟩,⟨(R u78 Z785 78),(R Z4646 u63 63),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u78 Z1545 78),(R Z5677 u60 60),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2328,Z6799,Z2328,Z2328⟩⟩,⟨⟨Z328,Z3538,Z7671,Z328⟩,⟨(R u68 Z1016 68),(R (R Z5018 u60 60) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1763 u106 106),(R (R Z5860 u60 60) u62 62),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u48 Z2476 48),Z6951,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨Z532,Z3762,Z532,Z532⟩,⟨Z1167,(R Z5184 u60 60),Z1167,Z1167⟩,⟨Z1937,Z6206,Z1937,Z1937⟩,⟨(R u53 Z2723 53),Z7132,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 Z696 78),Z4266,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1369 91),Z5392,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2083,Z6518,Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z7301,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3359,Z7505,(R u68 Z168 68)⟩,⟨Z885,(R (R Z4728 u60 60) u63 63),Z885,Z885⟩,⟨(R u91 Z1598 91),(R (R Z5715 u62 62) u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u78 Z2384 78),Z6852,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u68 Z361 68),Z3613,Z7724,(R u68 Z361 68)⟩,⟨Z1070,(R (R Z5055 u60 60) u63 63),Z1070,Z1070⟩,⟨Z1805,Z5986,Z1805,Z1805⟩,⟨Z2585,Z6997,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z577 68),Z3833,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1205 u56 56),(R Z5248 u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1968,Z6306,Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z7178,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z712,Z4390,Z712,Z712⟩,⟨(R u91 Z1390 91),Z5526,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2159,Z6610,Z2159,Z2159⟩,⟨(R u57 Z2955 57),Z7385,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 (R u91 Z3041 91) 121),Z7430,(R u65 Z26 65)⟩,⟨Z734,(R Z4512 u63 63),Z734,Z734⟩,⟨Z1471,Z5554,Z1471,Z1471⟩,⟨Z2233,Z6717,Z2233,Z2233⟩⟩,⟨⟨Z225,Z3425,Z7557,Z225⟩,⟨(R Z941 u27 27),(R Z4949 u60 60),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u64 (R u32 Z1624 32) 64),(R (R Z5767 u63 63) u106 106),(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2445,Z6908,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z428 65),Z3680,Z7771,(R u65 Z428 65)⟩,⟨Z1118,Z5127,Z1118,Z1118⟩,⟨(R u68 Z1853 68),Z6074,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2645,Z7070,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z631 78),Z4100,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1288,(R Z5338 u62 62),Z1288,Z1288⟩,⟨Z2009,Z6382,Z2009,Z2009⟩,⟨(R u53 Z2822 53),Z7228,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u121 (R u117 Z3136 117) 121),Z7453,(R u68 (R u65 Z64 65) 68)⟩,⟨Z750,Z4600,Z750,Z750⟩,⟨(R u32 Z1501 32),(R (R Z5584 u60 60) u62 62),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2293 u112 112),Z6782,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨Z290,Z3493,Z7646,Z290⟩,⟨(R u4 Z987 4),Z4996,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1724,(R Z5825 u60 60),Z1724,Z1724⟩,⟨(R u48 Z2463 48),Z6934,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z493,Z3726,Z7808,Z493⟩,⟨Z1151,(R (R Z5156 u63 63) u106 106),Z1151,Z1151⟩,⟨(R u117 Z1907 117),Z6142,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2694,Z7090,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z684 78),Z4166,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1328,(R Z5373 u106 106),Z1328,Z1328⟩,⟨Z2029,Z6462,Z2029,Z2029⟩,⟨(R u120 Z2904 120),Z7279,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3263,Z7476,(R u4 Z156 4)⟩,⟨Z833,(R Z4684 u60 60),Z833,Z833⟩,⟨(R u32 Z1555 32),(R Z5684 u60 60),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2342,Z6818,Z2342,Z2342⟩⟩,⟨⟨Z333,Z3543,Z7691,Z333⟩,⟨(R u53 Z1032 53),(R Z5026 u60 60),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1773,(R (R Z5867 u60 60) u63 63),Z1773,Z1773⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6967,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z546,Z3780,Z546,Z546⟩,⟨Z1175,(R Z5205 u60 60),Z1175,Z1175⟩,⟨Z1948,Z6222,Z1948,Z1948⟩,⟨(R u53 Z2735 53),Z7143,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z700 78),Z4282,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1374 91),Z5403,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u121 Z2121 121),Z6538,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2936 121),Z7315,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3376,Z7516,(R u68 Z172 68)⟩,⟨Z895,Z4909,Z895,Z895⟩,⟨(R u32 Z1608 32),(R Z5729 u60 60),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u48 Z2402 48),Z6869,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R u68 Z371 68),Z3632,Z7736,(R u68 Z371 68)⟩,⟨Z1090,(R Z5072 u63 63),Z1090,Z1090⟩,⟨Z1815,Z5999,Z1815,Z1815⟩,⟨Z2601,Z7006,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z586 68),Z3854,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u120 Z1215 120),(R (R Z5275 u62 62) u106 106),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1974,Z6318,Z1974,Z1974⟩,⟨(R u117 Z2752 117),Z7184,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z716,Z4402,Z716,Z716⟩,⟨Z1394,(R Z5531 u63 63),Z1394,Z1394⟩,⟨Z2196,Z6630,Z2196,Z2196⟩,⟨(R u121 Z2976 121),Z7399,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39337 ok39337)
