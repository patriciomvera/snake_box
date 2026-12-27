import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s22817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131950455947292) (lf 155653) (lf 155653)) (node (lf 56628003266595) (lf 8486466144289054965814) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436416069) (lf 792711605648752654) (lf 5436416069) (lf 5436416069)) (lf 7449927759)) (node (node (lf 1155085) (lf 1080977169327194190) (lf 1155085) (lf 1155085)) (node (lf 105015240155303) (lf 9371927891819419615318) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071970524325265550) (lf 8117288053041151606810) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 139105000063196)) (node (node (lf 118208171548823) (lf 1135019264605519900) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282290327) (lf 1130494776270176282) (lf 12282290327) (lf 12282290327)) (node (lf 1794139) (lf 990900775981645894) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 34636831121435) (lf 9297996777246626889772) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705583) (lf 124807858077766) (lf 69823216705583) (lf 69823216705583)) (lf 13208400242012121219142) (lf 3391835))) (node (node (node (lf 1597603) (lf 1134993976442454046) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 8855364999165921312826) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 6936669407425293664276) (lf 13893214411) (lf 13893214411)) (lf 7583965233)) (node (node (lf 81605370723237347941498886) (lf 1135032459349426276) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703087) (lf 9372081016405773746266) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 747685505382268960) (lf 16174948557) (lf 16174948557)) (lf 211114689265776)) (node (node (lf 10268893333) (lf 1080990361923141660) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 1130507970812559392) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 68725718605853) (lf 3424567)) (node (node (lf 52231030431767) (lf 9372026947921477763116) (lf 52231030431767) (lf 52231030431767)) (node (lf 860289795624386718) (lf 5903651734897633214476) (lf 860289795624386718) (lf 860289795624386718)) (lf 892971) (lf 3506535))) (node (node (node (lf 1237127) (lf 837765197128482862) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 9372080998813587701818) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 6936768486617095995412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 679987)) (node (node (lf 5435957261) (lf 1144046255808168048) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 846753702403866636) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 7231916401692590342182) (lf 14698569875) (lf 14698569875)) (lf 3244301)) (node (node (lf 120407194820747) (lf 9371765731446508404766) (lf 120407194820747) (lf 120407194820747)) (node (lf 8389107765) (lf 1022420481317765168) (lf 8389107765) (lf 8389107765)) (lf 52232909873183) (lf 3178821)) (node (node (lf 855771900802154638) (lf 8855419035764380090414) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14161584323) (lf 6936723446222775697420) (lf 14161584323) (lf 14161584323)) (lf 1859787) (lf 3252619))) (node (node (node (lf 1646745) (lf 1135007170716205110) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 8855401038958056620110) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 6936768487716607623190) (lf 52232238784527) (lf 52232238784527)) (lf 7986798647)) (node (node (lf 14161240211) (lf 1080959575597105180) (lf 14161240211) (lf 14161240211)) (node (lf 12685058213) (lf 846758100450377748) (lf 12685058213) (lf 12685058213)) (node (lf 52232641470535) (lf 855787289602146364) (lf 52232641470535) (lf 52232641470535)) (lf 3326231)) (node (node (lf 51129237069837) (lf 8855464062964560855070) (lf 51129237069837) (lf 51129237069837)) (node (lf 138551150149804) (lf 103360737509436) (lf 138551150149804) (lf 138551150149804)) (lf 811075) (lf 3457359)) (node (node (lf 55528894341157) (lf 8855419039062914973748) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834057990211) (lf 8117243010447808053262) (lf 47834057990211) (lf 47834057990211)) (lf 7315497005) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 139647037456412) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 8855419040162426601526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 855762000834707470) (lf 14027399367) (lf 14027399367)) (lf 7449731119)) (node (node (lf 81000833945388945089052676) (lf 1144027564110495822) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 9298194958719975735382) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843434569) (lf 8117414153830718210074) (lf 62127843434569) (lf 62127843434569)) (lf 2089087)) (node (node (lf 118209782210711) (lf 1080977167783411740) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482905) (lf 1130506870898262042) (lf 1482905) (lf 1482905)) (lf 104576584816600607743361050) (lf 3457325)) (node (node (lf 52229017165847) (lf 9371873825534146887724) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823216672799) (lf 138003474006108) (lf 69823216672799) (lf 69823216672799)) (lf 1071983720075411622) (lf 3539291))) (node (node (node (lf 172037) (lf 783720902088310828) (lf 172037) (lf 172037)) (node (lf 3959808043) (lf 9298122885732774887482) (lf 3959808043) (lf 3959808043)) (node (lf 13893198019) (lf 6125039689778361270292) (lf 13893198019) (lf 13893198019)) (lf 16175177905)) (node (node (lf 113811198828687) (lf 1080990363332509798) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879694508) (lf 9372081021903331885156) (lf 11879694508) (lf 11879694508)) (node (lf 6107619411) (lf 8117414157129253093408) (lf 6107619411) (lf 6107619411)) (lf 3416479)) (node (node (lf 1253525) (lf 1144046255204073500) (lf 1253525) (lf 1253525)) (node (lf 4094124085) (lf 137999447474208) (lf 4094124085) (lf 4094124085)) (lf 16980353243) (lf 3391803)) (node (node (lf 88521357615255) (lf 9297978763947629002798) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019320927797406) (lf 693631314737446924) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 811051) (lf 3441003))) (node (node (node (lf 335877) (lf 1135002772535476270) (lf 335877) (lf 335877)) (node (lf 59926403915789) (lf 9371873843126332932172) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 846758100114833428) (lf 121510062301325) (lf 121510062301325)) (lf 2056371)) (node (node (lf 1204243) (lf 981871586225405980) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1022425976460066828) (lf 12282388627) (lf 12282388627)) (node (lf 14832672917) (lf 936839987864404006) (lf 14832672917) (lf 14832672917)) (lf 3211535)) (node (node (lf 981871590588432522) (lf 8043699237328807100446) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 33538661785629) (lf 124806381633584) (lf 33538661785629) (lf 33538661785629)) (lf 69825364418591) (lf 3293509)) (node (node (lf 2214846481) (lf 8855473078959908634670) (lf 2214846481) (lf 2214846481)) (node (lf 8338874188302428700867) (lf 8117360102938608271372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1663147) (lf 3375485))) (node (node (node (lf 1812045835) (lf 1135009369605242938) (lf 1812045835) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 9298140911126400680014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 7305757412386998288406) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1040507)) (node (node (lf 10182836929063844724740) (lf 1080962874132037660) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846776247694688404) (lf 124804502634516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 118211661586583) (lf 882809986475393086) (lf 118211661586583) (lf 118211661586583)) (lf 3522845)) (node (node (lf 51129505521685) (lf 9298194927933650157598) (lf 51129505521685) (lf 51129505521685)) (node (lf 4228341791) (lf 103360737558588) (lf 4228341791) (lf 4228341791)) (lf 1859779) (lf 3244369)) (node (node (lf 125905692565667) (lf 9371972909123995729972) (lf 125905692565667) (lf 125905692565667)) (node (lf 118211393167559) (lf 7010456380421731205134) (lf 118211393167559) (lf 118211393167559)) (lf 16175177901) (lf 139647037456389)))) (node (node (node (node (lf 1138823) (lf 783713205641134110) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 9371972910223507357750) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712329) (lf 891790797451083790) (lf 1712329) (lf 1712329)) (lf 16175194287)) (node (node (lf 918828891447050372) (lf 1135024762902249558) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 9372081014206750490710) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540220432) (lf 936833391197290522) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 140204511707326)) (node (node (lf 7896026205551489900678) (lf 1080981565829988380) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 94905178124558541550665754) (lf 137999044821018) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1126020867820241098) (lf 3457327)) (node (node (lf 17044242358287) (lf 8412697176895033917484) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866551) (lf 5903624713299868942348) (lf 140200551866551) (lf 140200551866551)) (lf 1892553) (lf 3375461))) (node (node (node (lf 1220741) (lf 837764097616855084) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 9371927876426256826426) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 8117288049742616723476) (lf 14698504331) (lf 14698504331)) (lf 974965)) (node (node (lf 927837191354310790) (lf 1144040758250029158) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16107577516) (lf 9372081028500401651824) (lf 16107577516) (lf 16107577516)) (node (lf 1761491) (lf 855771896439357472) (lf 1761491) (lf 1761491)) (lf 3383707)) (node (node (lf 50029859676187) (lf 9297933719155262193694) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064504365) (lf 1022424878559035428) (lf 33539064504365) (lf 33539064504365)) (lf 1810637) (lf 3522875)) (node (node (lf 105014166282391) (lf 9298077843139431333934) (lf 105014166282391) (lf 105014166282391)) (node (lf 499761) (lf 6936696424625011425292) (lf 499761) (lf 499761)) (lf 1941731) (lf 3457393))) (node (node (node (lf 598041) (lf 1080962875541815348) (lf 598041) (lf 598041)) (node (lf 90673421238059478307602444) (lf 9298140910026889052236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 7010456384819777716246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 137454121795762)) (node (node (lf 10134659219) (lf 783720896249823260) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 1022405085873045518) (lf 29140480991253) (lf 29140480991253)) (node (lf 14765555860) (lf 7674692308155511570480) (lf 14765555860) (lf 14765555860)) (lf 3195157)) (node (node (lf 18143888236565) (lf 9298086841542593069086) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399665325) (lf 882808887701962812) (lf 103916399665325) (lf 103916399665325)) (lf 1802448) (lf 3227975)) (node (node (lf 10805821592) (lf 9372080992216517935150) (lf 10805821592) (lf 10805821592)) (node (lf 11953940561512800755716) (lf 855760900920426508) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 8389533805) (lf 3473789))) (node (node (node (lf 11476770955) (lf 1026932874152804428) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 8855473096552094679118) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 8117423158830949711894) (lf 131405666967695) (lf 131405666967695)) (lf 2089211)) (node (node (lf 1237015) (lf 1135007169977434140) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 855766399216762902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430027926) (lf 104459913592894) (lf 14430027926) (lf 14430027926)) (lf 3522847)) (node (node (lf 33537050976269) (lf 9372080983420424912926) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 138001460740158) (lf 8523341879) (lf 8523341879)) (lf 13134604257418382426180) (lf 3473751)) (node (node (lf 1026919682161262724) (lf 9372080995515052818484) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486430125394151096454) (lf 7010483402019495477262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484301) (lf 95666437472284)))) (node (node (node (node (lf 1335435) (lf 963857190736281630) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 9298239977124063477814) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6107537483) (lf 990869989656068110) (lf 6107537483) (lf 6107537483)) (lf 17114718415)) (node (node (lf 43432789811215) (lf 1135026961925505114) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959233624260750) (lf 9298194960918998990938) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595533) (lf 7010501426313609642016) (lf 132505178595533) (lf 132505178595533)) (lf 8523849841)) (node (node (lf 5972893719) (lf 1135026961187029020) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 846764697520144416) (lf 105016045559963) (lf 105016045559963)) (lf 1126020317460381850) (lf 3424565)) (node (node (lf 52228882915343) (lf 9298185928430976794668) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015642808479) (lf 666609716973174796) (lf 105015642808479) (lf 105015642808479)) (lf 131956832239816) (lf 3359079))) (node (node (node (lf 188423) (lf 1135001673023848492) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 9298194943326812946490) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 6494001592850987663380) (lf 51132727140421) (lf 51132727140421)) (lf 974947)) (node (node (lf 3288473615) (lf 1135039056553410672) (lf 3288473615) (lf 3288473615)) (node (lf 3959873587) (lf 1022401787203895308) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 6936768495413189017636) (lf 14698602707) (lf 14698602707)) (lf 3260681)) (node (node (lf 85232590957988797898440714) (lf 9371729702649489375262) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860077) (lf 1022424878693253158) (lf 68723570860077) (lf 68723570860077)) (lf 52232909938767) (lf 3440961)) (node (node (lf 105014032031887) (lf 9371873826633658515502) (lf 105014032031887) (lf 105014032031887)) (node (lf 4765294659) (lf 6493992581253686394892) (lf 4765294659) (lf 4765294659)) (lf 1958115) (lf 3391859))) (node (node (node (lf 1253511) (lf 1144013270459334708) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 9298194953222417596492) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 7010483406417541988374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523800679)) (node (node (lf 10403111059) (lf 1135001672419213340) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 1022424877082640398) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 7305793455477668479024) (lf 52232775721031) (lf 52232775721031)) (lf 3162391)) (node (node (lf 15944730714125) (lf 9371909846634584522782) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916332548268) (lf 1130512370738184252) (lf 103916332548268) (lf 103916332548268)) (lf 1704096) (lf 3457357)) (node (node (lf 12013854883) (lf 9298086853637220974644) (lf 12013854883) (lf 12013854883)) (node (lf 15369609413) (lf 5903633721598635327502) (lf 15369609413) (lf 15369609413)) (lf 7315693645) (lf 3383707))) (node (node (node (lf 13624270987) (lf 1144026464464650316) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122137102) (lf 9372026966613175435342) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 936862535504150670) (lf 6125039693076896153626) (lf 936862535504150670) (lf 936862535504150670)) (lf 8389566557)) (node (node (lf 84022336846697872777953286) (lf 1144016568389681180) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292339) (lf 124804636803094) (lf 12819292339) (lf 12819292339)) (node (lf 189121973370904) (lf 936856480941473860) (lf 189121973370904) (lf 189121973370904)) (lf 3195173)) (node (node (lf 85837127663780156267462668) (lf 8855247897879028072492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638576148527) (lf 1022438074846249028) (lf 34638576148527) (lf 34638576148527)) (lf 15906676901) (lf 3227993)) (node (node (lf 30239724216359) (lf 9298077847537477845046) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 7674584203072756809742) (lf 1646665) (lf 1646665)) (lf 8523751535) (lf 113258623778844))))) (node (node (node (node (node (lf 155659) (lf 138547391594524) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 8855401025763917086774) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 792711606051405838) (lf 5973286981) (lf 5973286981)) (lf 7449927727)) (node (node (lf 42333143932939) (lf 1135020364721520718) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 9298185951520720978006) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 720660609083113498) (lf 1712209) (lf 1712209)) (lf 139105000063164)) (node (node (lf 118209782161559) (lf 1144026463994478620) (lf 118209782161559) (lf 118209782161559)) (node (lf 855784546461073558) (lf 1022413882771505178) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961290) (lf 990906273539784784) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375405)) (node (node (lf 52229017165851) (lf 9298077842039919706156) (lf 52229017165851) (lf 52229017165851)) (node (lf 69823216705567) (lf 124808529117264) (lf 69823216705567) (lf 69823216705567)) (lf 13208400242012121219110) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 1134993976576671774) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9298086856935755857978) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 8117261028144852451348) (lf 13758980291) (lf 13758980291)) (lf 13577312605488510795824)) (node (node (lf 81605370723245044590043142) (lf 1135032459483644004) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583703085) (lf 9371981942711529554020) (lf 7583703085) (lf 7583703085)) (node (lf 16174948553) (lf 6936768493214165762080) (lf 16174948553) (lf 16174948553)) (lf 3162371)) (node (node (lf 10805780631) (lf 1135033558256893980) (lf 10805780631) (lf 10805780631)) (node (lf 9224218816401005428890) (lf 1022424878290599968) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 68725718491165) (lf 3473719)) (node (node (lf 52231030431759) (lf 9372080991117006307372) (lf 52231030431759) (lf 52231030431759)) (node (lf 1144019321196298414) (lf 6493947545257412608012) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 909387) (lf 3539303))) (node (node (node (lf 1368199) (lf 918829990421299246) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 7896134317226884448332) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 7010555462912068419604) (lf 114912724082829) (lf 114912724082829)) (lf 111830139851395718072385586)) (node (node (lf 3288604689) (lf 1144052852743716988) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1022420478901846028) (lf 12148170899) (lf 12148170899)) (node (lf 14832787653) (lf 792724800190939174) (lf 14832787653) (lf 14832787653)) (lf 3260685)) (node (node (lf 120409073901723) (lf 8855274911780210950174) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 1130506872374657072) (lf 4094009373) (lf 4094009373)) (lf 69825364451359) (lf 3195205)) (node (node (lf 855771350710796430) (lf 9298140893534214635566) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624729795) (lf 7231871351402665394188) (lf 13624729795) (lf 13624729795)) (lf 1859755) (lf 3449251))) (node (node (node (lf 109961364422788) (lf 1144014369836744758) (lf 109961364422788) (lf 109961364422788)) (node (lf 8707709976289488486564) (lf 9298122896727891165262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 43435743043599) (lf 7305703369191469744150) (lf 43435743043599) (lf 43435743043599)) (lf 7986667575)) (node (node (lf 1220629) (lf 1135002771930857500) (lf 1220629) (lf 1220629)) (node (lf 12685058197) (lf 1022421578950361108) (lf 12685058197) (lf 12685058197)) (node (lf 52232641372183) (lf 891816086218522684) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 51131384569883) (lf 9298185920734395400222) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564735) (lf 138001326473276) (lf 1564735) (lf 1564735)) (lf 811043) (lf 3490127)) (node (node (lf 88253503491431971867082756) (lf 9298140896832749518900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 56630687948871) (lf 675618015739559950) (lf 56630687948871) (lf 56630687948871)) (lf 16175177957) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 774706006252159006) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 9298140897932261146678) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646791) (lf 7305793436785970806798) (lf 1646791) (lf 1646791)) (lf 16175194343)) (node (node (lf 112711552835723) (lf 1135024762163740677) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015105904783) (lf 9371981935014948159574) (lf 105015105904783) (lf 105015105904783)) (node (lf 62127843434513) (lf 855768597904474138) (lf 62127843434513) (lf 62127843434513)) (lf 8523604031)) (node (node (lf 6715326495144419672198) (lf 1135020364117164060) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12215287960) (lf 1130507970409906202) (lf 12215287960) (lf 12215287960)) (lf 104576584825607806998102042) (lf 3359023)) (node (node (lf 34636831121423) (lf 8412679162496524402732) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216607263) (lf 5903597691702104670220) (lf 69823216607263) (lf 69823216607263)) (lf 16175128805) (lf 3244383))) (node (node (node (lf 303109) (lf 810742499852582956) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 9371909862027747311674) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 6493974571253223391252) (lf 14698537163) (lf 14698537163)) (lf 132507057660081)) (node (node (lf 783713206178758790) (lf 1135033558861054054) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131953275027628) (lf 9298240003512342544486) (lf 131953275027628) (lf 131953275027628)) (node (lf 5839151171) (lf 846764697184600096) (lf 5839151171) (lf 5839151171)) (lf 3482023)) (node (node (lf 1319065) (lf 1144052852273938460) (lf 1319065) (lf 1319065)) (node (lf 4094124077) (lf 846766896543399972) (lf 4094124077) (lf 4094124077)) (lf 14832853197) (lf 3440955)) (node (node (lf 88521357615247) (lf 9371765740242601426990) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228358193) (lf 6051252709085342334988) (lf 4228358193) (lf 4228358193)) (lf 614443) (lf 3457387))) (node (node (node (lf 598021) (lf 1135002772669693998) (lf 598021) (lf 598021)) (node (lf 90671650296583557193433100) (lf 8855401037858544992332) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323533) (lf 7231979442191768993812) (lf 130306155323533) (lf 130306155323533)) (lf 1859795)) (node (node (lf 1543675923) (lf 1080950779503951900) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 124803965714444) (lf 12550824099) (lf 12550824099)) (node (lf 14765670596) (lf 7010609521500759752752) (lf 14765670596) (lf 14765670596)) (lf 3244303)) (node (node (lf 981886983952621714) (lf 9298077834343338311710) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570810925) (lf 138000521216048) (lf 68723570810925) (lf 68723570810925)) (lf 69825364353055) (lf 3342661)) (node (node (lf 2214830105) (lf 9298194936729743179822) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 7010609501709550452748) (lf 1613893) (lf 1613893)) (lf 9224444023323630321834) (lf 3391869))) (node (node (node (lf 1812062219) (lf 1135009369739460666) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 9371927887421373104206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 846759199626461206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1007707)) (node (node (lf 12147925139) (lf 1135006070465789980) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 1022408384944848918) (lf 1499191) (lf 1499191)) (node (lf 14430126278) (lf 882809986878046270) (lf 14430126278) (lf 14430126278)) (lf 3408159)) (node (node (lf 33537319477261) (lf 9371981904228622581790) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341883) (lf 1022424880303865918) (lf 8523341883) (lf 8523341883)) (lf 1859747) (lf 3342673)) (node (node (lf 125906229502117) (lf 9371981916323250487348) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007486173379) (lf 693632414249074702) (lf 127007486173379) (lf 127007486173379)) (lf 16980484325) (lf 86870344319004)))) (node (node (node (node (lf 1204359) (lf 819742002525945886) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 8855473083357955145782) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 8117459183229922230286) (lf 1663051) (lf 1663051)) (lf 17114718439)) (node (node (lf 112161729912964) (lf 1144031962022789206) (lf 112161729912964) (lf 112161729912964)) (node (lf 8781442908838841073806) (lf 9298185953719744233562) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12396716465226540187664) (lf 84668704292890) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 17114808510)) (node (node (lf 7896026205551422750854) (lf 1135024762163740700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558541550600218) (lf 1022407286104293408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1126020867820241050) (lf 3211569)) (node (node (lf 34636696870935) (lf 9371927868729675431980) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911243935) (lf 6493920523659648335884) (lf 105015911243935) (lf 105015911243935)) (lf 1974501) (lf 3424613))) (node (node (node (lf 1351813) (lf 918828890909671468) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 9298185936127558189114) (lf 11745452195) (lf 11745452195)) (node (lf 8043708269824413548682) (lf 720657310548230164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 958563)) (node (node (lf 7600842271574514024582) (lf 1135039055815114757) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466419) (lf 138001326563388) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 891800693458386976) (lf 1794259) (lf 1794259)) (lf 3178761)) (node (node (lf 50029725442059) (lf 9371720695450234617886) (lf 50029725442059) (lf 50029725442059)) (node (lf 33539064504349) (lf 846767996055027750) (lf 33539064504349) (lf 33539064504349)) (lf 2072797) (lf 3350935)) (node (node (lf 105014166282383) (lf 8043708253324154880046) (lf 105014166282383) (lf 105014166282383)) (node (lf 499745) (lf 8117288045344570212364) (lf 499745) (lf 499745)) (lf 2056429) (lf 3482023))) (node (node (node (lf 598057) (lf 1135006071070359604) (lf 598057) (lf 598057)) (node (lf 103915728511147) (lf 9371927886321861476428) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707800064226900869260) (lf 693636812295585814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8389566565)) (node (node (lf 10403094675) (lf 810742494416699420) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 846754801915494414) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 846773492874969136) (lf 1761367) (lf 1761367)) (lf 3227925)) (node (node (lf 18143888236557) (lf 9371873817837565493278) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021045) (lf 1022424880169648188) (lf 139100906021045) (lf 139100906021045)) (lf 14765654176) (lf 3260743)) (node (node (lf 2617548835) (lf 9297978767246163886132) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 855760901323079692) (lf 13758931139) (lf 13758931139)) (lf 7584194637) (lf 3506557))) (node (node (node (lf 13624254603) (lf 1080976069681348684) (lf 13624254603) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 9298194954321929224270) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 113813078204559) (lf 855766398881218582) (lf 113813078204559) (lf 113813078204559)) (lf 2056411)) (node (node (lf 47830836387863) (lf 1144014369366392860) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503578646) (lf 1022424877619511318) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118211594469526) (lf 990896377935134782) (lf 118211594469526) (lf 118211594469526)) (lf 3211553)) (node (node (lf 51129237020685) (lf 8412499018511429255212) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228243487) (lf 1022425980218163268) (lf 4228243487) (lf 4228243487)) (lf 13134604257418382426148) (lf 3490135)) (node (node (lf 1026919682631049348) (lf 8855274924974350483510) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 7305631307199385174030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484269) (lf 95666571690012)))) (node (node (node (node (lf 1597579) (lf 981871589245796382) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 9372026953419035902006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107553867) (lf 5903633724897170210836) (lf 6107553867) (lf 6107553867)) (lf 17114718383)) (node (node (lf 43433863667727) (lf 1144034161046044762) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 9371981937213971415130) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 6494001599448057430048) (lf 14027448521) (lf 14027448521)) (lf 1040509)) (node (node (lf 2214797333) (lf 1144034160575987740) (lf 2214797333) (lf 2214797333)) (node (lf 105015911211163) (lf 1022420480244023328) (lf 105015911211163) (lf 105015911211163)) (lf 1810525) (lf 3473717)) (node (node (lf 52231030431771) (lf 9371972904725949218860) (lf 52231030431771) (lf 52231030431771)) (node (lf 140200551833775) (lf 5903633720499123699724) (lf 140200551833775) (lf 140200551833775)) (lf 909421) (lf 3408231))) (node (node (node (lf 319495) (lf 1135001673158066220) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 9371981919621785370682) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 6936723450620822208532) (lf 44535388872717) (lf 44535388872717)) (lf 974931)) (node (node (lf 5435957263) (lf 1144046255204073477) (lf 5435957263) (lf 5435957263)) (node (lf 3691405331) (lf 1022405085738827788) (lf 3691405331) (lf 3691405331)) (node (lf 14430134467) (lf 7010609514903689986084) (lf 14430134467) (lf 14430134467)) (lf 3293449)) (node (node (lf 102815008776339) (lf 9371756724247253647390) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860061) (lf 1022425978204897318) (lf 68723570860061) (lf 68723570860061)) (lf 69825364451415) (lf 3522881)) (node (node (lf 105014031999119) (lf 8855401021365870575662) (lf 105014031999119) (lf 105014031999119)) (node (lf 97322144410151951708749891) (lf 6936714439023520940044) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 2056431) (lf 3424627))) (node (node (node (lf 1646727) (lf 1080963975053443126) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 9298239989218691383372) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 8117288050842128351254) (lf 1695823) (lf 1695823)) (lf 8523800663)) (node (node (lf 12013723795) (lf 1144008871808172060) (lf 12013723795) (lf 12013723795)) (node (lf 12148170917) (lf 1022425976594284558) (lf 12148170917) (lf 12148170917)) (node (lf 52232775720983) (lf 7674728336952530599984) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 33537051025429) (lf 8855419026968287068190) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135011022429913260) (lf 936852083230507068) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 14765654176) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 9371873829932193398836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 6493929531958414721038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693613) (lf 3408255))) (node (node (node (lf 11476885643) (lf 1144026464598868044) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 9372081009808703979598) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 6493974574551758274586) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389566525)) (node (node (lf 84023517438318590189256710) (lf 927853678659469340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388631) (lf 124804636852246) (lf 12282388631) (lf 12282388631)) (node (lf 1549287205854838808) (lf 936857580050448454) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3162407)) (node (node (lf 1302559) (lf 8412535047308448284716) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 124807723860036) (lf 34638576148511) (lf 34638576148511)) (lf 15369543845) (lf 3277145)) (node (node (lf 56628003282983) (lf 8855364996966898057270) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528773) (lf 6936768483318561112078) (lf 4899528773) (lf 4899528773)) (lf 7584211023) (lf 113258757996572))))) (node (node (node (node (node (lf 548883) (lf 138547525812252) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 9298122883533751631926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973352521) (lf 846754801579950094) (lf 5973352521) (lf 5973352521)) (lf 8523735119)) (node (node (lf 42334217805837) (lf 1135020364855738446) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 9371972927815693402198) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434573) (lf 6936768489915630878746) (lf 62127843434573) (lf 62127843434573)) (lf 139104999932092)) (node (node (lf 100615985488019) (lf 963883575726948380) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499317) (lf 846761398985261082) (lf 1499317) (lf 1499317)) (lf 104576584825608357357961242) (lf 3391789)) (node (node (lf 18144022421519) (lf 8412643133699505373228) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638307647519) (lf 124808529166416) (lf 34638307647519) (lf 34638307647519)) (lf 108203214782563297027211302) (lf 3473755))) (node (node (node (lf 1089541) (lf 1144001175697211422) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 9371873833230728282170) (lf 3154485291) (lf 3154485291)) (node (lf 14698520779) (lf 693635712783958036) (lf 14698520779) (lf 14698520779)) (lf 16175194321)) (node (node (lf 96217938911371) (lf 1144039658604183652) (lf 96217938911371) (lf 96217938911371)) (node (lf 91882494582086001678942224) (lf 9298240002412830916708) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360118984) (lf 8117360113933724549152) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3195139)) (node (node (lf 1253527) (lf 1144040757645852700) (lf 1253527) (lf 1253527)) (node (lf 9224227823600260169882) (lf 882793496149786656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1810651) (lf 3522871)) (node (node (lf 86441664369572614550798358) (lf 8043600166933097791534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1144019321196298398) (lf 6936669403027247153164) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 909355) (lf 3359083))) (node (node (node (lf 1630343) (lf 1026916381478387758) (lf 1630343) (lf 1630343)) (node (lf 33538393350157) (lf 8043708269816829296716) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 8117360107336654782484) (lf 121510062301381) (lf 121510062301381)) (lf 2056419)) (node (node (lf 5436088337) (lf 1144052852877934716) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 1022421578413490188) (lf 12550856883) (lf 12550856883)) (node (lf 14832787605) (lf 846767995719483430) (lf 14832787605) (lf 14832787605)) (lf 3326221)) (node (node (lf 120409073868939) (lf 9297996769550045495326) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107757) (lf 1130507971886301232) (lf 8389107757) (lf 8389107757)) (lf 69825364418639) (lf 3227973)) (node (node (lf 1318945) (lf 9371927869829187059758) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 6936768482219049484300) (lf 14161600707) (lf 14161600707)) (lf 2056395) (lf 3187075))) (node (node (node (lf 1138699) (lf 1144014369970962486) (lf 1138699) (lf 1138699)) (node (lf 8707655931444491223180) (lf 9371909873022863589454) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 792716003695263766) (lf 52232104501263) (lf 52232104501263)) (lf 2056315)) (node (node (lf 83417800140907063963435012) (lf 1144009971319816220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148056213) (lf 1022424877485293588) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215151174) (lf 891816086621175868) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375389)) (node (node (lf 18143888187405) (lf 9371972897029367824414) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341815) (lf 990895278759051324) (lf 4228341815) (lf 4228341815)) (lf 1876195) (lf 3178833)) (node (node (lf 88255274414891845003001860) (lf 9371927873127721943092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98530627489893313900199942) (lf 5903651735997144842254) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980517101) (lf 3244417)))) (node (node (node (node (lf 1335429) (lf 774706006386376734) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 9371927874227233570870) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 7674728318260832927758) (lf 14027399365) (lf 14027399365)) (lf 17114734831)) (node (node (lf 94567463469188) (lf 1135024762768031830) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015105872015) (lf 9298239994716249522262) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226540220488) (lf 882790195668746266) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 115457101795695841518534718)) (node (node (lf 7895918115861830975622) (lf 1144027563506122780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 1022424877887946778) (lf 1531963) (lf 1531963)) (lf 121510733439131) (lf 3408175)) (node (node (lf 52229017165839) (lf 9298122878036193493036) (lf 52229017165839) (lf 52229017165839)) (node (lf 105015911309487) (lf 7674485122781442850828) (lf 105015911309487) (lf 105015911309487)) (lf 1892581) (lf 3318163))) (node (node (node (lf 565253) (lf 810742499986800684) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 8855419042361449857082) (lf 11611234467) (lf 11611234467)) (node (lf 13893197963) (lf 6936696429023057936404) (lf 13893197963) (lf 13893197963)) (lf 16174948529)) (node (node (lf 927828394254614662) (lf 1135033558995271782) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131953275027628) (lf 9372026979807314968678) (lf 131953275027628) (lf 131953275027628)) (node (lf 6107586627) (lf 7231979448788838760480) (lf 6107586627) (lf 6107586627)) (lf 3514795)) (node (node (lf 1269787) (lf 6420241643651337650206) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 1022420480512458788) (lf 4094124061) (lf 4094124061)) (lf 16980353243) (lf 3473723)) (node (node (lf 105014166282395) (lf 8855274920576303972398) (lf 105014166282395) (lf 105014166282395)) (node (lf 516145) (lf 6125039685380314759180) (lf 516145) (lf 516145)) (lf 109412288176133264657432618) (lf 3285391))) (node (node (node (lf 598033) (lf 1144009971790233646) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651620) (lf 9298122895628379537484) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 855765299369590804) (lf 121509793800333) (lf 121509793800333)) (lf 1859763)) (node (node (lf 1812111379) (lf 1134993975837704220) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1130524462145044492) (lf 12550824083) (lf 12550824083)) (node (lf 14765670548) (lf 7231970450385677025328) (lf 14765670548) (lf 14765670548)) (lf 3260687)) (node (node (lf 981886983952621706) (lf 9371864810638310735902) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723570810909) (lf 855787289937690684) (lf 68723570810909) (lf 68723570810909)) (lf 12913288357382309134366) (lf 3162439)) (node (node (lf 10625473221738958618640) (lf 9298239972726016966702) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11953832472922519257092) (lf 846753702068322316) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1941613) (lf 3416479))) (node (node (node (lf 9597722763) (lf 1144016568860000314) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 9298185947122674466894) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 7305766419586253045782) (lf 114912858300559) (lf 114912858300559)) (lf 1007675)) (node (node (lf 12147957909) (lf 1144013269854748700) (lf 12147957909) (lf 12147957909)) (node (lf 30239992635415) (lf 846759199962005526) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430126230) (lf 891817186132803646) (lf 14430126230) (lf 14430126230)) (lf 3473695)) (node (node (lf 51129505521677) (lf 9298239963929923944478) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228309039) (lf 1130524465500487742) (lf 4228309039) (lf 4228309039)) (lf 1876069) (lf 3408215)) (node (node (lf 810742502000967812) (lf 9298239976024551850036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023109831) (lf 6493974567954688507918) (lf 127008023109831) (lf 127008023109831)) (lf 15906676941) (lf 86870478536732)))) (node (node (node (node (lf 1597575) (lf 918821194462494750) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 9298194941127789690934) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302231115) (lf 891790797853736974) (lf 5302231115) (lf 5302231115)) (lf 16040911055)) (node (node (lf 1171471) (lf 1144031962157006934) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715651726) (lf 9371972930014716657754) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226405969936) (lf 6125057710773940551712) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 140204511707326)) (node (node (lf 1677910037) (lf 1144031961552699420) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 1022413883174158368) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1126020867820175514) (lf 3375413)) (node (node (lf 52228882915351) (lf 8486529189186280128556) (lf 52228882915351) (lf 52228882915351)) (node (lf 140200551866543) (lf 6936642381429482881036) (lf 140200551866543) (lf 140200551866543)) (lf 1876169) (lf 3457381))) (node (node (node (lf 1613957) (lf 1035922481221517356) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 9371972912422530613306) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 6125057704176870785044) (lf 1679437) (lf 1679437)) (lf 958547)) (node (node (lf 1140973581) (lf 1135039056419192944) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 124807858315334) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 936836689732173856) (lf 1728707) (lf 1728707)) (lf 3211529)) (node (node (lf 50031738724379) (lf 8043564129339985739806) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860085) (lf 1022420480646676518) (lf 68723570860085) (lf 68723570860085)) (lf 16980353229) (lf 3375425)) (node (node (lf 87421577519247) (lf 8855364992568851546158) (lf 87421577519247) (lf 87421577519247)) (node (lf 401441) (lf 720652912501719052) (lf 401441) (lf 401441)) (lf 1941707) (lf 3506545))) (node (node (node (lf 79791760605869320014184452) (lf 1135006071204577332) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 9298185946023162839116) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 6493974572352735019030) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8389566517)) (node (node (lf 12013707411) (lf 1026915279751708700) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950764785700) (lf 1022420479036063758) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106587207) (lf 846773493277622320) (lf 48934106587207) (lf 48934106587207)) (lf 3277077)) (node (node (lf 33537319477275) (lf 8855401012569777553438) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021037) (lf 891816086956720188) (lf 139100906021037) (lf 139100906021037)) (lf 1802400) (lf 3375437)) (node (node (lf 3422871587) (lf 9297996781644673400884) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 5903624714399380570126) (lf 125907840311491) (lf 125907840311491)) (lf 7584194605) (lf 3539325))) (node (node (node (lf 10403045515) (lf 1135019265209892940) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 9371981930616901648462) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 7674737329858134196246) (lf 131405532684431) (lf 131405532684431)) (lf 2056379)) (node (node (lf 47830836371475) (lf 1080966172666970140) (lf 47830836371475) (lf 47830836371475)) (node (lf 11437512780695877238806) (lf 1022425977131155478) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 189121973370952) (lf 7674737355146901635140) (lf 189121973370952) (lf 189121973370952)) (lf 3244321)) (node (node (lf 51131384569877) (lf 9297942734051098345516) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341871) (lf 1022431477776384068) (lf 8523341871) (lf 8523341871)) (lf 107598678076771388835266596) (lf 3178841)) (node (node (lf 1368103) (lf 9297996782744185028662) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 8117288046444081840142) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 15906480301) (lf 100064484048924)))) (node (node (node (node (lf 1335443) (lf 1035914784774340638) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 9372080996614564446262) (lf 2751782949) (lf 2751782949)) (node (lf 6107521091) (lf 5903651739295679725588) (lf 6107521091) (lf 6107521091)) (lf 16040714415)) (node (node (lf 81604190059559036492267526) (lf 1144034161180262490) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719405) (lf 9298239996915272777818) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 6936723457217891975200) (lf 16174948559) (lf 16174948559)) (lf 1040497)) (node (node (lf 5972893717) (lf 1135032458745249820) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 1130506871300915232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 68725718605901) (lf 3522869)) (node (node (lf 34636696838159) (lf 9371981911925203976236) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551833759) (lf 7010438364923710062604) (lf 140200551833759) (lf 140200551833759)) (lf 893027) (lf 3424615))) (node (node (node (lf 581639) (lf 1144008872278605868) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 9298239979323086733370) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947140) (lf 7231871355800711905300) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 811091)) (node (node (lf 2214731789) (lf 1144046255673950320) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 792710506875322380) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 855774095462613028) (lf 14430134419) (lf 14430134419)) (lf 3326217)) (node (node (lf 120407194820755) (lf 8855256897381701435422) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094074925) (lf 124805710544934) (lf 4094074925) (lf 4094074925)) (lf 52232909938719) (lf 3547567)) (node (node (lf 720663361889681550) (lf 9298122879135705120814) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13356277955) (lf 7010501415318493364236) (lf 13356277955) (lf 13356277955)) (lf 1958091) (lf 3506547))) (node (node (node (lf 1253509) (lf 1080963975187660854) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 9372026965513663807564) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784583) (lf 720658410059857942) (lf 52232238784583) (lf 52232238784583)) (lf 8523800631)) (node (node (lf 14161207443) (lf 810743593928343580) (lf 14161207443) (lf 14161207443)) (node (lf 12148170901) (lf 1022405086275698708) (lf 12148170901) (lf 12148170901)) (node (lf 65426915254343) (lf 7674737344151785357360) (lf 65426915254343) (lf 65426915254343)) (lf 3227927)) (node (node (lf 51129237069845) (lf 9298140884738121613342) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198964) (lf 1022431477239513148) (lf 138551150198964) (lf 138551150198964)) (lf 827491) (lf 3359055)) (node (node (lf 1351717) (lf 9298122882434240004148) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 6936651389728249266190) (lf 1630279) (lf 1630279)) (lf 8389501005) (lf 3441023))) (node (node (node (lf 13624369291) (lf 963883579015348302) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155307) (lf 8855419057754612645974) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656526) (lf 6936696432321592819738) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 114852565098911132447113276)) (node (node (lf 84023517546404981246148614) (lf 981896874993221660) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819292327) (lf 1130491477735243802) (lf 12819292327) (lf 12819292327)) (node (lf 1549287205854838808) (lf 8117504250012521594950) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3211559)) (node (node (lf 18144022454295) (lf 9371765739143089799212) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705591) (lf 1022431477910601798) (lf 69823216705591) (lf 69823216705591)) (lf 1062975421309026468) (lf 3342681)) (node (node (lf 56628540153895) (lf 9298086854736732602422) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416071) (lf 7010555459613533536270) (lf 5436416071) (lf 5436416071)) (lf 7584210991) (lf 117656804573212))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139646903238684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 9371909859828724056118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 8117423154432903200782) (lf 13490512069) (lf 13490512069)) (lf 8523735087)) (node (node (lf 80999653353768227677749252) (lf 1144027563976278094) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131404458762415) (lf 8855473100950141190230) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523155985) (lf 8117360110635189665818) (lf 44535523155985) (lf 44535523155985)) (lf 1139548160517701820)) (node (node (lf 118209782145171) (lf 981897974504865820) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499289) (lf 1022420479841370138) (lf 1499289) (lf 1499289)) (lf 104576584825608357357895706) (lf 3440941)) (node (node (lf 34636831121431) (lf 9298086849239174463532) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672815) (lf 15234482264) (lf 69823216672815) (lf 69823216672815)) (lf 15503777959) (lf 3490139))) (node (node (node (lf 106501) (lf 1144001175831429150) (lf 106501) (lf 106501)) (node (lf 3959791659) (lf 8855401027962940342330) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 6051252713483388846100) (lf 13758980235) (lf 13758980235)) (lf 16175194289)) (node (node (lf 113810124955787) (lf 1144039658738401380) (lf 113810124955787) (lf 113810124955787)) (node (lf 132503030849709) (lf 9372026978707803340900) (lf 132503030849709) (lf 132503030849709)) (node (lf 1728595) (lf 792721501656055840) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 10805780629) (lf 1135039055815114780) (lf 10805780629) (lf 10805780629)) (node (lf 1548349) (lf 1130524463487221792) (lf 1548349) (lf 1548349)) (lf 14832853197) (lf 3359035)) (node (node (lf 86441664369572614550798350) (lf 8855256906177794457646) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1144019321196232862) (lf 8117261023746805940236) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 811083) (lf 3391851))) (node (node (node (lf 139269) (lf 1080959577006932014) (lf 139269) (lf 139269)) (node (lf 33538124849165) (lf 9298086866831360507980) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 8117414150532183326740) (lf 114912724033677) (lf 114912724033677)) (lf 2056403)) (node (node (lf 5436219409) (lf 927828389891653660) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1022424876948422668) (lf 12282388643) (lf 12282388643)) (node (lf 14161584277) (lf 855775194974240806) (lf 14161584277) (lf 14161584277)) (lf 3162383)) (node (node (lf 837756402512576650) (lf 9371783745845017919518) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389107741) (lf 1022424879364341808) (lf 8389107741) (lf 8389107741)) (lf 52232641437727) (lf 3260741)) (node (node (lf 2214846493) (lf 9371972905825460846638) (lf 2214846493) (lf 2214846493)) (node (lf 14161633475) (lf 7010555458514021908492) (lf 14161633475) (lf 14161633475)) (lf 2056363) (lf 3219847))) (node (node (node (lf 1006739467) (lf 1080966174076698682) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 8855419053356566134862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 792716004097916950) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1024123)) (node (node (lf 10182728842672787832836) (lf 918833285130780700) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103915996881045) (lf 1130524462681915412) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 7674728344649111994430) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3490077)) (node (node (lf 33537319477269) (lf 8855473070163815612446) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341807) (lf 1022438074309378108) (lf 4228341807) (lf 4228341807)) (lf 1892579) (lf 3211601)) (node (node (lf 99517413499043) (lf 9298185932829023305780) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821732469624815622) (lf 6493947546356924235790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175177933) (lf 138547391594503)))) (node (node (node (node (lf 1597573) (lf 783713205506916382) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 9298185933928534933558) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646789) (lf 882783598598979598) (lf 1646789) (lf 1646789)) (lf 16175194319)) (node (node (lf 112159649513604) (lf 1135024762163740679) (lf 112159649513604) (lf 112159649513604)) (node (lf 7010555477762724118670) (lf 9372026971011221946454) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396576851988690042896) (lf 891797394923503642) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114808558)) (node (node (lf 7896026202252887867526) (lf 981902372551442460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 1130524463084568602) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 120410684874907) (lf 3440943)) (node (node (lf 52231030448159) (lf 9371909854331165917228) (lf 52231030448159) (lf 52231030448159)) (node (lf 105015911309471) (lf 5682263784414951669772) (lf 105015911309471) (lf 105015911309471)) (lf 1974503) (lf 3514795))) (node (node (node (lf 1155205) (lf 819749699107340332) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 9298140900131284402234) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 7231844334202947633172) (lf 14698504387) (lf 14698504387)) (lf 1085498367919390896)) (node (node (lf 927837190347636870) (lf 1144040758115811430) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16107577518) (lf 9372081023002843512934) (lf 16107577518) (lf 16107577518)) (node (lf 6107586579) (lf 8117423164328507850784) (lf 6107586579) (lf 6107586579)) (lf 3547567)) (node (node (lf 32437673631771) (lf 8412490003615593103390) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107771) (lf 1130506871569350692) (lf 8389107771) (lf 8389107771)) (lf 139103053766861) (lf 3506491)) (node (node (lf 88521357582479) (lf 9297996778346138517550) (lf 88521357582479) (lf 88521357582479)) (node (lf 516129) (lf 6493974566855176880140) (lf 516129) (lf 516129)) (lf 1958125) (lf 3441009))) (node (node (node (lf 335897) (lf 1144009971924451374) (lf 335897) (lf 335897)) (node (lf 90673421238059478307651596) (lf 9371909871923351961676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 5903651740395191353366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1728691)) (node (node (lf 1812127763) (lf 1144001175226662940) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 124803965763596) (lf 1482805) (lf 1482805)) (node (lf 14094467220) (lf 7305757426680649449520) (lf 14094467220) (lf 14094467220)) (lf 3178773)) (node (node (lf 981886983751221386) (lf 8855364983772758523934) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570745373) (lf 1130507972691607612) (lf 68723570745373) (lf 68723570745373)) (lf 14832771233) (lf 3211591)) (node (node (lf 10805829785) (lf 9372026949020989390894) (lf 10805829785) (lf 10805829785)) (node (lf 11953940559313576148996) (lf 7231979437793722482700) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584194661) (lf 3441021))) (node (node (node (lf 10403029131) (lf 1144016568994218042) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 9371972923417646891086) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 855766398478565398) (lf 114912858267791) (lf 114912858267791)) (lf 2072827)) (node (node (lf 810731505810817156) (lf 1080963973643681820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 1130506870629826582) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211594469526) (lf 936853182406590526) (lf 118211594469526) (lf 118211594469526)) (lf 3490079)) (node (node (lf 51131384602653) (lf 9372026940224896368670) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228309023) (lf 124807321206846) (lf 4228309023) (lf 4228309023)) (lf 64328208785445) (lf 3424599)) (node (node (lf 1026915284114751620) (lf 9372026952319524274228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7896134315035445444742) (lf 6936696425724523053070) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906676909) (lf 94566925828124)))) (node (node (node (node (lf 1204363) (lf 927828393717252126) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 9371981917422762115126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167996995) (lf 8117504219226196017166) (lf 5167996995) (lf 5167996995)) (lf 16040911023)) (node (node (lf 25840603766799) (lf 1135026961791287386) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959783715618958) (lf 8855473103149164445786) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 6936714450018637217824) (lf 14027448525) (lf 14027448525)) (lf 140204511707326)) (node (node (lf 2214797335) (lf 1080983764853276700) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 1130500274231050272) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9224362949183415074970) (lf 3391797)) (node (node (lf 34636696870927) (lf 8855464070661142249516) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866527) (lf 8117234002149041668108) (lf 140200551866527) (lf 140200551866527)) (lf 1974473) (lf 3539301))) (node (node (node (lf 122887) (lf 1080958477495304236) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 8855473085556978401338) (lf 11745452171) (lf 11745452171)) (node (lf 51132458688581) (lf 7010501419716539875348) (lf 51132458688581) (lf 51132458688581)) (lf 958515)) (node (node (lf 2214731791) (lf 1135039055815114759) (lf 2214731791) (lf 2214731791)) (node (lf 3959857203) (lf 1022399588180606988) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 87967239176224) (lf 1728659) (lf 1728659)) (lf 3227913)) (node (node (lf 50031738740763) (lf 8855220868584682405918) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064438813) (lf 1130507971215212582) (lf 33539064438813) (lf 33539064438813)) (lf 16980353229) (lf 3408193)) (node (node (lf 105014032031895) (lf 9298086850338686091310) (lf 105014032031895) (lf 105014032031895)) (node (lf 1441185969645944864) (lf 6125057699778824273932) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 1941675) (lf 3359091))) (node (node (node (lf 1106053) (lf 1144013270325116980) (lf 1106053) (lf 1106053)) (node (lf 103915460059277) (lf 9371972922318135263308) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 6936696430122569564182) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852564533)) (node (node (lf 14161191059) (lf 1080958476085461020) (lf 14161191059) (lf 14161191059)) (node (lf 11363716799950764785684) (lf 1130506870092955662) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48934106587159) (lf 855780692532379696) (lf 48934106587159) (lf 48934106587159)) (lf 3326229)) (node (node (lf 51129505521691) (lf 9298122870339612098590) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100905971885) (lf 1022425979681292348) (lf 139100905971885) (lf 139100905971885)) (lf 14765654176) (lf 3440973)) (node (node (lf 11208532131) (lf 9298077846437966217268) (lf 11208532131) (lf 11208532131)) (node (lf 13758963909) (lf 5682272792713718054926) (lf 13758963909) (lf 13758963909)) (lf 8389501029) (lf 3359103))) (node (node (node (lf 11476787339) (lf 1135019265344110668) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 9298239990318203011150) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416656582) (lf 6051252716781923729434) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2072701)) (node (node (lf 47832447049751) (lf 1135009369000722460) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 1022431474689376278) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549287205854838808) (lf 891820484667686980) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3178789)) (node (node (lf 85837127663781805736280076) (lf 9371729710346070769708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 124807723810884) (lf 8523341855) (lf 8523341855)) (lf 15906676933) (lf 3211609)) (node (node (lf 25841275035683) (lf 8855355989767643299894) (lf 25841275035683) (lf 25841275035683)) (node (lf 8486466157489704943750) (lf 720654012013346830) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584211047) (lf 112159246352412)))) (node (node (node (node (lf 1597587) (lf 1080950781048127518) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 9298077849736501100602) (lf 3288670247) (lf 3288670247)) (node (lf 6107521035) (lf 6493947549655459119124) (lf 6107521035) (lf 6107521035)) (lf 1974385)) (node (node (lf 81605370651179753903570950) (lf 1080989263820882020) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688749) (lf 9372026973210245202010) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432137) (lf 7231871362397781671968) (lf 14027432137) (lf 14027432137)) (lf 1024113)) (node (node (lf 5972959257) (lf 1144039658134208540) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 1022421579755667488) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 51133398229021) (lf 3408183)) (node (node (lf 52228882882575) (lf 9298239971626505338924) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551768223) (lf 675616916227932172) (lf 140200551768223) (lf 140200551768223)) (lf 893003) (lf 3457383))) (node (node (node (lf 1171591) (lf 1144008872412823596) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 9372026955618059157562) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 7674593213570546450452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 811059)) (node (node (lf 3288473613) (lf 1144046255204073479) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 792710508485935116) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 6936768496512700645414) (lf 14698569923) (lf 14698569923)) (lf 3195149)) (node (node (lf 102815008776331) (lf 9297978755151535980574) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094074909) (lf 846773493613166640) (lf 4094074909) (lf 4094074909)) (lf 69825364451407) (lf 3424579)) (node (node (lf 855771900802187406) (lf 9371909855430677545006) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13624713411) (lf 6494001588452941152268) (lf 13624713411) (lf 13624713411)) (lf 1958059) (lf 3539315))) (node (node (node (lf 1646725) (lf 1135007170581987382) (lf 1646725) (lf 1646725)) (node (lf 130304812916909) (lf 9372081008709192351820) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523106831) (lf 6936723451720333836310) (lf 44535523106831) (lf 44535523106831)) (lf 7986798679)) (node (node (lf 12013756563) (lf 1026916379263352860) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 1022413882368851988) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 936845485825196080) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 33537051025421) (lf 9371927861033094037534) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198956) (lf 1130517868296405052) (lf 138551150198956) (lf 138551150198956)) (lf 843875) (lf 3440975)) (node (node (lf 55528894308389) (lf 9371909858729212428340) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 7305586271203111387150) (lf 56630687899719) (lf 56630687899719)) (lf 8389500973) (lf 3473791))) (node (node (node (lf 7453250302387237781643) (lf 1080977169192976462) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 9298140915524447191126) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416623758) (lf 7010483408616565243930) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 139104127525053)) (node (node (lf 118207768879251) (lf 1080976068271767580) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292311) (lf 1022407285701640218) (lf 12819292311) (lf 12819292311)) (node (lf 189121973256216) (lf 936857580453101638) (lf 189121973256216) (lf 189121973256216)) (lf 3227943)) (node (node (lf 18144022454287) (lf 8412553061706957799468) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576082975) (lf 124807858028614) (lf 34638576082975) (lf 34638576082975)) (lf 1892455) (lf 3359067)) (node (node (lf 30239724199971) (lf 9371873831031705026614) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286983) (lf 7674638246268285353998) (lf 5973286983) (lf 5973286983)) (lf 8523735143) (lf 126452897726492))))))
set_option maxRecDepth 524288 in
private def p22817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23140f980630ce22744557867514820c1c70a8a1d07460d9c58e41f38ce2231433a8a410ada0a9c03189a306120cac1ad81f313e2078459749638d1a258c4424b4f8f8e1afa59bcb370a7622440314b379132018a58ec203166d05362c9814c91471a6c458414d8b2e05345b6814d1142228c031414d8b2605324f3cb2107662d3a0a6c14d13ce2a4e095855893cf19d470c8a33061204ac4f3862d06522c745494e198cea19c434d8a350c5a0c2409589e9066a2d0c58ec3b51639385e01c86db01f5053670b85970b2605345b6c67116d9385e33a830906b938560218219042a0c1c0068d6c9c2713fc35cc0550d721dea708c2e306b92e265c486b69abf1de45c4c7c10ed12db634d8acc961f171c2dd8d6d00c62b9e01f8298959b22944538062952719cc549867115521274536853f1695258e3ef8e011bed053633a8a330ce62a4c3388aa9064e199448e8135159a146c0a68a8306d61e1a0a6cae70ce62a4c33a8a33123a04d43388aa9029a0dac585414d8ce62a4c33a8a33123a04d45738671155205344b18543162105363398a930cea28cc48e81350ce62a4c3388aa9162214fc536814d093a06c42ac4ae7959a146c3398a930cea28cc48e81350ce22aa419386650c8e2b9c0a58b6d036e2c3c3c3c65b0a7612a428287870f1e1cbc3f083130b4a1a320a6c64709d9052e0a6801702952db65738b6d0ce62a4c3388aa90b8a16ec5b8853f14da127423e4b6d8ce62a4c3388aa90c8e06d45b8853b161f13b45414ae78cea28cc338836b15512b363398a930cea28cc48e8135114219c45548e1114aa147c5878e13159a2b9c00b814b16da1552593c53f14c52b9e33986490c8a19d46af814f01a62b9c0b28b2716db06b45c4868b16d9384e037808e9c2317142dd8675094218bc22a825d06bd383e1538611052938361898e070a15382e18180d9024a0432704c2cd0596108a703c7310e7a1e2217bc66305ed36463398d909b1f19bc6c7476f8f861dba3b1c78f0ec5381639e87309c071c8c700c7b30f3d36662d68d990e5937fe14e82769bfb19b415c837b061d37ee69c87c89b2b19b41b28d949bf30da4687475d8f921f643ae4d9f8abe367a17bc0f705ed37de1f185809beb0b2c26583d3004537ce2f286829be31f6439a4def893211ea6f6c421089d37ae20780628a2f1094259852b0a2d1b8e3e286e29bd31ae402a46b18d621c0a3d5c7ab0b59379e1c781d09bcb18343474de38c220a426f0c5290d09109e33a864f05960b3421385188d531aa43e54ddf846a172a6eec4230b95376e054847c9bb30f642274dd7896213b26eac64f0999374e33a83950c361a5a6e8c7d90efd373e1f68d088d2b183434a4dcd81b2044a6cbc675058a365a6e5c675058a0e3c18f4dc9896a12dc0114dc78cea0e5c34b4dc58cea0e5c3494dc38bd20d82216c42d0852008a2c2c55f0b0937062b3861507da16226dfc4211b5136f61cd86909b77159c2b582148f4b1ac43d285ac8f4f16b413a87a70f9a1c326dcc67d1b6f16b43e487d90f491ab635687869b6b1f343c04db38862109e21780228847109c21180229a6b34d43c04db1803e05226d7cda30fb936b62b4856b00451d663d987588e7714d439d4dab8baa121420a8085087d36a62fa8d708d5702a411a83930529118e2af87290e5a1aa4355870d0f361eac13d858508c616b26cec6691b39369e2c18da58e1e368e3e1879c9b43089414f82749a27344c2d64d9f87c616126cec22506ea0a746c5c68d1b1609d26cdc5ad0f0a36663d987aa9b2f0e3c18e4d339a661a326cac2b9061d364e11482b9062d364629686809b1f14cc34047558a0610fc3bf87d90ea936363bf87d90f911c463d987109b171c443d987de8d731eb435c4d89877a0fc26c3c03303ae07c26c2c2ff06150236017825d0119360e3688d818f8e1bca6bfc4b90a2535f606b80d50ca135ee15f831c9af31844049808d0bce01cc11b85ca9aef00c409480629aeb075c0f74d73808a0f0c21083ee9ae319d411785ca9adf185421085ca9adb010c0314d6b81a603ba1d0c3a10c360e926b4c0d3025203ba6b3c22b0bea10942e54d65825607426b1c0450816018a6b0c25d0561357e0a3814d01c219cc3284d5d81c212cc0a44d5b85d20c2a6acc5f504c5355e017808c8df31f1c37c4d538086354a6aac04303ae085a6a9c217001a018a10cc04304311d363e2874c9aa3127c0314d4f8e521f343754d4d8cce167c28383110efe18dc35887c90cf9167e33387270e5e1ac435687c90f0e141428386350b3e19f26a5c37f0136069a6a4c6690cba0e243464d478822018a6a2cd450cfa1f2435887270f6e0c3c2d486429a8b16742d08d438c860c3c6a0c7bb0f861caa69fc5250aa9349625985250ce6349269ec61d090134ee09e8141004534e63ec87269a6f06d41814d358d521f6a685cd0b0a3134ce68f83129a6304242764d2f857e0ba2696c36b1a351cee2f886868d5f1abc39d4d2b826e0c5a694c0f70349349e33984b91a4b10ac2884d198ce63462691c1eb1a4315941ec857c9a3f1f6c68ec7cd0e51346e15b830e9a3310ac68bc4b90a3134562d687db1a271f343d34d11858a0b2c10b4d0f8cd604dc18947d78fb21f5a686c343010a05da685c4bf0982008a684c5670c2e08442c44d0787860fda682c3e308cd) (ReplayFast.packedGroup 6 0x1c843f18b1705e61a341ee80f109c613c44464c2f907207844298bcf978600c40198035099e193c1af82e89787002402b823507260a4c2e5846d01592ede316855896db077c41c885f0c222d7c6f283a496c70d8c1b8869111852d7e13e8393073e172c43488c3082619b41138b250bfe3662592c227065636520efc02f00660a9c1158264804b009402b858f001a085442488ab006200bc01981df10a60c1442f8203186a2edc70d8c9483bf0174167830b0b262284424802516b220e432b814d1712077c5924b598cae15742ed829d044a0cf42b9824d0f261f0c3834b25805e00cc132826b1c4608bc193872710d21f6415b8a938e2a0b520efc5931142195c0ef82a8804b163c45588490c06164c450855d029a2e24012885f0cc2080c2c1879b0f3a1e7c3e687c30f661ca438787230ade214c312c6251c4620e43f3c29d16bd1896424802f00660a6c1548275044608a4134835110d115be15a82f0804b164c45080250ade0c1442981e11072077e2ac814d10922e242c988a10aba00bc01986250c5a388c132826b0e5a1cac19387b30f861e7c3dd830510a608bc43482b70cda21245c4858f1156180c0ef86911186138632c8b59162e190c27083dd094e13ac44641df9092077c6f283a68e731c4439641df85f2350c2538650804b05344248b8900ae163c0068215115600d42c988a1001e017c7108e1f004a18bc660860f04de220c1f88cdb08be3362012c84905360aa40ef8305004a195c42941df806200bc01a885f040630f45e18e1b193d009611f855d006200d4182885303be00946178b25195a2d8c70882d105f2230c39c86510cb21f0c2538b6c804b0c1442987e7004a0be432884a71a8620840e38802804b02dc018802f004a00d46738c4b179e33a408d816500ce021c2028a929a870e3c6a1822910d1350e1c7839d10d2230c3368329056e19646a14d419a82190a70fc0570b1e003410a8849115600d42c988a10c5a3304101885f060a214c32b8e1e9983327c1da8cc09c3f21242c988a103c220e40a68b890b2622842ae802f006618b4132826b044608bc19388690cda0adc70f830e9c4305344248b8900ae163c0068215115600d42c988a10aba38ac42f830510a6195c71085589c57080c6d383b5193d369e30186610406369c13c4e29859e389e02e830a9c4305344248b890b1e22ac3018593114218b4710855d1c4620e42ed829d044a15c413b87911c4b1f643854e23805e00cc132826b044608bc19388690cda3654187885f056e0c144294e218aba387e39387d90f2215c42ec84a110e938760f08b2c9c3705944014a9395260152708c2d3076d360615383609adb184411a838d05312e261b183750d2a230a5b1c36307220e6c18288691092214c3368229056e0ca41db830f1a721cd25afc22504e92d663348223045e21a41c0868d056e1f6c68e830e96971e743e1875e829b053401880350c8e133a59bc7b30f292c5e2ff85808d6f1f0435b80548927124c5c4805495af1dd436cc7c50db11996700878483e70494031414d8b2e2c5c0a681f30cca228e2ac887d8256018a332c5bb0ca6175c2c7855d0ce2199432385c5008200fc022847b10fa0c9c2778ad711461804577865f1bee1e643ec87910f9215c433e83cb0a36132a176c6010cc237dc3cd82ed0f731f343dc864295df1a6c44a4ad78ce21a6c444487d8ce219d443e832f0d3621ba43ec6470082011427785c5007e16ec23d8b5f16c62b5c5ac8aef08be137c43e4b17829a07cc2c7856d0b2e18b458b86470082011427780150ce219d434d88a3112a21bc250849d065e0f6c44484cf07c638445ac4b178ca6175c2ae86650c8e018c6bb812b099e13341e5851b0ae21e4c3e187cf0cfa0ec41d98b168dbb073459b86dc963b2c740738b278eee1b463e386d0963b100c27f4a93969e1ad242ac03f008a120235fc0cb01f5171e6c086be83e7165c0f985c710aa279e183806290ab19c433a896314820d9450e45c786c619c432486750082010c462886b06060df443043a3856e0ae44e9428d8f861c820f9c5bb03e618bc2c7814d0b2e2c7442a8059061204ac0948125060e0e8c593821700420a342b6864709320f6c267428d87462c9c33a835b13ce0a3432385c70b760e8c149821700420fc42758a92963b07cc2c7814d0b2e2d2c42ac55d0ce619c433286470b8e16ec33a80631ac635b4020803f1132231443588ad09de0a4c2ff865911222c7429d84a9060a1a3442a87dd056e386632b8e158f862db63dd86428e2f1f3438b4b4b8b8e19d402c83090256049418383a3164e085c0eb835d04c51de63e087788d8f1f143634b458ef22cde3e086f4964f19c432385c70b7619d41498291074a02a42768a93964e2a4c5944b278ce619c45878aa114f614e45484b0f961e2c9c53f4b0f8a7615145344a93876a2d2a1d1c6710cea0e8c5a283b5164107ce0a685970c5a2a4c0f9496386d60dc44fa41f38b1e07cc316855d0ce6199432385c50b762db458780631ac60d8c1428041115a13bc23d85ff0cb22cdc4b1889096db163c0f98b6d060a08640318b1d8ce219d41d188ad109621841ba8b1c96db18b42ae86650c8e17142dd867500c6358c020803f10d622b4425885509de11ec2ff865906ea08a419482b7112222141878df7165f380439641f38ce2)) (q (ReplayFast.packedGroup 6 0x159c6a988af05321984054888707e2159c45786010c9615746fb84eb11251e662e586510826129c28446258f3a201c2c988a50ca6175c18281df107a1844333805d005e017c1b183930c4a0c644128799038e20ac28d867d0f961f3439b83b70536090c2c7862f1576354c5e1482b805e1e4c43c8523010a2eca348c025042a0534415869b1bca077c2c988a50682195433385d70d3621b441e8691056e078411383ad05aa093438dc71b0e131ecc384469190da20f415b81e1044e1a42415ce29042a08d416781df029a30ba3c9c02f006a128422c470b805e00cc19383450f3a09a441542158f2600940a682150e151e7601880331a5d1c2e34d870b0f3a163c2c98de510c6213445288af10da1574301866104060cbc1148d95165e160a385c79d0b1e20c40e28de5006200cc431884d10ae22bc1b682bf0c06080c174832706a220f4112829d04ea0edc6f8870a90631e742c78de510612a4e63d8c2b02b22eba418c057001a084c018802f0066218c4268857115e0afc10182e906a20aa441e8807053a2efc61c816519351e7618287299bca215a10ac2151c51118e30186610406118a390c2291b2910de101856e847b08a468d4215842a1a6c0124215829a37942c988a5086e0b3c0128033029a15742eb82150e420aa41ad858f047a0d2c0f08cb903c20d2c1d68a928e4305346f280250682053421b82150bae19541678667109a21b411482b706ce0c3c39387d90f9219f428d802f006600d41ae880704d2148c2e4879c842b2b1442682150e6a20f210ac057001a1c84394858f042910de0128593029a10dc6f2869b114910de01282cf029a10dc2c78ae306b61a6c15485d70aba00cc11e834b03c2325c1da8cb8847b0034004823d0cce20f44188829106a18341978229056e0d9c30185cb061e104c6cc4ae3958a1a6c5714b1f8c1e12743174ae385520b3c019884d107a0d0414e81e106c232e2562c3910d292a4e6f285d70aba1954333884d10da08a415b830f0e4e1f643c8c7910ae51e66018802f0066201c5d58824886f00940a68799086d1d86254853b0a0910de34a84370b1e1a6c457475d8eba119a313c7b30ec110de1a086950caa189c34d884d10da0d9c21b46278bae199c0178033058a08bc1928265025a1a6c40386270ca235c4253850f0826226c290867d1b1a14223ccc025029a163c3cc869b1bca22ba3ccc363004a05341a0869b0f32379421b47bb8f2a2ec40ac8c7c8f2b05440b28ba4886f175c2ae86550cce00bc01a886d0f2a213411482b7061e104c39387d90f221f242b8867d0a3610dc3cec45710f11e660178033045e2edc132479590da213411482b7061e180c6cc4025804a1e4e32580350062133a39ac1e116b11386018802f15c62b140b28b1e804b164c45084e103be20e430880250b1e22ac02e803300be053439a879310a61e74182885f1aa61eec434836506560d7c65d47939072176c2ae865718960cf42b9885f0f221e546de87930fb21ecc461829b0e4e1e6438d86690cb217fc2c181f515260a4411182351a5a21a2549c38d10d20adc16a473589c2077c41c8611004a163c2c988a100ba017c0a681e110a60c146a9879d0f7620e40f08853060a217c4348b250e4e1f6439a832b06ca071401783b704860d7c5e547bb846a0afc14c8325035635923cec4e103be20e418280250c4a163c45580350b2622842ed86110aba00c40a68b6d0c5e153c268462580ba0e4c0e844e180ae163c006821510920094455859311421574019814d1712189442984e116b220e4713879d0e5221a4194835d19751e762c988a1109215742c788ab029a2e2431288530cae1c84434866d04520adc1948691861e1c9c3ec8a9289c3164c450855d0b1e22ac0a688491712189402e830b0b2622842ae858f115605344248b890c4a214c0f08839177a195c3018057001a0854012802f00661ca44348b630cda08a415b832904ca0c3c2df872d0e561a443d987c311861e7c3dd84e08e530b141178303064a06a46b246259092180c182885f0cc2080c2c1879b0f3a1f343e187290e1e18925dec14d10922e242c788ab0c06164c450855d10a62ef442f86610406160c5e7ce030add2ef62c988a110a6078441c8025005e00cc3908b6306ba09aa5b1c14d10922e24434866d0452214c19482b7061e1c9c3ec8735004a07145afc29b076d1c8602e8de6804b0094308814d0e4230d442f8b5f006200bc019880316c630dc64c816517792d7e2c988a1004a077c41c8721186a217c625885300ba163c02f8d530c2205345af8bcf0c5d2d7e2c988a1004a077c41c8721186a217c62588530bb618442c788ab0aba05345af882116da00c40178033057e0ba418c88031757071c5d58c2702b231da625c5db0aba195c19e82b50ae630f616a87950f661c6a61ac721004a077c30885931142002402b800f029a1e4c14d862f186a0b1411a838d064a172c14a846d015a12840a18432986b20e4019886906560c141ad83b5192d1e4e41c85db0aba0c144298657067a15cc3c987c30e0e0934111822710d230be162838d06c20c72390c02503be20e4308858f1156164c450805d00be05340f08853060a354c5db862f10720784429830510be19842ae8b63185e0a443488235118621a433485ff05722c94396872b0e621ecc3e1873d0f3e) (q (ReplayFast.packedGroup 6 0x284c6c98cad143617fc501865f127a27ec1fa83e30d3628641bb868d19da1f7c3ee87db074a189c3b78db51b1e27dc2da8a090f7e14a418c851493ef12a420d846b09ce06444fb4cad9406284c49e8c951a6627ec1fa8cad134d364e6ce8c951b26286a6cec79d024a042c66d801f07e11dce300855f0cbe0f8c3e0841b09521e6c3d08db50ec61dcc285846b0322139a35ac6b50e0208126ccc12901dd365611a831c9b271a6c50c8d2b0b3136366c285069b1735f40774d898a62156a6c2cd8d0cf935fe24b84210bda14c46ec4d7b8bda37624fbc4a90a161d8420c851b13ee35e62f886809ad701d40564d69894a15426aec37709521a343ed8db51b1e17c44fb84190a06147c4774d538a56351625985109a87186c34b4d338c362e6a696c2b7062d34ae2f58d8e9a37189c3c245378be214dc3404d1789521474688c4190a05342e29385109a0f199c114833b1b7133a620d850299cf03640854cdb89e213ac25e810a99b312e42884cc18bae19f265dc229062d32b61f1809b0162305264fc2250ef911e62de84789937151c29e89fb193334945044c97877a0fca64ac619173531de07980f50d461a9a10ac65704290bb62af82ec97170b346fa4b89807a2e2a592c66d1c192c5e3348d8a8eab19ac3aa4ac58cce35123ecc03f17111f363948e0a8f0f19b43c347c7805e35e23e2c6731a151f0e2af8da68f83197c6fb47bf8ce637823dec6071b391ede3368d2a8f67157c592477f8ce61dfa3d8c67115891eb63388dbc8f2705a43c9479582ce1e5211ec66d04791afe01c86be8f57157c58b47618cd21d823d4c1251b091e3e2fe8da08f1b0de46c9475380de3572189c66d062515c62ae857081cb00a407245818abe16020f2c02b03c9078e01581e2879b00b41e643cf805a0f3a043c027010d0226013808881fb00e407e40fb807203ea07cc03901f103a601480e8813b00dc04e40a1806e028204fc037013d028e01b80a2840f00ec103420580760812104c03b04110f4601683d081cf00a407343e7807a0f9a1f2c03d07c9160e2af85828e0b1f3438246bb8fb21aea003c7ad000d1d1e3d687468d871eb436146cd8f5a1b323a8c7ad0ea51d163e087448dff1f0437f46d38f821b4a39ec7c10ea11c9639e87248e3b1cf438e46f18e7a1bc2374c73d0dd11dce3c787728eb71e3c3ad46ef8f1e1bba373c78f0dcd1df63d987aa8e971ecc3d843bb8f860eea38cc7c30e311cce399874a8ed71ccc3be47438e661daa380c78d0e011a963e386a48e7f1f1c3a146a38f8a1a8a37dc7c50df5190e3df86428d7b1ef432146bb8f6e190a2d6c7a90b590eee39f83ba80ab1af402a46b58d760152359c6b500a91a9e3598054800f1a9c00346a58d4a001a625c3810c0e19a409a82291a651cc6398873d18731f8c34647818fb61f343c0850a861f19b418743178cda0c5a188c66d06210c5633683148cfb199c33e468d8cd21a32283c66b0a0d142e335850a8a0719ac28145058cd61412284c66b0a1115ce2ae85728aeb15742ba48a5807e22923c8c4990f210536337814c986f08ac70746958ce21a5261ac66f1be530be3388de4984f01146c446ab8c3a1aaa60dc0411b991cee337873a97ab19cc68b4bc38ce635fa5dfc6751af52ef60188d68976f00c46b542138086084a10bc043042d086e021821a87e701141f943f7808a0fda1f8c04507e10fbe02283ee87eb01141fa4bb1808a341a349c6710d251a5e338869683df00cc0f74bab8086344228ac6730a29144e3398512864b19d419245198ce61462288c6730a211a163378684811f00bc04741db8ad6076a1e4c569079103be01880ee815f00fc05740b3807e02ca2c4c5670b110436020810c821f010408741138082044a088c041022102c601f80b0815700fc05540ad807e02b2048c02f0121024e01780928217010408541ed806607b20f8c03303e10f6e01a83da863b19d418e431f8cea0c7a190c67506410c8e33a83228afb15942be46878cde1a1a341c66f0d051a06337868095c700fc57147cb8cce1f2a28bc6730a2d077e2f481de974f010c6dd468f8b6616bc3474ba58d36286a351c6a3000d2e6e338868e97170ff42494b89815601dc5b6c0790b9525d65b682a1054625d25b6c9cd053a267a5b1c3f30ad20f143284b599736306c0ac8c4e965f170c11d82390ca212ee25d84bd00452c7608e802d16392c962ff858295c711b4452c07901590a5611a838d052920c601f8043052520ae2ed81e104991f2e335866915411e763ce804509e11e7e32c865b15111e7627884ed078a0fc23ccc4b1099d1e4e0a88165174d130e26186508f23183c210847c8eff12cc32847298082010c181472797ca2e2c0ac8bd48e17004400981488d63157c30186610406160a348c031006a1342312c6b10e4d13866d28274842b15743c84025804a1a6c012821503be1384348814d0e520c146f28667006a164c018886d114a20f4431832f0bae194c59287270fb21f2433e851b0f2621e428e889b0a1f12cc26744e18d220854012814d1ba61a6c11a870b0c22164c42b88a50c4a08d415f8325100e0c14431805d001600243bf882503a205241b784e10b96143c328477f846a0afc192812d100e0c1443186530bae199c02e8057001e017c0a1889b0a4219f43e887c90f661f643cf877f0f32) (ReplayFast.packedGroup 6 0x3b5e13f82890b950f361fc8741079a10d4047425189be03ea125c24b0b4209425a2c1cd168a13da593c0e7164e13da6c1c1cd1b06039a3cac795171e05545ca4ed5811e09a2769c0751b593b3e2e18ece9da30c147584ecf9d6209a207cc115019603e2766c64d036606bc1814ecb85a63992764cde90daa039a763c06d01553b160348086805700b40158b309cf31b4473c4ec38022023a760c62d0b31171e05e80690b8d3afe0a880cd16393af63be872d06293aee09181b103a13ae607d8ad795ae13da75bc1531d6d3ad60908eb49d6f02f4034817d0b8f021c2e381cc9d6b03440774eb38be6363a758c5650ad607c2757c017011d13b632584ec979f16ac28447f38cc20db43588203179d1fc63f887f300c53ab620683da9d5700c47554b818aca159c02d8598827b050409e8dac95f72e045c384df15f53aae069806f1b593aa62b285671d4f01842cc4d919b22052a752c5b917350c463c48e0506211dee036808e8d731ae427b47518ea21dea751c42b08f913a627486509d431bcc36880e49d3f0b2c11c831c91cb084c2c4452b801e14aa0e1c041007e070a213c143084e050c4708324884f193c21348e18b9208e411d87c491bb12a428542d991ba238416c8c2f11c93a76267844d0999389e258865091c7345c28e8e2685b30b6434d88e28bd707842f547c18abe1f026e3c6191b8d39be092811091bb1a7c46e44278a3210c42134e3d87da13aa6f2c06f064135be2b38d6e91bf050c73748dd85b2238a468c5e51b1d1e5e0e785588e3b1e9438145eb9cda0ad46f242d98a6e19bc2998d8f0d0a16c42e685f30bd60c9c46888df1d3a23740f082d90aeb132c26884b71b310b6646f8e3d07963a6c2ba84cd0f2e038c38e82d90566194274ec6851d2e3a6c17184cc9c7b38f446f86530cae238c46e866f0a6614dc6c78e778d0a16c474b8e9b1cee133274dc4b51d33103c1ed4e9785c6134271ece3d1a56238a71ec69f0b2623823dac2bd0ca109363ac8709087a38f4126475b8eb61ed274ac227061d075e0eb82129bdb125c6f64d238bea348a749c3891a510b9e17384d09d2315ec2674e598286145a25dc02500c503fe00e801701fe12ea6b9c3f307de35cc72c40dd81ba036c3284e8f80da355c0478e71015638ce210861d1c651bee30b82908d4f007400c81af024602ac105810a840b08143534459819603a2228c4590b6a1142102c6d90df603e4102817b04da02aa746c02701821a9a745c5b70b921152744c12b1bd511fe066815101cd0f361dc83cc88f311e423f46c5879a1ccc3624e8788160fd26a9c4251aa50e7e30d839f0d2d3a162d785bd08a938ce2fa8e329d071ccc36b444b8be61a1a221c4430896172a740c46f015d39fe06f86509cfb194416181f09cf7032c0734e7981ca000c0434e7785be194273ac06f011d39ce1f8858b094939c603680ac9cdf10ac28c4e6d856a0b526f5c0351bd5124e20280c5092539ae25c84ec89233724267448d891a01342484e6985fe044225dc4bb09d9399e1148276992f101c64b4e6583a6078a12dc25b03dd398e14282a89317175c2ef898a9cc300d4017845285030bf414082189cbf0dfc1148d4b1a9e0c4a71fc6751c7d394e1628e529cbb048c0884e5b8da21b6a72cc6150b95395e03781489cab181c3464e5186de3942722c6191c89390e16283911c863912729c38d046a0c92220c41908811b966e886e49ca303dc3318e489c9f17cc1aa86829c9b08441814e4b8d3624a2724c2b505e5391e1b982251c1d39161c886969c8716fc1924e4184522c9271fc2c50ca138f60ee83cb0af92c5e3038b169c77078432b85729c7316ac18b47ad8c361eb271bc37f04521eda71ac5a10cf938ce11585ca9c63184c2c44e2f885a172a321c7250c8537ce19d81351be5369630a8da49c3719542ef8e1a8f87026c3e149c98c0e27223c3c1350f0d368632a8da09c5b18146a44e2b8bba19f2714c5df069e0932713c5dd1b09388e090810a9c43080c13a4e1f8cc2080c3588e039c060bc270dc34b0cf938461bd8a3e993f182464f4e0f8136182413b4e0d8d761f22705c6b70d9537de20d809b0c1211a26fac2b9062137ce2cf83109be3069c6f3c6f10f11379638e86429bc3080c4e6497992f20d341a4899e92f327b41a789789bb312c42664dcd825e0c426dec319029536ee091810a9b7307ac2f7857c97170cac11383128a5712cc28b852b028a2e2a685c2bf0ca101de03b80b2974b08bc5df493d884a342a42ecba5143224f42c8885d10b614cc43e8554974b24f46ce8ba49b4b0fb423b4d9d8c262e6a6aec4b3099530561de83ee93ef35f416e80ee927b36e46d289f700c224f44fd8c150a8e152c5018a1b09722e6c2de8d9c982b284c4fd8d5d14060f8c4fb8da5182a286c34d8a190a5210442a84c1593ee27ec030893d1a66269c058809b182a10246d34da5941236946dcc9f7093601846d3c1d10ab136964fd893d1426357450187738a821dca6d0c34d0cf936762768ce70a31364e1e6873300a935764fb80610816336a68cc5eb0d01341e11a8298995b01d40554c99882a341a4fbcc9913ed326e2988550993324f464c8c9b1405326649e8d9d192a286c2a18a090972346427680d9024a042a4fbca13127a364c5018cad143627dc64c869b143217fc32f8d5c93ef)))) (q (q (ReplayFast.packedGroup 6 0x333619e829d044a20aa65fc61104560a9c2f482911b0e098a65cc22b0bd2172a63bcd0907df102c1f741078c0e152c04d81070d19309e25c893c803b006400e81488e3b106428e8d8c853f0a7c112871d049d01c604880711bc93056251806286670adc1998dcc97f70adc1988e9496c700e463b44bb8b2e12ea147c18b051d2d0e08d8d828927047c2494b2f8cea2cba5a0c04516c51d5620c87548aef0ffc2bb449187fe124236ec0cf0db92c9e0358ee08493152412445c782a6171a297c5211be5094629782508f8302ec77147b3843a3b2a08bc1171d6d0f3607583cc8f570874732478d8b623b3a3abc6010f811d460928e688e8f152c71646e38cb21eca35fc1150d7d1b6632c87aa8dab19b43c646cf80da355a2d9c407182905362d9814c8d8b101c61346c3806635d2343c61d01520a62226c2c3089916de08e8b268b0f15046fb457b8a7e141a2bccd350d1915de08c83b909be01a227cc7b90e3e0bc227ac4f500a213e2263c4c70ca115c63a884f68adb00e408c86b689f7183c15744ab8b6a11f2073c0cd023a0574073449189b213f2238c4491ce901ee03e807b0b95113616080228887183c21085e70b9510f633a8d0a882f1694700858087fb105421e43e59b420ad470643d18ad2159c32584eb077710241f842db85b625644a9853912bd0b6e16d8a650a822a0216dc5470a7a29aa14bc12703a10a3e05b86cb06ea028a13bc2970b7e0a3a135c5fd04ed09462f88686849b16dc34342499d261bc43f18d4884830b146ca4107820e069a09cc5cf0ae1041e37787e081ff01bc6ab40e9822a39ea070c12505fe042a06bc5ed1a4103560bd81d08133110c0474007800e035c06a80e88113102423783ee80d30f3c39f877709f5014e7388ae308e100f621d86c51de5001e00380170026002c00e808f1b923a72003cc4116822d0c003811501ba3182003cbc501c2310406480130016039c003804d017a030405a8ca319a22fec208806319a6048c029803d199d014e63086d70ed6137c27d403d8026002c00f846f01fe0fba003cbc501c2032462080e70daa1b0c36786e30db200f404c8cb90052014c00b80130016007400f8b3f16822d0c76483f9011210d46698edf08060ffc6668ccf07b6372426685770a3603743288c6101be0b246428eff00d232fc04381d3049209040038417087a09343ab872d077612ac25680fb01fa37f409c40898192039c36a86c316822d0c044806907a100f601c803d18c1038662081071946054464280e101be03a2083cc41020e2d045a1825107a1098613085b704d509460098159178a04ac76c410787f2102c208840f199e33446698ccd023a094463080d9020e3be4642425199a604742078ccd0816333c1dc841119a20fe4064801709be0b6c3a686d907fa094422d845f1af9041e0148053002e2d045a180d9190a05645e28edd011e2fec21a80bb1b2500f600e801f007a00ec1f28ccf197e041c205858707e50f9601e803b199e3bfc65f409981323bdc63040e996822d0c328409996822d0c0748ccd0132100c66943d1990a09560708e7e81332d0c5a08099199e03a46668c41003a334c1f2844d03da15e42b6840b022a00e40148053002e007c5a08b4309220f4439f87770d6615ec12a808f1ae6134c27d457b978a099c06080b5045633447408bfa8923102c01c8053002e007c21a808f178a10ec6688e7308de33545fd84db016a1ae2226c3e50ada31045a18b410132333c0748ccd022a00e40148053002e002c16781eb08b21b543a38de907a210d46b1809102562f1405e8ca287cb0264667800b1ac6007418481f0879b005c009800b003a1242074c0170026002c00e83cc8133310408a80390052014c06480170026002c00e801f089a334c04c8ccd081e15ec7728dc903e20b3c07484cd1d3a1b542228bc51bd20304668409989be045401c802900a6032400b801d07720f9422c82cf03e215b41e787410e7e1d3436c80990d650f9626f803900a6032400b86cf0daa1d3436c8de901330f94128845b013235f60bd8ef4889b0fec66680170026002c00e8b4116860f362bd8dc91cf90b6e08a803900a6005c208840f19a2333474683cd1789014e009800b003a005c6e48efb16822d0c6be8c4100a6333c77f8cbf043a32e416d8e9103e1014e009800b003a005c6e48ef718c2038c66984df099e334c07180130016007400b8dc900a6013c0648b41168613ec26686510eee037c3688c85089a039a780c1ab1d1d11d61f38475079d3bfe2c382169d433a840e64efd88160fca77dc2c916822d0c25b8650889b05645e2844d011d3be60a88ca29def2d045a180dc9deb02b45fd4ef3818210ec04443fd87fa0f9236ec11702fa1b7407d409f816a027a778c0dd02193bbe223808e85f30be43284eed8966144a775c827104a018a774c00b0026018a73cc0090022018a16dc2db0ca11d9e5a78e788da71da43b386d3169e039400180889b2700f41dc8d929dcf021c00180e688ff046c23f4bbd85c62ef2039c07100e6172a772c57b07b53b8e230818d013d3b860c8826f01393b260148ec89dbf00a408e84051d913b760d78e8e9db706e465648c98a661a12463c8c7119214fc4674ed9805e018a236c46d08e311c42e544758e7e1d3a11ec32906ce08f2225c357089511ce23984750b95) (q (ReplayFast.packedGroup 6 0x11ce1708cbd059e3d9c7b48c4d023600a45b88b6f05521f1c5e9847318121fb430f862d1bd633bc675843b08021b4c24a47ed80821fb40c28c7288e7187c5b88b6f050609fc663821d0c523b5c57188a519de116c2398b8919d9014e5b88b6f018a02f405b82a9056233bc5e98c0904fe18ac0294f6b81ba042a7b4cb7116de3da27b3cb7116de3d9c6268f6982520b8c6c54f6782a205946458bd301ff097407f4d8181962d0a5dbc3af024a31cc0948c4d076a335c1d98ce1176e0abc1548695047e09745e98165022e322c6568c09030a233a5dbc3af024a31cc1da8cd716e22dbc1d98ce1038a350c5db818502fa3024645827f1ad6156424e846d04be0ac25dbc3af076633842aa853312e21a7c4b783091b01110620c85e1010a10fc20084408bd7049c5db407f846a01fa24cc33d0bd5113e2108499089d3d961a986849e8b386c1a581e11e8a1f3a7b1c4a90a7233a27a4c12d1ae93bb62928eec8883147c22042e781ae0f641734e358c2208ac1538e3484cf184411582a71e92099a000c3d700021ae271ace3505253cae29c88e29e33179c7b14b278cea3caa1a1c3431e310f562f683d48a5702e45934015802a14aa7a6c65b1e993c6e2b2843c9dc3179c7704e898b863c6a71dc03f1d11081601d820487cb19541f24c3d8bb638ec0f08c3c8e570ae439587208d1f14a434786809ec712843174f61893211da7afc06109493d760548d3c9b9b0ae41bd8dcc979f0dec5e7430f84520c3a7adc32d065e24aa6fac32d1be93d661de83da9c7334746da8e389d7329cc2c58a769c5f183c71743d782323ae2076c4cb099a0f5c0764e399c72142a796cf4f0a7e3cb27abc04102023052076c0ed00c53d562a48a7e852308ac30882a705213d4e70287e30e5e1ab4254853b0d1a168c28546c58d8a133a6fac1351be914b62968eec9ea304d4716c51f1c59385609a8e149e9f181429f868c9e9b18142a2868c8aaf181c2ab4f4b84560a4a7a4c77b0525155e30289b6824312842ab410f8242043a5eacbd517353b761148f46979f0ae43358137045a3b745e74f47861e37ee6fd867c9e8b1c6416a4f438bfe1a32395c2030e560a341784d9381ba044a3b8cd930ee138d63bd82648d5334743548e35061d3506092810e979f2f3c18b43378b56169c6a087b6845b0dec15c813704590b0e19b82270baa0b0a7a0c09505313cfe30484150f493c2e20d8f0a9e7b16fc1334f3b890611a277ac5e904c90b1e1638ef486af17cc1ab868297ab16f45ea4f398d260e845cd4f378bca1a026dbc55f0c0236da710c225053a38823ebc7d70e050b061608bd49e6b00cc01882e89e6702145e54d2182423482472c3ed0c2a2392723c29d1c8d1e9e2af860304061e9a798c399197d3cbe05487909acf19cc3088d669e5b34d4674407f814a01fa6eec0430cea179c3088e53046a082c09d8f1b1bb93cae3088dde9973184465c4f29881613c2793c39d0d253c961c88692964b04d45924e5f825e397a749ce93064932be6038c71030a32ba770c4990842114a03dc07b1dc13c8e0b88ba09c2f1a9408a8e169e4300d4019857c9d4305447504f1f884a115278ec55f0c02106c3be4f1b858a0e3c6c6813f0e5204ec6d64f19844a0a741274f178b1a2a9a160c2c11e2b17043284f13871e109a749c22f06c10b0e749831485830b041614f11889a1942787c137025e246a190c32506420afc1b04f0d838e34a25d9c159176537ce24b8df2993317743048c989e1718243be4f09808601142c44f078b920992782c419087d1e3e1b6878e9e070894127478f84061e3a750c0cd02363a822d4c55f0b511456163851487fb12141fe4eff826a3bfa726c3991c993bfe1b3822906253bee70087569df30d946fa4ef7897219421eac02107aa07b277ac2c900453bce2d583129dcb06b40e84ee38c3a11da770c255029d3b7e6e885089dbb1cac70ac5090b4e3852767c13512bd16a632f8e1483cf0b040f3422d8cda1e0c3c48e151c0a16a418b41e7845a079a739c4211ce53b2e09b841b16493b26119820d03b53af6019802f04c13ade00d801f028d3a5621084549d2718fc3be424f810a17841274e91838e026c2a081a698af2fbc62b819f19553a3606c80e09d030efc2194bdd9d0231ac0c68bdc9d0306240c28c049cff08bc15f835106452e961a88ba49cfb106c2854e7b831a2f6a739c49708f924c61a189309cd3157c732c661040613e2716c4190a11383673688f29bef3b5403782689be710846be4ded8be237b2126c24d064531166228df302d237da120c38d04811d0e3a18ca29b63006c6d84bbf87262efa642cc7b02be2eba3a1cbc502a6321202ac0550e86123a6fec06103a137de6f9815d18f537ce60f8157185531166528c4502a2321a4bbcdf312ee2682361c6c305620a4237dc2110df537ce151829d139d3796020803f038125de15089769bb702b414c4db3815206fa0f6c1ed0af9364e70085849b1b0b141c783249b070a9c3554d7d8c3a376a6bac23507260c92048c06f012135ce2f4862e9a931c443914bbf846a2efa270c60305421382690c0d102191456119820b03b5144e2eb86530ae50b0e32782c31b661462260c5130a2a13042188022897f12fc21785109a1710946d441e783ce076a668c5e9045e098a270c20309c21ac2667c66d1d79) (ReplayFast.packedGroup 6 0x16c40f88327068e0cfc4d189f104d20b945688add02e22aea0f8c1f115a304ac2e1864d03a22e9c1c78d8d060706a418141f18b8615942d8856b16362bfc1a88ad103e20992568c30705aa16e42e085b10c5a00946808d631d1200fc427847b104e2b4404d888895ff0c141b04ab995fe2c0c1218ab8959715944d189f114820cac5658b2c96cf106c6ac4b078246074257bc53107b52b2e55481e113452ade32f8582814f029c23e42d585aa159c2b28ea9060a1664208840b081e192c2d88d8f0996133c2988eb501de13bc00b808f0d3e297c5488ab71592137c5bb8b8308762b2a564cb7d16e610ec5644ab7956e2bdc21d8af2927b1a7c52f471b8ace15a45db45198aca15ac12c81ee85ab22f416a8a3f1d1215942b383070b3210446d342d585aa0c144f742d58e36387414d8f690aca2a9c32582d513423acc55889290a322d9c291852114ba24f454f4519859e3ac42e185b10a3214c46fb451992523da42e0864b160e04d428c8a9e8e37387414d8f69061a1594553830513de3dcc16ac2b70cae089c0f0882b0e360b5270ece1d061a0c141ac830d1ee13dce4d08f719d660d7270ec3051c393da6195832f1ed138762b28aa70b8616c475889ef04c60ca470e89a09ed326847598ab09da703647694f678d3e24a2317c6110c5d0a563088294847708ec09f8d8c9d273d9c7448f688e0b1c14386431f9d260c7a255c5af09553dbe34f88bc9edb0d840ef88b49ed312c471f4f67806200d43cc4f65853a0a8c4234d039c021b8a680c59700c530666818c1908be34027b0c49708f13cee25c84f28c3310ac30c4def8c1e011401f84211bdd34ee3098f08898312fc69d84c08c5f17a41538c370c5e025479d4f5b8066358a6ffc2251bfd3d4e32e83710add13ce020804509e52206440887f00453d060428a5c9e2b050c7764f11947e1a6c51e4f05973616f41f4438b883a142a083c38b020d388e0688e229c070ae41b28663040635267018d3084f70bdc6a4827a9def07d47a046658cca34c2779c7db1a3a0dac5fd4625847a18946664d4d9de6353213cc5331ec909ce13c85a504e509d630182749daf196c7a9424f8b4a093a751c5df069e19f268dc41b1ec6346c2354e3982fe302230cc61909010c5e29d84a91ea638e418b87db0b4a1a32748c7c91ba238b273ec4a91cf9392e20483f29c6f196c2a4868c9a63197c6984e0f812a11aa218c6730b8210c47884d9f8ce63c5428c42c18ce612e41604d918cb21a32107c20f0b111cae330872a9b030dac29d865b09520cb409a850b1ea63bca6acc5410a0d343e1148e0f0e72343a2ecc63d0c6618e431f8ac48673177428e8f04862b0ce42ef82270e5e1f4c29081350cfa18dc18a43798bb2194c28e867c84eb0de439082030e7209d211cc2cb04720c926a1c08517411b9620c86e4877f178c74f8b27077e07b23d3c225053a1e9a372c51f0a0e1b946864d318c02367a2bdc41b0af533c629185dd1b4133b61cb8694998f181c1ba868c997719cc77b47318c8218ec1c08731197516b6300855f0b5a368c3ab4cbd9eb623e41a38a40925b0a8c4964c9988423d82626c22f06a235625dec4a9026e142a470ce370c82142a18dc31b11c12ede20583f09713180c2c04b178aba2c5a5b7c1ab1ad52d0e28d8f62962f176c64f4a3b8906156a51cc611146f0a9c78c48a584523c2a3f6c60f093a3a8a3e3c65b162d1dc63b884e68d83148c64c46298a7a345a2f2cefb0f09171e2f38b268af314ec2bc87608a230dcc74844ff838e04c464144fb8a3e1784042875488e714847b143e98966149428843578a6215521aac0a91afa34f424d83f284a70d54468825286ab28e41aa8c2f0d3628ea129c25314761a7451b435584a628ec51b869914710bee1f4847884ff12c46984253946e071434f8a38838b2e6c2d78d8e822f189c235410d80ce0272029c3b5075e0ecc66b8ce100a605ec7b3810d19de03146788405023e073437a877909fd04367b3862d1ac20ac45e9823f19e202f40bd811f0b8e073464586f3177a2d3c626808700ce30240da8d8118e5014e1d783b519ae0ecc67080531ece2dc45b78f69189a046c086812518e633c4065811705620aa431480e916861b5c0c2817d0ed6302464584ff1ad609fc236840519dd045e1d783b519ae0ecc6708053021a0494639823f04ba2f4c08b8c8b04be3d9c5db869b0d3a2dc45b781c50f8e233417d8185181107161aa8d9080a702f4029825d17a504361d783b519ae0ecc6708f670d26043434e84951012201c6a3410d875e0ed466b835706160ecc670810d06c20d640e285e5056107165b78e3f0d020aa45b88b6f1ca60954286814900fa2c9c158410d875e0ed466b835706160ecc6708f671ed2313408d8b7116de071411f825d04be2f4c08683550d02094c60482fb1dae2b8c2ac42fb8fb213ec058425396e22dbc0338087169e1bcc0e6818502fe31cc64582fb02961434328410d875e0ed466b83b319c209745e98253047e0d5c1858f671ed2313408d835d0f8e0b141928cad1812019c04386c1169e1de437981cd030a31cc06c810d09a613d46784357875e0ecc67083b519ae3d9c2398357092a1fb43e3862d055d1fb630f869d0d3e0abc6a1892a8f8f350c15386d39c96249a239c3af076633841da8cd708e60ac224ac1c50ab1))) (q (ReplayFast.packedGroup 6 0xae598821d0552398c158826d16d600ac34a8371014103f601f8081169e15942b580331d6207bc12d82e1059e08fc5638b5302e21d9c7628115161a3b4c57940c781021be40518b39017202fc59881d3043a031c1548e6316d6359401481ab035e02945868af3019a04541778204818f2ce4598821d03a604ac11f81e3059e0c2c76681d081732dd42b2856b018e02ec0608b4715b22b1c37b825b0d9e2d4c598823f0f65028e05f8b75174e028c06380bb168e0a0c56c40a3814607f41808af3022a0bf45b58247005237a436f82810a31028e5d3826d03fa0bf45b5830115e602e436f86cd01fa2d1c1418ad9033a028c22d845f0e362dca07ec1fd05fa2dac2b282211662361c17083ab16a5020636d8081017307f418082fd05d62bcc05c8b6a81f30fe432686450ace2ddc1ff84ed09dd02fe3f48b7481030204579811501961b6c05f817b16f6062424840bf8fca03ea05cc0f903422dea040c0fd024a0f345b580b9168e02fc563808115b206ec142882c817f1b241e68b6b043602e45a380bf00be049407e804101c619342b2856b04b6356c6808d6081031b241e68b6b043602e45a380bf07f22ce401d8029016a2ddc08e8080817f04940208abb00c605ec0d881bb005e2c8c56c8ac70f56043205cc12501fa0f345b585c30b720a6c05c82930376042c00b80ad022202fc59c821f007600a45bb8cdb023a11bc359840516e902fe06380ad16ea11bc66d40b9879a2dac13780bf018602e45638b2315b201b40d880aa84df2ce410f821b079a2dac01d871301c600a413786b3023a2dda137c29b024a01042b2856707f2166455d80630c3e06c40db8033005e0b54152421b879a2dac09280fd167209b410d8b4704de2b640dd882d8216005c05547e9880a2dda10dc3cd16d603f43d482cf1d4a09b41d4817b043606dc5918b0d0f563a8228cc3ad168d0f361b183cc8103020435940fd8b7203f417f832386462daa040c5650ad6087410f8b31168e146412d8081158d03f617586db15e6045406580fd0fcb2dec3c6c4db16ed1ad60bd86b515b20a1476d8b0d02fa124235ac17b030a12466b28b228503159c2b5821705022e9c180828305d62dac5798ad9033a03e2123c03b00722ce41808af28103038c5a98491010216c434183b3164604ac1828eb10f1a2cc4158824705a620b425d44918eee2d4c32683b3164604ac6ad8f5b16e62ddc2488b7a843706c40d78b6b04362b62015c03b166200ac0e986b48f5702dc05e8ad9158e06ec1428ec68def01b404646a18a3221bc5a9823f02d6021a04fc0670ace15a43e0809f16ea116c23283bb16e513be5a08b7289af2dac1e6c5b906472dec34b868b0141086e2b3856b04da09c410d8b3883e307c402185b90b860e4c57381f18c9a07c218ec0310ad615a403a80d300450c0e2e885d7154d0bb67878ecf119d09a61138f46842b34e410a42458d3e28fa0fec5670ad6085a0f8cd75027604fc6d640a183e215942b381fd17023aa42cc8deb00be1044205830b05da135c17285b10d060b3c2b381f10ad6085c3258269166a2d745ab84cb079a14c46d6806501420914131c93d14b9028659685c30b62024c3bd823f04c62b543d582af0176117c37b826d0d8e0282134c56703e215ac10b85c30c9a16c418e82b1060609a218ec1f10b72170c32683cd1b5a32f418e8323027e01d414983a889af07f47548b811bd608f2176c1f103fa3aa41858b811bd6192c17184ce83fb159c0f8856b042e187c5658ac3114607c42dc85c10c9615942b38041007e01143f48865114e22c423d84ef111222541f18ab516fa2cec56d8b7f15ea10140fe80bb09ae15b417687e50ca61a82451cadd15d615ac4518ac90ace07c410b85b90b860a645658ac30b2e2bdc568855a95ef192c71d84ce9593159c4518acb1586165c2dc85c10c9616c4142855908fa04ac43e8ed90e36221c6f588af1cc221e456484eb07c6224a451cacb1586165c42688a295d72b2c56185970062228a568c64b0aca15a45684add84da2b2c56185970c9615942d885691aee0aa475984bb0256156c568caf7099d2b2e2cb856703e215ac10b85b90c9615942d885691e322c7c1ed871b15a22b745654adf876a2c8a56ec1f10ace010443288b1109e13b41018895167a2bac26f8b3a95a315942b485970b723c641ed864b0b8620c4565cd77099d2b0e2b2856708223b0255dc1251dd2038249cc9ab06de24e255cce791aad0b5655d8ab9076a2d1c5a48ebf15bd07c616a88d103e121be2b2856b03dd0d6e2928aa083e30b540f883050b2e04a47748d9886073aac1918cbc83e308f40f8864b0aca15a42078e9d07b509165618b5308762d7211ec64b099d07c60f882d50aca16c47688305060e08f411f835b15960d145968597048a2b340f08858847b0b540f88ed10b8616c41818265054e0c1416a85b90b82192c2d88567048a18b4020803f008a2164458884f10de11ec277823d1112225477d872c86070b542d8883f048907c616a85b1004a07c474482d50b2e0c1c6808eeb038e20220f8c64d03e20e3439482d50b62091618384ba83e307c411f85c3055209141b082e1174e2aec6b28d8d0c9a0c641814abb95762c541218b12848b170c6cb8d6515762c6c1228b1483e32b4419381f095a32b442e185b111b63b441344ad18b86) (q (ReplayFast.packedGroup 6 0x77c02b88470502077c34f8848815f015c14083cd015e20dc34f8838815f015c0ef83cd0556017c0738435094a0eec00480af001e00d41128d9d07e2030c1a58243053a337c2328cdc848700bc0198b8d17f2090c5ff434b8bc210541d580570502121421c88b51152199c32a834b1b6e19f21e6c3bb054b2e6c2d782a4879710ec67543bb84de0a0446180571edd039e1378057192a22f414080e68757015c42882810d3e214a02bc26f00ae30bc42b433d8952142210acd9d1155015e140826f03be164c02b88c31092228434a8657004a17a441c8625199a078419e88690e0e0e4438c8e6d10bd015e2c9828103be015c01285e7050621c439a884280af017418585dd0b260a0413781df00ae21344228695004a1ec41b185e9108220a45fd81e10429015e6178593050209bc02e805700be2b3425d87350bd220f21bcc3650e550ca60ef8829105e09d441a432383be3d941508828863b05940a88ba2854b077c01780330b7e183415243118d0217cc1ac4275845209d2177c031005e2a4a174c2031a61030e0618c0d181e117460542d39b3a22a208dc5db023509be140869d0d36077c0178033109222d43038375004a09bc2f385e910ea20e4154829d10060d0c0428703177238940f082d30fcd0b561c0822916490b4e429858f060a22ac101885e859b077c01780330bea08bc152c2af04c90a161018f528507179c2f4883284bb0ad4123423d913e03f443941df850208f434d823d006a00c426784a70d22146c29880ff0f32077c42f888d10ea225c1b8869d0cba14ec20c88b50a06163c35688ab0fc23d0a0efc23d05021a6c142826f050a22d40ef8839060a214c0f088b5004a179c43a81df10720a0c182802f006609747b68bba850b1a7411e4283860a214c1938241065221a2140c5330d2109be4508593116909a641b858f10690976042880284b708d472982c51b9e084434387cc847b00c401a850f1a6608f444d42478aba386211ecd33006a00c43cc8893095208f434884cf0a3614c4299864f100e21e446185dd048e1ab43e98da110ae3cd4193823e848f34cc7a88e2d1e9221b211fc05d00be0de434f8acd0b2622f211ecd33006a00c43cc8893104a1a4428d85250a6214cc403889b10f2230c098853d0bba18a43c486ad0de21f4c6d08857060a218c110c36f1e19087e2e685d70ba23c8444f421b8bba1c72102c199032231720fecbf7032a2f620f7c3110a09078e6188bb31901074e5ca8c2d02a630820ddc5df04d1046e2ae87a50e0620aa07fc031006a143a07ec5ed1e4103e615e8cba81cf1a7c46140e5808600fc2e485bd0531038e2038f5881c304ec1668d74819f0e845cd83a481931a6c47c40c789061542061c0c319f2117c67b40c388ca118467a40b980560f2c11e40a78ace15a41dd409f880a123c6af84f6813b05f406783d6805700ac040c081081e15942b48c9b07b5021e34d8912810315942b4840f07b612842b2840f0ace1662036c06d148e1484522406d8a3e148c534406795f600ee01d84d909b62bd201dcb7f09c62be2015c0b900562b9401d8b2309ae019c06881b101c1019e0338b0d00762c8c5bb854f16ea10145bd8af30f1a065408c8ad7010d019e01d8067164500ee2b285670ad22ddc01d83f9080a0ffc5ba8b7307e212742cc403b80562b9401d8b0d16ee029c56c808100de2dd42388b7b158e01b404e809f0d961de427b406f8906125201dc08100562b942dc8b7b03062ddc0638eb50a6200ec04e8b9b01421a2c5b5806f09ea1de437a81cd02aa0b8c5a9406f81861eac5a3403b808200ac572803101a236b40328b7b03062dd403787e9018a13dc3ba87790d8e1bd43e081cd15b2054c01d40c796f6060c0408af3010e1b843b58b7b15e61e345bb80f909f902fe32584f28173192c26540a7807e0c7204ec4d309b202745b940a38ef213d204ec5670ad2392a043c0cf0f1a03ea040c11f16ed01be5bd802b15ca00c42dc85c10ace15a4269878d09b22bcc5b980411a420fdc0538dac80db00ac5728031031206345798ad900823b4a01dc77b158d00ae0158b4715be00ec033c12b0b723b94191402b958600aa01dcb0d007600ac04086d10a9e2ddc0738b78807700ac56f8ac3168d00ae0158b4715be135c09580a3167200ac5a3821f01021be405c803b017e00a477281d1161a06c40d98af315b20454705852a8057020437c80a3167202e405f8b4f005200ac56c806d158e019c0378b2309ae0274043823f10de0aa4598826d043a35940bd81b1021a2bcc5bb856d0d95027609581591dca2c32037c02b15b201b4563806701021be40518b39017200ec05f8b4f0052046c35081651662087435b86f5039a062c5b5817b0d6a05fc5798e8d161901b60158ad901021be40518b39017200ec05f80290b72170c2b2856b04b62cc410e806d04ba03fc1548b0d04da0a64035806f1646046c0bf86b70d960272037c12b03a2024c1c9853706bd01b62b5856504b62cc401580a31672020437c86d101c616e42e1864d16a60ba416987b3047e355c0378b0d019a056c072811515e60aa43d482988057020437c80a3167202e4368803f01fa2cc40638b23023600ac017806d1b5a032437b8b5305a6059c072402b81462ce404086f9017203f405f80c71646046c3688b4f158e0594015823f1dcd) (ReplayFast.packedGroup 6 0x1a744cb88d113310af66ce8995185e34cc3498c95132e25cc4c2852b057a25fc6e28391125e0e1c4bd42bd854209d44bd8f27125e0af428c8990886310bc218452b8a5625fc19688d48a57374c34f89990d1e26446ce8995192a26144b98c2f132e3714792892f12f60ab42a082030542086466145198d1e1a7c4cc40818ca202042654031856e00c212dc617046a0e341088e5304b6376c03a829889c7138c2c2451186aa0e642e483db04161a1a287c2b7048d041610881048a1b17fc2fc89c8813301cc04c423381fe3ad2082c6150b120fac0548399053208dc11982c70046041472643818702395227ec4190a3e140a27ac247154913ce2ff8d9088f71a7c54741eb86a207aa1e4cc9708f507ce1e183c883d707ac691822f0bde37dc73f41e983d207cc26544ef881a1292276cf5f0aa5015e29280571a7d13861b88f2c89af1e5c23140c78a36031a260c3711e9912ee2cb84a10a62156c25bc1cf00c50e1e1b782a10f850ca61c38328892310b42ad448f86ea12a432d8f2c88df195473641f18252362a004c00903e1118e0048d00858300241604431801210c222fc00909810c6e004831a81db00240764457801238ba229c0091ead0b1e00482c6889b00246ee444180123c4a21cc0091d11109e0048426885b00246a84423801230521fec009089904f6004813c87f3002459743f78012279a1f2c0091c110f6e004842c879b002421143c3801237221ddc0090f890eae0048d628047002401140638012018a1c5c54505b50d2e30382a8866b06b46b2433191322244442877311590ca6101831680fb01f421943238ca6330218bcd311b5e3d32177c55d0cae0ad43dc42d38c96191c6c942618bfa0982073c2b701cd0b3629c8d1a8587196c18b42bd86fe343a154c65b0af10a9633588a4853f19547a2429b8bd238d2133c5e904cd00ce24280328507181c398407f827e01fa140c51f0881096e1c6825a84df12b41c5410d8a6a37b205ac0b5021909a625884f284cb19b416142618baa0a7a121c66707c908fe0988510847b0db4270421f86ca37d210ac5d307f903ee1a380fa84270cec6e641f380120f6425b8dc90846022c22b41df808a00fc65a8bf708be32ca07fc2bd1c4d03f60048d4681f70d041a288d2818706340e640af88de02b2055c4b109d5017e2c08b4b08cd0176004887c80af12cc77685eb099900d6054861d0726341a019c4150bf6119a018c657066230f2017c0090c9238246ef401f8036007c0a74025823203ea007cdf51c0e38b2006c3c31df9002e004804103e500260ef8009015e00c412140098062015c1828025005e32546ce80af043e00cc333800b001200340078229065e0d9c01a82a110b6220445484630e4100d6057832f005e0a941944033805e02bc02b8345053a1a7c0128031060a216c13a82d2806330bc0174025815e1a7c0178025185e219a017c26f03be2134017883d053a00c2017c0af005e177413781df109a00944368367065e08a402b805d006a017c6dc8acd0ca6201c2918f4705720c14431402f84de077c426802f006600d443c803105360a8414e88bd107a0a0c13285c90942114a018c057060a02bc012826f10da0cbc0ef884d10c609d434f88af0b1e22f2012c0af0cce015c13781df00ba00c40178033006a017c697832706a20094426883d100e177c11280ff11361484055887901fa2b342ae86530cfa1f4478588871dc23dba055c057006200cc697826f004a201c05780ff11360d4441e81df109a0c9c1a187090fa208fa012c057060a015c01880331a5e0d440618025072e1a540ef8f65064620da012c0c300ae00c40198d2f06a2077c02e805f004a1fc414e87ee804b015c01880331a5e0d44061821500ba002c08581d10012077c055802f038e084c4148f650d2a009418c85e716b21c9c42181911a85084e0618057006200cc6978351042a071c02e81d103be0034109802f05420a741348837105e080c34a8bad18520c640ac8c78842b077c407829d1015030e6e28c9500ae017401880331a5e07440ef8351055200bc0058009042a030c02b81df006200cc6978351055200bc0e3880f10260db411e8b93178e0c6418e423d82ca054c6218319183d085602e800b0216015c01880331a5e074400481df01560d44154805f0fe21fd43f587f906da026c5fe8bed17b60c640be8be681872ebc6158b1505de05cc21e81490a1a3292057c057050209bc0ef8031005e00cc4618849018621d405782151a5e0d4441c88030bc2089414e808506862af455f87031e7e220c6e38281018621d402b8215006200cc69783511072200c04281df10920a74057805d005e20840e881c7175d08561408869015e00bc0198215064e0cac1308838842b0a0413788c310d208f442f82cd03be212413a8214859b0a040ef884905420a7445a82cd107108f61828056815f015c11e8281006a36e405788b5059b17a4012423d83be0aa2061c28101fa02bc45a85e7004b0a0401240af850209bc461861f00be1664309828104de2e6c461405780ae02bc1d580c3066a21cc16688370e6a08f219ac0c3015e0eac140869f10ea0b3441c873501fa2282166c1df00ae0abc14082cd06ba3af2073c65501cd0aae29c852e81cf0cd476e40af81ce015c057887f05021a7c44142438d3e211a057c0af0187))))) (q (q (q (ReplayFast.packedGroup 6 0x179423944ef8a4a354c6ae847d89de15421e9cce519c6136c63442c784ca1a6c34e8a771556151451e82c7153a1eac35687e107a50b1e53b8a3d065a0dac7a687db1a3a050450c8ef9025a3bb20a0c6731dda14942598141010212fc23e84cd0f6a0b1c02c8d8a84cb09943d987c588f62a423d9c69b0f631a7454642658f6632f43e28a7b14822ac42fd87b1154204d429c841b0f561e143c486271c0a3bfc10f826513a228744d1861707323424108822b07ba383c14c47c5997a1ec43e1869f153e148423986ad0fa60c8c78b47c38d3e29e23d9c69b0f651f0630b820d0b111eee34e8a9c8f671ecc34e8a3c8f671ec434e836b14ee0fcc54e47b180ae0fa425985bd1e1210c23d5c5390ecd1ea63e48dd10f9e199c25485211c29172650689ff142214842e484728bdb0a9c61b829119721dec6aa86b4884f17b421345a78cc6080c1b68d48848719541a6867d04861f242d38ede8f4f080c3de47958836366c7b147938abe090a072c00901c20e4c2e38e9f01ca0f32213c3d903d9070e0a181c3084d1c161a187051c411e361f1805e8a07140c0ab850a8ef3077406b47738a3e1e1a3b5c2b705851d9e09a8e7c8e7312a47a84735860e03f2393c3650e4d0c4618886848e6307d469843ab8b320eac20884788e4f12a400746c186ba057a05dc5d90d81015605d80548c9b0ad41b68e688b931ab43e983228b0318441538d728ad7331c3eb8342849f0ed41d7878505521c24127452f86ea0d2a09ec64b0279059e2b585c9176a059c5cc447d9a8a17043bf43f38cb616046c0413d8c9a04f46cf418b857214ba0bec18b02fa32c20d0c72718fe0684627419d985e34cc15740818c9a192c0404193833a183c23e858f07e5062e0be8192811302bc00d80888303062c0c08e388317322c0c58bea82fb05f43488c53031e3142393c195033631620bec18102fa31ca0c2cc0918e60614658419d881611e20c3c187033a32ba1e0c3c11d59064e641819318b90df61be87268e5712cc266472790ba38444b7437d90ba0df41c489428a1f19b428747238612018a38ec41b0e371e047a7408b8116056a0acc71b18662ed40ac8c828e371c6c612815317311c6e0b281511751061e38d8187030a301a38dcc7103162f82240c60f09011c4e00283771b7a014e0298cb08d6700fc022847886e70dcc49c44e18cba1382295c21f13550f4e1b584f2861f0d9c18742a58646175c15287d0851301040de4287851202c213ec27d050e172a0ccc19917e100f61ed8ee2800b00f4002852b03121aca13ac3d316522bf40cd8b2081870a8413a40b7816e030a1c5c45b071516ee5ee8c56870b04ec1c2403d825a00f222cc66b1e39045608a84588adb183c64c42c19e760b02000c11900010efe2b283be80bf180402f445186da1e9a1e9c3d30306063c58543d396e20604588417f9c7e3daa039c07302fd07060e08de501b2008a0f9c5bb0b8a12020bfc3d31aad05d634e890282df05bc2b689070a8a243a0b7c915123614e4486410f82fe043c0b78c3102aa308a0b7c16f02c63072087c17f02ea059c087417f82fe30b40b78c4682ff05d46548151191105760bf81f302ba2e840b98c1c82bb05840ae8b908793108474283c908a1034e0698e568def1bdc67e428b85161f62188c31106b91a1e539841b15310fc634383f08e0f0a8416c46878d0e39ec63346f788ca305a370c7391ccd0e1609f82cb8596008a08bc385022d1b7e34f882282eb05d40b7815d18f90f4e2fa82570b95074e0e98a9283e71e4c0bf815702da2e3a0f1c1f30a4607cc28f895c82ff05fc0f1416f82d205bc0ab8c20863b1574121419d98b606745fa417182e20c745c9816b188105c66518baf02e230aa18ec16502ce2f120f9c94b0a4225220e9c6df063a054c5c9415b879a0f4c0f9410f82b63202068c0d1021d05fe3c98c2302a62e5a0afc1d302fe057c7918c1c8dbf0c7460f46cd8d3e2332364c5af1e791b1e1cb81c088ab17d422a46b7844e333a35ac5b51e0d07ce0f980228d6706345eb46a1854224b21f9c47908520fca348c17d030e0624645468f89522f3a345c3db1a791a1e0c281891805103e01f806287e32fb462a819f194d0cc61988822877b184c34640e3881e0ef4071858d07e10a4e30b8f08846f08dc5b68292880f01142038062889f179c22746598d7e396c07441fd85fe35020e9c17f02d61e520afc15b02be2e420bfc7bb03a500f6002817f02fa060c5f14005800a05fc0fe400597ca313c0cf8c8280072c74001800500790f4e1e98022822f080c2a383e3022d14162aa855105ef04ac07e427b895214f4282402f8c9a00ba08bc09b0c120bdc13d87230b56045a119c2331a411926223840d024e3b0c03142338466388a08fc11f168918b63168205882212920bfc17f04090cce1998d1f1c6d191e09a82c2882f105c2d641d983b2085a176c2ed128d189603080ef0999184e32e86590cb628022bac5330ae917be33785b10cfe362c26645c982e205ac61945c38936018a2dfc5b50b5e21522c2c0e30155160669a8f4e8af3231c2a1854b120d15b629d853f120915ae5e68c4902ca32aa0a7cee91cf2053c0e145699cf23ba40a7452b98a606145f545198c0a1a347a684f30cba2802145c28b15c6172a126c2bf06a609321c3c5330aa90af615e899b0d36) (q (ReplayFast.packedGroup 6 0x20c35141f3878638fa0d5c5150416096469b8276829f27741a4898c81cf14ec2b540738f36120c6da8b430aa100c674d847d0995003600685370a6619bc6c78d191cee0c42006c031192a039c0068031148201cc34e814f147901ce073800d006226bc5208a290cb6349451784a90a7601cc66387db1b6a13f450f85310d3a0a0c51e40739a4a28bc29d84a90c0e196c2b3861506ea331c3ef87db0e2236d427e8a1f0842125c2988e73012a37fc4c085f508aa154c0d981ab16e233cc645807302c63382007c135001d00360188c950019031e30e8f09018d064e34e89ec818f164425b407b93a2007e34e89cc801b00c407381931a4a07cc063801f001a01ec44888610572231444c836b0c8d01ee24d805c801b064c0f980a91afa003423c401f832607cc063801f1a4a01ec2e082a480f717042e285b50c3a01ea00fc0a91a4a3d741aa8c97003e0f140de80d1099d031e0a780c683e7064c30e8df31a4a159c2c880bb1e120a4c09a84b7058e07cc1618a91143a1c9c52f400f86ca003a0f9c61d1e12159c0548f5d0f821a2c0f9825505490b0e4b18f090b8604d41f583090252163474c83a3099e0b0c2538a05001e2932163c61d015235f425585c500f60a962e280a91b6606f406e81fc8527053c6928244850715b464b844e8327064c0ddc4971935064e692810503760d9c19682451dfe064c3d88a90848b1eec55041bb865a27444de89c313620dac3b941938e5e1ab409a8ed70e72297a073c031192a00c408280e6829f12740548192820b127435984d681cf00c4073869b0d3e2a3c51f8a1b06760ae433183651a4a2a7c290813509522b14007865314ba35fc55340e781ce1a6c12240e78062041407380c781520e6469280c7060e016c0a740e78d361a7c4e783671182349454f830507ee14844f785950606039a082c0c30061031e18383f70b2a0eaa061c6151e1216441fb40bb85260412018c0c3185e030c06387cb017600c40dd8a9114f6290455085390ece1e247028283043e2872141ca410a721d9c3c184a905050a6611582a705221bec0fa8d31155d0a0e2c78305155e164c4f8865f0a1e2aa20ddcb0f03760a0c514886b144612a414c89f509c2147c25d8a1e853328a430283990c22163c18282530b260d745198f311302176c16a822387c6157c2548ce9059a1e543c28095044638043988298850706ec15289630506298c502865d043e347c7a7428392c60fcc14142a583760a94531836b0b1e0c143cf859313ba0d747a78f311de62632152cb0f0506119c3b34283826a1844196836b0f0e3b5c5c5806d146e261a0ddca7f14d228bc1b583e91e9900c606382a5018e0cec34d80310a4204d40dd8283112a2994503841b1df21cbc70286ad0faa12ec2848a4f0c6a38aa141c1350a420cec14185390b3e087c2c985c8850727fc163821e837700c409a869b067606ec532841b0b1e0c14545859313be0d742af86011e62262c15b86b7131d06ee290833b037611cc35687d3062a0c8c182835d0b263cc415e41bb8a420cec2c7830514ea164c4ed865f14de195415b87a9064500c634d80c7113a00c42cb872280631a6c0638a810062283433189e506ba050432a836505720cec52985230d5206ec38f89930ade07d4133403187320c142c989e506ba2a5465f8031132502ee06180c701760a0c5208a23135e28bc51484a90cb60dd479682d58a3e050450f42838176030c063828313a22a4453d8aa10f561e247028cbd1dfd0a0e0618381026a2c3c22f8a63137a106c141832d05a9117e32d845f0f56119e35687e106d63d3222fc9b7065a312a1c0cb0f14fe270c534865b07020fa63ef8e010b1e1d5c54c40bb8186031c05d82a58d3628c45158a250a4211cc35687d3197a0c8c2c98a348177031c19d869b017626fc5328a810a420d9c2ec82a507a7164c54240bb86760f4c05d83e90a4204d429c859f1dfe14aa05dc33b0176148409a85390f56167c35687d306463bfc2c989c6817727141b38141060a294c05d89e487d30cec50689c50e421cb42c78e0105d22a6a1e9c33b14d626e477f82c78a420cec70287d505570c8c132c59314dd02ee32a80ba828314c42508550818f14946a98551097e35742c98eac81770cec29180ba8187050413284ef018628a45118a2f018e0e7c4d740c7883614e451e85fb1b3a3c9c12989f507c6080c698879b0f4236d43b18f63018e119a061c4ef018629dc5468a9d0f561e2470282ab073e2732155c1350daa3c9c50c40c3873e36743498f2706c60aac19682c707d2030c4e183d3136d0fa650583d313f90b1e53986871532272c25481350a723902155ca89137a281419680c284cb050413282c706760e7c15542c78d3e289a155cd9d1e4e1a7c54389bb06f2280a132c14104ca13bc1cf8d9d1e4e094c34f8a2d144226b44f985211ec6080c332426582820e7c6ce86931e4e0d8c277869f04ca0b1c1f482b90556380c4e043e9867628244d38521026a14e42cf8efe858f2a5c50982b90555099619d89fb14e20de44da414182821f143d9814184ca0b1c3e68aaf14f629041e9814115410f4e2f287aa82830b1c3e6826514f62abc1f188c514823bb429283e909660504096845f1762133450e8cbd01a23be41e9872d06ba0d7c700873103cd1f3613282c70d3e29e455684ef153e) (ReplayFast.packedGroup 6 0x19ac0f4863b0c7a34547a741e9883619ac6748f2d0f0a18e464f41cb80de096400681cb03d2147c0f9821d828226c20f9c501161e147c28081f30282087211dc6ad0fc2331a10ec41b0cb612a44eb833f198e0dd43ed87e31b6a1abc281821d13060a741db421d8952106c32d8cc70fb636d4285812d045e36344fc83290b1e29620f9c14100d907a60e5865b04b212a40378501161e00340f48361043a3cb41b18e9f06ea212c27089a9087208ec0f9421d8cb626dc4c38cc70a5e1f7c09687111b96163c4fe834914e507a62808b0f03d23d8c3c28e01091e163c3ab89ca83d308bc32d84a90cd627644db8cc70a5e1f743ed812d051a36344fe8f5304060bbc539858b14d9072e12c806f0a022c3c00681cb03d225d41b082ad0d3a25e466a420b8f0a09840b0850a83d314045878091083608bc28f865b095219ac34e89ed139a22e452d8cc70bea1f6c06b8db5154a142c177812d1b1a28620e5c65b04b212a403780fb81223cb41ba801e81231a7453b406f84b2003429081e901f62efc193869b01221a7c547834d057e35d41c98ba5131e1a7c547812d0fa21f4c3ac86e7112a148425d8a4f010a01bc19c4091857e35d40968bbf064e0e4c5d280090a420a0c23987850f061e2435687590e120a3437487d30646024430883930b260af42ef858f04162a8a048cbbf064e148419182bf1aea0e4c5d2869f13422a9c75186310c6e0c1450d8265117e22ec4d0812d0a422974048808505020ce4686848703960ed41d7824b05e22f4410e8e128507148434f8a7905061ab43e982aa850712a419e8e2d0826171c52442658a620b9a07dc00d03d20e4c070823504b2148434d826506420d8407d812d027e365474f82b30506277c5328895131e008c70d87d1053e1d645428427077e293c6d58a8e850736541598e9f0482148433584a9050611cc35687d306460b5442c89e900461a7c1df89ee85ab1f4c16a8e1b0cc625f2141c4a90a42276c4c489ff0bbe090e331824284cb003412c81e90d3609941c980090cea1a7c5478a3905220a9c61b8cb90b261dec6c386b484cb0e4c13284730d5a1f4c3c286270a72106c29082830c5e166c300858f1b4227aa141c4730d5a1f4c290833b19e236842e685d106220c0a132c9db06861f0a0f4c259001a099434d831506aa0a0c4c783470a4207a43e883230d3e2a142c98a8e83d326fc20d866b03d10a0e18a84730d5a1f4c290828306ca1a7c2c989ce85070c5423986ad0fa61e1470085390a420a0c1a38323057a0c144be82e90b1a26721aac00d062a106c0508521174a07ac73f838f025a0d54542834706461f246e88509094e10f21aac52108e61ab43e9835506cb271c1a3832286ab11cc35687d30f0a38042908501068e172419182e90d3e2a9c2c78aa2862b14841a38315064629bc34f859314f10c5653283150fa226e44c48711060a27fc1a48a750b1e1f0a1a4c36d0c06388218ac4a9068e14845d281eb1cfe29bc09681ad06461f246e88e2d06ae2922141c41b0a4219ac2ef8ea3050618d43c28ce884cb0964290866b001a1a6c18a826513be29944df8347083618241a4898f0bbe386c14e82250fa2116408d8a8b0b162a121a4c22f0caa0d1c2908349069b0c8c1e94349883619ac3e787c9051a37442c78a8b0abe0d24284812d1b1a281c1b682b51cc90d2605084a70c7638fc503836d086d0996290800d04ca276c23983470d5a1f4c191859313d10996132852108e61ab43e98655069a3cac19181410b26295a132c52113720d0c4c48e1b0fa21c246668264868714841a483431b410d2611781410f9237443e78655095219ac5248e2d025a36344ff82b50b1e16a453a43438bae099218ac2590d3611ec18a833b8d3e27ba18ac521069a19543e184731e561ab43e98e1b1b4217342e8830313420c4652e88c101ad0b563e986551b42167435e42839d4618cc64f4259801a0a0c78a8aa114d229fc44c8b0f0c0a096416a8009046a0e4c18a82450c22076c2e38a0b08260c4218acaa114d218145878a7f14a210541228611060a282c188c4c10fbe0a4c18842d584b23c545508a7f14d2270c18282d48623163c54c42599e2a2a845878a7f14d20964188822304890c461c989e3067e2a843028a51082a0c44505837109821f7c31382450c5e0d84670431184820d8444c81aa85ab282c1948a990b1e091212ccf15154229fc58789c304b229a2166c307058714c4216855084b32a8432d8cc70fbe3804122858f04b22a62141c00d05061a6c78a82c30d3e050454f42c78d3e2a7a161c34714d60afc529852305860e4c6ba8ba5025a264c16383230d3e2a542c98a9e858f021420a85dd0a461f443e987590dce10fc037c06f1a190b0e5358a53082a17742918667138a182416189930686089438187090f4a1f443198ea28587294c2918347045e0d440f58e7f152a0c8c34f87d1153e2cdc2f48df703ba144a152c977139e297478189a085270f8c3138e0108d63bdc6984283801a1a6c78a8a6b15021a7c54f814113ca294c67887d11c02163c3ab8a9a84b30f8c5c4422394720d84072420b8a7219ac300822283d31c24112829d06862c5c7148a4f0ef22a120edc2bf177e038411a80090b8e11341e682e103b5035e29880d707b207a20d5c393001208bc162823b048236340d581f28107))) (q (ReplayFast.packedGroup 6 0x8e40968e2d0f0a380455b407f8cbe198c50b40718d3601c2017c6151e1200ba038c009001a01fc03881050676024434f80351be62a3c52e84a917563d240524091801a002403f80710cce0cec32a869f151e2ab44e784a90cbe024450d838f058a0c7c09680a503762972052ce9119e102462af82b504060db427c40718d3e0414038408b87d6008a03fc0090b1e0cec03f852101861a7c5478a1b0952198c2c68303063a2a9a03fc69f00e3349454f406f8726360c01a836117563652017c0e1072602a401a80c7041a06fc09f81c107d61a2a004c00d1b8a003412c806f01f600241c98091152229ec254841b0a7200bc15f8d75025a04fc28587851c02098454884a914f614e420d850b0f0a38041258ba5057e231411a86170b1a1b0c21e8ec9078500be53d8a91072600240178ab1044627c419f8539095208d433a8a5f0a3e13f43c287891c021ba403f89a306c20c840428071025a2f2c1d7817680ff0a441538c3719720a643bd85ed0d6a162c6c3402f93e22a4453d8539083612a44628393046a19ac0bd80a514be00bc1b08321048236540968a1d070a142c33183d50f060974554402f82f62a4453d89f1014a297c25488c50cd617d405a8a1d0cc600bc3c1825d01ae2aa2017c5f5152229ec29c841b095223141c980e11ec6142c28d812d1aea08e432783e5005e189430b83f5011601fc0ad40b582f627c40528a5f118a0b32052c5fb0a72106c254826d0cd6147c27e84850ba61e143c187550eb2189c10a803308d20fec1ee83e107c602d455786cb1a121d1450e866304ba0f3a048c00d01f601bc12c80a5057e35d409680910236224453181330fb636d42bd851f09762932099ca630a022c3c182858f140a0dc428c411b81f6003412c806f014a024430882bf1aea04b41c98501161e08d4254811b0836181428587850d5a0a4c3f083050b1e130450a411b89520afc6ba812d177e0c9c1c98ba50a022c3c0048885130e046c2e381db082627f428583710d5a1f84279858f14e5046e2808b0f00da291c3b0824f0dc902463d882bf1aea04b42808b0f0952024420d850b0d5a1f84182869d09822862052c06f04b21404587800d01f60e4c004867502360294531841b0266053c4c68361048203940388a0502c62932099c60514720a441538c37197218bc0fa877b0d6a1d7c6c38da30b161b8c54440a5872608d400485010cea12a40c9851f0266106c052836106420904072812d13f2142c69a84c0814b146c51c8c37197202942198e81078e132a099c4a90265064e32d84a9072608d4004866b0a0204cc20d86051ec61e143c186270c5e0d8419082411b2a039409f82b30356064c12384e113a506ae2f183bf08662c9a0c9c4e1141d04ce1c980090cea276419f813306c2261c12080e500e227f4523816386e23cca099c61f14720a441538c371972291c0fa877b0d6a13f46c387851a063ae208dc06f0f6201bc12c8501161e003407d8393046a19ac254865b0236147c09983610642365474f812d0566024420d829f0a161e0c0c98247084e1a7455241338a3e024414f85f50cb612a433581330d3a27b445c8a1909820ad406b84f50fb904ce1c982c5060e1ca4161411b84b212a4037800d01f6046c048836104821a742708a1882430f8c20b411b8952024434e84e1117206ac50c40fb80de0964006811b01f62a4453d84a90a72048409984fd050104ce53d89d1083619ac3c28e010266268c58b8aa90b16092a099c7851c02274453d8ba5071e2874174858f155d048607d8a9114f6106c4e888c50cd62ac4099851b0a3e297c09089a30baa08942d68aaf0b220c2425b849082672ac44e88a91083619ac7b187850e96072c52f8121134617541128b1708b22aa42c68aae82432e9473f81ad06ad03ee07d81e90a3e04cc28f821d0a022c3c28f812102c6106c32d866b198e1f7c0a08983162e164c52a41218cb612a428d8501174a39fc14181ad024201b20f4c0fb0aae1404587826514c626f41ba81f3131a07a42ed81fe83e70dd420d8e7f025a07cc283863b047509962ab8501161e12a432d826502c63d8c79686ad06ea1f8426083051351058e32d89b7130e331c3ef858f0e2229cc1a4830513f903ee2808b0f01f61ec400f84a90cb60244141897508360dd466387db0fc636d4357850b0a06058c1db429f8d3a296a141c41b174a39fc1b1812d0e3503ee3d884a90cb603ea132cba51cfe0d8c105c12d0551046e037825902362a4410582650a3e0a060a08a5e84cb29ec7b187851c0209862c7824b8eae2aba105ca7b13a218245488539083612a44f8866b15620cfc150824b13460d8415685d5044a2cfc3be820b0f29092e4e88ab1054227c454885390836092c28f8a5f0bea0cfc25488c50cd6035c55482cd143a198c1b682b505de091c39b87830a060eda125c9d115223d8c3c28e010e96072c52f85f513a22ac41508609118a14c406b8aa90b9e1d5c5578591096e28ec31141cb95620a8430484850ba6188a08dc06f04b200342ab81cb14c626f43d8811b0a3e04ce0a08a4c8237106c4ee866b067e04cc4c68225053a046c0ffc593150504ce1ba833f1116223c0bd822f03e618d431d8641095a12bc7a787dd0fb61c641468db50af604b40998d8d140a3d4c72482d703fe385a0f9cf2d0b1e1e7a0f4c2250836) (q (ReplayFast.packedGroup 6 0x86033869d014d006e00d8021085e0eea05fc0bf031d00ae320802a833317947b1419796ce379c11f4193868e24c20c7ca910a7a2a820c1c1310305063627f8aa08307141c3b084191499060655089a3038e04c4372415991c6056410d417d85d603dc60d8c5c82f304c413d8b670a0e106452141638952090a0adc13105d90566098895882a72a7c4b78a8f0a7a054a0aac6710251054e07b81c718b904a6001812913ee194209fcdd305b104f61b78d2882670d1c2dd40bf8a863d5205cc05f02b1029e4b6869b12dd02860be81a10d22063c099409398a62e7c0a98c5c81230244049819b031e068c5f2409381220604641819717ed02460488093033231fa049c183031a2fa2048c1811961017e3bd805f000902060ad8f671255019e4b8869f12dd017e7578112807b1acc01e405d8cea024201dc4d3071500ae32f877080170e0c1994003800602fc02280410102019c3fe40038b722e6c050800b00ba165c00185b102f1000e00582f7001604ac231803b05c6002c02e840b02c6020401585b90b8235945cd80a1027e11dc09e815b02de024c5c38acf170a000c574403b82560c2c0aa8d64801702e42ac8129090602042b285b10ace10445618599163e128421180a700161ffc05f87fd0ff61fdc32f803b07c6105402f41798d0602040ad4163805610042018b8282c31b34465415b8d3a1a6c49341558872053e7b883588277112476180fc81031914040813b017216e42b285b10ace2e6c2088ac3025214cc2cc8b1f08460f44053800b000e019c2928aef066104ee2a88559027e14cc09d413f8c9602fc09f84ea827704ec2ac413f8816017209dc5b91736001c6b240938a6e3acc04941398062074208ace5b022901be0378742826731645ce815318a1046e33f8dc28033006400880170462115a086c4f1008a3ca402e410187f20c92055cdd70156102c0054031806204046eb40e38f32038c0554109978230ec0b28c9c800300e40004105935214844d241018212040418540fb8dee11742308c1281cf118460840c3867e030a06bc4b10d8a13aa063cdc50019030e196834713a902d615a85a6812310ac46f860f03860244325831b0b95024601f8045090100c6004801f012214dc4688d19006215d2052c69d149502462998008811712a43c0407180e2022c0b681571745022e6438153179101c663d8ca502c22eba00fc009001a09e400f406f990a05540b58ba2803f002400f88c8805f0ebc653401f801a00247278675003e01c4037401f803e00ba038c1cf1b1e34ac2ba8e9b0bdd01be1c38008805f17c429a8497021a3a5464b86cf1ec1007e30a85f10a6a125c7398d6f0d9e3a2a004c0070012371c0064007800e0c140048105001a0024003806f005e01c415689750122022c00f81c3018602d200fc00d0012001c037802f00e2024404580a5003e030e30982450d3a2864546899f155614ec3d340a586c6143472c869d1432267c5558a5b0e0a2732045c02f00e225d4156808b0386029405ac9bd1352270c29d837119ad02961ba8cd7048a14ec3d8408b805e01c4692808b003e0294122408b8c2a022a052c69d14322a344cf8a5b0cc6039a048c00d0012001c037802f00e2287455889d113460244557878f0e1e368c3584091800e01bc46285910e45022e24b8e7303663622017cba506a207ac73f802f072604b40a181ad04320914045869d14322a34555853b1bc233141d98ca081172a4450e8ab115522abc4e885fd0542173c358823d0f36368c2d58db50f5e0cf4311851b147501fe3678791012501be00383050d36001c0048105001a01bc333807f068e349416385210d3e286c4e789a10bbe022c3e88323154e35fc52e841908a21634556408b9342273c46087090e220a941a48497155a1e5c2c8806280ff00345d2835103d639fc0178143036e08641a382c70a421a7c5478a1b154e273c556807f0646180c10187d118be331470084e280e30ac4355402f974a0e4c2b3802e80df0e4c3558ba5056100be30a8f09174a39fc6df813b027e06e4017858903ce022a017c351045e185478481d71daa0c242e184aa800f01c4004800d000e0244017838f058a0c1c06181c3063e1ca4052812d020a273454e837500de0d2c546406f8a3e0b0c52d402f805e031c05a8393006a37cc03781c303b2296c50c8aab153a0c7c28f83710bfe082a063c105151902d605a810513d902d6017879f1a4a04144e68a1915562a74142853b051a1f74663402f8cd2163c0178a8d13da28644e6865b1a4a2a74254853b198e1f7412e858d15490246006800900e21a74003c007020a2ac2003c007118a030c05289d105422a442208aa109522abc32f838f058a0c7c09687cb060e27c419f80b501220b3452f40918a3e38b43c287830f122cdc3a586e9012102d62ca80628123174c55785f71552195c12381390c4615cc21d82d102f1001e4f88a91143a001c55785f70fe627441c980351be6070c52f80911541001e4f88a1d1522198c30f833f005e2744150836d1a4a1f2c55084a9016a0d84156800719aa332c0fe8c6109b6334a05aca1d13a20db430a82b5067e02846df858d14be2aa42ae865705de091c35d87370f061c541db8e2d02a20b5a052c38f058a0c7c09d84390d561874120851106c210a412f8d70812307d455784a9042e) (ReplayFast.packedGroup 6 0x446331868e821704dc2a0841b11c10426007855481ff04940f440eb822a1afa071c7bf004102fe06e811281730d9c370830e816708a41bf8d4b1a9e34b2052c3530061024e049800680ef02cc52780a500ee234452640b380ee071452640a7801e156a03bc69b0d3e293c6178a4a803301dc00c80b2812700c4126800c80f701ec34d869f139d024634d895281131a6c54740798a7a151c53340678d3623b202fc6431ca100f625e820d007900ee24282150eb6188a011c09b0e22189c2c3862104d5007630a8da51c7a0fb410784bd07b5006603c8066801f14cc0078c2f0156003c00c801d1b8a36741cf8f27192a0b64011803b1225008e011892311e2242c70188f680771a7c488402383361a7c48488f51c0623ba00ec559001e00642988dc5001a325425884eb0812129200cc00f185e008c00e8019001e00ec34982ff1e7100ee64a8d33016200140b04023801e30bc0078019003a05840118f25015639ba011cdd3000a3254058401d803a14940a5401d801e30bc00c81610ab2003c5cd8693063211c40ce86c90b5e32546e98cad1e4a367401180611ebe1c8c2228527003a07b4753402399ce16ec1d883f0803314940118019001e19c42ac8c2f0a623d7c01d814b1e720c140f8813b0d8100ee7928b9b0b5e34cc6178d9d0ce23d7c208862d0276166418582bf03d63c6c0538975098a15f41708170804700642ac800f0d262e6c011814b07420c141ae8531185e19c47af815b0276057a011c5310ab2003c6998d9d1e4a086400c80b1173616bc61786711ebe02ac0888411061618b409d8599057e059c0f580a7098a15f417081710266064c350810910ba24dc101896680333254007c00f0076017c01185590062006424f872280330224011800700321562044c023006206e42ac40238076003c011805f8a4a2462011c0ab00be00ec00785590a4a257405f80230d3a2a7425183f6804729fc4ae8a0b01ee0e2404485310045022607b8471183605f45cf8c7302d636f4635405f8076003c1ad403b815614942ac805f0942127400784830b1e022434d891b150229ac4f28a531536001c01d841519e218041f1875c8113128c391405f8d36003c29282c68047017c05c8d210125003e2ac851b0a02003c04480230946127405583f702b1022600785590906008c24e84a101561a6c280816f1206245448684191a2e1e142c78627124a18046824023801e020200ccdd7024a038c75a80eb060a008c085400f8a62156400780070032008e6eb841108a6129200cc1b90061003e0118501001e15640a58019026a03fc0448019074a063c048853f004212744a840ff997a29044b88369038e2bf463f8c7d074a03fc1ae4135801e008c00c85010296156409a818d161e02240c7c963074a322a0c6c501026a126c24e802107ee0e94048413592e2063c0c64019826204d44a24003800600620f8c00303e10266001809883ff000c2f641fd80061ed20f9c00304f905fe001817e83d3000c77841e780060a2a0edc003046d0766001823281ff000c07f41d780063c020e5c0030b8d03e600180f88383000c7b541bf8006115a0d9c0031acd068e0018e32830b000c65c41838006342a0c0c003098d05e6001844282cf000c21e4163800611b20adc0031b15054e00182f88243000c274411b8006389a07ec0031d1d037600180dc8187000c3bf40a78006130a03ec0031b51019e00185ca8067000c3284023800619d403380230066003c2ac851b037601f4251858f07ee030c4ab8951014e24fa061c79f0a022c3c0c186ad06ee1f847a784f314e501f6011800f0066156428d80210e6a14040dd8b0f03061ab43f0807d0b221292011c559093a00cc33a81bb0042150c00185590a02126c1fb8e6f1aee02e42388db1003a09540b3802300ea1c4a03ec1a106ee0ef2019c0030cea00cc033c03100ce001a019c003001e297c20c86750a0219ac2ac84830a3625c409881c7018629ec2a08b670302063465b87851b6201f4313858713a232e455885d3006606ec1ee8a910346342426e8121155d030e28d849b12e214040dd83f7031e068a007c531001d02860988b66801f003c0188559061203f2033c2bf1c4d003e2ac80670d36003a044c30501860222048c1310a860ddc645400f8a02052c28d815b197a003c044c003060a0d7458483070276362c0af400f8a02052c1d28089129a25044a385dd001e087c31a8dfa8113000c13a80910ef602840928f6a80cf1a6c03387350ab1019e0b185010ab2120c28d817905b6054c251858f011225344a08959068e198c254806709f606cc0f589328113000c0a9850102f20b6c09880891b62306c6b5807d0e460d1c2dd811b1b7a2c9c1b9818482a705e428080210262022460d869f02a621720b1c69b0ab2126c28d83f702c606ee00184b10cea375c092817e82c712740dc82630bba0084098869f151e21740b189ee8373126c39141799bae388c07140898a02146c16d805f02f202e46498c8317521ab42648d2102d61f4c6468c53000a0c8c2bb8089191d06ce4a6893b128225ac2ee8792835b236c70d88ec832f04c40cb4101857e04020d5c3b907cd068e5488971143a04c40e3827b1bce04f20d0c5f90bfe2aaa0cdc69f1241056649589191226242c47880a789521382033c94d12e2257c4b2865302b1)))) (q (q (ReplayFast.packedGroup 6 0x2b8408e8b60809f039c0288ab30ac2157c027874f022e2bb40688eb509a60b741f3812116a9013e02786f901ae3ad4576811782322d8206bc5630aba035a073c04f0ac6157c2ae82eb16c2047408c8ae115da0c0459982070dfa1be475a80d7859e0b940f28b2a8077146c073400f82ba003c30f8080801f05740a3841502921a7c0078057123219c40f88d9d01ae248c489865f0a721e32007c69f02ba051c2fd81490ba60c1447881171b3a248c038851b001e1a4c699854f06c60b6410c82a11c3e080c61f8cc900760aec58e411782aa1314038402b822e03dc2a383e30055057629984350c3e08142a841478d3e051a0a4c69f090a051e48581c50d3a24320a2ce93038605ba074c17301d1021e0a38145010e071448a4147810e24546178910810f1a7448888d1010d051634f89128253153c00741138d3e2902087c41d083e1a8a084c53d1779040e2668e9b09a10406042806100c503ee3c486f1044103be69082d3099903b6098852104f5037e20a809b0c1208a4336829d0bc2391c05c870d0c7e344a06ac7110dd900761f6801d09e1005606a80151199035606a88cf0d3a037a00ac0d50d36233a002c517028a005400240e7896204a46ec40e38a4a155414b872a81ab035461788ca81bf234446540d5838a1b32002c00501bd031e0028160814f00140534099800a0422007c005001d006e002801a81270014080408d800a0bda042c0050e4501c6002850480df00146bb4063800a118a02dc0050861016600280ec808b00140df4043800a3b62020c0051bd500fe00283e4802700141ed401180c6001600880591b4e031c018800504d209e4006400584d2001406380410026001c0be4013818e09a4002803f0026002440c403f818e09a4002803f008a004423c8009102d004e0208d3b000a0044022803f0026208c40e804307c603ec02d8cff090a14c440a405b8022011401f817109b6039a008c011031a14cc0084043800a031c0ef85230e16354c40a4011800a004c008817d0081004600886928083010c002881f0027031c022804109e20022008c06f00260044038814706321c2c0028043008a00fc02d8085094a18640714085800a010c40f82510dbd01c6038806f0086031c02c80450082016c042856902060c6404684a50e76044a046c0c7008a01042df868302250216063814304d20032038c06f00b23b92037c06f018e016402280410a9e13c404981d080df01bc002804303b6063a037c03f008201bc0de8533000a010c40f80c70022112c6ab82b1101a0a8c038406f8cde01bc0028043018e0164009801100b603bc0188085103e0d642f9853302ba023412b8099188a0e84150881107361a747754085818e057c08784491d8501be01f8041037a010c02c801300de03bc06a80851c9e0ac2042ce4f010903560028043031d02160028043103e031c0088d57101a0a8c0e9406f807e01040de80050086207c06380111cfe355c40682b1054601bc1a986de800b00146928148800b05ec021803f0082016c06a84a5010a00142a985250e1503560bd8059008200fc008801301aa149c0bd805903a215520a4c17b00b2004c008803f008203560a481d10009021602c80d48087010c0638059185e021433b8115000e0742089c4f1000d010e0dc8113185e031c02c80450026004401f805b008637bc2f384a11112061c0a3870b1dd6309c2938425112a3c7c0e58ab9109e060c04d860b11620f8c0e38bf2830f30bc0428677030e031a021cc2f010a19dc0638043030f09a40034043818e0214617811300b2010c0098011007e016c0a3870b1dd61fb444481871ada0b14427809b0e520c641a381c717dd061e617803f018e044c385805900b63bac042887b0a4601040ce8525030d067602c805b185e3bac0638113002600440a38085007e01040ce8319107e0d3c2dd419d985e06741d441df818e148c29088150a2e206a0edc03f0511044e01f8041037a010401f8005022506e634d8084822730bc089808483270e5c006410380b2004c008803f0082016c0a486c70ad10216081808511a2004c008803f0082064c0a380051045064e04280c7022a0032081c8d1185e040a042c8d100b202140e88ced0207031c02c81d1118a001c2698192810b234401f81030372208c38587ed110a0214468854b185e2312042c8d1018e071c008803f03be2fdc250809b011e21dc4258bb5033a021441d41b991a2031c01f80410d8e0454003410391a200fc0208103037a208a0c9c193022a22420cec22b054e1844418419b9b6a23720c9c69d0d3622e20c7c6df103d063602d8f370d0214dc2df84a482fb016402d8eeb0d32208a073c0e719f505c6022803f008231d42308bde818f031c402805b02e214dc4688d8f0b7e35a20b8c0c70a662012081c03f00820012063c0c70d3e30bc40040df81be0b2c0a340fb81f6306200ec2690206170c00e416b853a235a0b0c3fd006504463038e36815b04dc25482b906f6044433d81ee803300640ed80ac825f0cb40e3812f1b9a353c09e4159858a030a06ec0dd1b75035e6ce8c9501ad036606c8dba82af055c36e414d8af2231c48d8541121904ee147854c826b0b3c01840038bd2000a02fc66300bd04ce1348108822b164c0a0814d0b0a12c4094879882271a6c41340c78d362022049c0c70125) (q (ReplayFast.packedGroup 6 0x19601c806480c300e403040478072011a03dc03900f505a601c81a0804300e4010408180720202082c0390209001e01c800682cb00e40f14161807225d20afc0391165057601c835e82b700e450241578072270a0aac03912ad054601c89bc829300e444741478072222a09dc03912a104d601c8918825700e446c4129807223c2093c0391225049601c88f6824300e4491411f8072242a08ec0391201045e01c8926822700e44ae410b807229fa084c03913d9040e01c897081fb00e449540f9807226a2077c03913f903ae01c896881d300e44b640e7807226da06fc0391519037601c8a1881b700e455240d9807229da06bc0391399034601c8ab0819b00e451e40cb80722a72063c0391555031601c88b6818300e41b040bd8072296a05bc039133d02be01c891c815b39c414386c8810700e40418f10814f00a46ce8c951bfa3aec3ce40298362375a013c123036200a401383a4814b00e44d98521136d027601c809c807b38f46e083ed0079023e19582271bf1014e32b8498805f00bc0294003800605e404740a39e82268202cc90d124a0f8c48a4039807214cc2a840398a6e04a4695803900b2133204fc1371915027604e869d0d3e2a8204eca9f0d362a72041c69d022501d634f890880e323d434f88f680db0e0c09b876a80b714840988d8504f5012629e86630cce02b433c80708047008c39687850215008e11480228037003c00bc0f900ad003e735806d001e04a45e181a90265003e0078797009204542ac82c117aa14b409c8080801f003c25c86731cd604542ac807500a2048c6dd852900362f5400b80c702721b4a007ce6b001e187c2928074801f309c2928cd91a4e2f0c2de81b70d2e016c007817480b7149466c84b900b600c203acc271a4e2f0c02884ed19cd01b6339852500da375a038c2b906f612a419b8109095208b2036c1d900e101ae036806b1216147447d40719bb203ba01cc5330aaa049c01c406b91fa003c48b401d803a37041f688e508f213c435380a680cf03ac09a865880cb298c34f8a6080c3244453e8521151901661e084d0809b0264095806280130454004804d1869013e28d8070809b0294006402f875a00ba025c04d11d2012c34e88ec809b013446888ea809b012c03340059cb20014061404b809a30bc4748c95001e239c6bc804a809b30bc4748c95001e239c29a804b8d3e23aa024ce6b03521562023c901001e249a021cdf111b901060f982ac807300e4337815a80731a146bc8d190cde040c74b82df030100ce16c870702d500b619580de805319c406e40278cea05fa012c1af160d0046030808480032d84068802d15da004457080cb000201640198b510072158c2b08027004a1b6c352802900ca3bbc560402780822d840688059005a2bb40278b69033e06545698b05004e01d40578b54805300b4576801115c20164368802880832d84068802d15da004457080cb000201640198b510072158c2b0817b004a1b6c36886a500ca3bbc560802981d204a45b2401196c203440198b51009e13245b280291582004458c80b7017a05b40e680a30de900460198b5100b210340938010805300cc5a884c916ca034402c840d005a2bb42238e75160a00a458c8127008500a60ab804d0139009e1ff85710189000602c803316a200b45768029004e0124025804715c22b043248b19016e2d84020800080b32d845ad802d15da125458c806b00b2032c07a80cd15c10166035802d15da0164569819f16d101665ad8495163201ac06880d7160a013c0668ae11566075c5608b6f08b601640168aed0072030420285630ac213dc2db809f01061dd206bc02d15da06545b440cd824e101402780d709ed01660bd803316a200b45768ab30052009c5708ac1099203f45698191160a17ac73a875300b101ae24a8b1916b603345708127080a00b4576804f00d6035e202803316a200b457687750e9a03142038b5481a300b40208aec819b2da40168aed0196101426d83d6818b15842af84df07cd00ce2b0855d006603645b040b7805a2bb40c48b6880d7010427b40338066100c5b0406980623592019cb61005a2bb4019804189b62da2019c73f0eee013c27b402d809e15842ae811700822d440168ae101a2134c5b0840300d100b608b80b700a22c140208b51005a158c2b080cd006606bc569803700d61a8c3a080e68067045c01980b7822e04745828b69016e2b8406880c509a604945aa40b781b604745828b69036a2b4c0208b5116c2100c58c804f01ae1cfc37980b7023e029a08ec04116a22d842018b19023a2b8406b8e8308fd04760208b5116c2100c08b85610abe157406884d3018a11d45aa40c5963204740628b5b081201ba08ec11701a2134c0208b5116c2100c06d8b191566047416e8120824b01045a883fb0abe06ac39e878b01b605ec58c81b5036e2b4c5a684650275036e58c8b61022e388c570804116a2013c20180d70e7e1ccc3bb86d709ee11fc2698c1b160900ce6dd80db1cba2acc25e8032823f05940a8816915822c142388b64823b05ec018811e822f045c5a88041824a010208bc2ff169a04941808b3316c20bac2b185610abe157420183cf0e921d04380874d041209c4569840f08162d541f384d916d1039e5b085610aba036620183ce81af15842ae83ce80a306a406c404f809e) (ReplayFast.packedGroup 6 0x15430a807d016e333402140558016125c280801f0792034c02a4047860a011a022c03f01d20ddc00f812d005e037406f852f0552035c12d8168807f002c01780dd192a00fa005c01f025a00bc06e80df01b2002c02280d10cb6151403680cb09521c741bb80e9007f00fc08b406d81be036402280d10a8a196c005801f025a00bc06e8143022e03a40e38377020e3d3406b87e10fc6096c1c682410dde1abc0638327034e0c5c04a81f516be09da022c00b005e3c9406e400b8016003408b400b819a036400f802f01ba037c0748547022e3adc01b80d718ee033c06380d10c02002c021c3050211007e01780dd01be007c0688f250d2603341cd839d192a035c07480d90a8e045c01bc1c7065a397a00fc0e501be00dc2a4801f01d100de0728d2501ca007c065809f01ca037c32d802f01ba03a40718097006e0f7468480eb01ae07d46638045011500de07480e3013e037c02187db1b6a237420c8037008b106405e84130b56039430a80df00ea03a40718ed70d1201141d380ad00fa0582022c02f01ba394c10880cd1602023c0d180b68087037c32d802f01ba331c06b8e53060a03340368108806f02ec06f84a90cb6139427380f301ea15fc03a80e31dae039422d802f01ba057c06280bd092e324424687690eca1bfc01b804311ba1ab43f08cc70d1a035c10485a51ca607543db80cc8087057c06285ab021e07dc0ea80d70f6e011201bc4050cb600dc249810300861bc42d18c38812f01d406384f30fbe380404b86d8820700dc24981a6812f032c07180df00ea031c27987db1b6a237420f826f0fbe380408180970dc5040e01780dd01be394c08180cc812f037c1ef807509e61f84377815f01ae07ec100811316c6025c0e481a6822701d40d281c7022d03ae30a85888177039403a80df0cb600bc06e876d0ede36d43ee84f3198e1a3406380d70b46394c05d88dd019a04dc074409f81ca027c00fc01f022d027e03a80e901d6027c06640eb80ea00bc06e82c51ca60c9411782ad02c2335a072c0d901d603a434480e480eb1a24017836b00e9040e6c0811681d703ac066860501be044c0818108822700bc18280dc81d7181406f85450cb60ddc34687e10dde00bc06e82c51ca6035c08b823f0186032a067c02f0f5a0372017c0cf005e03a40758dc501a103ae34480ea819f033c075c02f01d203960038116819f00bc0748c9501b2033406f839f01ae380c6ce80c6805f0bac0bd80cf005e0342067c0eb01ca12cc0b380df0a92033a081c00b022d03ae06f810901ca0ad41c480f70cc6349406c87470fba0a3417940e58196037c2a481170262071c11082490dd6168c0cd40e38262045a070c09b17c500be64a8b9b1b3a186c01740cf819a04bc08b40c9824e03dc09440ad81ae1f1c06f40a7860a01a404c407581ba01d4022ce530199004e11a80e10cea011435580130c5635f2048c253144228b40cc8a26810f000400680ce80eb03441ba80d680e7013401040678082040a02fc13b01222e6c09d860d0d3e253a023c6750482068c06040418082038c0894041992a04ec01e81551b3a03ac29c841b0cbe1d5c039878c807f3a4c0034039807a3714016c00d0001008e1a38341009600b401183470682012c01c8e7f01320cd4349403986820d1c02583450d3e040446b402d82020202011c347000300b40a08081000200b40a0811700721a4c64a803d06c6047c043803f02520c143d68f2700ae0b6400a8023026900fe64a811f1a66367416c8e03024100b6000802d01fa32540268046805b000434e804d022d00060338001009a1a7c01c832f014e3ce2000c305009a053c01c832f0d3e012c32a803f005a020401e80c9010e00042548057122d00062a3817b00020adc22d866d00be23bc3d682d901362e6c0568c04807f013403a8c95010100ce24e8580805b019c01c832f0d3e013446b8c95121200f4064803311fe00b469982d8807b00f43494033992a242401c88d7044e1a4c1b1867102ba021c0648547007e245c5cd84250b5e186c020803319a9032600a80a7873e3c9c6ce82d911de0de44904039824a0324617803880cf01340404059945a0adc4f0402b8056256a01fc4a91d9500ae53e89c114ce00ac54b402f805e037a01ec0a7013100be42e80e901ae036401580c68033148449a4003845e19d42f48581054e061400c800311e5006633a82951ca60e340b18ae316de05140174003854e18442f4867500060a447a5839303ce35ca001c58f054e0bac1178675007a355400c80031de900f615389250cc2157c11780fd0cce1e6c3d187170e4a00f40d9891b007e03940bd8393064e0d446f1804b03ea195415a81230f720bd42548066807f249433a803d0346243430081b3030a00fc3d187250f421d8c20982a70c22198400a814d06de05bc7a5809508d6046c02c416f85d607d46aa856f189a012a01ec7a30e4a1e6c38b82a7124a1984175867501fa07fc1b1803d03ea35542b78cd106a2012a01ec26705360c9c1a881dd08de012a00cc9250cc22434300867502de00f415386110bd200647a5416f854e08bc1c98de3007b07d42c1401d807a0072015c2030c0600aa091c2b505ad009e0918027161607020b6c5470a8229f202ac753099900de01b805482d710440424071819a0ae406e4039807201c2035c03900d5))) (q (ReplayFast.packedGroup 6 0xc00783050251003e001801101fa005c02580c1004e04d400d8127003a04a40078dcb025a013c297401d8952000c00880fd0cb619a400b812b0072007401080ae803700e401d4017804e000c09a804f000600e400d80fd007600fc093811d0cb612a429d8d110f0a1ab470087e1198e0b640198019023e1d5c09040038d3600e40218039003600040018013009619540118039007600fc02789151206177433e87cf0f920a346e88e510c5223cc0ac891a800700e400b803b0005005e0008dc50182012c32a80230072236c0278025002e008448f40178f9e1c643e88709000233340f0800f1c19000e01c8001008e012c32a8667000623cc183801e8007000401c804700060b6448a8017009600bc00c8924805f000401c80b50c9a2434254802f123500e601c80118022000201ecd650131003e120800e805300f40098039000e00a404c403d80260e74002803d010d004e009869f0089004e0208072800b187c002400b8026002a023cced0015000e001800a806700cc00540098012002a022c04d0015010e080800a807f0504005403b822a002a01cc61f010100be02e800a805b01fc005402b9e5e002a010c5930015007e031800a803730bc00540198b1e002a00bc5e90015005624e800a802330bc002400f801e004400a8695000e0b6200ac011005a0b62008c115001f01ec002c693192a3c14008839505b20e441cb8005001e01ac0b28105007a0052002cdd31aa6001464a800f801e00440ab801101ce0b643448dc51e4a019c07c8541038e028409887890de204f401e8150800b001464a80110d1237146e9803d1e4a04fc08280a5002a006403340158016005434f8156802b1484098841b0a82054407d88dc80231a240058693072e1a7c033800b054209b4157869f192a1a4c1cb80b1007a0e44008809b002a2fb40e380c90ea22f6a00acc9504da1a4c1cb800b0162004404d82a1055e1a7c01e83911cba2f6c06480150a8e300a00acc9504da1a4c1cb800b0162004404d82a1055e300401e839106c6071c34f815b0292051c5f68e5d17b604640468bff090a122c24480770d7200bc0fc810b04e6035411f4011992a00f4032800b054232543498391072e09b433a8015002203dc34f80ee802b00f407f4011992a00f46ce8e87055e318c63284d918cd003e34f800b802e19c4007850100160054349803d06c63254010801b1e4a054c17e84b507de00447188091004604dc0154011802e006c792800b0022003a00dc017007a3254010869306c600540bd800f0a02002c42e801b00ca2444030818b032e289c6e989ba803700540bd885d002e00f464a80210016003c00f8001001e00540058017007a3254010817b10ba007c6e982d90036242200fc1310442379c076401b802e325400a817b1ba602c442e80f7007a19c407f802101c1005e005800f0036005c290801e806f14fc38e402f8a4e1542016c193000d007e00f89288057167c18985a11a99009e29284bf1aba354c2a88ead1a4a10342c984a4804b06b407e401d8aba014a00bc01f1252026400b830500d1005e00f8017151e02642588015001e04c40bd85010376375c0a5837d004d005e0128015001e04c400b801f02f6002c076805b0f12195432986e913de2a9c0bb8305003a028c42e81eb009228fa012c1c70029008600a800f0a7a15045304017803e002c2ee85d700490056015801500be3254010401580560054005802b0046003c290869b12de00f44aa84730f0a1ab470087d3064625842c68016805700e404080ab000d009652e801d154d003e0128057004a12cc0b3800f1e0a009200bc75712cd003e00b82eb00560df40128673001e002c1d28021010614946928d5d017e16cc04482b90016199c33180f718de31b46388af109aa19e43dc871f05e500ae007802c804b00944ad802b145a371404e402b804a256c007830d001a245a012c09d001e005c0bd8c95005628b46e9802480571a4c1b1800f14fa005c07b866300160ae4179871f1a3a084c48b400f805e005c175800e802f00ac01b803b002e217201dc27f001d00de015802f807a0272015c02b141200bc096800b004602743d686931e4a32544e0839d060a28b4533860912b6278402c816d013602cc1da80b8805f00ac5048a7d013a3c9c3d68c951c86256c4e08a6700f228b401b8916805700ac78a802c805712cc339885d0a4a030c0fe8dd505923662012cd9d0055007e34d800a803b00741ec853109a100762ca806e8037008c00540118a420002005c00b060a0042005c00b00230094034811680170094005803d01a203741b8865d003e006c0658011011a00bc06c801d022e031c0b484f30fbe1f6c7008d1d0d621b642c1821f01ae0f740fa80cd006a336a017c00b007a034406e83710cba006c0658f4f0fba0a3401782f301e2375c005402f81ba006c065800b0c8201c4270867500750096099800a803f006c065800b003e036429f803d01a1007e00d80cb192a03442a180e9001604cc0e7810d022e04e4012816b05f6021200dc01b0017007c692800a803f045c017801f001a052a017c03f019600bc0ac80dc807f002c01780dd007e3914068403f807e03a408b81c701be14f4005801f025a00bc06e8377008a146c28f80bd092e10846bd80db008e035c08887df0fc21c2437781a7012a) (q (ReplayFast.packedGroup 3 0x2401e4003800600f4055800c80070264002803d02f600c400380290126001401e8007014e014408640018006004407e800100260ddc0058d250006006c093801101fa00e408f8f4d0fbe38043ab80148017002c0018135007200fc08e80010026004407e8543009e00ec09384a91a221ab43f084f30029002e0008013000600441bb80fc8003000401c803b0006009c09a800f057e004407e8017025600e4093865b0a7600741b8800b05b21ef4101801580320482005c003004e04d409384a9002203f429d865b002e00e46ba8393025a00dc08f80150056002c01a80a9005a11e4677811d041a2f4c64b83ca803b) (ReplayFast.packedGroup 0 0x10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22817 : (runProg 6 (evenMask 217) (s22817,get4 s22817 0) p22817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h32 h64 h72 h78 h96 h106 h111 h112 h123 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u112 (R u106 Z2280 106) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u84 := (R u116 (R u92 (R u68 Z1016 68) 92) 116)
  have u28 := (R u92 Z1394 92)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s22817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4036 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,Z5476,Z930,Z930⟩,⟨(R u4 Z1831 4),(R Z6977 u108 108),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2818 53)⟩,⟨⟨Z228,Z4540,Z228,Z228⟩,⟨Z1160,Z5795,Z1160,Z1160⟩,⟨(R Z2029 u111 111),Z7303,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z526,(R Z4847 u78 78),Z526,Z526⟩,⟨(R u92 Z1375 92),Z6244,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2295,(R Z7827 u111 111),Z2295,Z2295⟩,Z3505⟩,⟨⟨Z708,Z5113,Z708,Z708⟩,⟨Z1568,(R Z6642 u111 111),Z1568,Z1568⟩,(R Z2634 u52 52),Z3735⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z5538,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1900 117),Z7058,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u64 Z2879 64)⟩,⟨⟨Z304,Z4686,Z304,Z304⟩,⟨(R u32 Z1191 32),Z5837,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2070 112),(R Z7420 u111 111),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u64 (R (R Z3285 u48 48) u60 60) 64)⟩,⟨⟨(R u68 Z574 68),(R Z4894 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1497,Z6316,Z1497,Z1497⟩,Z2358,Z3575⟩,⟨⟨Z724,Z5189,Z724,Z724⟩,⟨(R Z1600 u96 96),Z6764,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u53 Z2725 53),Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4198,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,Z5586,Z1082,Z1082⟩,⟨Z1949,Z7108,Z1949,Z1949⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z347 4),Z4720,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5989,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),Z7570,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375⟩,⟨⟨Z640,Z4965,Z640,Z640⟩,⟨(R u32 Z1513 32),Z6454,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2416,Z3632⟩,⟨⟨(R Z756 u111 111),Z5288,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u65 Z1694 65),Z6808,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2747 117),Z3854⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4364,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,Z5721,Z1123,Z1123⟩,⟨Z1986,Z7228,Z1986,Z1986⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z431 65),(R Z4780 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1325 92),Z6129,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨Z2200,(R Z7738 u111 111),Z2200,Z2200⟩,Z3430⟩,⟨⟨Z661,Z5043,Z661,Z661⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6549 u108 108),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3684⟩,⟨⟨Z882,Z5393,Z882,Z882⟩,⟨Z1776,Z6913,Z1776,Z1776⟩,(R u53 Z2763 53),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4048 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z5484,Z943,Z943⟩,⟨(R u68 Z1851 68),(R Z7006 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2822 53)⟩,⟨⟨Z250,Z4552,Z250,Z250⟩,⟨Z1165,Z5809,Z1165,Z1165⟩,⟨Z2036,Z7358,Z2036,Z2036⟩,Z3211⟩,⟨⟨Z538,(R Z4855 u78 78),Z538,Z538⟩,⟨(R u124 (R u92 Z1436 92) 124),Z6256,(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩,Z2320,Z3531⟩,⟨⟨Z712,Z5147,Z712,Z712⟩,⟨Z1572,(R Z6692 u111 111),Z1572,Z1572⟩,(R Z2665 u123 123),Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4122,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1038 53),Z5557,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1909 117),Z7069,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u116 Z2898 116)⟩,⟨⟨Z327,Z4694,Z327,Z327⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),Z5862,(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u57 Z2095 57),Z7449,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3331⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4900 u78 78),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u32 Z1501 32),(R Z6340 u111 111),(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u112 Z2377 112),Z3591⟩,⟨⟨Z732,Z5220,Z732,Z732⟩,⟨(R Z1604 u96 96),(R Z6776 u111 111),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u53 Z2732 53),Z3805⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4246,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1095,Z5662,Z1095,Z1095⟩,⟨Z1965,(R Z7134 u111 111),Z1965,Z1965⟩,(R u121 Z2941 121)⟩,⟨⟨Z387,(R Z4743 u78 78),Z387,Z387⟩,⟨(R u121 Z1277 121),Z6002,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2180 106),(R Z7618 u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3384⟩,⟨⟨(R Z647 u78 78),Z4994,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1517,(R Z6474 u108 108),Z1517,Z1517⟩,Z2420,Z3639⟩,⟨⟨(R u32 Z766 32),Z5303,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1706,Z6825,Z1706,Z1706⟩,(R u117 Z2751 117),Z3873⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4414,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1127,Z5730,Z1127,Z1127⟩,⟨Z2001,Z7250,Z2001,Z2001⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z464 u42 42),(R Z4795 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1339 u122 122),(R Z6158 u111 111),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2230,(R Z7771 u108 108),Z2230,Z2230⟩,Z3458⟩,⟨⟨Z665,Z5049,Z665,Z665⟩,⟨(R u32 Z1556 32),(R Z6557 u111 111),(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3691⟩,⟨⟨Z897,Z5407,Z897,Z897⟩,⟨Z1796,Z6923,Z1796,Z1796⟩,(R u117 Z2783 117),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4056,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z5498,Z961,Z961⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z7017 u108 108),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u117 Z2836 117)⟩,⟨⟨(R Z277 u72 72),Z4616,(R Z277 u72 72),(R Z277 u72 72)⟩,⟨Z1177,Z5816,Z1177,Z1177⟩,⟨(R Z2054 u48 48),(R Z7385 u111 111),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z544,(R Z4872 u78 78),Z544,Z544⟩,⟨Z1470,(R Z6284 u111 111),Z1470,Z1470⟩,(R Z2342 u111 111),Z3540⟩,⟨⟨Z716,Z5166,Z716,Z716⟩,⟨Z1592,Z6733,Z1592,Z1592⟩,(R u124 (R u116 Z2700 116) 124),Z3775⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4134,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),Z5565,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),Z7078,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z332 u72 72),Z4708,(R Z332 u72 72),(R Z332 u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5871,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7458 u111 111),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3341⟩,⟨⟨Z603,Z4919,Z603,Z603⟩,⟨Z1505,Z6370,Z1505,Z1505⟩,(R u112 (R u106 Z2385 106) 112),Z3596⟩,⟨⟨Z737,Z5256,Z737,Z737⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6783,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u117 Z2738 117),Z3829⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4298,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1102,Z5685,Z1102,Z1102⟩,⟨Z1972,Z7179,Z1972,Z1972⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z415 65),(R Z4751 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,Z6042,Z1296,Z1296⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z7646,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,Z3413⟩,⟨⟨Z653,Z5010,Z653,Z653⟩,⟨Z1531,Z6537,Z1531,Z1531⟩,(R (R u112 (R (R Z2501 u108 108) u111 111) 112) u128 128),Z3645⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),Z5312,(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨(R Z1738 u42 42),(R Z6851 u108 108),(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R u53 Z2755 53),Z3877⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4490,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,Z5743,Z1146,Z1146⟩,⟨Z2013,Z7261,Z2013,Z2013⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z493,(R Z4811 u78 78),Z493,Z493⟩,⟨(R Z1363 u28 28),Z6197,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z7788 u108 108) u111 111),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z2240 u108 108) u111 111) u123 123)⟩,Z3467⟩,⟨⟨Z669,Z5056,Z669,Z669⟩,⟨(R u32 Z1560 32),(R Z6592 u111 111),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R Z2581 u52 52),Z3721⟩,⟨⟨(R Z914 u84 84),Z5417,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1814,Z6937,Z1814,Z1814⟩,(R u117 Z2787 117),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),Z5504,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u53 Z1879 53),(R Z7031 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2846 117)⟩,⟨⟨Z290,Z4644,Z290,Z290⟩,⟨Z1181,Z5830,Z1181,Z1181⟩,⟨Z2059,Z7402,Z2059,Z2059⟩,(R u64 Z3266 64)⟩,⟨⟨(R u4 Z555 4),(R Z4881 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,Z6309,Z1476,Z1476⟩,(R Z2347 u111 111),Z3566⟩,⟨⟨Z720,Z5181,Z720,Z720⟩,⟨Z1596,(R Z6745 u111 111),Z1596,Z1596⟩,(R u116 (R Z2715 u84 84) 116),Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4182,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),Z5579,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,Z7095,Z1935,Z1935⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z340 4),Z4716,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1248 57),Z5966,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z7502,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3355⟩,⟨⟨Z624,Z4936,Z624,Z624⟩,⟨Z1509,Z6418,Z1509,Z1509⟩,Z2412,Z3616⟩,⟨⟨Z745,Z5267,Z745,Z745⟩,⟨(R u1 Z1663 1),Z6794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2742 117),Z3835⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4312,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,Z5700,Z1113,Z1113⟩,⟨Z1976,Z7193,Z1976,Z1976⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z424 65),(R Z4766 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1313,Z6070,Z1313,Z1313⟩,⟨Z2194,Z7660,Z2194,Z2194⟩,Z3422⟩,⟨⟨Z657,Z5028,Z657,Z657⟩,⟨(R (R Z1547 u78 78) u96 96),Z6544,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R (R u112 (R (R Z2505 u108 108) u111 111) 112) u128 128),Z3675⟩,⟨⟨(R u65 Z851 65),Z5371,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1755 106),Z6902,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2759 53),Z3881⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4510,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1154,Z5749,Z1154,Z1154⟩,⟨(R Z2025 u111 111),Z7294,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u64 Z3170 64)⟩,⟨⟨Z514,(R Z4825 u78 78),Z514,Z514⟩,⟨(R u92 Z1368 92),(R Z6214 u108 108),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R (R Z2265 u42 42) u48 48) u60 60),(R Z7805 u111 111),(R (R (R Z2265 u42 42) u48 48) u60 60),(R (R (R Z2265 u42 42) u48 48) u60 60)⟩,Z3489⟩,⟨⟨Z677,Z5084,Z677,Z677⟩,⟨Z1564,Z6614,Z1564,Z1564⟩,(R u116 Z2599 116),Z3727⟩,⟨⟨Z922,Z5452,Z922,Z922⟩,⟨Z1818,Z6953,Z1818,Z1818⟩,(R u53 Z2808 53),(R Z4006 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4042 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z5477,Z935,Z935⟩,⟨(R u4 Z1833 4),(R Z6979 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2819 53)⟩,⟨⟨Z237,Z4546,Z237,Z237⟩,⟨Z1161,Z5805,Z1161,Z1161⟩,⟨Z2030,(R Z7304 u111 111),Z2030,Z2030⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z529,(R Z4848 u78 78),Z529,Z529⟩,⟨(R Z1393 u123 123),Z6246,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2316,(R Z7837 u111 111),Z2316,Z2316⟩,Z3527⟩,⟨⟨Z709,Z5136,Z709,Z709⟩,⟨Z1569,(R Z6654 u108 108),Z1569,Z1569⟩,(R Z2635 u52 52),Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5540,Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z7064,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R Z2882 u52 52)⟩,⟨⟨Z306,Z4688,Z306,Z306⟩,⟨(R u32 Z1197 32),Z5856,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u112 Z2073 112),Z7424,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3317⟩,⟨⟨(R u68 Z577 68),(R Z4896 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1498,Z6318,Z1498,Z1498⟩,Z2368,Z3577⟩,⟨⟨Z725,Z5192,Z725,Z725⟩,⟨(R Z1601 u96 96),Z6767,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2728 53),Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4206,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,Z5654,Z1088,Z1088⟩,⟨Z1954,Z7109,Z1954,Z1954⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z351 4),Z4730,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5990,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2167 106),(R Z7575 u111 111),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3376⟩,⟨⟨Z641,Z4975,Z641,Z641⟩,⟨(R u32 Z1514 32),Z6456,(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2417,Z3633⟩,⟨⟨(R Z757 u111 111),Z5290,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u65 Z1698 65),Z6810,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2748 117),Z3861⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),Z4366,(R (R (R u68 Z174 68) u72 72) u84 84),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨Z1124,Z5723,Z1124,Z1124⟩,⟨Z1990,Z7231,Z1990,Z1990⟩,(R u57 Z3015 57)⟩,⟨⟨Z440,(R Z4782 u78 78),Z440,Z440⟩,⟨(R u92 Z1326 92),Z6134,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2207,(R Z7749 u108 108),Z2207,Z2207⟩,Z3441⟩,⟨⟨Z662,Z5045,Z662,Z662⟩,⟨Z1553,(R Z6552 u108 108),Z1553,Z1553⟩,(R u57 (R u53 Z2525 53) 57),Z3686⟩,⟨⟨Z885,Z5395,Z885,Z885⟩,⟨Z1782,(R Z6914 u111 111),Z1782,Z1782⟩,(R u117 Z2780 117),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z5486,Z954,Z954⟩,⟨(R u116 (R u68 Z1854 68) 116),Z7009,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u117 Z2833 117)⟩,⟨⟨Z264,Z4613,Z264,Z264⟩,⟨Z1169,Z5810,Z1169,Z1169⟩,⟨Z2040,(R Z7367 u111 111),Z2040,Z2040⟩,(R u64 Z3221 64)⟩,⟨⟨Z540,(R Z4857 u78 78),Z540,Z540⟩,⟨(R (R u92 (R Z1441 u84 84) 92) u96 96),Z6260,(R (R u92 (R Z1441 u84 84) 92) u96 96),(R (R u92 (R Z1441 u84 84) 92) u96 96)⟩,Z2321,Z3536⟩,⟨⟨Z713,Z5159,Z713,Z713⟩,⟨Z1573,Z6716,Z1573,Z1573⟩,(R u116 Z2693 116),Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4126,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),Z5558,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),Z7070,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2901⟩,⟨⟨(R Z328 u72 72),Z4702,(R Z328 u72 72),(R Z328 u72 72)⟩,⟨(R (R Z1231 u72 72) u84 84),Z5864,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u57 Z2097 57),(R Z7450 u111 111),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3335⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R Z4903 u78 78),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R u32 Z1502 32),Z6361,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u106 Z2379 106),Z3593⟩,⟨⟨Z733,Z5221,Z733,Z733⟩,⟨(R u32 Z1608 32),Z6779,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u53 Z2735 53),Z3806⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4248,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1097,Z5676,Z1097,Z1097⟩,⟨Z1966,Z7137,Z1966,Z1966⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z389 1),(R Z4747 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z6010 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z7643,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,Z3385⟩,⟨⟨(R Z648 u78 78),Z5000,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1518,(R Z6484 u111 111),Z1518,Z1518⟩,Z2421,Z3641⟩,⟨⟨(R u32 Z770 32),Z5305,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1712,Z6839,Z1712,Z1712⟩,(R u117 Z2752 117),Z3874⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4416,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1128,Z5731,Z1128,Z1128⟩,⟨Z2003,(R Z7254 u111 111),Z2003,Z2003⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u106 Z476 106),(R Z4797 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1341,Z6182,Z1341,Z1341⟩,⟨(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z7773 u111 111),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z2236 u108 108) u111 111) u123 123)⟩,Z3462⟩,⟨⟨Z666,Z5050,Z666,Z666⟩,⟨(R u32 Z1557 32),Z6570,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 (R u117 Z2551 117) 121),Z3696⟩,⟨⟨Z908,Z5411,Z908,Z908⟩,⟨Z1803,(R Z6929 u111 111),Z1803,Z1803⟩,(R u117 Z2784 117),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4062,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z5499,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z7018,Z1871,Z1871⟩,(R u117 Z2843 117)⟩,⟨⟨(R (R Z280 u72 72) u78 78),Z4618,(R (R Z280 u72 72) u78 78),(R (R Z280 u72 72) u78 78)⟩,⟨Z1178,Z5826,Z1178,Z1178⟩,⟨(R Z2055 u48 48),(R (R Z7389 u108 108) u111 111),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z545,(R Z4874 u78 78),Z545,Z545⟩,⟨Z1471,Z6294,Z1471,Z1471⟩,(R Z2344 u111 111),Z3546⟩,⟨⟨Z717,Z5171,Z717,Z717⟩,⟨Z1593,Z6736,Z1593,Z1593⟩,(R u124 (R u116 Z2703 116) 124),Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4142,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),Z5575,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1919,(R Z7079 u111 111),Z1919,Z1919⟩,(R u57 Z2916 57)⟩,⟨⟨Z333,Z4713,Z333,Z333⟩,⟨Z1235,Z5914,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7471 u111 111),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3351⟩,⟨⟨Z608,Z4920,Z608,Z608⟩,⟨Z1506,Z6409,Z1506,Z1506⟩,(R u112 (R u106 Z2386 106) 112),Z3613⟩,⟨⟨Z739,Z5260,Z739,Z739⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6789,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R u117 Z2739 117),Z3830⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4306,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1104,Z5686,Z1104,Z1104⟩,⟨Z1973,(R Z7185 u111 111),Z1973,Z1973⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z418 65),(R Z4752 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1305,Z6061,Z1305,Z1305⟩,⟨Z2189,(R Z7647 u108 108),Z2189,Z2189⟩,Z3415⟩,⟨⟨Z654,Z5011,Z654,Z654⟩,⟨Z1533,Z6538,Z1533,Z1533⟩,(R u112 (R (R Z2502 u108 108) u111 111) 112),Z3647⟩,⟨⟨(R u1 Z814 1),Z5325,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1743 106),(R Z6853 u111 111),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2756 53),Z3878⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4498,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1150,Z5745,Z1150,Z1150⟩,⟨Z2016,(R Z7262 u111 111),Z2016,Z2016⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z500,(R Z4812 u78 78),Z500,Z500⟩,⟨(R Z1364 u28 28),Z6202,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2241 u111 111) u123 123),(R Z7791 u111 111),(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3470⟩,⟨⟨Z670,Z5067,Z670,Z670⟩,⟨(R u32 Z1561 32),Z6602,(R u32 Z1561 32),(R u32 Z1561 32)⟩,(R Z2582 u52 52),Z3722⟩,⟨⟨(R Z916 u84 84),Z5427,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1815,Z6939,Z1815,Z1815⟩,(R u117 Z2788 117),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5505,Z969,Z969⟩,⟨(R u53 Z1885 53),Z7038,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2847 117)⟩,⟨⟨Z301,Z4646,Z301,Z301⟩,⟨Z1182,Z5831,Z1182,Z1182⟩,⟨(R u112 Z2061 112),Z7411,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u4 Z557 4),(R Z4882 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1487,Z6310,Z1487,Z1487⟩,Z2348,Z3568⟩,⟨⟨Z721,Z5182,Z721,Z721⟩,⟨Z1597,Z6749,Z1597,Z1597⟩,(R u53 Z2721 53),Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4184,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),Z5580,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z7097,Z1937,Z1937⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z341 4),Z4717,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1251 57),Z5970,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2123 121),Z7522,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3357⟩,⟨⟨Z637,Z4951,Z637,Z637⟩,⟨Z1510,Z6422,Z1510,Z1510⟩,Z2413,Z3619⟩,⟨⟨Z748,Z5281,Z748,Z748⟩,⟨Z1680,Z6796,Z1680,Z1680⟩,(R u117 Z2743 117),Z3837⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4354,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,Z5703,Z1114,Z1114⟩,⟨Z1977,Z7198,Z1977,Z1977⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z427 65),(R Z4767 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1316 92),Z6074,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2196,Z7661,Z2196,Z2196⟩,Z3424⟩,⟨⟨Z658,Z5032,Z658,Z658⟩,⟨(R Z1548 u96 96),Z6545,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R (R u112 (R Z2506 u108 108) 112) u128 128),Z3677⟩,⟨⟨Z859,Z5372,Z859,Z859⟩,⟨Z1761,Z6905,Z1761,Z1761⟩,(R u53 Z2760 53),Z3882⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4512,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1155,Z5752,Z1155,Z1155⟩,⟨Z2026,Z7295,Z2026,Z2026⟩,(R u64 Z3171 64)⟩,⟨⟨Z515,(R Z4838 u78 78),Z515,Z515⟩,⟨(R u92 Z1370 92),(R Z6222 u111 111),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7818 u108 108),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3498⟩,⟨⟨Z705,Z5096,Z705,Z705⟩,⟨Z1565,(R Z6618 u111 111),Z1565,Z1565⟩,(R u116 Z2602 116),Z3729⟩,⟨⟨Z924,Z5460,Z924,Z924⟩,⟨(R u4 Z1822 4),Z6972,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2809 53),(R Z4008 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4044 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,Z5479,Z938,Z938⟩,⟨(R u4 Z1836 4),(R Z6998 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2820 53)⟩,⟨⟨Z248,Z4548,Z248,Z248⟩,⟨Z1163,Z5806,Z1163,Z1163⟩,⟨Z2033,Z7333,Z2033,Z2033⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z531,(R Z4850 u78 78),Z531,Z531⟩,⟨(R u124 (R u92 Z1424 92) 124),Z6253,(R u124 (R u92 Z1424 92) 124),(R u124 (R u92 Z1424 92) 124)⟩,Z2318,Z3528⟩,⟨⟨Z710,Z5142,Z710,Z710⟩,⟨Z1570,(R Z6662 u111 111),Z1570,Z1570⟩,Z2639,Z3738⟩⟩,⟨⟨⟨Z35,Z4118,Z35,Z35⟩,⟨(R u53 Z1027 53),Z5541,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1905 117),(R Z7065 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u116 Z2891 116)⟩,⟨⟨Z321,Z4690,Z321,Z321⟩,⟨Z1205,Z5858,Z1205,Z1205⟩,⟨(R Z2079 u72 72),Z7430,(R Z2079 u72 72),(R Z2079 u72 72)⟩,Z3319⟩,⟨⟨(R u92 (R u68 Z580 68) 92),(R Z4897 u78 78),(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨Z1499,Z6319,Z1499,Z1499⟩,(R u112 (R u106 Z2375 106) 112),Z3579⟩,⟨⟨Z728,Z5214,Z728,Z728⟩,⟨(R Z1602 u96 96),Z6769,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u53 Z2729 53),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4230,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1090,Z5655,Z1090,Z1090⟩,⟨Z1961,Z7114,Z1961,Z1961⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z352 4),Z4732,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),Z5994,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2169 106),(R Z7594 u111 111),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3380⟩,⟨⟨Z645,Z4977,Z645,Z645⟩,⟨(R u32 Z1515 32),Z6460,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2418,Z3635⟩,⟨⟨Z758,Z5291,Z758,Z758⟩,⟨(R u65 Z1700 65),Z6819,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2749 117),Z3866⟩⟩,⟨⟨⟨Z175,Z4368,Z175,Z175⟩,⟨Z1125,Z5724,Z1125,Z1125⟩,⟨Z1995,(R Z7233 u108 108),Z1995,Z1995⟩,Z3105⟩,⟨⟨Z461,(R Z4783 u78 78),Z461,Z461⟩,⟨(R u92 Z1328 92),Z6138,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2210,(R Z7751 u111 111),Z2210,Z2210⟩,Z3451⟩,⟨⟨Z663,Z5046,Z663,Z663⟩,⟨(R u32 Z1554 32),Z6553,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3689⟩,⟨⟨Z888,Z5396,Z888,Z888⟩,⟨Z1787,Z6917,Z1787,Z1787⟩,(R u117 Z2781 117),Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z5487,Z956,Z956⟩,⟨(R u68 Z1857 68),Z7010,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2834 117)⟩,⟨⟨(R (R Z275 u72 72) u78 78),Z4614,(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨Z1172,Z5812,Z1172,Z1172⟩,⟨(R Z2051 u48 48),(R Z7374 u111 111),(R Z2051 u48 48),(R Z2051 u48 48)⟩,Z3237⟩,⟨⟨Z541,(R Z4858 u78 78),Z541,Z541⟩,⟨Z1447,Z6262,Z1447,Z1447⟩,Z2328,Z3538⟩,⟨⟨Z714,Z5163,Z714,Z714⟩,⟨Z1590,Z6725,Z1590,Z1590⟩,(R u124 (R u116 Z2694 116) 124),Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4128,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),Z5562,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1913 117),Z7072,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u116 Z2904 116)⟩,⟨⟨(R Z329 u72 72),Z4704,(R Z329 u72 72),(R Z329 u72 72)⟩,⟨(R (R Z1232 u72 72) u96 96),Z5865,(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨(R u57 Z2100 57),Z7453,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3337⟩,⟨⟨Z599,Z4904,Z599,Z599⟩,⟨(R u32 Z1503 32),Z6362,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u106 Z2380 106),Z3594⟩,⟨⟨Z734,Z5231,Z734,Z734⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6780,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R u53 Z2736 53),Z3823⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4250,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1098,Z5678,Z1098,Z1098⟩,⟨Z1968,(R Z7142 u111 111),Z1968,Z1968⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z392 1),(R Z4749 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z6016,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z7644,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,Z3386⟩,⟨⟨(R Z649 u78 78),Z5001,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1519,Z6533,Z1519,Z1519⟩,(R Z2426 u48 48),Z3642⟩,⟨⟨(R Z780 u48 48),Z5308,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1734 u42 42),(R Z6845 u111 111),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2753,Z3875⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4418,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1129,Z5741,Z1129,Z1129⟩,⟨Z2007,Z7258,Z2007,Z2007⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u106 Z482 106),(R Z4798 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1355,Z6193,Z1355,Z1355⟩,⟨(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z7779 u111 111),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R (R Z2238 u108 108) u111 111) u123 123)⟩,Z3464⟩,⟨⟨Z667,Z5052,Z667,Z667⟩,⟨(R u32 Z1558 32),Z6588,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2560,Z3718⟩,⟨⟨(R Z911 u84 84),Z5413,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1808,Z6934,Z1808,Z1808⟩,(R u117 Z2785 117),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4076,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z5501,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u53 Z1874 53),(R Z7019 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2844 117)⟩,⟨⟨Z281,Z4620,Z281,Z281⟩,⟨Z1179,Z5827,Z1179,Z1179⟩,⟨(R Z2056 u48 48),Z7398,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u4 Z548 4),(R Z4875 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,Z6302,Z1472,Z1472⟩,(R Z2345 u111 111),Z3563⟩,⟨⟨Z718,Z5178,Z718,Z718⟩,⟨Z1594,Z6738,Z1594,Z1594⟩,(R u124 (R u116 Z2706 116) 124),Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4170,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),Z5576,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,Z7082,Z1924,Z1924⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z335 4),Z4714,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1239 57),Z5927,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7476 u111 111),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3352⟩,⟨⟨Z609,Z4929,Z609,Z609⟩,⟨Z1507,Z6410,Z1507,Z1507⟩,(R u112 Z2388 112),Z3614⟩,⟨⟨Z742,Z5264,Z742,Z742⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z6790 u111 111),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u117 Z2740 117),Z3831⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4308,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,Z5696,Z1108,Z1108⟩,⟨Z1974,Z7190,Z1974,Z1974⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z421 65),(R Z4762 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1310 u28 28),Z6062,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2191,(R Z7649 u111 111),Z2191,Z2191⟩,Z3417⟩,⟨⟨Z655,Z5025,Z655,Z655⟩,⟨Z1535,Z6541,Z1535,Z1535⟩,(R (R u112 (R (R Z2503 u108 108) u111 111) 112) u128 128),Z3671⟩,⟨⟨(R u1 Z825 1),Z5338,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,Z6886,Z1744,Z1744⟩,(R u53 Z2757 53),Z3879⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4506,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1151,Z5746,Z1151,Z1151⟩,⟨Z2022,Z7272,Z2022,Z2022⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z506,(R Z4822 u78 78),Z506,Z506⟩,⟨(R Z1365 u28 28),Z6206,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2263 u42 42) u48 48) u60 60),Z7797,(R (R (R Z2263 u42 42) u48 48) u60 60),(R (R (R Z2263 u42 42) u48 48) u60 60)⟩,Z3471⟩,⟨⟨Z671,Z5071,Z671,Z671⟩,⟨(R u32 Z1562 32),Z6606,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2585,Z3725⟩,⟨⟨Z917,Z5429,Z917,Z917⟩,⟨Z1816,Z6942,Z1816,Z1816⟩,(R u117 Z2789 117),(R Z3990 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z5508,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1888 53),Z7053,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2848 117)⟩,⟨⟨Z302,Z4648,Z302,Z302⟩,⟨(R u32 Z1184 32),Z5833,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u112 Z2064 112),Z7413,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨(R u4 Z561 4),(R Z4892 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,Z6312,Z1495,Z1495⟩,Z2356,Z3570⟩,⟨⟨Z722,Z5186,Z722,Z722⟩,⟨Z1598,Z6755,Z1598,Z1598⟩,(R u53 Z2722 53),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4186,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1070,Z5582,Z1070,Z1070⟩,⟨Z1945,Z7099,Z1945,Z1945⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z345 4),Z4718,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1265 121),Z5981,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),(R Z7536 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3359⟩,⟨⟨Z638,Z4962,Z638,Z638⟩,⟨(R u32 Z1511 32),(R Z6430 u108 108),(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2414,Z3620⟩,⟨⟨(R Z753 u111 111),Z5283,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1689 65),Z6797,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2744 117),Z3840⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4356,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,Z5704,Z1116,Z1116⟩,⟨Z1982,(R Z7199 u111 111),Z1982,Z1982⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z428 65),(R Z4768 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1317 92),Z6110,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2197,Z7667,Z2197,Z2197⟩,Z3425⟩,⟨⟨Z659,Z5034,Z659,Z659⟩,⟨(R (R Z1549 u78 78) u96 96),Z6546,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3680⟩,⟨⟨Z864,Z5388,Z864,Z864⟩,⟨Z1765,Z6907,Z1765,Z1765⟩,(R u53 Z2761 53),Z3883⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4520,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1157,Z5792,Z1157,Z1157⟩,⟨(R Z2027 u111 111),Z7297,(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3183⟩,⟨⟨Z517,(R Z4841 u78 78),Z517,Z517⟩,⟨(R u92 Z1372 92),Z6236,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2267 u48 48) u60 60),Z7819,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3500⟩,⟨⟨Z706,Z5101,Z706,Z706⟩,⟨Z1566,Z6630,Z1566,Z1566⟩,(R Z2611 u122 122),Z3732⟩,⟨⟨Z926,Z5462,Z926,Z926⟩,⟨(R u4 Z1825 4),Z6973,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2810 53),(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,Z5480,Z941,Z941⟩,⟨(R u68 Z1848 68),Z7005,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2821 53)⟩,⟨⟨Z249,Z4550,Z249,Z249⟩,⟨Z1164,Z5807,Z1164,Z1164⟩,⟨Z2034,Z7339,Z2034,Z2034⟩,(R Z3208 u128 128)⟩,⟨⟨Z535,(R Z4851 u78 78),Z535,Z535⟩,⟨(R u124 (R u92 Z1430 92) 124),Z6254,(R u124 (R u92 Z1430 92) 124),(R u124 (R u92 Z1430 92) 124)⟩,Z2319,Z3530⟩,⟨⟨Z711,Z5146,Z711,Z711⟩,⟨Z1571,(R (R Z6678 u108 108) u111 111),Z1571,Z1571⟩,(R u116 Z2649 116),Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4120,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z5555,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z7068,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u116 Z2892 116)⟩,⟨⟨Z322,Z4692,Z322,Z322⟩,⟨Z1212,Z5859,Z1212,Z1212⟩,⟨Z2083,(R Z7431 u111 111),Z2083,Z2083⟩,Z3323⟩,⟨⟨(R u68 Z583 68),(R Z4899 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1500,Z6336,Z1500,Z1500⟩,(R u112 Z2376 112),Z3589⟩,⟨⟨Z729,Z5218,Z729,Z729⟩,⟨(R Z1603 u96 96),Z6775,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2731 53),Z3803⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4238,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1093,Z5661,Z1093,Z1093⟩,⟨Z1963,Z7133,Z1963,Z1963⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z353 4),(R Z4740 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),Z5998,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2171 106),(R Z7602 u111 111),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3382⟩,⟨⟨(R Z646 u78 78),Z4978,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1516 32),Z6462,(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2419,Z3637⟩,⟨⟨(R u32 Z761 32),Z5302,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1703 65),Z6820,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2750 117),Z3868⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4406,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1126,Z5728,Z1126,Z1126⟩,⟨Z1998,(R Z7235 u111 111),Z1998,Z1998⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z462 u42 42),(R Z4787 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1331,Z6156,Z1331,Z1331⟩,⟨Z2215,Z7770,Z2215,Z2215⟩,Z3456⟩,⟨⟨Z664,Z5047,Z664,Z664⟩,⟨(R u32 Z1555 32),Z6554,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3690⟩,⟨⟨Z895,Z5406,Z895,Z895⟩,⟨Z1789,Z6920,Z1789,Z1789⟩,(R u117 Z2782 117),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5497,Z958,Z958⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z7013 u111 111),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u117 Z2835 117)⟩,⟨⟨(R (R Z276 u72 72) u78 78),Z4615,(R (R Z276 u72 72) u78 78),(R (R Z276 u72 72) u78 78)⟩,⟨Z1176,Z5813,Z1176,Z1176⟩,⟨(R Z2052 u48 48),(R Z7380 u111 111),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z543,(R Z4868 u78 78),Z543,Z543⟩,⟨Z1469,Z6280,Z1469,Z1469⟩,Z2339,Z3539⟩,⟨⟨Z715,Z5164,Z715,Z715⟩,⟨Z1591,Z6732,Z1591,Z1591⟩,(R u124 (R u116 Z2697 116) 124),Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4130,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),Z5564,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),Z7074,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2909 u128 128)⟩,⟨⟨(R Z330 u72 72),Z4706,(R Z330 u72 72),(R Z330 u72 72)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u96 96),Z5868,(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨(R u57 Z2102 57),Z7457,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3339⟩,⟨⟨Z602,Z4915,Z602,Z602⟩,⟨(R u32 Z1504 32),Z6364,(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2382,Z3595⟩,⟨⟨Z736,Z5233,Z736,Z736⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6781,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R u117 Z2737 117),Z3828⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4252,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1100,Z5679,Z1100,Z1100⟩,⟨Z1971,Z7173,Z1971,Z1971⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z398 1),(R Z4750 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z6018 u111 111),Z1288,Z1288⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z7645,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3412⟩,⟨⟨(R Z650 u78 78),Z5008,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1520,Z6536,Z1520,Z1520⟩,(R u112 Z2495 112),Z3644⟩,⟨⟨(R u112 Z791 112),Z5309,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1736 u42 42),Z6848,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2754 53),Z3876⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4420,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,Z5742,Z1135,Z1135⟩,⟨Z2010,(R Z7260 u108 108),Z2010,Z2010⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z487 u78 78),(R Z4809 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1358,Z6196,Z1358,Z1358⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z7784 u111 111),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3465⟩,⟨⟨Z668,Z5053,Z668,Z668⟩,⟨(R u32 Z1559 32),(R Z6590 u111 111),(R u32 Z1559 32),(R u32 Z1559 32)⟩,Z2580,Z3719⟩,⟨⟨(R Z913 u84 84),Z5414,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1813,Z6936,Z1813,Z1813⟩,(R u117 Z2786 117),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z5502,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u53 Z1877 53),Z7023,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2845 117)⟩,⟨⟨Z289,Z4642,Z289,Z289⟩,⟨Z1180,Z5828,Z1180,Z1180⟩,⟨(R u112 Z2058 112),Z7401,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u4 Z551 4),(R Z4879 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,Z6304,Z1473,Z1473⟩,Z2346,Z3564⟩,⟨⟨Z719,Z5179,Z719,Z719⟩,⟨Z1595,Z6744,Z1595,Z1595⟩,(R u124 (R u116 Z2709 116) 124),Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4174,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),Z5577,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1929,Z7086,Z1929,Z1929⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z339 4),Z4715,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1242 57),Z5962,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7480 u108 108) u111 111),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3353⟩,⟨⟨Z615,Z4933,Z615,Z615⟩,⟨Z1508,Z6416,Z1508,Z1508⟩,(R u106 Z2391 106),Z3615⟩,⟨⟨Z743,Z5266,Z743,Z743⟩,⟨(R u32 (R Z1627 u28 28) 32),Z6793,(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩,(R u117 Z2741 117),Z3833⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4310,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1110,Z5697,Z1110,Z1110⟩,⟨Z1975,Z7192,Z1975,Z1975⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z422 65),(R Z4764 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1311 u28 28),Z6064,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2193,(R Z7657 u111 111),Z2193,Z2193⟩,Z3420⟩,⟨⟨Z656,Z5027,Z656,Z656⟩,⟨Z1544,Z6542,Z1544,Z1544⟩,(R (R u112 (R Z2504 u111 111) 112) u128 128),Z3674⟩,⟨⟨(R u65 Z840 65),Z5361,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1749 106),Z6901,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2758 53),Z3880⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4508,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1153,Z5748,Z1153,Z1153⟩,⟨(R Z2024 u111 111),Z7293,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3158⟩,⟨⟨Z512,(R Z4824 u78 78),Z512,Z512⟩,⟨Z1367,Z6210,Z1367,Z1367⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7800 u111 111),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3488⟩,⟨⟨Z676,Z5072,Z676,Z676⟩,⟨(R u32 Z1563 32),(R Z6610 u108 108),(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R u116 Z2598 116),Z3726⟩,⟨⟨Z918,Z5450,Z918,Z918⟩,⟨Z1817,(R Z6943 u111 111),Z1817,Z1817⟩,(R u53 Z2807 53),(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z5530,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1891 53),Z7056,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2859⟩,⟨⟨Z303,Z4678,Z303,Z303⟩,⟨Z1186,Z5834,Z1186,Z1186⟩,⟨(R u112 Z2067 112),Z7415,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u4 Z564 4),(R Z4893 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,Z6314,Z1496,Z1496⟩,Z2357,Z3574⟩,⟨⟨Z723,Z5188,Z723,Z723⟩,⟨Z1599,(R Z6761 u111 111),Z1599,Z1599⟩,(R u53 Z2724 53),Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4188,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1076,Z5583,Z1076,Z1076⟩,⟨Z1948,Z7101,Z1948,Z1948⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z346 4),Z4719,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5983,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),Z7568,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373⟩,⟨⟨Z639,Z4964,Z639,Z639⟩,⟨(R u32 Z1512 32),Z6453,(R u32 Z1512 32),(R u32 Z1512 32)⟩,Z2415,Z3625⟩,⟨⟨(R Z755 u111 111),Z5284,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u65 Z1692 65),Z6806,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2745 117),Z3841⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4362,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1117,Z5707,Z1117,Z1117⟩,⟨Z1984,Z7217,Z1984,Z1984⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z430 65),(R Z4778 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,Z6122,Z1320,Z1320⟩,⟨Z2198,(R Z7675 u111 111),Z2198,Z2198⟩,Z3427⟩,⟨⟨Z660,Z5035,Z660,Z660⟩,⟨(R (R Z1550 u78 78) u96 96),Z6548,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3683⟩,⟨⟨Z879,Z5389,Z879,Z879⟩,⟨Z1773,Z6910,Z1773,Z1773⟩,(R u53 Z2762 53),Z3884⟩⟩,⟨⟨⟨Z225,Z4538,Z225,Z225⟩,⟨Z1158,Z5794,Z1158,Z1158⟩,⟨(R Z2028 u111 111),Z7298,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3204⟩,⟨⟨Z523,(R Z4845 u78 78),Z523,Z523⟩,⟨(R u92 Z1373 92),Z6238,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R (R Z2268 u42 42) u48 48) u60 60),(R Z7820 u111 111),(R (R (R Z2268 u42 42) u48 48) u60 60),(R (R (R Z2268 u42 42) u48 48) u60 60)⟩,Z3501⟩,⟨⟨Z707,Z5109,Z707,Z707⟩,⟨Z1567,(R Z6634 u108 108),Z1567,Z1567⟩,Z2613,Z3733⟩,⟨⟨Z928,Z5463,Z928,Z928⟩,⟨(R u4 Z1827 4),Z6976,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2817 53),(R Z4032 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22817 ok22817)
