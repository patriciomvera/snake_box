import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s38542 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293453) (lf 1022413882771505178) (lf 90117)) (node (lf 55528894308389) (lf 126452763508788) (lf 7010555464011580047382) (lf 55528894308389)) (node (lf 5973352521) (lf 1144014369366392876) (lf 5973352521) (lf 5973352521)) (node (lf 1859747) (lf 8855392030659290234956) (lf 1859747) (lf 1859747))) (node (node (lf 1187973) (lf 3227973) (lf 1022435874480783408) (lf 1187973)) (node (lf 26941055082509) (lf 1080976069681348684) (lf 101166076067876) (lf 26941055082509)) (node (lf 62127843418129) (lf 95665833541678) (lf 62127843418129) (lf 62127843418129)) (node (lf 893003) (lf 1117019159478976590) (lf 893003) (lf 893003))) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 82472767504396) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 1144030862041055237) (lf 120960238452816) (lf 34638441930791)) (node (lf 7986683991) (lf 963870381587218484) (lf 7986683991) (lf 7986683991)) (node (lf 111225344864161882050265136) (lf 1144031961553010774) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 119857170497674) (lf 95661001654277) (lf 8117360104038119899150) (lf 119857170497674)) (node (lf 17114325175) (lf 125352647884805) (lf 17114325175) (lf 17114325175)) (node (lf 68725987057741) (lf 1144050653250650164) (lf 68725987057741) (lf 68725987057741)) (node (lf 7986798647) (lf 1022438071088152588) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597573) (lf 3277089) (lf 1130504672277626912) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 954863182198259717) (lf 7010483408616565243930) (lf 88858040197222780681601030)) (node (lf 51132727140427) (lf 8322138156) (lf 51132727140427) (lf 51132727140427)) (node (lf 9003056068993060733092) (lf 8412724216084984234060) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624254603) (lf 3260753) (lf 15235219512) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 119852807864325) (lf 96768163708966) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 9371864819434403758126) (lf 5839167571) (lf 5839167571)) (node (lf 1958091) (lf 8855419056655101018196) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 3219847) (lf 7674701295563557027852) (lf 1220629)) (node (lf 100617327796375) (lf 1080981567239487574) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 117653516173364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958515) (lf 9372026973210245202010) (lf 958515) (lf 958515))) (node (node (lf 1810593) (lf 981880382318559237) (lf 127552879132686) (lf 1810593)) (node (lf 5033746499) (lf 131950321827952) (lf 5033746499) (lf 5033746499)) (node (lf 8523620443) (lf 1144014369366589494) (lf 8523620443) (lf 8523620443)) (node (lf 13872496543863466164312) (lf 1022424877082640398) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 565253) (lf 3440943) (lf 1022413883442593828) (lf 565253)) (node (lf 2751782949) (lf 1080963975053443126) (lf 6789140497428692369440) (lf 2751782949)) (node (lf 114912724082829) (lf 1026940568519524396) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870067985174806694) (lf 9372062994310682837068) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1171471) (lf 3490139) (lf 1022435875957178438) (lf 1171471)) (node (lf 62125695688745) (lf 136348502523982) (lf 108863462883376) (lf 62125695688745)) (node (lf 46734814781461) (lf 8855401021365870575662) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389501005) (lf 9150621005030519259220) (lf 8389501005) (lf 8389501005))) (node (node (lf 819738705199775878) (lf 116557292929029) (lf 81373390077966) (lf 819738705199775878)) (node (lf 66524279119897) (lf 1035947769988956250) (lf 66524279119897) (lf 66524279119897)) (node (lf 136904298930391) (lf 1144030862041055284) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023603) (lf 1117015861212676192) (lf 2023603) (lf 2023603))) (node (node (lf 4228079639) (lf 1116988374025961518) (lf 7674638249566820237332) (lf 4228079639)) (node (lf 97926681115943860034904068) (lf 819750793317302316) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1040471) (lf 9371927874227233570870) (lf 1040471) (lf 1040471)) (node (lf 2089211) (lf 1022413882368851988) (lf 2089211) (lf 2089211)))) (node (node (node (lf 598023) (lf 3178809) (lf 1022424878693253158) (lf 598023)) (node (lf 15637749925) (lf 954875280114745420) (lf 108862389141536) (lf 15637749925)) (node (lf 44535523106831) (lf 126452159529004) (lf 44535523106831) (lf 44535523106831)) (node (lf 108807751456828358694338600) (lf 1144031961552699470) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731789) (lf 3457383) (lf 1044959922884509788) (lf 2214731789)) (node (lf 3691421747) (lf 1026937269984591877) (lf 118760007204926) (lf 3691421747)) (node (lf 121510599237781) (lf 9371954891426951331886) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523735087) (lf 8486511197877514797142) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893333) (lf 119855827861548) (lf 7231844330904412749838) (lf 10268893333)) (node (lf 172627486720026) (lf 1080987064931844192) (lf 172627486720026) (lf 172627486720026)) (node (lf 12765561280206010400794) (lf 1117015860944044084) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 7852564565) (lf 9372063014101892137072) (lf 7852564565) (lf 7852564565))) (node (node (lf 15100813457) (lf 9060335668) (lf 127553281785876) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 123151745187884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 9372062982216054931510) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227907) (lf 1022413882503069718) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 90119) (lf 3244303) (lf 1022425977399590938) (lf 90119)) (node (lf 88255274414891845003001860) (lf 136347495333895) (lf 8560145016600784257046) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 981896874993221676) (lf 5302231115) (lf 5302231115)) (node (lf 107598678076773038304280612) (lf 8265105227498765598796) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1384593) (lf 3211591) (lf 15235153968) (lf 1384593)) (node (lf 11068532857727317475340) (lf 112158508154885) (lf 8117459195324550135844) (lf 11068532857727317475340)) (node (lf 101553901350691461298454544) (lf 8264961095818015064110) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 909355) (lf 131949717749838) (lf 909355) (lf 909355))) (node (node (lf 3422724115) (lf 3424627) (lf 6493974566855176880140) (lf 3422724115)) (node (lf 34638307581975) (lf 981902372551442437) (lf 127558113624156) (lf 34638307581975)) (node (lf 47834326425623) (lf 1116992771199516724) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057856721) (lf 9150593986731289870426) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14832378011) (lf 819750798753185838) (lf 101164599672846) (lf 14832378011)) (node (lf 1564857) (lf 1144039658604183652) (lf 1564857) (lf 1564857)) (node (lf 123709890977997) (lf 7896125297933001785398) (lf 123709890977997) (lf 123709890977997)) (node (lf 16712130791) (lf 1022398488803180558) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597575) (lf 3260709) (lf 1022425977802244128) (lf 1597575)) (node (lf 100617059377319) (lf 963870384741597238) (lf 90170288537626) (lf 100617059377319)) (node (lf 51132458688525) (lf 1035944469373550636) (lf 51132458688525) (lf 51132458688525)) (node (lf 57731273252903) (lf 1008918475039309900) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476885643) (lf 3424597) (lf 1022431477373730878) (lf 11476885643)) (node (lf 105015105904783) (lf 123154362794062) (lf 107763280150566) (lf 105015105904783)) (node (lf 14698586323) (lf 1080959575597367342) (lf 14698586323) (lf 14698586323)) (node (lf 2056395) (lf 8412724220483030745172) (lf 2056395) (lf 2056395))) (node (node (lf 10182981044251920580612) (lf 3441021) (lf 108861046964236) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 1117010364392734806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 131948912164916) (lf 53332287348821) (lf 53332287348821)) (node (lf 811091) (lf 8486529217773582450784) (lf 811091) (lf 811091))) (node (node (lf 990879889287708812) (lf 1008901982968873006) (lf 6789122476433113088020) (lf 990879889287708812)) (node (lf 13624729795) (lf 1144046255204073479) (lf 13624729795) (lf 13624729795)) (node (lf 794711) (lf 9371900852629469298742) (lf 794711) (lf 794711)) (node (lf 136905775456473) (lf 1022431474152505358) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1613957) (lf 3244337) (lf 1022425978070679588) (lf 1613957)) (node (lf 3288670245) (lf 1116992772206690358) (lf 6789149504627947126816) (lf 3288670245)) (node (lf 130306960662733) (lf 119855089664044) (lf 130306960662733) (lf 130306960662733)) (node (lf 57731273498697) (lf 1008922871206674510) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723237347941498886) (lf 3318163) (lf 16845946950) (lf 81605370723237347941498886)) (node (lf 11215841098488869093392) (lf 139646433083397) (lf 127555160834096) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 8265123225404600696878) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175177933) (lf 1080980467123880020) (lf 16175177933) (lf 16175177933))) (node (node (lf 963870385950048390) (lf 136348368306183) (lf 7010438366023221690382) (lf 963870385950048390)) (node (lf 11511308765289750265880) (lf 1117012563281772634) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622493337) (lf 1080981565829988404) (lf 123709622493337) (lf 123709622493337)) (node (lf 1859795) (lf 1035953266943115364) (lf 1859795) (lf 1859795))) (node (node (lf 516123) (lf 95666438111278) (lf 8560117993903508357140) (lf 516123)) (node (lf 125908377247941) (lf 1008901980485435436) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510321745) (lf 9150593966940080570422) (lf 6510321745) (lf 6510321745)) (node (lf 208915598835804) (lf 936830092997951508) (lf 208915598835804) (lf 208915598835804)))) (node (node (node (lf 598021) (lf 3309881) (lf 1022431475763118118) (lf 598021)) (node (lf 8560118009301034123428) (lf 963882479369502796) (lf 120957017227296) (lf 8560118009301034123428)) (node (lf 5302181903) (lf 136347764326444) (lf 5302181903) (lf 5302181903)) (node (lf 132506789404841) (lf 119855089664078) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436088337) (lf 3342697) (lf 15571116136) (lf 5436088337)) (node (lf 12282388643) (lf 1035944471454072916) (lf 8560181070686570725444) (lf 12282388643)) (node (lf 134704470204565) (lf 9371972905825460846638) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194287) (lf 9371954913417183887446) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416393365) (lf 126450682658821) (lf 6125057700878335901710) (lf 12416393365)) (node (lf 1564735) (lf 123153624596487) (lf 1564735) (lf 1564735)) (node (lf 1126020867820175514) (lf 1080989262411497524) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16712114389) (lf 1022398488668962828) (lf 16712114389) (lf 16712114389))) (node (node (lf 1335331) (lf 117653515960325) (lf 8117261029244364079126) (lf 1335331)) (node (lf 117661100425350) (lf 136347495333932) (lf 117661100425350) (lf 117661100425350)) (node (lf 123709823844512) (lf 1008918473160114252) (lf 123709823844512) (lf 123709823844512)) (node (lf 3547567) (lf 1130512368188047382) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3227925) (lf 15234973722) (lf 286731)) (node (lf 92370051022980) (lf 139646903238708) (lf 8560181045397803286550) (lf 92370051022980)) (node (lf 99739700883462732043010058) (lf 112158508154924) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307766132901) (lf 963882478765523020) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1006739467) (lf 3342663) (lf 1130512370469748792) (lf 1006739467)) (node (lf 26941189349391) (lf 1144026464464650316) (lf 114360215797796) (lf 26941189349391)) (node (lf 132505178579089) (lf 819750798014988334) (lf 132505178579089) (lf 132505178579089)) (node (lf 13355938164704931299370) (lf 139646433460302) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 12013707411) (lf 3309943) (lf 87970325725196) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1026938369496236037) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748119) (lf 954875276826345524) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587504) (lf 8855464095949909688410) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269901) (lf 95666571952174) (lf 107761669537806) (lf 1269901)) (node (lf 12819308705) (lf 1117019160351539302) (lf 12819308705) (lf 12819308705)) (node (lf 14832853197) (lf 9371864823832450269238) (lf 14832853197) (lf 14832853197)) (node (lf 17114783959) (lf 1022405085873045518) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1335443) (lf 3260711) (lf 990879885596262432) (lf 1335443)) (node (lf 127005875298467) (lf 981884783385329718) (lf 8560145018799807512602) (lf 127005875298467)) (node (lf 51132458639373) (lf 981902372551442476) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563297027211302) (lf 9150611993433217990732) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 42334217707533) (lf 3178841) (lf 15235268670) (lf 42334217707533)) (node (lf 8781505959783715651750) (lf 126452763508814) (lf 120957419880486) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 8043735274921919152174) (lf 14430134419) (lf 14430134419)) (node (lf 1941613) (lf 1008922873085821012) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 3359103) (lf 118756651761676) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 1144031961552699397) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 963886874261880884) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023669) (lf 9371972933313251541088) (lf 2023669) (lf 2023669))) (node (node (lf 270363) (lf 1026916381612605486) (lf 6125057704176870785044) (lf 270363)) (node (lf 55531042021443) (lf 1144050653250650117) (lf 55531042021443) (lf 55531042021443)) (node (lf 6107619407) (lf 8855401025763917086774) (lf 6107619407) (lf 6107619407)) (node (lf 136905641107641) (lf 9530269710) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 319495) (lf 3391797) (lf 1022438072698765348) (lf 319495)) (node (lf 7046832169) (lf 1144014369366392837) (lf 96767761055776) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 1117015860944044076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500754985) (lf 1144030862041055310) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 783705509597364358) (lf 3391845) (lf 13959454800) (lf 783705509597364358)) (node (lf 11879702697) (lf 963886874261880837) (lf 108863999754296) (lf 11879702697)) (node (lf 102762974726246480931749908) (lf 9150566940944269787182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211047) (lf 1144030862041382996) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410071) (lf 8925904940) (lf 5903651735997144842254) (lf 3825410071)) (node (lf 16711622839) (lf 1144034160575987717) (lf 16711622839) (lf 16711622839)) (node (lf 1008925627905638552) (lf 1008926169741606964) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2007157) (lf 1117018060235931748) (lf 2007157) (lf 2007157))) (node (node (lf 516111) (lf 1144009971924451374) (lf 107762072190996) (lf 516111)) (node (lf 8412670172895966150788) (lf 1116988373152940076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510223393) (lf 9150611981338590085174) (lf 6510223393) (lf 6510223393)) (node (lf 2089087) (lf 1044959918052671508) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335897) (lf 3440955) (lf 15235072038) (lf 335897)) (node (lf 385067) (lf 981896878013235276) (lf 8560036937906308562980) (lf 385067)) (node (lf 53331750412365) (lf 918829986595897390) (lf 53331750412365) (lf 53331750412365)) (node (lf 136905372803241) (lf 1080987063388209230) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11879456911) (lf 3457387) (lf 7674485122781442850828) (lf 11879456911)) (node (lf 31339638464533) (lf 1080980467862077524) (lf 118760409858116) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 1080959576402952238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144046262788341934) (lf 8855473100950141190230) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14564139161) (lf 136347495268357) (lf 8560027918612425900046) (lf 14564139161)) (node (lf 516143) (lf 1144037459715145824) (lf 516143) (lf 516143)) (node (lf 53332555817045) (lf 1080990361923141684) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523817079) (lf 1022407284762116108) (lf 8523817079) (lf 8523817079))) (node (node (lf 11208532131) (lf 119855693643828) (lf 7010483406417541988374) (lf 11208532131)) (node (lf 1035945575395639430) (lf 100060793061420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1859683) (lf 1117004865827618892) (lf 1859683) (lf 1859683)) (node (lf 3227913) (lf 990874388038123542) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 1130494776672829472) (lf 77978150488493595035746308)) (node (lf 125355601207428) (lf 918834388602028086) (lf 114359276273686) (lf 125355601207428)) (node (lf 14698504387) (lf 125351037091884) (lf 14698504387) (lf 14698504387)) (node (lf 134705543946405) (lf 8855419052257054507084) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 5033385995) (lf 3490125) (lf 990893079735795768) (lf 5033385995)) (node (lf 25841409253391) (lf 116557292929102) (lf 127554355527716) (lf 25841409253391)) (node (lf 131955422757008) (lf 7896125293534955274286) (lf 131955422757008) (lf 131955422757008)) (node (lf 1941707) (lf 9371909876321398472788) (lf 1941707) (lf 1941707))) (node (node (lf 14161207443) (lf 3449251) (lf 7674638245168773726220) (lf 14161207443)) (node (lf 101717107859607) (lf 1035945570965700694) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 1035940071326974004) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085497268139327664) (lf 1035947769384976474) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1319061) (lf 954858787574546478) (lf 7969930266636251168782) (lf 1319061)) (node (lf 1450145) (lf 126452897906790) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 1008906378532208694) (lf 14832804045) (lf 14832804045)) (node (lf 16577650871) (lf 1130494775464869902) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 3457325) (lf 10738229280) (lf 1089541)) (node (lf 8486322021408760414342) (lf 1026920777309929477) (lf 118757591285786) (lf 8486322021408760414342)) (node (lf 100344827885064449117683724) (lf 1117010363385823276) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 135805189808295) (lf 9371981929517390020684) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797121270329483268) (lf 3293529) (lf 1044959921273897028) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 131950455947342) (lf 101166881374256) (lf 8781505959233624260750)) (node (lf 51133264076883) (lf 954858786836348974) (lf 51133264076883) (lf 51133264076883)) (node (lf 7584194605) (lf 9150611997831264501844) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517546404981246148614) (lf 3473791) (lf 5903624714399380570126) (lf 84023517546404981246148614)) (node (lf 66524279136309) (lf 1008926172358901850) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297449857048) (lf 1035944469373550644) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2007219) (lf 9371981940512506298464) (lf 2007219) (lf 2007219))) (node (node (lf 4228128783) (lf 1080959577006932014) (lf 8117306064141126238228) (lf 4228128783)) (node (lf 55531042086981) (lf 139646903238780) (lf 55531042086981) (lf 55531042086981)) (node (lf 745551) (lf 8265123229802647207990) (lf 745551) (lf 745551)) (node (lf 1121531563521802424) (lf 1022401787740766228) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1368199) (lf 3359031) (lf 1022413883576811558) (lf 1368199)) (node (lf 12416524455) (lf 112155421147141) (lf 7305793446681575456800) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 1080989262411497516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500738633) (lf 1035945568885194830) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140973581) (lf 3539301) (lf 1044959922616074328) (lf 1140973581)) (node (lf 16174686377) (lf 981901276059746388) (lf 120958627840056) (lf 16174686377)) (node (lf 119311307530389) (lf 8486511175887282241582) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523735143) (lf 9150566962934502342742) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893717) (lf 8926117932) (lf 6051252710184853962766) (lf 5972893717)) (node (lf 16711622809) (lf 1026943869403299936) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1144034160575987764) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 9372026979807314968678) (lf 8121131061) (lf 8121131061))) (node (node (lf 1297089471455625232) (lf 112159112134708) (lf 8117504222524730900500) (lf 1297089471455625232)) (node (lf 56630151028807) (lf 112155286732844) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332287299617) (lf 9371981917422762115126) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204511772862) (lf 1022405086409916438) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 1106053) (lf 3350935) (lf 1022425978875985968) (lf 1106053)) (node (lf 95668988559498) (lf 1026932874152804428) (lf 96768029491236) (lf 95668988559498)) (node (lf 62127843434513) (lf 981880382318608430) (lf 62127843434513) (lf 62127843434513)) (node (lf 1117024664621465768) (lf 1035953265466703950) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 14026940557) (lf 3375473) (lf 7231790286609372577804) (lf 14026940557)) (node (lf 93091568007182266614972436) (lf 1117009264881107028) (lf 118760544075846) (lf 93091568007182266614972436)) (node (lf 5973401683) (lf 1144009971320455214) (lf 5973401683) (lf 5973401683)) (node (lf 62129722499121) (lf 1080981566635507798) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6107127827) (lf 139646432804869) (lf 8117315068041846112270) (lf 6107127827)) (node (lf 69823216672815) (lf 1080989263820882020) (lf 69823216672815) (lf 69823216672815)) (node (lf 68725718605909) (lf 1117024657037197364) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523800679) (lf 1022421578413490188) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 125351036878853) (lf 7969732112650693017622) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1008906378532012076) (lf 7047028807) (lf 7047028807)) (node (lf 811043) (lf 8043735291414593568844) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 16845553686) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 1022418280818081818) (lf 155653)) (node (lf 55528894341157) (lf 131950321729588) (lf 96767089967126) (lf 55528894341157)) (node (lf 7047094345) (lf 112155421147180) (lf 7047094345) (lf 7047094345)) (node (lf 1876069) (lf 9150539935839179931724) (lf 1876069) (lf 1876069))) (node (node (lf 1253509) (lf 3260741) (lf 1022438073504071728) (lf 1253509)) (node (lf 11068532859376786292772) (lf 1117004865827602437) (lf 104464611000356) (lf 11068532859376786292772)) (node (lf 62128917192777) (lf 1144009971319865390) (lf 62128917192777) (lf 62128917192777)) (node (lf 892971) (lf 126452159529038) (lf 892971) (lf 892971))) (node (node (lf 1204243) (lf 3539313) (lf 84671790792716) (lf 1204243)) (node (lf 34638441930775) (lf 1144030862511161428) (lf 127557308317776) (lf 34638441930775)) (node (lf 5973401623) (lf 981884780365135924) (lf 5973401623) (lf 5973401623)) (node (lf 13577312605488510795824) (lf 8412724223781565628506) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805797013) (lf 95666437521454) (lf 8560081961807954444302) (lf 10805797013)) (node (lf 17114325167) (lf 125353252061284) (lf 17114325167) (lf 17114325167)) (node (lf 68725718556749) (lf 139646433460276) (lf 68725718556749) (lf 68725718556749)) (node (lf 7986667575) (lf 1044959917515800588) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1138823) (lf 3359011) (lf 1022421579755667488) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 954863185486839862) (lf 8117288053041151606810) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 139646433083436) (lf 44535388921869) (lf 44535388921869)) (node (lf 9003074083391570215076) (lf 8486511192379956658252) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403045515) (lf 3342673) (lf 16845832248) (lf 10403045515)) (node (lf 105015240155303) (lf 119855693643854) (lf 8560118003799113007142) (lf 105015240155303)) (node (lf 6107603027) (lf 963865983540903982) (lf 6107603027) (lf 6107603027)) (node (lf 1958059) (lf 9150566961834990714964) (lf 1958059) (lf 1958059))) (node (node (lf 46732801122323) (lf 3375485) (lf 104463000387596) (lf 46732801122323)) (node (lf 105015642742935) (lf 1080981567373705302) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270018969750) (lf 119852807864372) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 974947) (lf 1117012562677792858) (lf 974947) (lf 974947))) (node (node (lf 1220749) (lf 981880385204600878) (lf 5903633724897170210836) (lf 1220749)) (node (lf 97322144410151951708749891) (lf 131950456045680) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 794715) (lf 8043735279319965663286) (lf 794715) (lf 794715)) (node (lf 13872496543863466164280) (lf 1022425976594284558) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1155205) (lf 3457327) (lf 1022418281489170468) (lf 1155205)) (node (lf 3288670247) (lf 1080963975187660854) (lf 7969732118148251156512) (lf 3288670247)) (node (lf 121509793849541) (lf 1035947767908483116) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 1144026463994871884) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 3539291) (lf 1022438074980466758) (lf 43433863553039)) (node (lf 62125695688721) (lf 8322138117) (lf 114361021104176) (lf 62125695688721)) (node (lf 51133264076869) (lf 9150548926545760272430) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389500973) (lf 1035944470850093140) (lf 8389500973) (lf 8389500973))) (node (node (lf 963853893275631750) (lf 116557158711303) (lf 5682272792713718054926) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 1035947770123173978) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509721) (lf 981902372551442484) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056419) (lf 9372063005305799114848) (lf 2056419) (lf 2056419))) (node (node (lf 221207) (lf 1116988373152940039) (lf 96766955749396) (lf 221207)) (node (lf 117111747289283) (lf 918829986595848236) (lf 117111747289283) (lf 117111747289283)) (node (lf 1040463) (lf 8412724203990356328502) (lf 1040463) (lf 1040463)) (node (lf 2056411) (lf 1022418280415428628) (lf 2056411) (lf 2056411)))) (node (node (node (lf 139269) (lf 3211577) (lf 1022425978204897318) (lf 139269)) (node (lf 12416589993) (lf 954875276826345479) (lf 7969930276531855818784) (lf 12416589993)) (node (lf 7449747535) (lf 1144040757645852716) (lf 7449747535) (lf 7449747535)) (node (lf 132506789404901) (lf 1008926169741606990) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473613) (lf 3211625) (lf 14764761180) (lf 3288473613)) (node (lf 434227) (lf 1026937272199315540) (lf 120959030493246) (lf 434227)) (node (lf 134704738771141) (lf 8486529190285791756334) (lf 134704738771141) (lf 134704738771141)) (node (lf 7449731119) (lf 8855446079352376918102) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805780631) (lf 123154228576300) (lf 7674566188674247294990) (lf 10805780631)) (node (lf 172627486654490) (lf 1117015860944044037) (lf 172627486654490) (lf 172627486654490)) (node (lf 121510733373595) (lf 123153624596532) (lf 121510733373595) (lf 121510733373595)) (node (lf 7852564533) (lf 1144046255204171888) (lf 7852564533) (lf 7852564533))) (node (node (lf 1843361) (lf 116553870114821) (lf 5903651740395191353366) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 125351036878892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709622460577) (lf 1144014369366966326) (lf 123709622460577) (lf 123709622460577)) (node (lf 3416479) (lf 1130500273559961622) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 1022431474957811738) (lf 155655)) (node (lf 88255274414894044026257412) (lf 8321925125) (lf 104463671476246) (lf 88255274414894044026257412)) (node (lf 6107537483) (lf 1008918473160097836) (lf 6107537483) (lf 6107537483)) (node (lf 107598382910851810972958756) (lf 8486466156383682871372) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1384601) (lf 3227975) (lf 16845766704) (lf 1384601)) (node (lf 1433647) (lf 112159112527948) (lf 8560181053094384680996) (lf 1433647)) (node (lf 101553901350691461164236816) (lf 8412535048407959912494) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811083) (lf 1144046255204073550) (lf 811083) (lf 811083))) (node (node (lf 5570207763) (lf 3473779) (lf 6789122472035066576908) (lf 5570207763)) (node (lf 65425170161703) (lf 981902375437156438) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839052823) (lf 100063880069172) (lf 5839052823) (lf 5839052823)) (node (lf 132507057856689) (lf 1008926171620704346) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403094669) (lf 918829990421299246) (lf 8117423154432903200782) (lf 10403094669)) (node (lf 1564849) (lf 1144039658738401380) (lf 1564849) (lf 1564849)) (node (lf 15101305051) (lf 8043699250522946633782) (lf 15101305051) (lf 15101305051)) (node (lf 16712130775) (lf 1022399588314824718) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1130512368859136032) (lf 1204363)) (node (lf 127005875314855) (lf 963870384875814966) (lf 91269800181786) (lf 127005875314855)) (node (lf 51132727140421) (lf 1080980466318344236) (lf 51132727140421) (lf 51132727140421)) (node (lf 61029808136231) (lf 9371954907919625748556) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13624369291) (lf 3473749) (lf 972881979761164350) (lf 13624369291)) (node (lf 105015105872015) (lf 125351037091845) (lf 108862791794726) (lf 105015105872015)) (node (lf 14295916739) (lf 1116988373153202222) (lf 14295916739) (lf 14295916739)) (node (lf 2056363) (lf 8486511196778003169364) (lf 2056363) (lf 2056363))) (node (node (lf 10182981059645284720644) (lf 3473789) (lf 8560226075896518934540) (lf 10182981059645284720644)) (node (lf 9076653869361651925158) (lf 117656066375685) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 136347495546932) (lf 66526426882133) (lf 66526426882133)) (node (lf 811059) (lf 8855464099248444571744) (lf 811059) (lf 811059))) (node (node (lf 2214813719) (lf 1008901983103090734) (lf 7969714097152671875092) (lf 2214813719)) (node (lf 14161600707) (lf 136347764326405) (lf 14161600707) (lf 14161600707)) (node (lf 8523620431) (lf 8043744286519220420662) (lf 8523620431) (lf 8523620431)) (node (lf 136905775325369) (lf 1022435872199081998) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1105927) (lf 3260721) (lf 936838889090973732) (lf 1105927)) (node (lf 3825541157) (lf 100063880069125) (lf 91270202834976) (lf 3825541157)) (node (lf 121510062301325) (lf 1144034160575987756) (lf 121510062301325) (lf 121510062301325)) (node (lf 57731273498665) (lf 1080980466318344270) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96216999387275) (lf 3490145) (lf 1022435876628267088) (lf 96216999387275)) (node (lf 91882494582086001678942224) (lf 139646903238734) (lf 104465953177656) (lf 91882494582086001678942224)) (node (lf 102762974726248130400632900) (lf 8412697177994545545262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906676941) (lf 9372026969911710318676) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 8926494727) (lf 7305586271203111387150) (lf 1253401)) (node (lf 11511308765289616048152) (lf 119855089664005) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762026649) (lf 1117010363385823284) (lf 136903762026649) (lf 136903762026649)) (node (lf 1859763) (lf 9371981942711529554020) (lf 1859763) (lf 1859763))) (node (node (lf 4228046863) (lf 95666572329006) (lf 101165002326036) (lf 4228046863)) (node (lf 954875284410613892) (lf 1026916379263352876) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6510321697) (lf 1008906380411404342) (lf 6510321697) (lf 6510321697)) (node (lf 208915598770268) (lf 1022431474555158548) (lf 208915598770268) (lf 208915598770268)))) (node (node (node (lf 204817) (lf 3326265) (lf 1022435873809694758) (lf 204817)) (node (lf 1400875) (lf 963882476215304199) (lf 127554087092256) (lf 1400875)) (node (lf 61028197523471) (lf 1144050653250650156) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905372803301) (lf 1144034160575987790) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5436219409) (lf 3359083) (lf 5903597691702104670220) (lf 5436219409)) (node (lf 12282388627) (lf 1035944471588290644) (lf 108864805060676) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 9150620984139798331438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114718439) (lf 8486529212276024311894) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877013) (lf 126452763508780) (lf 6789140487533087719438) (lf 14563877013)) (node (lf 4228309039) (lf 123154363023456) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 1117018059967332404) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16443547861) (lf 1022399588180606988) (lf 16443547861) (lf 16443547861))) (node (node (lf 2617548835) (lf 117656670355508) (lf 8559982887014198624278) (lf 2617548835)) (node (lf 126457193447558) (lf 8321925164) (lf 126457193447558) (lf 126457193447558)) (node (lf 123709823778976) (lf 1026932871938031692) (lf 123709823778976) (lf 123709823778976)) (node (lf 3383707) (lf 1022431474689376278) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 3277077) (lf 16845586458) (lf 548875)) (node (lf 1026913085091496068) (lf 139646432870407) (lf 108861718052886) (lf 1026913085091496068)) (node (lf 13758980291) (lf 1144026463994478636) (lf 13758980291) (lf 13758980291)) (node (lf 134705812644037) (lf 9371909871923351961676) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1812045835) (lf 3342667) (lf 936849884207251512) (lf 1812045835)) (node (lf 34637904994343) (lf 1144026463994478599) (lf 8117540260117842952228) (lf 34637904994343)) (node (lf 132506252353681) (lf 9371765740242601426990) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958125) (lf 8043744303011894837332) (lf 1958125) (lf 1958125))) (node (node (lf 14161191059) (lf 3375481) (lf 7674584201973245181964) (lf 14161191059)) (node (lf 101717107957911) (lf 1026938371710943318) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 963882476215304244) (lf 119311441649815) (lf 119311441649815)) (node (lf 8892402629997261095088) (lf 9150612001129799385178) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832328845) (lf 954858784151683077) (lf 8117459183229922230286) (lf 14832328845)) (node (lf 12819243169) (lf 1117019160485757030) (lf 12819243169) (lf 12819243169)) (node (lf 123709890928845) (lf 954863182198456374) (lf 123709890928845) (lf 123709890928845)) (node (lf 17114783927) (lf 1130491476929937422) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597587) (lf 3309863) (lf 1022438072430329888) (lf 1597587)) (node (lf 127005875364007) (lf 1008906381015384118) (lf 104463939911706) (lf 127005875364007)) (node (lf 59929625468941) (lf 1008923970718318636) (lf 59929625468941) (lf 59929625468941)) (node (lf 131407277777095) (lf 9371972922318135263308) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887652990688889487364) (lf 3211609) (lf 16845881406) (lf 9887652990688889487364)) (node (lf 8781442908838841073806) (lf 126452897726542) (lf 127554489745446) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 8265096203806836424750) (lf 14698569923) (lf 14698569923)) (node (lf 7584194661) (lf 9371954912317672259668) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237015) (lf 3383707) (lf 120955675049996) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1144031962022789206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103971162662587912732344344) (lf 981901273039798324) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056437) (lf 8855473106447699329120) (lf 2056437) (lf 2056437))) (node (node (lf 2214780943) (lf 1035923580733145134) (lf 7231862348601457147924) (lf 2214780943)) (node (lf 46734412161093) (lf 1144050653720461432) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523571287) (lf 9150548930943806783542) (lf 8523571287) (lf 8523571287)) (node (lf 136904835801273) (lf 15234875406) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 581639) (lf 3424565) (lf 1044959919126413348) (lf 581639)) (node (lf 7046897705) (lf 1144014369836744758) (lf 8117396142730743578656) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 123153624596524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642341) (lf 981902372551442510) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 95667176464518) (lf 3424613) (lf 15235416144) (lf 95667176464518)) (node (lf 11879702673) (lf 963886877550231636) (lf 8117504242315940200504) (lf 11879702673)) (node (lf 102762974726248130400518164) (lf 981880384600621102) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523751535) (lf 8265123247394833252438) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893719) (lf 3490021383) (lf 7010456380421731205134) (lf 5972893719)) (node (lf 136901614297257) (lf 1144034161046044762) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117012018962530456) (lf 1080983764853276724) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 8389599349) (lf 9372063007504822370404) (lf 8389599349) (lf 8389599349))) (node (node (lf 1318945) (lf 100064484048948) (lf 8117459186528457113620) (lf 1318945)) (node (lf 1026937276964839556) (lf 95665833492524) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 53332555800657) (lf 1026920778920919094) (lf 53332555800657) (lf 53332555800657)) (node (lf 1720444884563640382) (lf 15234924564) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 598041) (lf 3473723) (lf 16845684774) (lf 598041)) (node (lf 352291) (lf 1008918475643289676) (lf 91270471270436) (lf 352291)) (node (lf 62127843434573) (lf 95662746533934) (lf 62127843434573) (lf 62127843434573)) (node (lf 1117024664621465828) (lf 1117015860944044110) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14026940559) (lf 3506539) (lf 78074720927756) (lf 14026940559)) (node (lf 64324987297813) (lf 1117009263874179077) (lf 120959433146436) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 9372026949020989390894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 1035945570361720918) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161576596) (lf 136348368306220) (lf 90169483231246) (lf 7969822190145161576596)) (node (lf 8523341871) (lf 1035953267547095140) (lf 8523341871) (lf 8523341871)) (node (lf 53332555817037) (lf 1117019159478976564) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121147495) (lf 1022408384273760268) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476967587) (lf 119855827861556) (lf 7231844335302459260950) (lf 11476967587)) (node (lf 4899528773) (lf 954863182198259756) (lf 4899528773) (lf 4899528773)) (node (lf 827491) (lf 112158508171340) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 1022438071759241238) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 1022413883174158368) (lf 1138821)) (node (lf 1368103) (lf 100060793061381) (lf 118757322850326) (lf 1368103)) (node (lf 14698504331) (lf 126450682937388) (lf 14698504331) (lf 14698504331)) (node (lf 9003074085041039229124) (lf 9150566957436944203852) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9597722763) (lf 3457359) (lf 1022438074040942648) (lf 9597722763)) (node (lf 34637770711055) (lf 117653516173317) (lf 6789194543922755797030) (lf 34637770711055)) (node (lf 131956429430928) (lf 8043699246124900122670) (lf 131956429430928) (lf 131956429430928)) (node (lf 1941675) (lf 8265123246295321624660) (lf 1941675) (lf 1941675))) (node (node (lf 12013756563) (lf 3473785) (lf 96766418878476) (lf 12013756563)) (node (lf 135802102669463) (lf 1035945568885194759) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068102) (lf 1080976068271767604) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 974965) (lf 9371981937213971415130) (lf 974965) (lf 974965))) (node (node (lf 14832378005) (lf 963865983540641797) (lf 114358739402766) (lf 14832378005)) (node (lf 12416589985) (lf 1144040758115811430) (lf 12416589985) (lf 12416589985)) (node (lf 1008927827197329612) (lf 1026920777310126134) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 2039929) (lf 1022413881966198798) (lf 2039929) (lf 2039929)))) (node (node (node (lf 106501) (lf 3522861) (lf 15235022880) (lf 106501)) (node (lf 8486322024707362447494) (lf 1026920779524898870) (lf 120956614574106) (lf 8486322024707362447494)) (node (lf 100344827939107644646129676) (lf 117656066375724) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266394310) (lf 1080976069077368908) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758472331) (lf 3359067) (lf 15235317828) (lf 13758472331)) (node (lf 1450033) (lf 136347495546885) (lf 8117423173124600873008) (lf 1450033)) (node (lf 48933972369477) (lf 9371900848231422787630) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389501029) (lf 1026937271595335764) (lf 8389501029) (lf 8389501029))) (node (node (lf 100615582834835) (lf 3539327) (lf 6051198666989325418510) (lf 100615582834835)) (node (lf 66524279136297) (lf 1026940568519524357) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509781) (lf 1080980466318344244) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056439) (lf 9150666047623862812768) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 1080959575597105159) (lf 8560027921910960783380) (lf 270351)) (node (lf 97926090784102505085681668) (lf 139646433460231) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1040475) (lf 8855419040162426601526) (lf 1040475) (lf 1040475)) (node (lf 9187586568371679461560) (lf 1022405086275698708) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1630343) (lf 3408183) (lf 1022418281623388198) (lf 1630343)) (node (lf 15637749927) (lf 112159112151116) (lf 8560172043696106668064) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 1117018059967332396) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642313) (lf 1080981565829988430) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731791) (lf 3359079) (lf 14496325720) (lf 2214731791)) (node (lf 16174686353) (lf 1008922873689800788) (lf 108864402407486) (lf 16174686353)) (node (lf 121510330785989) (lf 8855446057362144362542) (lf 121510330785989) (lf 121510330785989)) (node (lf 7449927759) (lf 981902374833176662) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825475609) (lf 116557158711340) (lf 6493974567954688507918) (lf 3825475609)) (node (lf 1116994424628641944) (lf 1035951068658057312) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6241869851) (lf 1026943867054456884) (lf 6241869851) (lf 6241869851)) (node (lf 8389566565) (lf 1117019159747559526) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319065) (lf 112155286732807) (lf 114359142055956) (lf 1319065)) (node (lf 56630151012419) (lf 116553870114860) (lf 56630151012419) (lf 56630151012419)) (node (lf 12986944727638820388896) (lf 1080963974449463350) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 140204511707326) (lf 1022407285433204758) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1187975) (lf 3547567) (lf 1130512369932877872) (lf 1187975)) (node (lf 26941055131685) (lf 1026932874287022156) (lf 7674674287159932289060) (lf 26941055131685)) (node (lf 62127843418185) (lf 1008901980485484590) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117024664621449384) (lf 1117018059967332430) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11879587985) (lf 3408241) (lf 7674512144379207122956) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 116556554731525) (lf 120959567364166) (lf 11363716796102272647188)) (node (lf 48934106587207) (lf 918834384642424884) (lf 48934106587207) (lf 48934106587207)) (node (lf 62129454063665) (lf 9372026971011221946454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6107127819) (lf 139646903238700) (lf 8560036925811680657422) (lf 6107127819)) (node (lf 8523341879) (lf 1080989263955099748) (lf 8523341879) (lf 8523341879)) (node (lf 68725718605901) (lf 131949717749812) (lf 68725718605901) (lf 68725718605901)) (node (lf 8523800663) (lf 1022425976460066828) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 125353251864628) (lf 90170020102166) (lf 1351717)) (node (lf 5436416069) (lf 1026920777309929516) (lf 5436416069) (lf 5436416069)) (node (lf 1876195) (lf 8265096220299510841420) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 1022405086678351898) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 1022421579353014298) (lf 286725)) (node (lf 88253503491431971867082756) (lf 136347495333893) (lf 101165136543766) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 954875276826345516) (lf 7047159881) (lf 7047159881)) (node (lf 57731139018789) (lf 954875279510765644) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384581) (lf 3342661) (lf 1044959919931719728) (lf 1384581)) (node (lf 90673421184014633310388236) (lf 1117004866700378188) (lf 8560172045895129923620) (lf 90673421184014633310388236)) (node (lf 101553310987325458780586000) (lf 819750794927980590) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 909411) (lf 1144040757645852750) (lf 909411) (lf 909411))) (node (node (lf 1543675923) (lf 3359091) (lf 6051252709085342334988) (lf 1543675923)) (node (lf 65425170178103) (lf 1144030862041055239) (lf 120960775323736) (lf 65425170178103)) (node (lf 48934106488855) (lf 1008906378532012084) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074449) (lf 8486511200076538052698) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805797005) (lf 819750793317302277) (lf 96766553096206) (lf 10805797005)) (node (lf 140200551833775) (lf 125353386279012) (lf 140200551833775) (lf 140200551833775)) (node (lf 12839366271999406669900) (lf 918834384776822838) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 113039213253971785714155574) (lf 15234859020) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1204359) (lf 3195173) (lf 1022424878290599968) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 954863185621057590) (lf 87971265249306) (lf 88859811120685952419553286)) (node (lf 51132458688581) (lf 981901273039798316) (lf 51132458688581) (lf 51132458688581)) (node (lf 1892455) (lf 8855446073854818779212) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3375445) (lf 1022425979815510078) (lf 11476787339)) (node (lf 97318524477583) (lf 119855827861582) (lf 101166210285606) (lf 97318524477583)) (node (lf 6107619411) (lf 981880382318821422) (lf 6107619411) (lf 6107619411)) (node (lf 1859787) (lf 981901275321548884) (lf 1859787) (lf 1859787))) (node (node (lf 46732801155093) (lf 3391869) (lf 107761535320076) (lf 46732801155093)) (node (lf 135802505322647) (lf 1117010363385823237) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108003719927611542) (lf 123151745400884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974931) (lf 9372063002007264231514) (lf 974931) (lf 974931))) (node (node (lf 1810581) (lf 981880382318559239) (lf 6789077440436839301140) (lf 1810581)) (node (lf 13356277955) (lf 1144046255204073477) (lf 13356277955) (lf 13356277955)) (node (lf 6510272591) (lf 8412670160794827784246) (lf 6510272591) (lf 6510272591)) (node (lf 13872496543863466033208) (lf 1130512367651176462) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1220741) (lf 3522863) (lf 1022421580024102948) (lf 1220741)) (node (lf 3825541159) (lf 1116992771199516677) (lf 8117306070738196004896) (lf 3825541159)) (node (lf 121510062301381) (lf 1080983764853276716) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243941) (lf 963886874261880910) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 43433863536651) (lf 3277149) (lf 1044959921408114758) (lf 43433863536651)) (node (lf 62125695672361) (lf 8926494798) (lf 118759067680816) (lf 62125695672361)) (node (lf 51133264076821) (lf 963865986091106350) (lf 51133264076821) (lf 51133264076821)) (node (lf 7315497005) (lf 9371981933915436531796) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026202252887867526) (lf 117656804573189) (lf 5903633721598635327502) (lf 7896026202252887867526)) (node (lf 11511308765289750364184) (lf 1080983766262743130) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 136903762043033) (lf 1008923970718318644) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056403) (lf 1144037459111149664) (lf 2056403) (lf 2056403))) (node (node (lf 4228079631) (lf 1116988374160179246) (lf 7674674278363839266836) (lf 4228079631)) (node (lf 125907840311491) (lf 954858784151683116) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 8486511180285328752694) (lf 1843297) (lf 1843297)) (node (lf 1711436585663037532) (lf 1022421578950361108) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 204805) (lf 3227961) (lf 1130512369261789222) (lf 204805)) (node (lf 15637815465) (lf 954875280248963148) (lf 114359947362336) (lf 15637815465)) (node (lf 5436465167) (lf 131949717749804) (lf 5436465167) (lf 5436465167)) (node (lf 136904835916005) (lf 1080983764853276750) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957261) (lf 3260777) (lf 15235514460) (lf 5435957261)) (node (lf 3557187619) (lf 1026937269984591879) (lf 127556100358206) (lf 3557187619)) (node (lf 119311307415701) (lf 9150611976940543574062) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194343) (lf 9150593984532266614870) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393367) (lf 123154362794028) (lf 8117288046444081840142) (lf 12416393367)) (node (lf 172626681348122) (lf 1117015860944044039) (lf 172626681348122) (lf 172626681348122)) (node (lf 1126020867820241098) (lf 1144037459110920244) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 7852433461) (lf 1144050653250683000) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100813465) (lf 116557158711348) (lf 6493947550754970746902) (lf 15100813465)) (node (lf 98531217821735768226848774) (lf 126450682724396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709823844560) (lf 954875276826361932) (lf 123709823844560) (lf 123709823844560)) (node (lf 3482023) (lf 1022418280549646358) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3178773) (lf 1022438072027676698) (lf 548871)) (node (lf 88255274414894044227608580) (lf 8926494772) (lf 107762206408726) (lf 88255274414894044227608580)) (node (lf 6107553867) (lf 1080976068271767596) (lf 6107553867) (lf 6107553867)) (node (lf 107598678076771388835266596) (lf 8855401037858544992332) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 756688309946728580) (lf 3260743) (lf 1022421581366280248) (lf 756688309946728580)) (node (lf 26941189349415) (lf 112159246745676) (lf 108862657576996) (lf 26941189349415)) (node (lf 132506252353741) (lf 8486322024702932336686) (lf 132506252353741) (lf 132506252353741)) (node (lf 811051) (lf 136347764326478) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 3539315) (lf 7674566187574735667212) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 981902375571374166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 1144014369366392884) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506789224625) (lf 9371954915616207143002) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269909) (lf 95662746484741) (lf 8560145012202737745934) (lf 1269909)) (node (lf 1564833) (lf 1080990363332509798) (lf 1564833) (lf 1564833)) (node (lf 121510733455565) (lf 8265060179407863906358) (lf 121510733455565) (lf 121510733455565)) (node (lf 16712130743) (lf 1130485979371716622) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335435) (lf 3162407) (lf 1022431475360464928) (lf 1335435)) (node (lf 100617059360931) (lf 981884780365135877) (lf 7010555466210603302938) (lf 100617059360931)) (node (lf 44535388872717) (lf 116556554731564) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118798918) (lf 8486529206778466173004) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7453250302387237781643) (lf 3490133) (lf 1022435875420307518) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 125353251864654) (lf 114360350015526) (lf 131404458745999)) (node (lf 14698602707) (lf 95665833754670) (lf 14698602707) (lf 14698602707)) (node (lf 1663147) (lf 8855446078252865290324) (lf 1663147) (lf 1663147))) (node (node (lf 14295408787) (lf 3506557) (lf 114358605185036) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 117656670666838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 8322138164) (lf 66526963769431) (lf 66526963769431)) (node (lf 679987) (lf 9150612004428334268512) (lf 679987) (lf 679987))) (node (node (lf 2214813711) (lf 1026916379263352837) (lf 8117288049742616723476) (lf 2214813711)) (node (lf 8338874188302428700867) (lf 136348368339064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 794703) (lf 8265105215404137693238) (lf 794703) (lf 794703)) (node (lf 136905641238745) (lf 1022438071222370318) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 122887) (lf 3309873) (lf 1022431475628900388) (lf 122887)) (node (lf 7046766629) (lf 100064484622390) (lf 6789194540624220913696) (lf 7046766629)) (node (lf 130306960629957) (lf 1035951066443415596) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528037642343) (lf 1117009263874179150) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 783705509597364358) (lf 3514795) (lf 1022438075651555408) (lf 783705509597364358)) (node (lf 11216124826914795094032) (lf 139646433083399) (lf 107764488110136) (lf 11216124826914795094032)) (node (lf 102762974726248130400632852) (lf 8486484154289517969454) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131957302001868) (lf 1117009264142909524) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1677910037) (lf 139647037456389) (lf 8117243010447808053262) (lf 1677910037)) (node (lf 12416639145) (lf 119855693922394) (lf 12416639145) (lf 12416639145)) (node (lf 136904298930329) (lf 117656066375732) (lf 136904298930329) (lf 136904298930329)) (node (lf 1728691) (lf 1080989263216902244) (lf 1728691) (lf 1728691))) (node (node (lf 188431) (lf 1144009971319816197) (lf 104463537258516) (lf 188431)) (node (lf 1026932878448541828) (lf 1035923578652311596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510288977) (lf 9371954895824997842998) (lf 6510288977) (lf 6510288977)) (node (lf 1711436585663037532) (lf 1022435872601735188) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 335889) (lf 3359035) (lf 1022438072832983078) (lf 335889)) (node (lf 3154485291) (lf 963882479503720524) (lf 7231871364596804927524) (lf 3154485291)) (node (lf 100949364581849158054887438) (lf 139646433460268) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132506789388457) (lf 1026943867054456910) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956877) (lf 3391851) (lf 6051171644292049518604) (lf 9731956877)) (node (lf 100067571941522) (lf 1080980466318344197) (lf 8560226106682844512324) (lf 100067571941522)) (node (lf 8117540287063797563540) (lf 1035923580129165358) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16040911023) (lf 1026938371106963542) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 126452897726508) (lf 7305649321597894688782) (lf 12416458905)) (node (lf 516151) (lf 1144037459580928096) (lf 516151) (lf 516151)) (node (lf 1126020317460381850) (lf 125352647884852) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136355885383892) (lf 1022401787203895308) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 2885984291) (lf 117656804573236) (lf 84672461881366) (lf 2885984291)) (node (lf 1035945575395639430) (lf 139646432870444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709555343520) (lf 1035940071326990412) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178761) (lf 972859989528608790) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 1022407286104293408) (lf 286739)) (node (lf 1026913085091496068) (lf 139647037456436) (lf 7969930271034297679894) (lf 1026913085091496068)) (node (lf 14698520779) (lf 119852807864364) (lf 14698520779) (lf 14698520779)) (node (lf 134705812644005) (lf 8265123241897275113548) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 2885787659) (lf 3375437) (lf 1022431476971077688) (lf 2885787659)) (node (lf 26941189316623) (lf 116553870327813) (lf 8560262117887677497380) (lf 26941189316623)) (node (lf 131956429430988) (lf 918829986730311726) (lf 131956429430988) (lf 131956429430988)) (node (lf 1941731) (lf 8855401042256591503444) (lf 1941731) (lf 1941731))) (node (node (lf 10403111059) (lf 3408249) (lf 90169349013516) (lf 10403111059)) (node (lf 105015777091751) (lf 1026938369496236039) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 981896874993221684) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085498367919390896) (lf 1026940570130219098) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1810587) (lf 954858787440328750) (lf 8560181040999756775438) (lf 1810587)) (node (lf 1515697) (lf 126452159528965) (lf 1515697) (lf 1515697)) (node (lf 15101305045) (lf 963870381587415094) (lf 15101305045) (lf 15101305045)) (node (lf 16577781975) (lf 1022407284896333838) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597603) (lf 3375405) (lf 1130524463487221792) (lf 1597603)) (node (lf 6715398561535624495238) (lf 1008906378532012039) (lf 7969930273233320935450) (lf 6715398561535624495238)) (node (lf 100344827939109294114947140) (lf 1026938369496236076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608413863) (lf 8855473095452583051340) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797105876965343236) (lf 3227993) (lf 1022425980218163268) (lf 9887797105876965343236)) (node (lf 8781505959783715651726) (lf 131948912164869) (lf 8117396151526836600880) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 8412670156396781273134) (lf 14698569875) (lf 14698569875)) (node (lf 8389533805) (lf 8486529211176512684116) (lf 8389533805) (lf 8389533805))) (node (node (lf 5838675991) (lf 3408255) (lf 127552744914956) (lf 5838675991)) (node (lf 1515577) (lf 1144031962157006934) (lf 1515577) (lf 1515577)) (node (lf 103972048106303450790821912) (lf 1008922871206674484) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2007267) (lf 9150621011627589025888) (lf 2007267) (lf 2007267))) (node (node (lf 4228128791) (lf 1035923580867362862) (lf 7305649324896429572116) (lf 4228128791)) (node (lf 55530505183301) (lf 1144050653250650119) (lf 55530505183301) (lf 55530505183301)) (node (lf 745559) (lf 963870384137617462) (lf 745559) (lf 745559)) (node (lf 1121531563521933528) (lf 16845488142) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1171591) (lf 3473717) (lf 15235055652) (lf 1171591)) (node (lf 11342766245) (lf 1144014369366392839) (lf 101165807632416) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 1144037459110920236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454227529) (lf 1008923970718318670) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 95667109314694) (lf 3457381) (lf 16846028880) (lf 95667109314694)) (node (lf 16174686383) (lf 981901273039798277) (lf 114361557975096) (lf 16174686383)) (node (lf 121510599237843) (lf 9371927869829187059758) (lf 121510599237843) (lf 121510599237843)) (node (lf 7584211023) (lf 8412697199984778100822) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797333) (lf 100064484048940) (lf 8117261024846317568014) (lf 2214797333)) (node (lf 136901614297241) (lf 1144034161180262490) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454570648) (lf 1117012562409111604) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131109) (lf 1144039658134405220) (lf 8121131109) (lf 8121131109))) (node (node (lf 6509830169) (lf 100064618266676) (lf 8560181044298291658772) (lf 6509830169)) (node (lf 1630279) (lf 1144009971319816236) (lf 1630279) (lf 1630279)) (node (lf 53332555800609) (lf 9371972910223507357750) (lf 53332555800609) (lf 53332555800609)) (node (lf 140204511772910) (lf 16845537300) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 598057) (lf 3506491) (lf 1022418282294476848) (lf 598057)) (node (lf 11745452195) (lf 1008918473160097799) (lf 7674638258362913259556) (lf 11745452195)) (node (lf 62127843434569) (lf 954858784151732270) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080992019110461608) (lf 123153624596558) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10805715085) (lf 3539307) (lf 5903624713299868942348) (lf 10805715085)) (node (lf 11363716797751741530148) (lf 1117009264746889300) (lf 127556503011396) (lf 11363716797751741530148)) (node (lf 9003002018649834291348) (lf 1116988373421981742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913489) (lf 9371981935014948159574) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 136347495268359) (lf 7305658328797149446158) (lf 1269787)) (node (lf 1040447) (lf 1035953267681312868) (lf 1040447) (lf 1040447)) (node (lf 68725987057755) (lf 126452159529012) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121147479) (lf 1022413881831981068) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013838499) (lf 123154228576308) (lf 8117288050842128351254) (lf 12013838499)) (node (lf 5436416071) (lf 963870381587218476) (lf 5436416071) (lf 5436416071)) (node (lf 843875) (lf 1144026463994495052) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 1044959918186889238) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1130500274231050272) (lf 1204357)) (node (lf 56628003282983) (lf 100064484245558) (lf 120956346138646) (lf 56628003282983)) (node (lf 981896882577490058) (lf 131948912164908) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9003074085041039229092) (lf 981896877275037772) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403029131) (lf 3211601) (lf 1044959920468590648) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 117656670355534) (lf 8117360117232259432486) (lf 91277957943850287122169894)) (node (lf 1080987069898653840) (lf 8265060175009817395246) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1958115) (lf 8412697198885266473044) (lf 1958115) (lf 1958115))) (node (node (lf 14161240211) (lf 3506553) (lf 7674674273965792755724) (lf 14161240211)) (node (lf 105015642841255) (lf 1035945571099918422) (lf 105015642841255) (lf 105015642841255)) (node (lf 972895731106496662) (lf 112158508154932) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 958563) (lf 9150666044325327929434) (lf 958563) (lf 958563))) (node (node (lf 1319053) (lf 963865986695086126) (lf 118756785979406) (lf 1319053)) (node (lf 104465954111648) (lf 1144040758250029158) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510305367) (lf 1080963973643878454) (lf 6510305367) (lf 6510305367)) (node (lf 66528440295481) (lf 1130500273023090702) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 172037) (lf 3359023) (lf 16845635616) (lf 172037)) (node (lf 8486322024707295297670) (lf 1035927978779656246) (lf 127553684439066) (lf 8486322024707295297670)) (node (lf 100344827939109294114897932) (lf 1144031961552699436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076870068535266394278) (lf 9372026965513663807564) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13758505101) (lf 3440987) (lf 16845930564) (lf 13758505101)) (node (lf 26941189365777) (lf 136348368306254) (lf 104465416306736) (lf 26941189365777)) (node (lf 48933972369429) (lf 8043744282121173909550) (lf 48933972369429) (lf 48933972369429)) (node (lf 7315693645) (lf 9371972926716181774420) (lf 7315693645) (lf 7315693645))) (node (node (lf 118209782161559) (lf 95666437472263) (lf 7674512145478718750734) (lf 118209782161559)) (node (lf 66524279136281) (lf 1026940570734198874) (lf 66524279136281) (lf 66524279136281)) (node (lf 136903762043093) (lf 1117009263874179124) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023651) (lf 1080987064193646688) (lf 2023651) (lf 2023651))) (node (node (lf 516129) (lf 1080959577141149742) (lf 7305658332095684329492) (lf 516129)) (node (lf 97926681079912863791333380) (lf 139647037456508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523538511) (lf 9150566945342316298294) (lf 8523538511) (lf 8523538511)) (node (lf 1121531562716496056) (lf 1130491477332590612) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 204807) (lf 3424567) (lf 1022421580158320678) (lf 204807)) (node (lf 11879653541) (lf 112155421147143) (lf 107762877497376) (lf 11879653541)) (node (lf 44535523139655) (lf 1144039658134208556) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642281) (lf 1117010363385823310) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473615) (lf 3408231) (lf 15235481688) (lf 3288473615)) (node (lf 1080961229026295952) (lf 1008922871206674439) (lf 7969930293024530235454) (lf 1080961229026295952)) (node (lf 121510599237829) (lf 9150593962542034059310) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449927727) (lf 9371927891819419615318) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972959257) (lf 117656670355500) (lf 6789122473134578204686) (lf 5972959257)) (node (lf 4228210715) (lf 1080987064797626464) (lf 4228210715) (lf 4228210715)) (node (lf 51133398278171) (lf 1035951066443415604) (lf 51133398278171) (lf 51133398278171)) (node (lf 8389566549) (lf 9372063008604333998182) (lf 8389566549) (lf 8389566549))) (node (node (lf 15100813465) (lf 5234917381) (lf 118757188632596) (lf 15100813465)) (node (lf 56630687948871) (lf 117653515960364) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961617) (lf 9372026953419035902006) (lf 123709890961617) (lf 123709890961617)) (node (lf 1148555360443678910) (lf 1022408384944848918) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1253511) (lf 3490115) (lf 936845486160740400) (lf 1253511)) (node (lf 26941055131661) (lf 1035940073407561804) (lf 8117396144929766834212) (lf 26941055131661)) (node (lf 62128917192781) (lf 1026916379263402030) (lf 62128917192781) (lf 62128917192781)) (node (lf 909421) (lf 125352647884878) (lf 909421) (lf 909421))) (node (node (lf 14027071633) (lf 3441009) (lf 81373255860236) (lf 14027071633)) (node (lf 1499191) (lf 116557159039060) (lf 127556637229126) (lf 1499191)) (node (lf 48934106587159) (lf 100060793061428) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510992464) (lf 1117010363654537302) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698111123) (lf 139646432804871) (lf 91268994875406) (lf 14698111123)) (node (lf 8523341871) (lf 1117018060839911524) (lf 8523341871) (lf 8523341871)) (node (lf 53332555767885) (lf 1144046255204073524) (lf 53332555767885) (lf 53332555767885)) (node (lf 8523800631) (lf 1022431474018287628) (lf 8523800631) (lf 8523800631))) (node (node (lf 29140078370853) (lf 125351036878855) (lf 7305658333195195957270) (lf 29140078370853)) (node (lf 5973286981) (lf 1080963973643681836) (lf 5973286981) (lf 5973286981)) (node (lf 1892579) (lf 8412670172889455689804) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 1022407285701640218) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 1130507970409906202) (lf 548869)) (node (lf 88255274378863047984037892) (lf 136348368306228) (lf 7674701301061115166742) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 963882476215304236) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304280644) (lf 9371900864724097204300) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1253521) (lf 3162439) (lf 11811971120) (lf 1253521)) (node (lf 11068532859376786292748) (lf 1117004866834595916) (lf 107763145932836) (lf 11068532859376786292748)) (node (lf 101553901283135817486237712) (lf 8043600166933097791534) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 909387) (lf 1117024657037197390) (lf 909387) (lf 909387))) (node (node (lf 1812111379) (lf 3391859) (lf 6125039685380314759180) (lf 1812111379)) (node (lf 31339772698647) (lf 1144030862645379156) (lf 127557845188696) (lf 31339772698647)) (node (lf 5839151175) (lf 1026920777309929524) (lf 5839151175) (lf 5839151175)) (node (lf 132507192074417) (lf 8855446081551400173658) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1319067) (lf 819750798618968110) (lf 8560117990604973473806) (lf 1319067)) (node (lf 139650796011694) (lf 1144039658134208517) (lf 139650796011694) (lf 139650796011694)) (node (lf 123709890978005) (lf 7822338321638029361206) (lf 123709890978005) (lf 123709890978005)) (node (lf 17114800375) (lf 16845471756) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335431) (lf 3227941) (lf 1130511269347491872) (lf 1335431)) (node (lf 100616656707747) (lf 963870381587218437) (lf 7969732114849716273178) (lf 100616656707747)) (node (lf 42336231399437) (lf 1008922871206674476) (lf 42336231399437) (lf 42336231399437)) (node (lf 65427989127207) (lf 9150593979034708475980) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13624270987) (lf 3391829) (lf 936853182742134846) (lf 13624270987)) (node (lf 105015240155279) (lf 123154228576334) (lf 8117423167627042734118) (lf 105015240155279)) (node (lf 14430150867) (lf 1008901980485697582) (lf 14430150867) (lf 14430150867)) (node (lf 1859755) (lf 9371927890719907987540) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 8560181039900245147660) (lf 10182836929063844724740)) (node (lf 135801968320663) (lf 1117010364258517078) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 126450682937396) (lf 1777753) (lf 1777753)) (node (lf 974899) (lf 1144034160576266330) (lf 974899) (lf 974899))) (node (node (lf 1810573) (lf 981880385338818606) (lf 82473304375316) (lf 1810573)) (node (lf 14161584323) (lf 1144046255673950320) (lf 14161584323) (lf 14161584323)) (node (lf 8523620439) (lf 954863184882860086) (lf 8523620439) (lf 8523620439)) (node (lf 113643491687329514818043960) (lf 936826794463068174) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1351813) (lf 3211569) (lf 1130507971080994852) (lf 1351813)) (node (lf 7046766631) (lf 1116992772072472630) (lf 90170691190816) (lf 7046766631)) (node (lf 114912724033677) (lf 1117012562409111596) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755045) (lf 981901273039798350) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5301985295) (lf 3342685) (lf 15235334214) (lf 5301985295)) (node (lf 62125695672337) (lf 9060712526) (lf 120958090969136) (lf 62125695672337)) (node (lf 48933972254741) (lf 9371909855430677545006) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175177957) (lf 9150666041026793046100) (lf 16175177957) (lf 16175177957))) (node (node (lf 963870386017198214) (lf 119855693643783) (lf 6789077437138304417806) (lf 963870386017198214)) (node (lf 94300641405253634983526424) (lf 1117012562409111557) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930389) (lf 1035945568885194804) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056371) (lf 8855473108646722584676) (lf 2056371) (lf 2056371))) (node (node (lf 221199) (lf 95665833492485) (lf 8117396136133673811988) (lf 221199)) (node (lf 125908377182403) (lf 981880382318559276) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510321753) (lf 8855446061760190873654) (lf 6510321753) (lf 6510321753)) (node (lf 208915598835820) (lf 1022425976996937748) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 335877) (lf 3277113) (lf 936839988602601510) (lf 335877)) (node (lf 15637881001) (lf 963882476215304197) (lf 118757993938976) (lf 15637881001)) (node (lf 43435743043599) (lf 1144046255204073516) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803303) (lf 1117012562409111630) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288604689) (lf 3309929) (lf 16846127196) (lf 3288604689)) (node (lf 450611) (lf 1026937272333533268) (lf 8117459212916736180292) (lf 450611)) (node (lf 134704738771093) (lf 1026916380874407982) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114734831) (lf 1008923972597448790) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563877015) (lf 125353251864620) (lf 87970459942926) (lf 14563877015)) (node (lf 1414164371210584090) (lf 123154228805728) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1126020867820241050) (lf 1035953265466703924) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16712114405) (lf 1022395190134030348) (lf 16712114405) (lf 16712114405))) (node (node (lf 15100813457) (lf 116553870114823) (lf 7010456384819777716246) (lf 15100813457)) (node (lf 127008023044291) (lf 131948911951916) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013430876934635680) (lf 963882476215320652) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3514795) (lf 1022425977131155478) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 1044959918455324698) (lf 155659)) (node (lf 125905424130211) (lf 139646432870405) (lf 8117459187627968741398) (lf 125905424130211)) (node (lf 6107521035) (lf 1117004865827602476) (lf 6107521035) (lf 6107521035)) (node (lf 130307766132933) (lf 9150548943038434689100) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1138699) (lf 3293511) (lf 1022425979412856888) (lf 1138699)) (node (lf 34637904994347) (lf 1144026463994478597) (lf 8117504231320823922724) (lf 34637904994347)) (node (lf 123709085556881) (lf 9150404811357684154414) (lf 123709085556881) (lf 123709085556881)) (node (lf 614443) (lf 1144050653250650190) (lf 614443) (lf 614443))) (node (node (lf 10403094675) (lf 3252619) (lf 8117288045344570212364) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 1008923973201428566) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 112155421147188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587536) (lf 8486529214475047567450) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14832328853) (lf 95666437734446) (lf 104463134605326) (lf 14832328853)) (node (lf 12819308721) (lf 1080990363466727526) (lf 12819308721) (lf 12819308721)) (node (lf 14832853205) (lf 9150503894947532996662) (lf 14832853205) (lf 14832853205)) (node (lf 17114783975) (lf 1022401787338113038) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597579) (lf 3227943) (lf 1022435873407041568) (lf 1597579)) (node (lf 127005338427555) (lf 981884783251111990) (lf 96767358402586) (lf 127005338427555)) (node (lf 51132727140365) (lf 1144030862041055276) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798886) (lf 8855464088253328293964) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155085) (lf 3424599) (lf 12751495230) (lf 1155085)) (node (lf 7010555477762724118670) (lf 125353386082382) (lf 118758396592166) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 1144009971320078382) (lf 14430134467) (lf 14430134467)) (node (lf 9224444023323630321834) (lf 9150593983432754987092) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14295441557) (lf 3539325) (lf 8560262104693537964044) (lf 14295441557)) (node (lf 9076626847213796245654) (lf 117656804884566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769429) (lf 139646433083444) (lf 66526963769429) (lf 66526963769429)) (node (lf 13651122103079349665842) (lf 1026943868665102432) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 4228128795) (lf 1026916381478387758) (lf 87970862596116) (lf 4228128795)) (node (lf 1613893) (lf 136348502556792) (lf 1613893) (lf 1613893)) (node (lf 1040481) (lf 8412679167994082541622) (lf 1040481) (lf 1040481)) (node (lf 136905641238713) (lf 1044959917650018318) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 188423) (lf 3375413) (lf 1022435873675477028) (lf 188423)) (node (lf 3825606697) (lf 100064618840118) (lf 7674638256163890004000) (lf 3825606697)) (node (lf 121509793800333) (lf 1080987063388209196) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500755017) (lf 116556554731598) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 79174434898054) (lf 3375461) (lf 1044959922079203408) (lf 79174434898054)) (node (lf 11216124826914660876304) (lf 139647037456462) (lf 8117459206319666413624) (lf 11216124826914660876304)) (node (lf 102762974708232082422267924) (lf 8855419035764380090414) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1957999) (lf 9372062998708729348180) (lf 1957999) (lf 1957999))) (node (node (lf 2214797335) (lf 95666437472300) (lf 82472901722126) (lf 2214797335)) (node (lf 12416639129) (lf 119855828140122) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570708) (lf 1144031961552699444) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9224480056518695862450) (lf 9372026978707803340900) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 516119) (lf 1144009971790233646) (lf 7305793440084505690132) (lf 516119)) (node (lf 1026937276495052932) (lf 1080959575597105196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6510288929) (lf 8855464076158700388406) (lf 6510288929) (lf 6510288929)) (node (lf 1711436585663037532) (lf 1022438071625023508) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 598033) (lf 3391803) (lf 1044959919260631078) (lf 598033)) (node (lf 368683) (lf 981896877879017548) (lf 7305658340891777351716) (lf 368683)) (node (lf 1712209) (lf 819750793317351470) (lf 1712209) (lf 1712209)) (node (lf 136904835899561) (lf 1035951066443415630) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805715087) (lf 3441003) (lf 6493893502061884063756) (lf 10805715087)) (node (lf 29140480991253) (lf 1080980467727859796) (lf 114362363281476) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 9371981913024715604014) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718383) (lf 9371972927815693402198) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563942553) (lf 131950321729580) (lf 7674584203072756809742) (lf 14563942553)) (node (lf 8523341879) (lf 1144037459110920199) (lf 8523341879) (lf 8523341879)) (node (lf 1810525) (lf 1144039658134208564) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 1022405085738827788) (lf 2023543) (lf 2023543))) (node (node (lf 87650737709102135901454371) (lf 119852807651333) (lf 6789122477532624715798) (lf 87650737709102135901454371)) (node (lf 126458200121478) (lf 918834384642424876) (lf 126458200121478) (lf 126458200121478)) (node (lf 1013430876934635680) (lf 1080976068271784012) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211529) (lf 1022435872735952918) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548883) (lf 3326229) (lf 1022408385615937568) (lf 548883)) (node (lf 125355399856260) (lf 918834388467810358) (lf 8117504223624242528278) (lf 125355399856260)) (node (lf 13758980235) (lf 123151745400876) (lf 13758980235) (lf 13758980235)) (node (lf 128108474179749) (lf 8412697194487219961932) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812062219) (lf 3457357) (lf 1022435875017654328) (lf 1812062219)) (node (lf 34637904994319) (lf 116557158711374) (lf 120957285662756) (lf 34637904994319)) (node (lf 123159329734800) (lf 7822338317239982850094) (lf 123159329734800) (lf 123159329734800)) (node (lf 2056429) (lf 963886876812034132) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 3424633) (lf 7674593209172499939340) (lf 12013723795)) (node (lf 105015777091735) (lf 1026938371845161046) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 1008918473160097844) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367650955440) (lf 9371972930014716657754) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805747853) (lf 954858784151683079) (lf 108861181181966) (lf 10805747853)) (node (lf 1515681) (lf 126452763689062) (lf 1515681) (lf 1515681)) (node (lf 15101305037) (lf 981884780365332534) (lf 15101305037) (lf 15101305037)) (node (lf 16577781943) (lf 1022408384407977998) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 3440941) (lf 1044959918857977888) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1008906381149601846) (lf 114359544709146) (lf 8486285992611741450374)) (node (lf 100344237589254090412032012) (lf 1080981565829988396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407143297191) (lf 9150621000632472748108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797121270128132100) (lf 3277145) (lf 1022431477776384068) (lf 9887797121270128132100)) (node (lf 8781505959783715618958) (lf 131950321729614) (lf 8560118009296671146032) (lf 8781505959783715618958)) (node (lf 1744981) (lf 8855392014166615818286) (lf 1744981) (lf 1744981)) (node (lf 7584194637) (lf 8855464092651374805076) (lf 7584194637) (lf 7584194637))) (node (node (lf 5838921751) (lf 3441023) (lf 5534689832924518449166) (lf 5838921751)) (node (lf 31339772813353) (lf 1008926172224684122) (lf 31339772813353) (lf 31339772813353)) (node (lf 103972048137830297584074776) (lf 1026937269984591924) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007251) (lf 1035951067919859808) (lf 2007251) (lf 2007251))) (node (node (lf 270359) (lf 1080959575597105157) (lf 7969732111551181389844) (lf 270359)) (node (lf 55531042054213) (lf 139646433460229) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523571279) (lf 9371909859828724056118) (lf 8523571279) (lf 8523571279)) (node (lf 1121531563521933496) (lf 1022399588717477908) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1237127) (lf 3522869) (lf 16845668388) (lf 1237127)) (node (lf 11879653543) (lf 1144014369970962486) (lf 104464342564896) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 1035953265466703916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454227497) (lf 1026938369496236110) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 3506533) (lf 1022438076188426328) (lf 1187857)) (node (lf 132503030849681) (lf 981901275925528660) (lf 118759604551736) (lf 132503030849681)) (node (lf 119311307530437) (lf 8412724199592309817390) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584210991) (lf 8855419057754612645974) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410069) (lf 112159112134700) (lf 84671925010446) (lf 3825410069)) (node (lf 16711622825) (lf 1026943869269082208) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454554264) (lf 119855089664052) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 8121131093) (lf 1080990362728530022) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509830161) (lf 112155286732805) (lf 108861583835156) (lf 6509830161)) (node (lf 47834058006599) (lf 100059182432300) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332555735073) (lf 9150620988537844842550) (lf 53332555735073) (lf 53332555735073)) (node (lf 1148555360443678910) (lf 1022401787874983958) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 1022421580829409328) (lf 79791760605869320014184452)) (node (lf 11745452171) (lf 1008918475777507404) (lf 8117360116132747804708) (lf 11745452171)) (node (lf 62128917192783) (lf 963865983540690990) (lf 62128917192783) (lf 62128917192783)) (node (lf 1117020816129425576) (lf 1144037459110920270) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11879456909) (lf 3285391) (lf 6051198665889813790732) (lf 11879456909)) (node (lf 11363716797751741530132) (lf 1117009263874179079) (lf 114362497499206) (lf 11363716797751741530132)) (node (lf 1761367) (lf 9372062977818008420398) (lf 1761367) (lf 1761367)) (node (lf 62129722695729) (lf 9150666042126304673878) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 745499) (lf 8926494764) (lf 7674593210272011567118) (lf 745499)) (node (lf 4228309039) (lf 1080989262411497477) (lf 4228309039) (lf 4228309039)) (node (lf 51133398294605) (lf 1144040757645852724) (lf 51133398294605) (lf 51133398294605)) (node (lf 8121147447) (lf 1022418279878557708) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013854883) (lf 123154362794036) (lf 87970996813846) (lf 12013854883)) (node (lf 5973286983) (lf 981884780365135916) (lf 5973286983) (lf 5973286983)) (node (lf 811075) (lf 7896161338824648720460) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 15234940950) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 1022418281220735008) (lf 1335429)) (node (lf 56628540203047) (lf 100064618463286) (lf 127553416003606) (lf 56628540203047)) (node (lf 1679437) (lf 136347495546924) (lf 1679437) (lf 1679437)) (node (lf 8707908163813707907236) (lf 9371927886321861476428) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11476770955) (lf 3244369) (lf 12348842040) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 117656804573262) (lf 8560081975002093977638) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 918829989817319470) (lf 1728595) (lf 1728595)) (node (lf 2056431) (lf 8486484175180238897236) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 101164465455116) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1080981565829988357) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004270019068054) (lf 1144026463994478644) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958547) (lf 1080983765658763354) (lf 958547) (lf 958547))) (node (node (lf 14832377997) (lf 963865986829303854) (lf 120955809267726) (lf 14832377997)) (node (lf 4765294659) (lf 131949717749765) (lf 4765294659) (lf 4765294659)) (node (lf 6510305359) (lf 100063880265782) (lf 6510305359) (lf 6510305359)) (node (lf 66527500640313) (lf 1022418280012775438) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 303109) (lf 3408175) (lf 1022408385884373028) (lf 303109)) (node (lf 1384489) (lf 1035927978913873974) (lf 6493992592248802672672) (lf 1384489)) (node (lf 121510062301387) (lf 1008926169741606956) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076843046387410583718) (lf 1117004866096398412) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 918813498284261508) (lf 3473755) (lf 1022431477910601798) (lf 918813498284261508)) (node (lf 62125695688749) (lf 136347495546887) (lf 107763951239216) (lf 62125695688749)) (node (lf 51132995625029) (lf 8265105211006091182126) (lf 51132995625029) (lf 51132995625029)) (node (lf 7315693613) (lf 8855473099850629562452) (lf 7315693613) (lf 7315693613))) (node (node (lf 118209782145171) (lf 100064484048903) (lf 8559955861018387841038) (lf 118209782145171)) (node (lf 66524279119913) (lf 1026940570868416602) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441764505) (lf 116556554731572) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023635) (lf 9372026976508780085344) (lf 2023635) (lf 2023635))) (node (node (lf 1812127759) (lf 1116988373152940037) (lf 6789194534027151147028) (lf 1812127759)) (node (lf 97926681115941660810297348) (lf 95661001654316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 712783) (lf 981884782647132214) (lf 712783) (lf 712783)) (node (lf 1121530463204868280) (lf 1022408384810631188) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 335879) (lf 3473719) (lf 1130507971215212582) (lf 335879)) (node (lf 12416524453) (lf 112159246368844) (lf 8560181050895361425440) (lf 12416524453)) (node (lf 5436465223) (lf 1080990361923141676) (lf 5436465223) (lf 5436465223)) (node (lf 108807456308923179341512744) (lf 117656066375758) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957263) (lf 3424615) (lf 16846094424) (lf 5435957263)) (node (lf 1466419) (lf 1008922873824018516) (lf 114361960628286) (lf 1466419)) (node (lf 134705007239381) (lf 1008901982364893230) (lf 134705007239381) (lf 134705007239381)) (node (lf 8523735119) (lf 8412724221582542372950) (lf 8523735119) (lf 8523735119))) (node (node (lf 5973155865) (lf 119855693643820) (lf 7010483402019495477262) (lf 5973155865)) (node (lf 172627486720042) (lf 1080987063388209159) (lf 172627486720042) (lf 172627486720042)) (node (lf 50033349713947) (lf 1080987063388209204) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389566517) (lf 1144040757646032998) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319057) (lf 8926117940) (lf 120956211920916) (lf 1319057)) (node (lf 98530627489893313900199942) (lf 119852807651372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709890961569) (lf 1116992771468492854) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 1130494776001740822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384583) (lf 3195205) (lf 1022431476434206768) (lf 1384583)) (node (lf 24741897609229) (lf 1035940073541779532) (lf 8560118002699601379364) (lf 24741897609229)) (node (lf 53331750395921) (lf 1116988373152989230) (lf 53331750395921) (lf 53331750395921)) (node (lf 893027) (lf 1144039658134208590) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 3457393) (lf 5903633720499123699724) (lf 14027202705)) (node (lf 31339772796967) (lf 116557293256788) (lf 118761215164496) (lf 31339772796967)) (node (lf 5973401671) (lf 954863182198259764) (lf 5973401671) (lf 5973401671)) (node (lf 13577312605488510992432) (lf 9372062999808240975958) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14698111115) (lf 139647037456428) (lf 7674638246268285353998) (lf 14698111115)) (node (lf 12819292335) (lf 1117018059967332359) (lf 12819292335) (lf 12819292335)) (node (lf 68725987057749) (lf 136347764326452) (lf 68725987057749) (lf 68725987057749)) (node (lf 7986798679) (lf 1022435872064864268) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528357437477) (lf 126450682724357) (lf 91269531746326) (lf 55528357437477)) (node (lf 7047028805) (lf 100063880069164) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 8486457149184428113996) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 1022408385213284378) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p38542 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d3c3e18f270a824fb678085b11d214d3e3e1934f0a824f7a9f2c9210ff54f7e9f285b327bd4f9676d85bd1cd14d3e3e1934f1e1616ac734534f8b424d3c2a285b31dcd4d3e5b593dc81f705bc07d808ca0bf0dcc6484e578d3e395c3884ed58b6e2b1a72bc7330e764faa70bc21f20bd2e2e07e808c93631cec39989b10f722e2c70b816f2079385e5c587330e7626c43db86710f724fb49f2903d1cae385c0d090e69caf1a7c38a90d527ee03ec046935700aa43247da8461155d2e2e399873b13621edc3dc93ed27ca1a7c5c58e571daa1c549ff934ea8070f74557534f8e761ccc3dc87b70ce2199c9a753ff8ba243529fed01303563fe276ac6710f86385c87385dd27fe3b542cd84910b42500a76ac7c30a7a169c2d08ed49c2f1f0ca0293fd0a8e385c2ba93ffa7fe4fc270bd4031e0612442c08e16a80b1f0c2bc857f27fe500a72bcb8b0e661cec4d887b70cce1ee49f6807d0a8a059c72b8ff8a7fb4ff474ec5751d39395e3e183ef2192395c2858ed497171f049f687330e7626c43db86710f863c5c3dc8b8b1e62167c73f4b8b8f822e2c5c4869f0a9a4fbc9ee84930e29500e59f8b3d0119395e2d985b71cad500645284cca69f1f0c3a3873b07160b549a7854d0a8a059c2a58f291e06335c76f832d1d521de41b984a11b861d742bc93f585ce4d0a9a7c2db269e4fc65ab8b5901194d3e3e1934f0a8216cc58b8b1327b94d3e59f8b3d27b93696470885493634fb44d88da5072a422a6d2c243049241cc109905693634fd43d990df0cce099c9f686ab0d3e0e241cb839506b20d44859903d0e2a422c0ae80e71b4a439c2ea93ff269e26c483982b1052626ba4d8c7c106b24fbc9a293f106e626c29ffc7c30f82124c7368f310b6e3c0a6d2c69f0e2a069486f8fd51b4a12dca004da58f824ffc75e836f1b49500626390bd009211141e953ff9faa00f486f87450e6613c40248445079a0e94864819500a60fdc8098077020e1fce3f9812911ee204a9b3c07726ce22da9fece9d1d5215ec2468dfca7f34fe43f853fb880205742ec8539091622d49fcc90f113d4fde86a86a90092010c22a90bd1f0e10b453c53f58d3e4fce1ca8710a7e31aac34f935d011a015415c4827921e209a9f7cb89171602329f6c73b0d3e1ccc335871127d70e543db53e981e602329f2c7c11eaa1f0c9f28f14a7cf0e2c38a53e58b6e39f29f1c17101194f8616a839ca7bf16dc72f53dd85b60b6404653db84de0d8a27ac333065604540b2814289db13b439b84f490ef21dc43d88c2a7b31f043c786eb0fad4f0e3c193c2915f246445753d781fe02329eac87b10ed4f4e42f88e1920223829e8c36f27014f3e173836d06bd24c6498886d279b1f4c393835ea7970dd41af53c9a676248a9e3c6ff05760ac29e2c6a50e9215aa9e1c13706214f061ee862ca77f03c406753bd882a12a42c6856aa7774d9c03b53b9903e21964878864a76f098433c4869919221a29dac6e90e2923c64788690a7671b9c3ea53b18dd20ac269ec7910fa924963ae8d3c8fc71f8c49253af88e61c0a3f5c7eb12461f1a9d6c3c908a14eae39c874d09dd22ee49988ba91971b9c3ed47e78fce232a9d4c11502914e9e2dc8d2a8a471b049d2451d8a461cfc28e53a58f8a4e8e43793a18ef21b643e946318bea18c29cfc6c10f9f1d743e74385870a1f5a9cec25b04aa18729cdc5fd0c0208da475c7eb11d61a429ccc7cd272f1a44491893311d523063f388c0a72b15240465393882e104c01b53918c8a18ba9c7c8df126d4e362ff8601006d4e2e49588979202225a9c4c6ff270f249449388faa70b1b4c3e948ed88de0afc381486fa6e224c2422c5f50d2223b43f1883f11ba0a8423486308fcb17d443788730fc61f9441f88dd11e20a8431884670d211fa63f48844a707210446fc91911bd4c6698c8690917f1a4445f890111e14e06173835ea6ff09c49bec2e706cd4dee0b38140a6f311bc37e5377895a14929bac0f301a54dce45d93719266248a421c90110854dbe06a80d30056021c0a1536d821a04c29b5c78d06a21eea9b4c34900ee219c9b3c8f70fe54d961d283ea8427011c12a8212a6c7248440e5361895a159a089c11302221d3a9afc1410f32050a987c797261d497e3a0874d0a35496e31a9358842707c41095259a4b2497c1f9925aa4b30fe41ff9258a6b301649ac535d80b20964046535b882a1aba9acc239006a0fb29abc05b01194d5693586fb24c94d4e2fe87c10f1e1d3a412c92110494d3602c934ca6a3095402c81f104714d3e02c8259269b08e400f808ca697016412b823a8003004c004800100ee0f7c3f68887923e221a9a4c7c10f0e4d1e37783830fad4d161ab835901194d0e9a087cd12461fac436890506be1a3439753418cfe1a0c397835f267f242448c8870a67b021c2a848f391321a443f388f2a67724cc436533985d20d34113832aa66f0b9c3be8367266b4c843e9531b8be61d8c35f931aa66717cc2be86bd0772134c178860ca66317ec30d532f8f321d3a996c7c3082a15aa995c17706cd4ca62fd83c90c454c9e3af93258d861f1a991c5af1eb14c8649a931f924e21ba98ec2e306bd4c6e101860ca633249c476531785ce0d9298ac3a50ece1da41e7531382ee0d8a988c93312614c3e2fe86ed04661902986c7930fb94c2e138826f17a1) (ReplayFast.packedGroup 6 0x914a1292708c9319244a590ed282e020400d8079019943b68b58043008e43b40709158a2d7010c023942292972834024861b285e2e0a324c0490c362e0c1c794210c9250b4a18894b285544ee1dc92869297507c526838f141a1da457e894b051602040228039003601e4023879b06a2033489d916b024a4da2a18ca0d285f080c4bb542da85250aea0b89c88faf1b9c3eb5429818e2b12a13c93310da0d7a324cb970ed22bf40248649076e4bd2a12d417046d508e06d80d922095086a0f8a4d071e1cc4372863b00f2008439d8ac507d250845b393b30b562ee2a10c54106a21ef2a0fc38f0e6201e400f808505fa507c5cb86e524de1c4416a8234a83f1cc439d941f27662ee2a0fca0d0092186c5c18081010a020c17e8625269a006c03c8021008e505c4e48ac507d603444bb884584da1afc1018844a83b4f541af526f8dca18f21c7c73b24de2ee43c386e70f6e1c441c787d6a4df49bc562541b8952163c27954198f1615043da526fa4de505e37482d50e2149be024861b170601e400f808512ee49bc5cb87890dca18f43db8351046949be0428079003e189411b802107d61afc4e4826d0036020406880471cae2934422905784062832422c7790dbe0de410f916924de119c4224e5786a21e343db461b8bf61d9c335861a936316dc4ac473b8e76395c3e089b10e1a505c82b897aa82f1f0c82b8959282b16dc4af50df8a7a146a82bc043008e415a864c90111a9415e845905705023e1a56bca6f0b6e296a4d8c73b008a010c0248e570cce190c4d885f30f861f043a286a90d3e1ccc38a845521921aec3ad82d5282a2b5c9ba90df152229bc2d08a72a1bf010c02490de95af256c5308b0315d22b5c13786d9081615ec9cc54158eb61f0c3e09411152229f4537898b0ef215e4251837326860b8c4ec54118eb6503e35d940d8be60ee42c1860711a624649fcc9290f994dd62a384f0a1bf435485e842d1f0d43265a68bb90b6e2b12851c6d90c591fc648787f100ed41ce2448e15a7f201da3e2c8d3123224a23a3c16501191cee72b87c50e8e1a7c38a873b0e660b6c9ee93450f7215142a6937485470a8c11b4a4f8a9a02323a3c05500b61d1c3d98a4f20e63852848c927120e1cba839d0d5219211847da4e158e8a015c02d873b0a422a7c86f85052191293e02b8ff88e8f016402b87c30f821d1c39d832f149e3fe470a83072145385602c9072949f295c51885b7143d1f164d88a4f1cae1f1439d87331c2a1ee4386909126891fce3f98076a123437c84587450e761aac34f805700aa016402d8ff91f6a41cc15990c90a420a54282899ea0f722d40948fe99166203e490880e8f8b26c472b8a4f1c2a1c3433386430f3601ec06b80f901fa124c07984910f893e362bd8e2a916b0ff429c47c58eb61aec30185f32116437c81e8f871f6a057401d8091009a3e3445a87c51256240446a86090c0e092414083fd1fc701dc0598fdfa7ca1fba45ac4b721be05743a287330ade1754275936521920fdc29c88b5121e3e9640f81d89f1b1f0c1e9859b217a439c26184310baa37ea70ac6030f863e3407c80fd092612449ba853d07a6166c87390bd207a3e1c2189363282238527ccc57528213e363d9870d0ce21aac34f940d0a9a1504a04935700ae015402c82b31f323e947f18f8d1fd20a5423489909f4b015483d8fdf1f4941ee7cc907b1fbf142c7ef507b80ae1cec3a38059065e1a7c3558055056641eca079090a0cb0c1c4c44fdf8f861f0454f8b350b6e2c327ccc05900aa015c7cc8fdf20ca142c2348a9ea8273a6c2c18e14a82315ec2bc8dfaa81b503434f80550d56016415980570e761d1c19790a321163fe47da9073281f0c1c14a8988a81b02342a293758f824dd4a05d40b0b3a167c2d08e60a817502c73b85b11dd1502e2d985b71ca94dd63e187c126ea3c349efce630b7a3b4a9bac7c30f82385c823cedd0b4a39aa70bc5a70b56394a527ce570cce19c434f8e170e2a411c5274ed59daa4dd471485771d614dd62b885731c093b567858e1d0afa3a92527c73b0e661ee434f86ab0f821f0c76a8a4f0e8a4dd41bf93df056608e401a803107d64deca0553df8e761ccc3dc80f3011a15149ef484990ca21229bac73b0e661ee43e087c31daa503c9ba940ca6c7172c87347fba6c61feaa07d40919f2334c2d08cdea81b293c3e087c31daa50348398fb5052a422aa06c7450e7608ec1918237006a0faca05c52527bd50262a6905f8926023276acb4f1daa2ef2527c73b0e661ee48598369149e417c046816f0739417e1b480fd0739411e34f8e170e2a411c1a88a4f06d21aac34f905f056a03cc9a2505f8f82417c1b7836b19f1417e3e0905f1bc5293e1b487c10e8e1cec02b8059177a0ccc1b78a4ea08f395c33889b10c0608643e187c12812411c6248c6d0b6e3082a04c7c30f82360c6ab85b71a59411e1018389208d342e17182e71a15217648c885ca80f1d8c9fbc91927db24243974851924e2142402c91f10094f7e3e187c1269f4f7c9f68f269c2f395c39d8733269e1ee41ac86710e761ccc3dc93f70f861d1470b82d7011a4d5c02b852127bd385e333873b0e661ee49fb8351071e4f749a58b991396293c1b98e16a80b238443953f78f822ef41ac93dca69f4d3c3e093f71e8a1f043e18f2727ff167c74853f78f82)) (q (ReplayFast.packedGroup 6 0x1ee21a9c35506a550cea1985ab0b4e397aa19ce750b7a3b9a260c4c125e9459609e9164a6eb50cc9ba54358f161da429e87b8a86716ac2d08e68a6eb39d42db8f0a8f7f1da49ba47bd8f7a1cc43df54318f5e1eb40b9541f949e17ba9d1c16702ca1ee226dc76909b61d3a8b2c5450a3925ae3b484a90e9d0d4e1a9808c91ab1e3433883530f6d21b603f80270429157602b805906650e3e91191f5037e459203cc73b00f2505c3339349071e012430d896b0d8623542ae89fb14762dcc5c4826f0ebe0dbca18455d8102021404194170cce4d3416a86e90c864d24a1982b104d61ab4a1d855d13a60dbca1a455d8eb617cc361820305c64e8c304941f06de234c4998a3d123221b4482877912520d9439787cd02ea157424f856f0ad628baa1dc75b0be61b0c5298a1117360b843c082030c12507c4698933123221b44828929262e1cbc3e681750aba127c2b7856b16a550ce3ad86c3282e199c374934906d250ca46ac96b00f20b5437494170cce190c9a4838f0092186c1a8837f073a06840f1943b11aa0dd45c448d586ea09bc3ad85f30d8601140248a1116da080c1718609283e234c499891910da24a41b287cd02ee15fc5a988d5160550ee361943513f62dcc5c4826f0ebe50c2a1ac6c30eb650ce13793a314222804a18c6d912614e8e137820305c6509ca0f496b80f2505c333838f0092186c4b589670d7625443af934912f61f1c1ba93a2a85f0dcc1b58a52a85725541b5894e81a317d436e8781286501e639d838f0092186c03c942101a2260c4fd8a110d764e663ad893f84e22422422c4092731034639d807928420e3c024861b0ebe03443618845135e2e24136890986e650d2422c73b071e01e40688203284221144e78375285521161b8804704064a0a068c94f06e250ba03cc38f0092186c03c801f010a0da449f82fd046a49c4068898313f6280435d827105ce0d7c10f87810dba1f944ef40d180f2021400f838f127e0bf411a927106d2012430d94310d8603444d78b7304da4c7410f87810dba1f9455640d1871e24fca1886c305c21d7c03c8085003e0bf411a927106d2011402485f3040603444d9826f06be1e04436887112662464491942512121f344ca872f0ade1da424f84f281a30e3c49f9431040617cc00f801b0d861d7c03c808505fa08d493883690102010c0108047009209b498e886d1266233c41a8923283e183414487cd0d421b9c2b7843101a20fac22c8a7d14b621145485433843e18ba954c21f255124fe1b480490c3650cc361893f130627ec4e9826d0eb60e0450894358dc224c249fc6c306d2012430d80390f361d7ca1a8a3b127e261c13882e3263a17cc101886d1266233c41a884f0c12183414182f505f609441ff82bd2873055c9b4543586d2012430d9435135e50de98e886d1266248c99354358f1a1d7c3618369040650d4171826f06be21b4499942528521da44ca5371808a01249b854358406006c0408079019a007c0429435046e0e2c83d5435808e45cc1c59273052a49e2a19c95128630da4a17c75f0092186c4a78967263a1aec3f5542d8e6e14443dc542b808e4a0aa14c5f3119e213c30482f50c860cd43db54258eb61aec2f988cf109e248c30682fb09921f32a11c75b0d761f1a938c5fd24e150863c387d6a83f17cc46788350c120a0c32182bb0e21507617a82832797215441cc90110714a061019280a6e3151c276533f80860124246845aa63b09c498e52a9826e0f748fe52718cce1e24937507b8cce1b94388505784a64da2498c7c726e224c244dc90111351fae3f5886c9297131c83d44c1a55218a4975438f871e199c5cb86430092186c5c184c10dd225dc16a93491772415c50686d90ef21afc2f987630c12233c499886d11b649c4317821b056209ac17193ca898313041c78667172e190c024861b170617cc4e486dd12964cfc5268781043e18bc46d8933119e190c024861b170617cc50687630c121afc4bb53ed85da1d3a99fca0d06a21e344e4808500f20e3c333801f046e252c32180490c362e0c2f98763071a0cac16f827112ee1afc30488cf126621b494ac37106bd4a16138836b06bd49fe0d0845891ab1da425484f289830e3c32180490c362e0c2f984c112ee1afc16a9349177228343b182030c12233c46a8933120221b442a9271073a0cd41a88d0b05e949c61bf8a4d237709bc9e851b185ea241e46a890110a913061c7866700f2007c04289c9046e252c506838f0cce2e5c36e86430092186c5c185f3008a011c3b191bb149a1e0410f82e124da46c431788db11ba24cc49388cf120e182439786bd093e13045458afd0ed2166427951bb8092186c5c18763071e190c2f9835123760e744bb83690d7e09b430482e3283a23628ddc7630be60aec4bb86bf04da18244698919106e0a0a8b6c8d3123220da8b5c84310e545a648c849f27d9456699f872e907b24cc41e438f871e011c82a838f0092186c5c190bb21db18148744fdf848241ba324cfdf00ed0e3ea0b89c9285250845cb808500f2007c11b80490c362e0c1c787690e62507c3249431149a1ce404180810036011c1a881e30f7a0cbc06685510a2645a48b8862922d9192e03b8fdf017119263249421172e0e3c506876915fa012430d8b83008a01e400f8047010a192c10091bb250a131c94a87b124fe) (q (ReplayFast.packedGroup 6 0xd92a71c7a5119221c2a70c16f0aa9385620a85910ad5121e70a8486a90f521c49a54df8d761d6c3e654dd814a0352a32c41528c953363c494cca8df1994a3754db8e9e53661d383caa9af1e3c37587d4a99b199431d863f0d261bb49ce94cd0469535625484eaa9a721bc3e354d183ea0842a67c0f3056953360f8861ca9970b8ca6354c9874a0fa2a63c7c727920d82455c89711555316375878f0c8218ec12d867aa98707842f754c1894e13aaa5fc1ab2415032e13b80cb056952f60a0802b01a952ee932926108c2459aa5cd18923421e7c8ce54b784b608d2a5ac11526bd52ce0f185eca9630eec4428076a95f23dc3d094ad919a244aa55d26724c214148fb546b83c617ba9fdc0a3019936760868140921f243c9fd8ddc921f36744874db18fc624526ced46b1a7a1a846ce85b928c636ea487c90f1b6152a60b28140a8d751ac6e354a783ce4d12a52c2670ce9528e15a82b704ea08e2a50c84d0fdd527e1018904a93b028c06a546f8d9651baa4dd26b24ce1e7c92a54998fde213416649278d7a249aa4bc6c30f9952562cb85eea92712a42c683c909d552463b5933092671e2c04585450f7a24cc3dc548f8b260f24253853b0ed613aa9d6c6cb2759523605193bea917028c06754898f0e1f52a43c7e30f9952162a387bc85a70b4c168808ca9071634a40c4a90ac951fe1c1947d8dde1f6aa3dc60728f3132ca3bc8ad11ad51d62c094738d821f32a38c6cb0ed651be1e4933092d71d744b5546d8f224d1aa35c5ad1b3951a69b987cca8cf03cc06954658b121592a31c4ad0b161592a30d167036a453aa2fc24f26d151561328674a85b4f2498e5429806605029fdc5c31b394f0608a8140a6ff1d4c3e3536f8eae14bc3d053378fde213416753338d8216049d244b18a3a146c2588140a14712b42b2496b8afe1f22499c7670ce9249e1dc8606924314b43d0491f8c3e0974108491981e2034a48bd2af0c524be2488c3a507e1243e2df8d9c921b4c6446e490b8a561e82482c76328511f9637187e48c9700ec32549018ec64cca2aec05528a913d62ae84f491ff03a49fd48f78efe4f0247ac36f266d23c639f942c91df1f0c4b543858f820e12474c5f521450a8e02c82a291cb015c9b748db86d64dfa303c5f30c0d049e01e81268c5b17d4316420b807e082a103c03f040d082601f8208840b00fc10243bd80820ef21ddc04107750efe02083be816f00ec05b40b3807602ca05ac03b016902e601d80b88273013c09c40c9809a0322111c051044508860288220825700f409543c180820f02106c03f041908960288224825300f409443e180a60f821f1c05307c50f7e02983de87cb014c1f2462f8bea18ba453c927114d234649388d08fef24cc3fb41ef926607ba466c93311b521664998858910723dc441483191ee20c2414c8f710511ffe47b87fe914323dc472484b91ee212a446c8f71141222e47b888c8033243c00c4881921e2202417c90f105d2046487881090f7243c445485790f6215a41dc87b10750e8e46683a2915b23344564899919a2262473c90111e1234e48088fe9193246448b48539232214a454c919115121e648c88d2882321e420848c790f2231a442c8791109228e43c88e8912721e4451489190f222423c2c8c90f0921fe46488e6909b23244264833919220ca415c8c9105521f6490887e8fbf247c3ef482d923e20b23c2c9110f091cbe486872e9047242c39747f7920a1cba348c8f50d211fd647786908823224c20843a390fa0e8a0f7c82303dd01de3fb80768fdf1fd403b47ed8fde01da3f0c7ed00ed00663f08018a7231b442fa93908c1317cc304460b8be6182a306c5f30c19511e02d9446a8870154a21537b80ae4deaa10c7c128411f5e3e087d6a77f01549df526f8bfa49ba99fc6c9267d232e3e088caa7671f049d94d3d8f8234f29afc05726bd4e762fd939ca6db01149b6536580b64d929d4c05727514d863e19360a4b7096c92d53478f824d1a11ac059046908de02c82368473016411c423d80b208f21f8c05b07e10fae02d83ea87d3016c1f443ef80b60fba3ecc7c10fb11f6e3e087da8fab1f043ea47dd8f821f72986c7c1261908ee02c823a8ad31f0c2b445678f86159a2b6c7c30ad915963e185648ad71f0c2b541f98c0207e21d6c5ff0759035602a80d48c8317f4320414380ae050a0a2c0570289052602b8148828f015c0a340d380aa034a066c0550199033e02a80ce817f010c05f4131808a04c20a0c057028118762fd861c8c4317ec310463f8bfa18fa31ec5fd0c7918ee2fe863a8423011c1084219808e086210ac0470429085e0238216879b01241e643cb80920f2a1e8c04907a10f3e02483ce87a701241e9461f8bf6187a311c5fb0c45512602a9448a77b1f0c9de486d808e21b230dc6c70c354f163e193c4a73701649cd531580924c52a2ec3dd25f91f7e3ef8018a8b71da42a85459a2d60a82a2bd251245e06b48c25455819a0294053c0a70d5d48ae915924b035a45f2a29d1a1035a48f2a28c21f0c9a4acaa27d2c9258a1e7c95c43ed87da17fc1d5874ea89b1d3c08f944b8d4e512a4a5c1590082252aa25c6a5015a4e32a24c0f32885511e1d483eaa88b1cd439e87b4a887029c067544180aa0164159543f8ece19ac3da543d8d7e080c141543b80b614721aac7690a96) (ReplayFast.packedGroup 6 0x2c56029919700a245f492d91a10a32059c0a28553021a4c543d88767228246448c48213157f45cc4e1c2f10c0a27f228cc05122fa014c8cb8fb51f66270c0b385130aa614640a280332bb618e41f8451980ae0c9c19083190f6e18d41f645178a2e14643a749c380a245f402991971f6a3ecc4e185170a321d3caed832103ee2afc11c808b2cb52afe02991971f663ed428c95db0a2e4674028917d0c6a5974a6b91a1157e1e7c8c481652cb52afe5da85c3157d270e8ce805122fa014c8cb8b150c6a18e4b2e91a12cc20c8c18c8233231e4f648c4879f13860df45da56619f663ed4ac8d5db02912c568ce805122fa014c8cb8fb51f6624448c896612b224d4492d91730c4246843028ae5162a14ac5bf5591864e0c843a783ab07e14d6604583f126b20eac1939590acc3598c92d966102ca1ef2b31c32706321ee2b30c14524b600c43de965f84b208e2b2ec6350c721ed2b2dd35f2b2205029b6c16126d907c60f8821098fb1d7c3ad8c7cacb3085410982610c79595e31182612661595623e84771929594e36583c50c4557ee3aa95faaca303dc07f8454ac9f10542c48568ac9b17b40f281e72c974d1404686710f79584e1dc9612ac93050428e56478efa1f4ab22c4150ac91c669ee87178e321a4c38b56438bea23dab20d3730ac158fe3e6963d9b621e82b1dc2e10f061fdab1cd6210df952be36a85f50c9a52bab1bc165028d58d64668922ac6724ac46986fcac6312b428d4fa58fe23e92b17c6530f4158b61d78606ac57199c72b53298ed64ca2b14c2370655589e07182c901664f9442355f7abee1e82b12c7d30d120d7a25ec85311924fdc17b84bd0f49588e3d19621919223f2b0fc7950c75587633186e50e1d586e3738d3cac33239c41156178a821ee2b0ad4d907960e9428d56138c0e10d4b08c89911ad583e1308218ac1b09bc1af560b8c860aec37f56098792186ab03c64328e1581620a84190799580e46888faac0316641e495ff89da13ccafec4a70aa957ee3298606abf31d4c3af8c7eabef234448a55f58d96114422c933101f219bc04655f38ebe1f1aaf8c629261157be1e484f2abdb12b470a47cf8afe1f3aaf5d3231e65578eaf1816702864dec288831f2bc157a618f937aabcb5794af48c250aea30b2af4c5710afe3122af3c67100f20232af2cc27187e15e462955e3822e0464af0c7ad0f521d3aaefc2f104091eae0b287b30f621eac31e83192bbb0514aedc119022e1d3aaecc275045e575e37682b0ab2f059cacb55d58d261a8422a55118cea544433d445b88b61a6422955d3824e0d0cae8c8691029573e00480b4ab9b059412c831906b5572e070803b009e04143f955c98d361ab422b55c78e121c1435755c58f6656b4ae1c6c70ced57062ee87149037224440d55bf8dd61f72165c7ef109a0b2aadec3bb110a200aaddc67901161552983c0870aa9245e48b9306ab73112c24e55b781f2126aa2dd45b0f6d520e20a9482ab6b1cc439f84eeab671a4c3508456a4ff1a84349819d24fd56c6044849aab5f19141de55ad8f6619e2abdc6b52af556ae1fc87f0ab530bf409b95512435569e3cb86ed046618f2198c05902c20434046822902810ca619887410651569613387b30cf5135e26b84e30e9d568e014808cab432384411557781da55daacfc617079d567608d874eab370414094482b8c2e19ea03ac07300de01d4102882b102a2004accc127001e02caacbc5130285565627b8550ab270c6c189874eab230c843a7558f90562002413c8270ffa02caac6c1070251562e4078128ab1320ac40a558781220322ac2c09b01da033aac1c74b0e7a0cba9e6d58111ce21cc49c93ccab031c8c395957f8fa64c86990835eaafb097410a557ba7121f3212fc25f042955e63c6832aaaef026c05f5575aaea3aac2ba8e9eaaeb15fc2bc8f04aae712b428f557191921e8a796cf2d0a523ae2ab7d159263955b63bb87751b6955ae3fb8912aad31f14303556781ba036c927556581d2037c8ad44878482121aab1d0c120d618a486c5561898a04a2aafc317028d5576361875d0f8d556e6d887c8a71f1de49d0938f11d155660f58204aaaf166427755558092010c22a486f90de1f2aaa9c86f0f9155460b18146aa9f03bc0694819824e203c40c554d837e457aaa5c85305ed55262388e0caa8f1d4c3e455458eba525aaa1c6bd2a3955063ff8812aa7f102c21d553d9abe3cac1018c4eaa7708cc1995539822a050aa9bc2e1061d54d61369506a62709c4989553384061d8c30443858f261bbc1c255318ee64fdaa97c2e9046d54b61b88271265554ae1a89434aa5305dc1b2552784060bd2606c6c1181954963b483510f71548e35d86c318b154863c3951f8a8e1ed2a8ec3b90c19546e063840905421fa434855198f2a1d3aa66c7672999545e3af9496aa2b1e1c3ec5513813600daa88c7890c813bc63c087831de1543e0b08140981b1b0c606550d8f024f4e10f80d127a60c32a85c5f50f024fda226c44d0d5d542613793ceaa0f031c371829eaa0b1fdc491550385ce4f0aa80c08b0aad53fe3a99474a9fb0b9c1b054fb82ce051aa7cc259047553de27784ed29eb1dac1e654f3894e13ba1e1c3c309d5212642482cea9e3021c24e54ef8f221f72a76c75d0f9153ae0b18140a9d3021c2ab54e78d960f3aa72c26f05c6)))) (q (q (ReplayFast.packedGroup 6 0x1924b5d56c589220f32b61cdb10f4d562e07980ce903704e440d83e28a6b14d4ac588b2ad83185c33b4b15962a14cab5fc1710f660d6a31ac63507d55af61d283caad77039421680b4ad73024c05a56b784ce0232b5ac58f2d6712a42b556b18cd61b1c38856afabb6050ab56c17126b95aae40e81d8ad5304340a156a784c24d5ab52c7930fb15a8e2548566ad43178c2aa569f80a656aab4ec01d004a0232b4dc1f505d95a6600d8023011956669f29598aba357440955697802e003c21895bd01695a5621880b48c63424446e8630ad27014c1cf94b0ad23099c33b40a182aa563204fc09f01421abab47c03d03b2207440f880f2d1b1fc4005812883e309540f8558f8116050c0a385550f1a576a3f9c03d0fe5504e0b395389f33129c292488987e60e7c1ef83bb10fa222276acf991daa504c2bf85811bf13e667cc8ed4888303e422080a1017d02de05b958f2ab15a2e08382f1024d5a26043849b0d92125ab43c0510fde21a41a156859066088a7f4c1291fd214cab41c11526f55a0612081eb0411222e253853d0ed213c2003c88b2776001c1ef567f8936125cb3ec6c908b159ee2828ff491a3182446888dcacf3028c9c6567780ae0164ac1567581b63ea2b35cfbb02b240ba85cc64d1d6938de3148d269ad7191471b4d678bf617f46b38d6b0c9a35a285bd0b721720fec8674fdfacd63f7c829567382ba05547e6566581da5992b38c093016559be2fd86012af959b60b584e10aad35e66bc8d72acd70934123903ea16f100c1ff90b6acd303840748f7cab33203cacc566780a201347cb566581360332b31d661210a090c837566184a2091c82c565d8e1a5292b2cc10712955736473887306c93b0614a8fae9d733ae43228ec0ab97380c6ff86471bf935e63228d7884bf17ec300825eab7356e479486531e6556e6323864d1e55528699d884e9ffb400c7fe82f11f7140963029024a8f7014c0278fe6a7bf039c99b5367a03e175484d53598e7a1d242fe85ff07d614829a8d0e921ba1e7c85045d39f6a40cc2e9902e9f6b3ed42ec85d721ad3ed686685d5219536763478560976b17ec3008b7f84c2085257bc6bd077251ea572d0bb098e437255fd025098e40ba26ec5fb0bfe13741e74a09a1ba434c2ec903a93fb11141e649e7860e3f622e9c5d3205914660228518938719144bad0531fa20bc484e488585e241421e0c077110a0f024a1c0f9088e1272451c5fb0bfa01fc33a48a181f256e2435d4a105911ebe07c84968f57170c72a463982aa091cae546378ec6181417a46258fa2502c9ef4539a03e40541788fba8a33043c04e938c8a2f17ec2fe84e9811619d21f6c70d077f03fc24d432782fe05f401b43218da61dc43e9405d809e01748a74061a6ce14ca02fc6930d360ad202ecfb51f66014c028919722fa0c9c31a86370c7213a402e87b50f6e144c3d5405d9f663ed4028917d00a6465c193863909d2576c31a83bf07da01748ce8943064208ac26b81f10c4101761f6860300a245f4ae691891f663ed40299197064e18e427495db0c6a4684312805d00c2017c3cf86611146228443588b70a3214e40a282fd06910fb6028917d2b9a46240299197064e18d48d0821322e60fb48ce879f14122dfc101897487db01448be821322e63ecc7da8053232e0c9c31c84e92bb618d48d083bf12860c843a784d709b20fb2274c053232e01448be83270c6a468431c83bf1f6a3ecc39c87690ed65734109918922e613a48ce84d709ce0fb68c889c322810c9e1df805122fa014c8cb80571f6a3ecc3d7832706420c648c483ed0a26145ca1a919d0ed6084c55f917309d246821f6d18900a245f40299197122246441f687690ed6084c8b98abf234213a4302919d13fa139c4f34abf84b619da1f6c053232e3ed41f647af80a245f402991971f6a3ecc3d78239006207dc55f851726b2051255fc053232e01448be87af047200c44a1919d26a245cc1df87690ed657348c484e90cee4682274c76b0ed259643cf9191141213a44f3c2f12281250e0b3851302891ebe028917d26a245cc029919701161ebc8ce851307e200cc0a247af80a245f412c918904b6468404585270f3e1ef450482f11b3a450229cc3bf096e0174030816302ce459c8ce85cf0a7114661df84b700a6465c02e806109ee144c29a919c877f01448be83bf0632462428c8053232e4db48a087af233a059c2898553262a1d9c3d6919104262afc8d047afa6da4504028917d077e0c648c485191286131c3d79190928701448be89e705e245cc10986150ece46843cf8af68f5f4db48a0851900a61ebc8cb43bf8a32014c8cb8ae50a2646749b69141077e46443d7d315074a496c3098bb523410efe9b6914100a6465c5728513233a13dc28c805122fa131c4a189e72cba0efc301821322e6181417891a123121ebcae6565d80ae173c2e691672336058c07e808d26ba09548c482f122e5596e07e8496acb31e7c3028b7ea4b70e941e743bf801a01740308533077e2c5644188b695cb2c548ce8053232e01448be925b23422b940a2816102ca45048c487bd0f3e2bdc26394c923212b9628c8053232e00cc018810d07e245045728bb58a3201448be95cd23121e7c57b8a09098e0bc48c891730c320f3a572c053232e01448be86370e624c543b39659232245cc263860515c9) (q (ReplayFast.packedGroup 6 0x20bc11158078dc6239a1aec8bb0d6a15e4be0840d06ba5bb2c02c7832685600e3d084bb2bf5600602c805b0c814fd63bb93f4afff12f4bfec9290f915f0625197c0897b1ddc17084bcaff71b4432687730c5d5fe63c89630a1330b8484c57f7820e049abfac03d00821342bf9c64d0ee61e8abf8c6cb0c3d5f2e2fa97caa7db00cc01a93ecafdf09dc13a8036afdb11ccb7b5477a8ee1832bd4c7610d6e5ea449346f587721d842f9840b0aee1adc864889711ce249c37a8434afd75844a9f50998eae214c46484bd05ee1e942629098afd317d436d88e6afcf21dc1b157e5895a1d3abf1c6db11d554fe2bb953eafc300d41e29778afbf0bac01b490b8eae242abeec5610d1e0d8abcbc7572f2d5f6e36a97d0afb30f3c22d57d784660caabbad7752b4d5f5618a82b492171dd448557d3811619eabe8c4730df9580eb0186fcae635cc4bd657cfaaee06a2be6c8710ac21a2c9fb57cb8efe4fdabe4c21b066a0caa3fac8790fe922fe25186d704e21adcbd688bf0e461cacbe157c78dd61e3c31e57c5821e04c2be1c8bd11864fdc9ea868d06cd12f63ab84bcaf5b15dcbd657c1881a158245fc577081622fabdfd3d90ce55ef6375863caf77086c31e57b988461c0abdbc03303015ed608e8180a6b71b249ad57b3881210eabd8c0f7017d22fe45f97aca3e71b144735161a2c207348f9515d822a5b728a3d14723de07348ae5147836e06ec8a35139a346073489c57afa1d6073487f53af8daa4ebaa56c21f29593d6e3298f5aaf5b128c2058560af570c3c42c8912af53580c37f57a78fee233abd2c6930d421142bd1c6d70dfd5e8633287890c795e7e1e59778af3b162c9b0579b8ece1994a6697998c3a18841d286cb07955e5e3ba852b0f495e560b58130af27194cbc2579180b60f9c01b578f84b208dabc6c6451ebd5e2e46688f8af13059c0a157878466575aa9dc7972a755e163268f4aaf07128c2b057819e4a3a3c2d88efeaeff0ac49df82b8a4bf497c9bd8524aefb595c33c9330a95b1dcc368864d0c5e52b43d1577b894642429ced39d0cf21872a57c757295d5de6311965704215dde47588f8aeeb099c33d5773861a0a7442fc84310bd5dc6119974f06660cac01981650285582e37682b12c1618f2bb7c6430dfd5db61738177094a4564a7e576b84ea08b40fc576985761c5abb3c6bb0eb61822bb2c58b2ec75d7419385670ad212d4bb0c41b006d5d7e11881f8aebb12cc20c8564aeb717f4575938caeb3123c04657578f8e4f249e755cd84e21b74ae6575584da50f2ba9c6ed2b4e08cc32193c6aea3534ca13c9230d12509aba7c3e9261d5d363b186532e815d2e2569464ae931a4c39887dcae871af435f8c04ac47588c37f48d18d6619144689742ae8f09b415f9327287a5d1641d892ea9a7534c3e9542da85a57caba1c64501a15836171960ca173194c85c574186721ddc3d1551b8dc6546a318c5f50c615a3e0aa968eabeb1d9cafa54878d6a521ab9dc6b52e75568e02495a2962b0ff458a453582b214d2b49c3f32d2502de12080b6800f014c00355d382ae574ab00c76b2c014cd63be9334ae47057cb915715880a5c52b64c2472d91560634295808663011419856478da6591aadfc7912b7d5c3e0ab970e9717015c5c5568b82ae5a2ab94c1550251577e12595deab5b099cad655258f1a54920f7c5f903dd0e8e2fb83a291ef1b6c47b56c182ce5ca2b54c2612d815a860b796a082c30584b54482b84c220aab5fc2672d7d5cfe2f1965aaab30904aac55fb8d6657eab9ec1690261590e36d9642abd3045caf4561d8d8e5872ac3c0d92b0d559e06f9566aacb03acab2555f82ca557a606c6b5181951be3b3946eaa471ad4a9154938ed6524a474c77911d10a8e12b82a280bb013402e473b8d2e1cea99ac36f266a4f42a43d4872c8d5ceea6996469fd305647f45739a7aa24bc3e457378f0e4ecab9ac4150b2215a2b99cc270d863ac2b98c87706c95cbe33e86832afd5cb633587671cad5cae3cb8640a7c7098c9f157298a2a0512b93c3cb2d9a0f3ab92c76b0c415c8e3cf8348ae431e5431f571f809e054c3f8571d8ece1872b8dc059006e08c40a0571981e6522ab8bc5410a39568e24684932b460f2aab0c10702b25582b8ac2532e27057c3f8400d808222043f8800d07755c4607893fa859f1bcc167570f85e204aa3fdc7fb03b123163ff88c4ae1b1bcc24c54c5a98a19cab85c029079d5c2630b960eae0f1e2c292570584ca4f5ab81c0ab01521abaacec76b2b395c0607e849cadff03cc24b56fd8d921abab7dc6c1081615ec21a4b8b82c62e2a58acb1507755be63c887d6adef102421a56f5a70e1c0ab79c7370e7e1ee2478c51d0f1623c428d56f18bfe17f43a4873d07d6146a15bc2b71cc216e476e42b78b7e16d473542af856e1a8c15756ef8dae0a7ab76c5f50da223aab75c6652b4d5ba633387bca9cf539c22b445388a6115c365925aadcf17fc2fd83ceadcb03bca4556e188ee5b82b71c73906595b86063919aa95f1dfc29594aeadbf1ad4af9559b829a566ab6ec165062e0502b6dd3bb116e14dab6cc0e91f495b5e9f296b8ab3b1b1c30e411d823a5672b6ac42f2da30244b6856d38ce64ca63659328ad930a6cb6456d181b202d2b67c12d0aad5b36365861cad971bcc24a56c98c520892b63c09301ca) (ReplayFast.packedGroup 6 0xdb41ba8dcc84eb09d4b0550ab8c9a55aa49cc8db280a034247ac6df29a5148ec5e852311ea623247bc6c7313123d666c85231b961ddc47b8f45215e314c6e58e750dbe1f4c47a89388a4762fc291879b096e60e2291c8f7317e42ac29198b7189e3154b2386b5126a1f8cc4145238eee1d5c85885230dca62dcc648583318d148ec5b84ad0a46160cc6150abb17e3364c6048f7b17e33643ab93d9307a42acc658f371dce55b4250909111ba232c79e864d11ee39d2c65c79b096e60f4c1cc54f25c262dcc1c48f5895a09bc47a81751c2a39d48f98e28b1933154c63947312464c443e986df182d631e25687c318aa302c60b8e1526b61b7c0ba826b11e9631610f951a8a473154626852331871f0c62a896512c6313460586d92742385449a817502fe05f498f88f511b64e341358bc90dd24d6abfcc92b1252238446497f927b23712bfcccd90eae1934368890b0c5a1e846d683d50a4e5fe2855c79b096e153c2fa90ab0a563b82c5ed8bd30e962363cd84b71dce153cc4658bdb17e62dcc618777317a30fac61d8bf19b2372cc60d8b717f162fe1738cd905c634126cecd9d06cd62f625187570af24d0ac5dd3e5017162e6c5b8c3eb0071d5c3299802b16f09bcaae93c906bd57de32995f72bf547ce20491f2a7074e0c15058b584b608eac59c21f2ff562c60ba94c6af870db417381772f8562be326862caad71d5c250956ab15b0dc498e58ab8bfa19cc874516d8d660afca99916d287962a617182fab14f0df43e954a185c609bc101836529420beac52c3752c195da62379768a76b0b549da58a385c61dc4abfc3730dc209c4abf54018eae128429587f72801628635c86b71815627e1b2989da676233ac4dd4ef0d42428ac4cc6630e21625e371840911d562561019424b103617caa25871869e076c1ce5807881a601a66cd87119b26172c38d87119b262541b4837f0ee21d5cba88c7b0dc21f4c49a87e3310162566b2837f19c261f43618c54ac8b1644b2258938d8e4cc2c48c22d0655623e3ab85c12ea23512c46c52b25c10eb61e283acaec35d74bb08564b11705fc20d856cb0e361c43ab87712ea2170c69258718eae61c466c8d650f92248c62a933b31130b8c137960d310f07241b257e38bea5f8ac38ccd90f3612dcc38854f1dd23594171988712526222c43c7750a5612843ab88c92f964fdc4858f392156190c1b895a719c161c666c85831c56621cc3884ad1c2a05d46b282e306ca4f544979889a64e3152c43c26f18a962163239532921309bc3618908b0e33364c22575186ea0b8cb9797512be53ca63298f2899b30e0466c4ed3882a428a66cc7931da656fc3eb8cd927b261c266cd3d919b161ee6a2987d197d33663c987d7070a61fc35a9883125624a449188e111a61e6c25b854f0eae61ecc1b84a10a561dd417193f72a6242ac1b88cd8b10757ccc40d55d17c161ee72a8c331dc21b5413787730c9a5bb437e845d0c595fbe46487570ee61934a9884b90f4156fe25694ef0d42615a94ac2e32a0a57ca769c381252a4f64c3798712b7e1ad476982e31aa234942d88d449da71d5c76984a30af21f3449495312fde3b82c38cf3d1cea3b9ca578f36afdf16c473755bf9abe0b8cadf4ed3987e3b4c782955d303e24a2adfcf07094656faae6d33b2a5156fe3ab8c4f1e665574a988928a52b0e14c38986f0f2656fc3ab95cd30fe1ad4c3d85790f9a6204491833506565fbc16f9294b1031ad43ab87cd12522324bf98f050b7239ba94ad33b04e24a52c3dccc930fa3542c38d86f070a086c9ec87572b9a61c42bc987f0d6a1f34495892311c24cecc3d587f989e357c66d86c330fb0dc4a1655cd9e16314c6b18f3d1cea337c79b82e30d7205dc20685f52b9961c661f98711aa258d4993587bb0f65fec9898cd8b0f74c4c66d587984de0dc4c3bc2bf2a0d61d678598738b7239d2c38cf072ff63c12c37c79307021f5a989c371262561b67148e7508e63cf2c31d8631a2d61ae3ab887127aa232449797971dce61a62c19472afbf0ba4bef5867a1461a8469e58658d426152c31cd5f08e63492c30c26f2ead617e9e493dab0bb3d14c2dc5c31ce961662e18de8b0af15940ca856cb0ab12b42b65853897a21c2c28d1df260a131c979584f8dc21f4ac26d311064149be3cb926e8f5717043d5584b8da61ad4a69493790e224dac24d5810e5e4fdc9ea8937926e5892ac0c68d2b01611e248935cb08b61142e185bb1cc5611678685b91ced5ce6b9c931caaa7554c3e958438e6e1492c20c51f0a3a12bc1f5583f882a1644851583d8f221f62c1dd267233a06cc90d58398a5630cac1bcd450b7e3492c1ac52b1a895fbe66485b9194d12d620a85911c2a4f1425984b52fde1abaaaac04900860204b3f9554b0675f4c2ab58318dd618eaab5c7752ad6242a479c8f32ded60be02480470c4560b63c8851ab057105422b58298bea1b6c20688e6b04f198cad355318bea54c2c12c857125d608e29384cab0430f3c22c580585ce1d74c02581f8eba607271cc75d1c2638e4c0ec4a12f95606e346872b06bd60162509804b03311bc2f35817805a5dae174976b045a07cc350977eb02b14049fb560b845e582ac09c043008a06a2bc1c5792f0560463b39778a4231914908580f87725bdac06c7890c75602e39c87410f75602620488e68447))) (q (ReplayFast.packedGroup 6 0x390c9fa8d1eb21b130c8e8590b810e125a479c40911e5642623896f6b20f15f472158ff8b5a3a42bf7c8d31f61588635986532c5e58847d85731810e1262b1cc6d10c9a58e29c1c6b5298d3ec636a84770df9310e36886fc91fb09bcb9844b98972586c25c8fb10f220b9cc7f856f270615fc1ae81e329ae1f543ec85eb0d9e0da423798b7188a1ad447e8c42a70712e47d8938291fb1934bf788fd0df94e0e3c8946d0fb234f4a6b83690d9e4e0ac7fc4b91f621e443ab82e7268e535c69e87d90d9e0da49c198b731fe1ad43e6892b11c2310cc598bc6b1ff0b9cc5b8c44a7073c7c78c8e6919a6031cc598271043e4e0a7d8c4a30eae1ddc7d8952d8af258627d8c79131fe15bc2b8835d03c64d1c2f594672a5a3ec481c552d89461d5c3bb82e727ee21c42dc952d195958e6b1c936eaf871934c5c555b9ab24fd63bb83392ab61e9225cc4fd09725f0c79384fd27e95f0ec838fed0eee1d5c25197c2b20f13f4c7f85790aee390c0f198a0b1ff128cc7dc7570eee58629fad8fb321112e627e93f509723c9c79086b50eae1a34bab44b989fa4fd479387570eee0b9cc7f990b0972642449488c9320d642e3ab87f712466426aae8c4ab20f1e9419c8d58b1ff13f49fa8f271e421ad43ab87cd31f7248c99d950918954fd63ab877709464fd47f697c38ae258661b68d9ca7eb128c3ab84fd0eee0b9c9fa856f0b2e63ec9fa859709461d5c27e87771c8605dcbe197aca50b0b9c94253f589fa63fcb0c84a30eae0db49fa561989461d5c27e877705ce3d8c636826f0d723a4436a840d21c65862c82d33b06c9640e48a87a532030ce46c158ff8af263e2c7dd8fb31fb1f34a3986b51c7963ee494892327ee22ec34581772f0563e62dc8e90b1ef05c42a958f584e20d7a9d7c6b7275d63ce1d283cc9d2f14b474b58f1a5b24b542eb9254b1df1b4c37e58ed8d6e3042c75c5750b023022b16c6432c59176e0d585dab1d3163cb5158e780a2013c18858e5857e339a9cac76b272a13bac71c3f91f4960263609808b1c30f3427958df8d421162c6ec75505ce0ce4101960d31b7632443857418eb25d022afc7290abe636613786b911cd58be3aa962e9bd711dc23e8deab1af11f468755c5826e30eaad4c2672b893fa62ca8fe8a66b0ebc2794937a63e56a227ec5af126e13f499a58cb891a632ac6ac51f0f2a4d92ab6d36509e13fa629d85e8926f1ddc3a9988c89fb1d643bb836f05ce612449b88c910ba214cab683392e820bdc3d2830f020a101427e8fe8aadb1d5cab698d5266b2fac13793350dbe34b2c68c26f31a163563bb988cb18b1b84c62588d85ce0dbcb9787c7311a623ac69d8c702e217a2c68c6d32669633e34c86a10e2163363ca86ed0c79632e36493b4b18f154c2f458c58dbe32b2c61c48d0e2d63062e18e68b17317d4ad080d0b143165cc0cc48d0bd5588e2e18e64aa6b1e8437e8527303150de15f9534a72702ec20b8456878b1b2c9c983c5006d33663bb833905c2588a1e2c3c508a10d7666c8fed06ba62841c18c891b960da45fc94371a09628666c8fed1b9a170c6cc5537867254dac32d8651a79614e19c84bd0d0619fcc2993ceb11f5cbca69588d92461a2499d93d0b0ff09c4bde587ba4aa06cc8c45873a6764c72b0fc6ed2c3d61ae0d5924aaf9b0094c464d9d85ce05dcbe197cd1b395ef6bb9835eaf575424bb9d3c90f9923de37288f69fdb3fb4c398fed09460d741b487570af24fd27d8c1bb1f613fb6173835d1fda0da4c5c8f0aac475eacbcb55a982ea236aa56c6a10565426610d830c9fdb4264c3f8fed295a1e6c25b854f19b2314c773852b026e61ec7148d6306ba0da419c986b2c1952b61ae8383095a591479e98a10f220b9c3bb835d06d21d5c6298cdf04de0afc36b8d63067252b4b1197731e6e190c10d97bc9fdb0d741c190990eee33643ab879b096e1b9c66f8d3d0a9e3b9c250852b026e56a49338fed036248e2c3fd09930b912f63ab83392be65d5c494868d0979600e35a87570f9a5414495892921922324c015099a1321ddc1ae83690eae623cc60838330fe1ad43e3892326764f3ca8482711791623eb9d97511abd5cee369973a9fdb0b9c0ba93a911b63fb48ac57bb8dd61e3cbdd587ba43660d69d49734a1330d741c483690eae6314c4787d10706631c3e4892921321644c6186c1300a61ea84cc79b096e153c98290993069623e1ae8369311e6302c64c85305e9623e3bb988eb18b0da4c62961b318163162e198c4aaab1b24aaa58c78b0615bc1ae83690f3612dcc61841531820e0c851854f318a0b9cc5b8bc9186614ac09b80c7243623948ce58c1b1823152c62d8c1182d630e60598c185ce62dac5fd7910c8142663bb8339213162f635a87ccb133126cad9588d80fa04c2c41c3770bea6312bfcc08705b954162f9950529bd591e1409132ac1701240218458aa97552c494556d86720dbc1738771126e560425e4dc584de4cd2291c21f10e22174186435d99b21d5c291956d2c16591c6e58db90af2232c6e386b50f9a248c9ec8dc506ba3662b23c36d0a4555b666c956d2c160db46e58dad0eea232c6e3964719b25fe2855c5f52155582eab68cd92c1660e66d68dcd0b7a3662b23d55d17f1582eab6836f1e8a3ba41b7960b2aba3152b05c36f12522324bcb83391ac955b6c1e8cd9215f) (q (ReplayFast.packedGroup 6 0x631c68c8c710116052cc0f90ab31720dac13886dd043e08ec420864f0ca262dc14e93df24950d9e250856f096e0b9c17e94d728fe17a4c638d751902022c0b397cb06d609c410f823b10e20d9cc3591fe899b360c2c18d1e89770cf419d83bd09763fb42be857f1c2112ee1de833b067a12ecc2983bd06760cf425d83390ade12dc3cd82fd099a078ca6b947f31a6631c7798cc50116087c11d92a4899b13f41de8f008977344c2c18d4c867b0cf47f685a9067a12ea25ed797122a424484f98f721b50cf626684a10eae1ddc173833d0a1e0cf426684bd05ce17dcb27964502ea535ca3f873f0fb20da4c5b85f90bea16fc69345f989421d5c3bb82e70e5e4f5446d8bbe8bef0cec19e8579099a16fc691433d899a0cf43f384cd897a0cec1de8757099a15e4c29877705ce350c0f194d728fe5194c508d4718ee127cbe18d48899b0cec2b783bd0eae12dc3bb879b05ce353419c81e30bd2149c3d28915099a5dec8488edb093e5912266d8f7213d12f625e84a10eae1ddc17385f9099a143e19c9797122a1f8c848867f2be5133625e84fd0b7e34ba25ec3bd09fa353cc298f0089770cec7f6857f0a5e0ef43ab877705ce35341b683390f4a2454489931f10b25834ae2830e867b0db409b8cd886770cec25084bd09460ef46a1833d093e12ec3ab84b70eee1e6c17e84cd1fda153c29793050b22344cc34892912462174464933b26de143c6a482e729ae51fc4658d4718ee0da410f88db03860c42287c64d29ae351a266c58b28fe15942b3841b01aa4ea48cf81cd243912f619e833b0e521d5c19c97fe867b0cf47f683bd067612842d68e5e867b0cec25084a3077a12dc3cd81e31db635342c5833931a64b6219dc3bd0eae12dc3bb879b099a12f42fb867f0f9a24a445488af11925fd426587a50f420ffc19e833b10fe143c86d90e30a9e177c2ee85c50cbd21fe3ab87770cfe1f3449488c90f4a0cec19e87a107fe17d425d83bd096e1e6c86d90e30a9e177c2ee85c529ae40e48688b1b2db117de3ab84cd0eee0b9c2fb465fa0725b6486844bd8eae13341738777077a14ac297835d0bee19fc2fa90e30b1612f419c96191a8512f63ab87cd1252232442e84bb0eee0b9c3d18643097a1bac3c793d90c7a0da484c44bd877a12f46a345f7a7ee5ff2266c3bd0eae12dc3cd84cd0bee12ec3ab877705ce21fc32f909090ff13341de87570eee24543d283391a9a1f9e2df8d2c8cbf17d4871858b29ae586478c45f79fda153c2d4877705ce353419c87a5122a436c84844cd877a1d5c3bb85270a5e14ac1ae81e30bd2162c1b68d9d1db512ee27e83bd099a12843f387571e0240c425085f71e021d5c293852f097658e41ae8e1303c6162cc3486c10bde24ac730846f112e5bda2edc8ab087513363f386f30eae1ddc17385db2a0a538c9fa94010d1a17d433f87cd1252248c45488c92676133426587a50f420ffc19d865f10fe0cf440a8127020e3b72a00c7772802176c3ab82e729c64fdc4949473321d538e3ab877705ce176ca0083bd09fa14ac70998691252248c9fb8ff1a676538a2edc3bd096e1e6caad852b0bb6153c86d8ff0aab713f478054018fce58e4aad85a9077a12dc3bb879b05ce0d74246859703c64c1498090e324d2154c074956b280205540b8816703b2100c01e92d9243a207c19d804f0fe1556e27e83bd0fce556cb1cc5270a5e0d74441c48d0b2e51aa3f3c4fd077a220c25087e71fda14bcaadc7571e0240c69fa8d4e91071e6c1de84b70fce153c7f687570eee0b9c81893f72ffa220a818c52f21b5220e173877709fa1f9c7f6852f0eae4244c8147e7877a1d5c27e87e7206263f449489232676220c3ab877705ce538c9fb450f80a6013c28754e38d1a4f3a818c3bd09fa176c2508f008bb7176c2c583bd09fa3c048718ff18eae13f43bb82e721222454c8097969dbb0db41b347e783c6176c2c583bd0eae13f417e98350bf21f9c441c4a11df61ad4bd58c3c8fcf1d5c3bb82e70f9224a449193f726761a348188ff105ce0db40d583668bf30ef427e8f0106da04dc66c8d828bb71d5c2ed84fd077a17dcc7d8edd0a56556a2fbc4a309423b722edc75709fa1ddc79384a32c3112e62cb90e288ff1b5474843bd8972538c1de856f30cd0ef6a71961b29c6535c3ab85db2c723fb429793f529c612e43bb82e70fce1ad4c0187cf125223249b787a50cba196c326833d0f224d1c256988b2c8a0db435a87cf12464cec494885d11520b9cc5b98e7179a09c436b88db02ea615406a8495080e23ac39485f70bf2133426597f5020e049c40688130fbe220c9dd8097077a11fc7d347e7ac723fb42ed87570a5e4fd43f35639a9c612e448ecd3d0d42518a3f3c5ad1a51176ea71961b0972538c3c893470eae1ddc69e94d70d42428c2c58fed0a5e646cc8e847d0d6e58e43bb82e71aea33b419c836b0f4a2454489891d263e21643f388db0bb60c3ac8ec4b9095a5914c8a591b8b5a3a22c8ac5ad1be5538ec8a875732363fb4297857f29c5646e25c99150ade1d5c27e974b03c617a429394e30b06614c68f591983764642c8ad91509720bf40f1858b24d24d842f49683036e4872c8bc3b9321164567f6852f0eae13f417394e327ea2fb41b698b6a9c713f43bb8d8318da0ce41b694e32c19644e36197aab223198c30f590f89fa) (ReplayFast.packedGroup 6 0x191c874594386e233caca0c5fb0bfa096c33a506f8bfa17fc06383dd07e23e8a760cec120dd64fe1bf839cb27753a424d516d84da45b2c97cd811ade191c6bb59278d361a8c38856a7a0be155aab8d57112515a8e923911105024942b23c35d0439585e93485d12601582e93493050bb24c02aa5d2c325220a048964231806a08c41f5550f8086011ca81d2972c8e4b1aa39d54b0f99514e29e87b4a65f5f7c99753db8ce202329e1d19b08d24bda92fc791095a3d0a8b5c07d2e6e15542ab8791094e3d0a89ec6eb0f1e6002890d45324d54476333980ca22f011cb5348c5898a02d446285849ec3445c890911d062a096411a4f4380ae016c2924f4195722adc01b4f3b8b82170c72d4f358e82497a78ec78b2c2d3c262c396a29def1e64174874e9dcb1e344774eaf821a543a743c6ad0d36582a3d2c57d0f49217e9e1885f054139cec2a86a129dd2d8e74385ad16c5389e0b2953896c73a1c10e8b630b723c7214ec6dd0539372613783731ac31b844984cdd8d86534a628c57b28e52d8e2c58b6296cb22f430a863c96c72d8c7b085c31d0d2d8e74398670b7e3bda496c36d2a050ece171875f2f7908767a0821d1dca16fc739421db25e3d0ca6b8f350bea647c7848c510b22389c360858f1d5e15bc6e4892d11322d945b184ad1a7a51b4b0d988b1ce6035435086cf19ba649c79d8495018e6154138931908e65fb40c9818f0312546c41f913d21e20ecc8b1821d2a0e05540718fa498a335840ba8dc918a24f6c9ea892f22d535866b0991f1e1264fc20a875f18a264ecb518eaeb27f3144c8f8f090ad612a47578dc91ac264f617198b6b2770b8c361826f1c4e37242c197bcb0c31b0cc30572b84625caac9cc7810a4564de05d8458b26b17cc35d939728451fae3f58364b2671ca438e87230e564d0a21ec60d10f224a4a114437887a1a0421b59318bfa17ec33b592f8fa24c8699086c318a164b648987c5124d4c867a183752641649686488aea6433d0cc928f43126209bc6284931926264b43909320b25b1f4c38d8930b2574f6411b59298d6a1f1ac93c4091ce5649636f8e72925b31447a0892d22d74c9c6b043a98c820ea41f4429d86d64a1410f916b0539648e35a942cb1b70b8c98e875f31b564861e384f284f709ec473591f8b7239cac8ec09d006d5f963e197e4b22f0dfc15882d3027a0d3c194572f8e5a1c7c344867d0fd60d7aa13d72f311e509c3e34dc99b920dd47a14dc99b920dc466e4dc986d21bbc1b6930d1b91411ea059046ae475c8c31e53c9a7920d92c87d3c931e9640e2ce85a51cd123ce2f988f28cb30edc32c860692431dd449057d18daa5f42c18c6bd118615f4c1859018b5a3a2ac7dd8fb08a163f6364848d0b1310542c48450b1f7069c22a58f78d7a230c1dc857d1d22235c44c9908b1cf167c74558c98676378ac5cc5ad1cd536c66d8937eb157191c47458a789fa365ac42c4fd1b7d61ae65e85bd19495f4632997d0b0d30a240718282b0bf13f46cf58538a5e0d72c1ac7370e62146a9dcc15b03b24ee41a15831ac22645a98bc26f262d58e63479638b00f09c4c03581f8aea15e475758058af215ec70148f387721af42be88f2a92b1234a4a580389460ee42bb84d0903304140a6881891e711c447957eb87725fac49357ff9052219a9e8c2e722b24f42bfec58b2fc3078c2f557d78a523bf2b77c26d057e5bbabe4c6452c855f0e07f8498af5705dc9b957978efa6232317c929119224ac47087730ea21ce4398862f2f921e8abbdc6e1314d5d7e2e18d9aae47098433d5373af5a4dcc48956358e721cc4beb555db0be5572269c03d0082134a327c7370e62193c3ea50b98d6a5fecb1a87cc9d8f1b5436b8cae9d6f3adc76386471d7d3ae685c8eb89ea319343228f50ae07151cb7bc7690f715b6604586750f795a1e1c09514ac9f19ac38b563984fe10eab0cc1b9233d57163c587baaab7526412782510f455556275819b09e1550eb8197b4aa6700ac0a1552d822a54860518180aa3b04bc276550588c24862a71c76b0792116cb2b9758a8cb15ec3e5540187025a929fad33d092d4f7e25485870ac94d6e1a8878d0f7146c62a385eea157129c29e851ea13f051c0a0878b2bb54266024805501e24f8a81cc7b10a221d3a818d2c52386131c95f4fed91860ee4bf549d7882a275a779d517040663244944eddaece1f14a6f4d9d875e048427943bd8d920ef26a3c1050fe5349e20588e69a331afcc424cd98bf662aa638c7612a392efe36597e096371f0c9ad49db84a65c8a4ebd33f2aa9249e3b0954292271d74c3448c38ec2249a45ec2e92ebd22be35f953291571da4a90487f807e5a1a42cc6bf2a66080c8d848418d921c42331c66328e11f9e3238f4e8f4b1af4c8b452385ce148c942472f8d261a6432fc7d50e7e1592328c3691195193e2c585f98d4215922fbc6c70cc61b94388870f05b6125a287c4a32a5913363c79830897b123422b845b08260f3a25dc36d30090ef6246871486cf22f446193f727aa1a341b2433d891a165cc5085e503ba154a19dc2e70eee0ef425d84bd06720cf419d83671fda15f42bf8d1c86cf0b9c3bb83bd097612f419c81e306cd12f629584a10eae12dc3cd84bc86cf12ec250833d067615bc1de8757096e13f43bb879b05ce0bf426683670b06276c4eb94d728fe))))) (q (q (q (ReplayFast.packedGroup 6 0x597e2fe86012cbd42d685a86052091667e8388629218d2afe55f8fbab33343a485d860520a9663e8129036973b17ec2fe8b9d29496526b2c9000acbb3d3cca48d7c973b2e74b2e998e973b66343d985fd057a1804133823932b6667cccc82bd0bfa015c52b8b9d13a24d6410f8b3520d63f742829062b33366341ac99990d3a1a5438a84932bcd667e34e85fd057a180413382390d4e66761c482b085af1a74353869505ae0acc0798714b3330e24ccc599bb3263152cccc69d33321a9c2fe82bd0c02099c11c8395056159762fd85fd2cb966662fe82bd0c02099c11c8389176a6674ccd999f3332668c85859998bf633a4ccc9054b34717ec2fe94a50e1a66861499088b33f17f415e860104ce08e4838599d857a17f479c8ce11b9a087c1b5905cb33766343d9839714116666641820317a9665e6c88e0706763902ccac83b0511664e457989d2c1966464bd897f27b5656613299308f9f17ec2fe995918b90af615e87cf04ce0d44c98598f8d3a1a541ca87148f9f0af43e793f38d3a1a549f9598d8bf617f4b48598b8d3a1a5438a4ae595ca3f4acbfcf6f20360a0480a4db19b621e8acb8c295202d560e7eb8f8f03663fea9bcc089326125d6b3b873d0e9625d215ed6770f9e1cf43a582bd26f20e344bac32d0656058c4ba53798e7a1d2c7d08393065525d634e85fb0d2a17f438a871101fa096caf38676857b560ccbf82bd12ea1f3ccb89677073a0da41bf875f0d8617c42fd82e304de5834bde88730ade43244578b8919d2655c78b98071cfd25d615e997f26f2560c2fd8f5512ea22bc80a88cf2676270a15ecd8332fe4de415e5989a10641441408f80b30b41d482182811eed660e125824f20813e862fe860133050af63e7873d0e9617f4300998504de1f3c34e869506d20e2c1bf8715057a35942d68d2e857b320c2fd8d6f0d861f3c17e85f10bfe1234a338d2f079a347c063951b1f423e447cf8f951f3609141da815b057a21facbfd97f17d9661e1d784f0b2ff31b43e7873d0e9617f4300997f06d26616195839d33070b6416a8236b3030694275597facee1f3c2f885fb0bfa31744bd8c630d764f845ea86dd263a09c443983b311ce15bccab8c4b081a308a9f0c37f27c165f639e87350f7165ee1148268b2f3111c1e65977a186175c85f59758bfa17fc28983f0a0c340fc3029060b2e715fc2c08e06af1b1394b735583af1a560c3e799718e7a1d2c16c82d527360e2c195596f8d3a1a5438859679736191c5d9595998d6191c63156c5809217ec2ff96c506a55e361ca95838c861a543e7869d0e2141be39e874b0bfa180419682a32b0540968129014910b065c0c1944a8f9f17ec2fe906f0f9e22149b5d78d1ea92216874936b110a1f3c837873d0e966504195837f0bf631b47aa916d19f14dae3e78d829f1b0afc67c49759eaa080c63647cf8f9e22161a885fd0bf619cccac47cfa0de0bf430085ff2cee4dac3e788851f1a42747e8815726f225d4829824b0686574c4318103020e4f94407938d201e04ac193809d014635647c18faf2f565b429bcc5fb0c02085a7c6d06f2f0a1cd43e78e5693870b8cb06826f035e0d92442c5fb0bfa011c5088b8913862e6a3e7c5fb0bfa1f3c04286748f9f4dac5da99692ffe145c2fe85fb0ce6190c837873d0bfe1cd43dc9379079e659c3e785510286504c0f1802b017e06a42c582b68f9f59dc3a48541027e4e34c4587cf0b363e347e788852135659e2ff85fb26d64de41e785fd20de1d2c39e994106560dfccb786730e6a1ee4cb486432cee1ad4352869532ce150409f938d017664dc22a856f08de1f3c3af96330f99659e3a4941332cd65ae17895d2a6f31cf42fe85fb0ce61cd43dc99690e9254aca09937932cf385415b53798e9217ec2ff8735079a13cc2c782b68f9f1ad435285fb0d2a17f46b78d771aca3504a0886d10f9e347c49580bb08aa234c9bc5959a0de1cd4cac536ba0de1cd4cac936b0bf635bc83786b50e7a1d2cca0832b06d20dfccb5536bb2e24daccb485fd0bf619cca958160a6d765c4cb3936b19b165363fd80b4a6d70114b3b812d271a1cd49b5994d09c21394cab90e1326e3e36cb985751f1965ce78685811c3d64de3528695326d659e022967732e241bc2fe978532ce1914ca684e10a7a3ce4cab8ef50b3a3c6acb8d06f0e6a4db4cb499599cae656288bc261222e5442cabc6010bfe655acb7c6d70da233bacb6c6d10daa3a12cb5d42d19d165a639e874b065a560c1bf995cb2cf41bc39a864326d65e12cb2c0ed0119658e17182f4b2c3415484482811f09657e82a90a105e23f4acaec25b27355ffe2fd85fd2ab3022433a4347868e5ffcaac595b8bfa17fc1f5595999b25e162fe9784b2af0c9c9e25955831a04b40d1944aaf0b5e1432986451eb95e162fd85fd2f0a3d4aca9c6fb2111654674c8e510b623a9aca7c73d0e960a9c152832ab29b1cf439a85470f755f2ebe58870b297003cb9459458c8e3362837c5fd1eb21cf43a585fb0e6a6514339851706a2652c1bf8cf332821ee419786750112034cca6813f1df641bc745594d82861504c808f3eb29717f42fd99450ce60d4439e874b32820caaca2c5fb1e9e17f47ac994506a22d8c12f8d7d0c8e414cca4c20318cd59e608a9678b28f3a2c2df8efab28b17ec7a785fd1eb21cf439a87b716c6) (ReplayFast.packedGroup 6 0x5c4aa2ac5ff0bf60f3c25b873d0bfa1cd433a8673294a5154130907520825c3c7e0978d0f71408e2fd85fd0bfe40b44fe991d2dce0f347b7841f0076024406c80b50ffa1fe440280c90516408ccae9017052a406cb2fc70d28a9408e408887b096e013481b83f92d9240bcbc68fbb2b363f64811901f02ae094c3f85023a046557e18c965ea04740dc1fc83d51eb2405c1f2829b09ee557c81156c987f220bc02687490e6a149cb8a84ef203e097c80a824d2e3e3f640868eaf2dba0bf418c90232d92405acd9d9b3207566e62fd85ff079e16641e659b3b36642eacdbd0d70a0a3fcacdac4a109a166ce23799b1833a0684cd159ab8bf617fc1e659a38d4a17ec34a85ff08ae0f32ccec12d110965e63798674b2df17f49b25945a1d2654c869591d8bf617fccbc4e17a186142c7f946259c2e1892c75d8eb09fe140c7f358eba182142c7f742a580ae045415255b98e7a1d24abac05700b6148279bcc1131d6302a761d5751e6e3b0c2b88f18ab33503c10e551380aa544aa07c5fb0bfa56e299bc10d271920c60a88307266e0d24418886692a70154a0746598bfa17fc1f842a58c0217fc021991c8413095c152939a80eb024c07180b2802300f414080b32b32254c00880750fd9042648a87a08017207c432881d104a203c0ab803d04960bc4b87812706960d0c0058015021604243bb87570fe2081410487f70d7e233c32c592f84a25a7abb6c2670f6664c2bb3c051048e1fb2a06c01101654cde122830704413e8606d80e71f352216022888492eb1a7434a8fa112ea657438850b1808a668a4bac9750d2a505c801c25b326125d616a873d0e6a34643db99ad06fe25d41ce4d1986a2597a5cec73d0e6a65043db4a558c8e19145b149e783663e3a43fd003057b06ac0d68f8a85570aac1b682bc8fcf1bfc9c3992886ab0c247f242bd857a343415e87e719260d546f18c0104da0aec2fe8dd90bf637545ce873d0e6a080ca1e883710f25d9c68c86430f6e37823f3c35505aa0d545ce87e72ed90d5615e82ab06d217f43008355047a66846494355973a0aac1b482bd0e7a1a7435386950e6a0ac4cd687b70e225db2155c2ab13ce21fc5ce873d0e6a1ee43db82bd0bfa37645298a570bf6375434e86951bc61aec3ad8a550e2a19c4a048dcd266e364424890b12bce23741aa87e31b5215fc3e65337857a1cf439a8b9d0f6e19c43dc8a5314ae1a7434a8715281237342fd8dd51bc61d6c35d8643281a36a4a1a8db70b4a3682858c64314ae12446d095e72c8615146db4a55857a17ec1558dd50eb61aec4f3887f0e7a1cd45ce87b70c861e6c2fe8a5114aa1a9434a85ff1bba19d411f90b1266e64bc6e697031b520f3ca0698fb1b2164be84490a12076434c073815b09064da299bc2bd0bfa376436885fb1baa1aec321846f2c66508a858c38d216121fe15e85fd055637642fd8dd51bc2191c66c90b1071a0af41558de113ce1bcccb799ad326208fc130992f057a17ec6ea87550bfa37643238a5114aa2e7484490a120aa41c481d90dd01ce056c6f186bb284624ac864860707fa21fc1019336b25f0af42fe82ab1bb21dcc2fd8dd50eaa191c29387a1122a1f8ca118de2aedb0af42fe8dd90bf63754ca28de085570aac4f3c38b21611f9e39e85fb0bfa1cd4a2a87b68f9f17f4300825704710b5e4f3901e85571a9c34e87cf057a0aac15987e7335a43a2155c7cf05ae5db4353869d28822e7415e87490bf617f439a87e717da35dc6b78a1105ce1b0c137875b2a125ef443988710ade4324a8599570c0e12fc6ac83af1a8205dc2798eaf05555db616b8d82a0073f640df8f908557503c80282ab2005503e02286010bfe028c087803685af1f3c3f387cf325e17ec16b999b0d4e1a743e79441057a66b4158838d0b4666cca0780852eda64c2a07d957034e18042ff832732ae0694a07599bb3363cc2bb6c5fb0d2a17f404280790ce9503e2fd99b10ebe180410b8b9d1ffa06a40bb856f3366644c2c8858f18ba304ca078c2e85af1a9c34e87cf28822e7415e873d0d2a1cd43f3992f335a66743dc976d0a9a0b5caf3599d8d4e1a743e782bd0fce64bccd682b30bf62e74a2085fd0ce60b5cc9880cf29160214045802b0282400c0bb99b4b25f2e74c9799aaaedb17eccd8999d0f022e7439e85f10bfa1cd4b8187b90f6e150433a80852eda66d6cd9858b32ad66ce62599931e2d66c67aa999318d95db63af850f2eda3a623f3cb9d0e7a1a5439a8643282e1edc3f359af85ce669e13797bc8f9f1f3c5ea85fb19d21a7434a8c833326190c38899a6b35b17f4300825b047166ae5ce873d0bf61a5439a87b7282e3d4c63587e7332564be19c909ca0073ffc7eb83072005279e4f390168f9f1f3c17385fd0bf663d443993d511c224bc068992f1e9566762fd85fd1e96318ccc98d76b25f508c7af47cf8bfa180415e828b047a41c439e8735173a190c3db87cf05160af42fd85fd043e66747a598dd325d6326c648ed0973b2e7487482bd2cbe5e141c48395173a4fcccd399a1a0e2668485859a78bf617f46778cf30c8a33a2ccecf5d1bc2087c67b57858d3a1a9c1ca999c9eb3669c81447e7af0a17ec2fe8b630fce3d62cd4c3f907ee43624fec5fb0bfe27f21e8c5fb0bfe163c2c883d0b34f405c3149036b33f667c87459a5aaae0f32cd1d95526d9)) (q (ReplayFast.packedGroup 6 0xc649b280b5209e41acab187fd03d6088a07ad0bb00923e5cc8e87490e6a5b9c277812f025a032c0a0886d0bfe180402b8037011e17ec1e6841f096e004418b833112a63ebc7d58fad1ece058420285d5016a13dc07a8532866342ec02480570e921cd4b7384ef323a1cf434e86a70e96512c079808d28ce0cc4195826305610c5e85d96e7025a04bc0a0805721765b9c096991d00921a7435382fd062e0c8c5c5944b02c2645ca334b8b92a63ebc7d58f671f3e599c202803b0f3e415a436d0bb2dce1d2439a84ef0196015c06090b0819742ec7cb96e70e921cd4277812d025e17ec300886d042e004406d85fd21764d64488908d1fde51ecb7384b7323a351c0658f831efe3e047b58f7b1ee21754282824d00c1032e85d991d1a8e004406d85fb0bfe0f3420f80490d3a17f430096d10ffa1fc411f8fdf1716016411c8037011a03fc06581b333060c547f2486da1763e5cb7387490e6a13bc096812f031a004485d991d2dce12dc3a4873509de17f49ac8911211a429402485fb20ee4114436944aa0ef0044070803b0bfa42ec9ac891128f617ec2ff83cd083e6474024860100aa03cc01b808d011e08fc83b50a59ece3dac4a99062a12f039c0708f74a0ef3fbc83b508db352430420290c49fdf05740a78feea0ef1fb49f280b51ed6418e0d58f6ca08b351ca3d8faf1f563eb47ca8f671f163e8c202815d0baa093407090238a0a01827eec05300a2418a7dad9b721853e5e0088fb503a61a7434a85ef288a0874387940f21d13b0603f880a9af305746b3c15b212d351e01f803b1ee12e2e11f939b1fbd2dfe074967493fb06b47c449759d56191c7544885a1b259ec8624355a0b60d54846480b80921d242fd86950bfe1cd4b7383cd09de4e4c096938c8ff33fd41fc8fe6847b08f413443d18bfa359c4058a550ca635c2166c7490e96064408f409780aa012435285fb0d2a17fc26e8171079a659422b4011812e004481d40f58ffe22da064d95321d1004685d80c901ea178c07e801107a2126a07ac4dd33561a9434a845701ea3ecc077c09b019d0046166976d2f1a4174c8e80fd2dce12dc2fd85fd01de19dcb549003047e004434e86a70ff103bebb6978d20ba647407e96e702de03bc3a585fb0bfa14f448888850cea2e7413089752aa20e34abc49759fee431ccb0995f0a162f72442c6952bce015c02a80592cee3e2c7cf8f97060e287a064d0bb019217fc2fd83cf0e921cd44fe819909dd202e2fe8d791acd032635287490bf61a542ff87352dce0f34aab859901911fe6069838d056100467c48f671f3e3e6c7ca81572e1e0bc4071954100210f4634e869507321c42166c69509ba66ac3528457033756147d940ef83c63ecc077873d2916034c9a382ab059a0f449e240c9832e115a04bd0bb012e032485d96e721761fe40cd87490e6a202c0d084ee901717ec2ff84dd079a1a9434a819d08ad1fe685d81990e9227f439a87f909dd202635f93988ff3178c4fe81870e7a1a7435287490ad60e343ee82ab059b16acc2240c98bfa4d942349028812f42ec2fe809701924d9481440c9a17617ec2ff82cd13fa6474b7383cd083e65bc7bd80d901225b443fc8805019212dc06087490e6a20247f38057333a13bc405838d21492026b6887fd102206fcacd900903063f1a166d9b1217509569b290be812f42eccd980972045066e0cb819b3345025e04b90d30e9217ec2ff873513fa5b9c1e684b7083e0b34b6887fd0ff22044402958704aa2024277880b110a25d41c9908892eb41dc7e2908d2cde5c3c822480b81fa178c39e836906fa0aac3eb849a90130b342fd85ff079a107cb6887f9100a561c39e869d10120da41be87dd0555202612a8809101622161cd839120ed202e83a839321192026bc699a9059a17ec2ff83cd083e5b443fc88052b0e0a2c9f287fd01b200ec02680490c0220245c5939b042a3f7c3f696c902a23fba404c04d018201fc11f87ed2d9205447f7810d1109095616685fb0bfe0f3420f96d10ff22014ac3828b0ffa20449f280d900765b9c25b804d018217f43008297052a2024760823704b2095411f909d20a65b24b8790d92f1a3f42404c3f904a21fb44048157071a0e5c8464809b23a01242fe86011012202c02b944b021a3efc7e283230479202eb73991d0092202cbc6812d2896016483581531fb920260a588090306202e2fe86011f7e3edc11b825902a23f0a404c1150282060c7df83231f89201e0a68d46859b64747c24097812e036406e965f323a41747ba40978bf617fc1e6841f059a1ff440496d12cbe647482e8f751016032404b880690170a2c14a995d1ee50b361668091012e597cc8e8807830e3db2166d45516fe17ec2ff83cd083e0134064880b100e21349f280b52cbe64747ba97130de60b344ba82431ee55c4e40885ff0bf60f3c25b85fd0cea529411f82611eee3dc401f970f2d923da4bc68f7eacbf06747be5455a0ba66c25bfc28b32ba2dfc8348295053641fc1c990a896ff0a2ccae991d20ba2dfc01d8f73052a3dd282ec5fb0bfa597a5bfcb7f0516657440885ff0bf60f3c25b804d20b20a5c82e839120b6093cb64906b2f1a3efcb878bb5207d2dfe408804d052a0a6ca2a870d20ee2dfc1c8907496ff20442ff85fb079e12dc30082452d924204bc68fc12e1e2dfc82056c987ee) (q (ReplayFast.packedGroup 6 0x244431c801101de055485d96e7096e0764b47881d07ea203c3fc4639814203bc2f89095209a002c31c47fb8012662a3fcc0ef21765b9c25b90492e1e423a31cc0a100220f46077815503b10286004801101d2039c83f409b81ce0762004d0bb00e21374bc699ab00921a9434a809b08ae03fc82e80091fa223fc7e380a104a6091c7e196ad1f7d02860088009217601c4bc683d11f86056c04d8f6901c200ec34a84dd33561a9422b905d1fa2028402998e287a3004404d90bb00e25e340048f6901c200ec34a84dd33561a9422b905d1fa203fc20f804921324f8c7c480570096016cb688fb71f8e1ff40a795aa8013028485d80710d2a1374cd586a50136115c82e96e7002217f400480e101b63e0c7b39365041242647bd8f732cde3ddc3148f7105e23574246854707a1002600486390021002685d809b0bfa279c4a9800926ca3dea004c9e712a61fec0088155217601c434a84dd33561a9404d845720ba107cb7384b7009221b405a808f0012003c3f981b70ff2015ccba938d022a40223fcc5fd26ca1fe24f3d0bb00e21a5426e99ab0d4a026c22b905d083e5b9c25b80111f0621b4b68900f2e323eba4b2c1b71fe9254e029801102aa00f434a90bb00e21374cd586a50136115c07f841f2dce12dc02483f90ff6201c3f687f3101e003c05a8f6b2cde015c7b893e32e1e3dda3fdc695217601c426e99ab0d4a026c22b80ff0092094c12682470ff63ddcb568f728ff742ec038869509ba66ac352809b08ae417420f96d12cde3f7c1048f948c7305543fd80a1813642ec03884dd3356107cb7384b7002203bc1a18f8101c223fc86186390142403247fd96f217518e600890bb00e2137404d83431f02038434a99ab0d4a115c82e90e101de055401e841f2dce12dc1fc86391f5a5b443fe93e510225a7cbb3959b04a641b47f9955f213518e685d807109ba1a54cd586a50136115c82e834321c23e0407796e7096e00440248055041259e483686391fe521b607080a181422196aa096b88687172c00840efa17601c4bc68fd2813742ec03884dd2f1a0044c8e80ef01363f3c2eb8fca813703bc0c890bb00e21374008809b0686175c7d681ad20190d0e00890bb323a03bc03884dd057b172c866409b80220554077819101ee42ecc8e80712dce12dc26e978d00921d243a58055013608249c68103023e059ccba808d1fba65dc11f8265057a1fcc1fa83f9219d0af60088155217601c4b7384b700aa012404d938d020604a440a8869213218042fd957d323a03a41a1904d05e24252077c1912176647403884dd2f1a66ac20f96e7096e004407780e9219a3f2c80580a1102e231c2ad858481df064485d80712f1a00440778fb92b0a27f2077c0f701de064407b86010bf655f485d991d00e20044024886527c60af443681ad1fae18042fd957d217601c4bc680f700924f8c0c88ffd323a402c2fe816732ea023413282571ffe402480784611c6d21b60088155217601c4b7384b71f3e3e3c7d48f951f16092ccba8fa300a60fd418c42bd802204cc15e48658022015c43282bd857a279a432c0111f1606b47eb484d87ea4eea1a1d0bb323a004403680e916fe4254104834320d20c0485482a72cc9202e095880f2d5501c603899b9217520062fd86012cc655f47ef464b84be4102243d6d70fd90cc67ee955f28f50c6608387f2862f085482942cf89225ffa111c69d0d4e17f43008259046e08e49ae831501fe533a07ac5fb0bfa194c3268b748197015c99b4071802242ec02487490bf617f42ff873500e20f3c1e684b709de04bc20f8bb5019664740c580bd1d82202cc98867526ae015c02a804b00b21e6c3798fef16fe03d4865904f21823eac83583f5007e118424340f591fe402c0d58fea819701c43a485ff217617ec1e78bb50e6a13bc096812f079a0044352869508ae351c82e90970196088c8409083208205742ea82cf335a03d41209058859f2ed485d86950bf617fc1e686a508ae417482085fd059e529418c848d16b227dc101896481eb417484085ff0bf60f3c25b85fd335a050482c93591fc2014448880f520f10b3e85d86950bf617fc1e686a508ae41740089097079e04b420f80490c0259dc01b808f3299088e065801100e242ec34a85fb0bfe0f34352845720ba425c3a483cf176a1cd4277812d083e04bc0248601062e088c02b8141006e023c05a87fd10024f94432884d103a0c646bc8bb521ba0b3c1409054863317ec2fe94a52d8a6632167c2cf05fa17ec2fe86730f36074c0ec834926cd088e85d804900e217ec2ff83cd0e921cd41e784ef025e2ed434a86a508ae0c5c065801120ba425c6a3841f096e17f49ac8fef1222088c86e4317a0ba17ec2fe823f3306092412186752086611c81f4223a8f6088c14090511fb641242ea80f4844751ec32580b907ee4f94861881d0baa0762065c01100e242ec34a85fb0bfe0f3435284571efe3e042ea80ca81eb0fdc81140cba0ba3dd45da8f710492351c008815d2176417484b85fd26ca3dec02983f71f4901c600890bb00921d2439a8f97323a5b9c277812f025a032c02b886d028201c406b80e701c202347b38f7504c6653ca334071a17601247cb991d0e921cd4b7384ef025e04b4065814105fa17fc3008057006e023c2fd83cd083e00442fe80f500e205746bc8f7f04be) (ReplayFast.packedGroup 6 0x16ac55148ff8ec22bda447c9df0b6e27c21aac04700921b2c1aa486d8b4216dc553481b974e19145cd4807a7de16f4556464b966601241e88a9d161616acc7e8b0e89172c2c2de8aa286ab60bc30f87670cf10a961aa82a5011a0e14245864b10365d2c4038a5b0b862a4240dc81b0b8616fc599481b9596170454e48078c96201c2e1858b26c20dd40ba89df158a18e617187650b061b0431c48078c960e1450887650b164d8417181751772160c36087cd12464cec1b2826f12f51fee2c198808ff30ee498d465986a20e72325c3850bc118e6bb9836089170a940468385091617862f085c30b5e2a9a2f0cacb0b5a2db2245c355054a02341c2848b160614ce56585870b7e0f7c599448b8b82170c54e8a970b0e0f7e02280490a7613b21aac385054a02341aa85bb0b722b2a1e8c5bb0b6a2cca1aac38516a6170c55142d786ea0b8cc4742a5870a0b5c567838505ae0a9215cc05900aa1ab435082b885af0b5c1a1c5c10b862a7a16bc05b00ae1e6429284ad059b16ec2e18aa4854b016c02b85b90b7e2d5459a879926ed09561cf80772d26224425b959507bd066e07984988257577cac4968a81df4db426c84e70e9d025e1c087d880df1af4b09406b80120ebc5724015802a068c00a806b03220674008887f1ff501ae00a82cd008618042ff9512802b004400483af0e921cd407780e304aa4d6432c801520f2406c7f090810a0a55540d08009075e1a9434a84590336420a00ac12b04aa4d6432c801100120ebc2fd85fd20ba025c00a82fd0f9e0e6c7ec902f206e3d6481485051dd659bc8124015812e03bc06c8011002a08241cd8f90802b025c095905d04aa4d6432c801100d601bc0368009054a0e6c81790171eb240a41cf850507c6206c44780152d090a9604b801107363f6204bc12b04aa0044152906f0f9e1cf482e87350f764d6432c966f26a217ec2fe8dd11bae36cc04b8884854b41bc3e782d7054a3fdc1839070854b41bc3e7839306a9095607780e521a6095407780e301b2035c00483af0d4a0a940b783431f360154b9f967f0936122c1e8801b019d122e0b785990aad0f4634e869527b61c421a1c399054b004481d425581de038c06c801100120ebc35286950bfa095415283430bc619642ee8fd91f22406c814903320ba082428584311eb21164705434381ca434a152c73d0e92656c29242558e7a1d2428f80ef01c603640088009075e1d2439a865902560d0c1e882a51fb21784c7582551fe50f4600485fd205e3eac84085e120ba0824c7590d72ac610c4705434380120ebc352869508b2178481d42a58b8a038c06c801100d601bc00485fb0bfa0a947c8901b20524174104839f0a0a3d641f18e0b1dd6221c1dc88b10a650a9600483af0e921cd42f098eb09d6066c872412b81de03640728feb02563ea212ac4eb033710c42618df68257035c0e1948b201503be7b580d7038607347b6948b1ecd004607080db01de59a47b380111ed65c64831401181c203bc008966920ba3e0c06d8f6704123dcccad8f7b0c52066c02a96790255066e00485fb0bfa011c5b986051ee104ae07080ef1eda03bc070801101b63d9cb34812b035e3de2095c2a728cd03be06d819a812f00241d790b50c524182038c39f07bd004684b95851f41002604b90bb00e2137400896e7096e66ac20f80ef00123e04436900d009204ac7f980572cf206ec7d6412b836e0042064c25104a609343259074801342ecc8e8009002201c426e80970ba2433204bc343001300440778155007a002485d99ab083e5b9c25b8097323a425c06488ff0256207440f80a11eea64bc7bd412b802242ec04b991d0012425c1e840c9802242ec04b991d0012425c077815504aa0324b5580112176002484b80ef02aa66ac20f96e7096e203c050812b1eee0bc45da8f708193004485d8097323a002484b80ef02aa66ac20f96e7096e032212ac011217601c404b991d0012425c07781553356107cb7384b72eda03267c196ab01434f94407994b0169025e00490bb00e21374cd586a50d2a115c0508639012e03248679085054a093c84e40c9812e002412a80c904a6094483a4255a17617f420183f904a9032605090bb01de5b9c25b968f0021025e34a8639014242ec03884dd33561a9422b87f9012e0324152c7fb00a60fd41524097801201c485d869d0d4e17f4300823f2cc6025c11c97d5046d0a9600880ef02aa42ecb7384b70632201c80782a51fe903263fc80c907ea014c03881710d2a002431c80a121761374cd586a508ae00440778155083e5b9c25b8049017a4d744008319100e122c80082a51fc103263fc80c900e205c434e8695001218e438980a121761374cd586a508ae00440778155083e5b9c25b80490bfa1fec05e935d2b325984245853b122241e23fdc07100224314cba8964891700f420186fb0916227c408968c8ff3032403881710d3a1a5400486390e2642ec26e99ab0d4a115cb7380490bfa41fc8678251017a4d7483480510ff20fe485f89110a7656623fcc011217601c426e80a10d2a66ac352845701de0554b7384b70632201c80582a51fd5032686985fd217601c4b73853d12221a5426e854702e21a7400486390e2666ac35284570092032479980bd26ba667a31cc0712eda028485d80712dce17ec2fe87fb0ce619d429e823f04c2)))) (q (q (ReplayFast.packedGroup 6 0x14cc36f8a9692a7254c2994f8b9f563e2c5874fab8b4e16cc59b4dd184fe0124022888b0a6637445144fa98ed2547a6e8c5bd14392b5e0218049082a1644b3e427f96fe2b5c491933b1ba214cc13f84fd314a274a7cbcae3067628ea56bcad71ba21b0c9bf827e9ba314cc13f84fd16fe255213fcad704fe2bd43ae85330106020404282a52f2e291a56bcbad04fe374457e448b8efa4f4213fc533010602040428ad704fe13f41528a4c84ff09fc2ca8f9709163ea456b876b04fe0f7c2998fab0dbe10242de8b1304de64d27d5c5330106020404284fd054a28727d4c27f1f423e6c1e885329f43011402484a70a7613c27cfcb830ca62e827cdc045009212a42c384f29f2f14cc13f89b112be161c4ac83df0b7a25727cac4a90b0e15aa4d8c9b10a653cce32986d30d7a1d543b880432c5e57dc2d9891b122a234c3f186fd18a210b4596853b225d2b5e13f859515ad2b962d98b4895af09fc29983df14672c9c2de8abc900f201c589448b84fe14cc519859307be520c1e8c7d107a2122a519c533124214ec53485330b7a296a490c045009213b42c38ad68c6f16ac52d427f8106020404282a5146609fc490853309fa285a238c33905c20bd213fc27f12423ccc7bc8a330102125c32386430a66020c02380851f2a18dc4bb8b97158a080cad3847106b62a8c93d46378c8e190c29994ff125624a486488530b562564558931b2b4e287457282e10c6d3e562d589de9e673de4299827f0b56256456285811e663b727c7c043009244d497a842d26053dee1018edc9ef32a9c2e185329eeb18dc98d49218a6608742d58abc84ff3de451985330102010c0238049124208745be8a850ed6188c7bb86b116c6127413f897292433de451985330102010c023892116ae29cc3b58f7716ce3dfc5ae849d0ea615bc4b186d32af60aecaa58473154d248629987711ef228cc0408043008e01247ba876b0c463ddc7bf86b1093a15bc4908a8b12ae2a043a994970da655ec49482bb1192552c2e687a09243010c02380491ef624845d0827f8da611f4896929125de434437e842704fe5dda490c771008a01243a994ff125223243d089210a4e13c425484a71f1716845854f7b92ee25bca7f86d308fa58ca7bcc6430092011cb928b571eeb14cc2d58aac946714cc519881b0c86011c9948f751ef2011c99480810086012424d8db10b1a116a7bac5330c86007400d801f00423dd432985b71e823de636494169eeb3de42994f718c9a2dca6d8cb450ca62cf240dc0810086012455e85b71692163440d4a338a66021451986e91b622af42db8b491eea64c48744e878b1a16dc59b4db1808e4ca46d88af70ea61dc474387a10a4e3dc27bcc5b715593a1e3a989150fc61f342b78f7b1d0e1cd458d886c9ee3011402484ed0b1a21b2799c20313bd36c65b385ab158928ce0408043009216646bc463b8ea60bc46d84533808a011c042863b14663dc45d98533174e3e247bc8a9126522e2433d87551e662ee450891e125320bc4ab894229eff020c02280492bfd3cce31d8a331ee22ecc3b987771e662e6a7bcc63b1466284431d8a330a662e9c7b88bb317721d4c7c48f7916a6314449488c91efd3e260418081008e012404286430ca65c949f74f7f8c7628cc7b88bb3010602040428f889ef318ec5198533174e3dc45d98bb90ea6020c0408047009202147bc98bd125223247bf97250c863e26ba082a514a53dfe5d98bb90ea62e9c7bc98bd1256234c35b8b892fa22b2a7bcc4a9083e2e9c5d98081008a010c02480850ade13cc3b58b890cf62b2c24c865308e64bb4218912a8a6718ec51986e914222ee47bc8f7f152214cc2bd8b529eff15bc1558f75267e2d4c2ba8b6c9ef7020c022804909da13cc99f95fc9ef318ec5198f7117663ddc5c4875512f6545c49590c9115e190ccb395a714a60b8419c8ef29eef011c024876b0d8e188a7bac58d1d0e2c6a299c63b146614cc31d85e1946617827b8c63b008a01243b4941b0c7628cc5a98f7116da0124022888b0b3a2cca7b9c5f3280d3dc64f8863a9edb0114024941a9ed715542764f678d6a1f2a519ca331ece4d1a519cf6b0b2a163c2b780830102021451993491692257c3a99913054a28ba519c5a3010602040429349323e258c3a982a5322628ca7b5c5950b1e2d342d18b669ed3070c8a24f67808a0124775c7310e7e13ca638d2212a9a47c231dceeb26922c0c5088eeb177225ec7b38b890c762d4c638858b1ed2078cc094f69840605d4171826f320a5092638c2030d862c0c3b28081008601245b6857f0f9a24ac8648c711522164440dc4152cfe116a31dc97b04061b0c3b285790f9a24ac864931b115e31c4548863b16da167c565463b8c86011401080470b2e4cfc8dc881b098e1bb43c4863b252615041f44f67942225ec3618765003e011c024861b0ece60443108ba70d96190c3328a911736160c36887cd1256234c36186fd08e62b2a799d5a714a53baea3f8b7f13f93b063c895729c6f0f7497c4dd196fe351a6bcc49b08b5351e19d8a4c97171dcc326936e96ff0214041808105492bde35d86c312cd2b9650e8abd0672277a551ca4d141a0ce45d649fd94a62c0c19d8bb293ef1b0ccd349f18b2a4dc24f3cb130b662cf24b2c3512e05254e4a98a9d0b4e2a9a4a9c5ab0b7a2c3a436c86d166e) (q (ReplayFast.packedGroup 6 0x24a4464810b0fa2020c04080850ee258bc40340399252232449588d3096e042c35a86d30de602e401c89a31692251c1e88db10ee213dc37f86fd0f421e8c16082c308f6057c030442593e20ed43b58595021616cc04286f30cf6011402484ed07be149c5938f3316250ed67d08f9b07a1042e0858a030ebe208211cc6c10be6080c11c931b076a545c49588390c6e239a1dac4250862665434842398d82233c46c887911d620ec49482890852545a085c2390d82042c05c80470092212c1da86030c363ddc363861f09720a9457a899512b6188c3218ae9264e1dc437094d306d20de43178a22876b042c42582390d8224fc1da4637884e0a221dac10b101208e436080b9007224f44c1894f135e18dc993820304de5e5c171892b1252432441c885311924c6c457828330d2658c17d83b504a6055caad9368901302e44ca895b10122b8a425c75b0ebe0a9231bc0b9008a01243b8877b1382222c4ce4239821608e431b895712b62564a0a858d13ad206e372911c8c6f08e44b745e184e2358211cc2390fa6042c31b85e08c974c44bbd4637817224249938923262218dc57a89b1132918de9938923262202e431b884b150a26c44c546378c9618dc539464b8fa2206c4b385bd0b56192c4368e871da5259e3b8932712464c4405c977b131d24263e980b91212260a425c593267d1f4e3a9875f140d08e608582390eb61d7c7eb82a593ca3ddc4fd42398bc202e403c86c912cd042e05c875d054a212c3e980790d92042c11c89679212262a085c7d30092186c02289f506a2042c4a88967325a0ee48e882f12599042e3e980490c3627d41a8875d0172042c48489ae8217244c49488a90b061d740228049325a0ee4a088fdb03fe474496686432ba61ef4085982293eb28ec4aa8fdb13a51f4e05c89f50fa61dc44e08a07143a2a144898aa792464cec4474a9d8d8e12e250ecabd0b6e2b5c5a449f5926a4c7c3f1891313ea02e44c5888f13b127d649a87e329da25acb23856f267d1f4e05c8375309e1f4c36f898e93631dc4bbd488f86e64c72425c75d104325bc2f0c0b9121226e213fc2710eba012430d80790d621b24c7a97bd2676160c11c827f312a29e2299c04700921b1c30f84b90c8603445c844b9808e0124c8842a58eba5e5a13fc0790d92276211cc6c912ad02e611c89b10172257a11ccfbf017209fc29982390ede1dec3be8779054a2cdc5178b0b10962d02152c5330ef21df43bd876f0b6e287429985b71f7e2a9c13f835106fe2a745ae8ab084732dfc44788210472107c05c85e1054a2d147e584a30af2545c494837b85c63dca152cb7f0d86223c05c85e10eba14cc0418081010a1b4ca6982a509720dec51744b98a6602e4436853316fe17842db857909464c9c042808301021d7415289291042287417084b927ed223e05c888f0a65212e1bf835116b920867bc853310421bcc05c827f01020f4424c85412965208605c853310422d142db8ab6904302140418081054a2dfc2f0827f0a66012430d8af7104215e42db8959143a14cc2f08b7f0eba3742410cb7f009209fc30d8af7017217843ae853314de28bc4af85831ba108e67d5827e81732dfc2f0875d0a6608e47f598bd12464cec05c85af13ea62944b140b99fd609fc05c85e1051601140218047009217140f1858b252e6144871913324d203840aa81d91042002c42592d906a20e54b5f950f258e4c2412882c89fd714cc5bf85e10b063fac4ab8fb913b13fae024856f0086116c2f080b9099208e437980810036126c0f1925d019e64625aec5412c6a1ee25abc6d306f6521a11cc23904fe14cc0248b5d0c362b5c2d78feb16fe17844b189f514e62d5c1dc8a969fd72dfc2f085830afe29ca32cc2d506fe19625aec2390bc22dfc3ae853316ba280c4b7857f05c63f86361826f06ea5ef211ccb7f0bc214cc022804303c6162c0d481750472280c4b782e304de0dd41b28639267662547e5423984fe020400d801f0042021437482d500f21a6434d80cf28c6017c15983e906fe447411c4fdb8772160c54b4fcb84fe3f2c7ebcb7915023f463b38fb69f9709fc024861b00f21b2453c40b99ef2078c02280430b1606a40ba827f0b8a17845bf853301060114021801d009243f48ef91d1235e160c26180e123ba15040a191a7029e076440e93e501720dd4aae4f798a6616bc7bc4fbf8b5e14ca7dcc37532793eae364807896ff3eac5bf8a4c9f573eac13f89530a66178413f8ba100f21b247dc8a8a9f573eac4bb4fb9877225dc50691bb313a4c6a7dbc04700923eb636586229ba30dbccd74a97aa2e1f1498d45e196fe2a5c2f08dd092a701245c1861b17411786024827f0bc214cc4a98b830c362e84c68897692a72a5c7d6853304fe1da40248045111625742d9895f1f36254a7d6c27f152e1da40248045111614cc36191bb27aa24bc3e5856f26e23e2e27984a91f153eaec68853295b71df43af988c952f178413f8533010602040238049010a288c571861b0ece5e6c57e8aef0c42188c9a686b50da6190c349869b12b62794993875f12565cec4698369278d178656d85e1152e508c57e4a9784fe14cc022804911161da49b88f9b0ade537c5a685b3165917862f08a970a652b6e2998fab0bc22a5e56d85ab152d3eae13f89f112464c442998a230efa3eac1bd87d29f57) (ReplayFast.packedGroup 6 0xed405c898300722844040801b003e021406689df29ae025c11b8a01018e274c10f917c876b01e450180b9130600e4508801f010a1e3c3c38793046e2804503867928a2274a152c7870042535c1f58083003a025c2a0964884ff5834101933b120901e601c80830102012404282a5076a186c03c86c904fe0bf4c37864b177225ec9f78a9104da3f6c11c8b030dba1da4b158b9a84ff0ed4152827f00920114445876900f227c47b684b9010a02e400f823524e21b2435880490c36109c291899d135216744d1452384da148c51d8a3d0dfe285a291c26d0a4629cc537836b0aea0eca291c26d0a6608e436e8523168114ce59e852386d615ec1d9442792ba258c2ce895e84ff0ed415280b9084e25dc4a789552856256c170827e884f021405c801f046a49c403c86c90092186c2918afd132a2ba45718a61084e1bfa291c0850172007c11a927100f21b24024861b008e148ca1083690a6627245268b83172e2a2c101821f077249b2299c0790d921ac405c84270766160c171827f1315148e01c80b9139e2ee452982e1285e09fa1dac2a50072011c02483b50a4661bc5dc8b890ebe3ddc3638a9d0c3e60bc1718b031736190c2998b530af21a444bd4533807261bc5d9877305fa192c36e85f504e22ee43af85330c9e2db42bf862f0f91193e01c8bb9009263f45658a910d82160c422453384e200e45dc804906d24c744398871119214ccc7e8acb30122a42299c03917664dbc5b64523876a0a9401c80470092148c51d8a4714a63ddc3638a9d0c3e586c1718a23147a190c51485f52ad5148e29180390106020404285330e364fbc3278f968e3700e47bb86c7305e27f439893b28a471c6c17085230a6702e44e08b7d250a50142994523807202e40418081010a0ce43bb833b0fa63ddc4d7836b0a462dcca6b93ee8fa702e4023804915c626543638a9d0c3e0dac574864327a51c6e01c8a3b149a291c5298a2f1eee1b1c54e982f0ebe0b8c5118a3d0e6215e425187730fae0da49a143b5854a0ed43e9986f0c961c6c526464f810601140248f6d0c9e163cb0d8f6a8fa70ed432582a500722ee438dc6bb30f9192e01c80b9139e61bc4c343b5854a1d8c05c801f010a0bf41708235076a270419c864b10b2253a325c0390172273c32186472f8e26ca1dac08501060bf41ad82a505c21d8c301864b12922eb435d8271250a0dac1d9897310e621c499d83b50406432441c8853284a183417d98db051261a41ff8157066e5a5c3f9464b8c960dacc6e89768c970ce402392810d7602e417e942b28590a964a88039142261bc38d8a0d0fa6281c4e980b913061b0c136864b0eee283405c8983008a012494282e706d60cec43897bd13ca0a942b785f322d213ca38dc0392e6e284237fc6dd04711a4601c80b9139e09b45dc86c306e25ef2325c751007202e45088a0d13062544c3786c304da5d5c4e9429d84e20a7231bcb6314820cec57745e185863dc224ec7632a4d109e05c827104de253a1dacb7d332625ca161c6530c8e2e3201cc3b50172020404282dd0072109c0239278807300e41da8ba10c6e0b0a213c039076a2e8416186370072283401c8977093a00e41da8ba105861b8405c808100860124042826d0d72080c16e8b83257e446c84387670bc23edc47d8a8b084e4c6224ec03905862eb43b8849d141918de15f89768bc3011c024982f0c421ac4bb743b5858600e450683b531462eb21dac039141a0ed437980450086011c0248953040601e488a92870d922a2c1dc843115fa4a5c44589f10b1e12e65968b670b3a2d3224ec2e32afd0ed601c8976858700e405c89c88217011c02497f0807300e416183b502161ad449f80b9129e042c212c6b50da609bc1ba8930876b1d443ae875b1f6e2b8a161c0b90586262c4c18375017200e44ca891312464cecb06894e8587042c35a828e85831dc4a69428f86e6178201cc0b9008a012401c828f0586248c98882c1131629cc2d38a69111626c454242c18b320b02161c28f058215bc08598bd0ebe16644ec428f858215bc08586b5051e24ac3e5428f810200e408586f3083e127402182c308fa1094896804925de109c023929121a21b4c160856f076a1ad405c88d311ce1bf438186430c0a5c945be89af051e0c82212c2c302160b042b785a701720114024888b133a27ac3af8aa731790ed635a886e858700e43e8804500920b0c990876911162c3c2d98f6d166d0b0e01c80b913520b042b7810b0ee21d4cc5e864b12450b0601c810b0de6020c04080850586107c24e83b51efe1dac33d8f8f07a20b0410e43d18b0211f498043b5808a012401c876911163e2a161c039008a01241618a73076a222c2d38a68876b00e41618a73008a0124276852702163dfc542876b0ee229e4b108a5a858700e408586f30102010c0248d788583194c9f84039876a00e4160859309be2482160c2c10ed61da43a8810b008a012427683df0a4e64a4085892911920b0c3b8962f13cd0b0e5728b2685831dac3b4810b008a01242c384ed07be149c16083d08073042c01c82c307a31d44c9442c38072042c35a8f9b058616ccc94875313e22d22161cf9b1f42519458540398216248c98880390ea21c6c7d08f9b270a0dcc05c899d0b66268a01cc5c5008a01244f883b50ed6109401c858709da0f7c29382c19466))) (q (ReplayFast.packedGroup 6 0x16c02b84ad2e0d187e5aa859f159d17861e48676899b0c7c3a7412b83d604aa25cc01b26890296a2480d3019e126c24b80a50dd25bf2243c01b2d6d11b601d848687bf447c89a879f22610ed635986b51ba50d561fd804101d2056c3f64315807603643f042f38f1a1eea177c4a70f16437a161c0890cf10a96194952f06590a8e3a9875d1d450a5e3a9875f124908de3b484ee82170fec20192e8819b00f401d90f4818b232442e877706725d0418686432f75030e14b8295254d02e68c091790526462a042c78b0ed2514a041c6b904da0afc14140819d7a1afc04088af10f224a4af98ed081033af435f8ed1160a57cc03cc26f05c6080c3b186bf125624a449190c91072214c99d931b050661a4cb182fb06ca0ffc024c24f02ae0c62023c87527aa230449785610d021f2a022c01b011a4f8c13287b68087006c07f970527c61eda01cc6c70cd65c72010c32d05460cba00fc01b00ae1d1a00ec75d0af251a4bc1401b80720ed405c8045008e030c00e93d900f2007c021801b139226cc35a802113821dcc8f0863b2531007e02380490c425d2430f401b80f2007c04280b9007200749ec82370102006a03cc039003a4f6403c801f0092021433a8679084e1a4cc084081a5ca0a6c9594043807200749ec80c300f217840108b910c8a2df2010c01d2a2a00e200dc01d0036020405c80cd231a007c04280b9007200749ec82370036020406683b5008a011c8bd9171227e0a4c1789183072a461a00ec10b0072006c04080b9019a01e40418047010a0e04010835b003a010c5628a8b175a2a8c6a380c715fa4ca47cf867b230d010e06186b5003a031425c83b4803b02140418039070200841ad83b5018a0b8400e814106d2030c00d8081017203344e489c12bf21ad419c94c7231206fc9024021876a031417080390702020c00e814106d2030c00d80810172033403c80210936010c4e4898f13521d7c35a84772432531c0df919a85231d7cc3f4043810201e4010849b00721e1c06280c30086012414895d50fa90a4608583b50a462a2a010c0c500720e04041801d02820da406194d7054a00844f88290804300841f5810b00f202e4042898f131626cc4ce8fd107ba04dc4d7867524210a4601083eb076a0b84085829115d229f458c931d09423f443c188711ee62dca148c01b010202e40668291158a2cb406383dd026e452a148c5230769031601c838101860ed405c8a4d0a66261a061c03900f2030c1c082ef1481030e03c80c305222de401c8643018a0b0ca8a8b6285df02e403c89b90072030c32180c5171a087c3c08ba105222de435d801f003600740108f41076a0da4138828d8fca4c72062c0b9003e02149ec97c7070208d2061c07917420a445bc86bb0be6042c540801f003600740108f41017226e401c8085051a1714a6b83eb0cea2e341798b6301862c84ba585b91689030e3b983b50ebe042c00d8081017203340228043008e590c1ee88dd11c2449c8ea919525161f8c48d82ef018a030c17887a710461f3425288c485e701e401c828d29ae2e3404282910cea00841f5801f003600747a080b91372020406682a516420f740639194851b01e41488b790102126c1464291821601e45408039008e02147e8932906aa4f641c08636851b0124021810b00f22a0422d856f17420ed476e820312dd042e0858079156e020420f849900720214a6b8ab1051a0a4455e86790c9a3e3a148c039003e01243c398110d261f52146c10b156201e455b8081083e12640428675155a19147c7410b810201e420f84990172010c0238085021626e423982dd2a96253a085c10b0d8a09b42048039076a01e4146847317424c9c49597e929ae2e32146c08100f202e404282dd083e126400d80cd076a010c179828d05020a4487842f38d8a09b404080790172021416e86e30812107c24c83b5008a011c8e0927520fa0bcc98c91f311f624ac38187c71741042e03c896f021625da148c0b9008a010c00f804721f6444c88c82f1052e0a547b0428d80f2020420f8499003602e40668047018e45ba085c6b7076a1d7c3e384730d6e1b8c204808100f2107c24c8039003602e406683b5003e021449589231136234c38186fd0c86042c2368fa707aa625c266828d046e45da085c4730d6e02e4022801f008e021414b8291052a625c83390a71f92412c11a831505e2424a01cc3b500f200e405c8081139e2ee45d38acb0dae1d7c35a810b16da126c23b862f15220f7ca3a462f80722ee435a80b9139e1b5c021804908b615bcc5e83df9256234c3258702821700e403c8ba717721ad405c89cf0dae2b2c1da8043009218bc495892911a623241ef8b03021615bc2c18a9108b623b44bd464f857e5d52085c03900f22e9c565862f1256234c085864f0b2e2a42327c03901721a444e7410b807201e45d38acb0102042c548849908e64c02085c03900f22e9c565862f1256234c1da864f02162ecc0418081008e01240428fd127de1bfe9798605252d042e01c80b9139e190c3298b8902162a44348c64b275d193e01c8bb90ebe02e44e786d72af6192e15f897a87bf00e45dc875f07be161c2dc8b5287bf00e4022804926e20f7c2768bb31666149c7c487750f4118be01c8079174e2ee435a95f3076914ce35a987c8a471ad425cc36b2859109e3c387dc876b) (q (ReplayFast.packedGroup 6 0x4e8c84f4439956a16fc58f42858f0e0a1421bd3b316ed0a164558787269225a43b38e570f6a1edc2a6854129f60d5ca7c83ef050a186c36386e72b461c3a142cab5136e243c9548b1e80d300ec01f8041170e25345d2866b0d8e505c03489791592273454786c304da1024c4b8835112a0a14bb484388447185c923406592d2170c3bc86d900c901a633598c312ae15344ef406580ca1d7c4ee406585ae2772031c9350fc664a2003c969000e2c940328063176101965d585f5012e51b4b0d983d157629144df8b6306d2087c35a85b904e22d1ca8d974b1505018e2e18aba800f16fc55d400592d217d401d8041000a1af40318bab0446233c46b88cd1132001c55d86db08125f24b21843911d62d8c321846f0e2e0b5498540078d7a2eac11188d7115a226446788cd0eb6171401d8041164a01945798583087610dc4f28687000d01964168b47007601042c3853b27be101c0344063800a1af420f860312d200ec02085070eb6088c46b88d91132215c305882d0f76018c2a3876900ca161ca6a98f300ce2a6c2048069887211bca3540678f1658c2032c03f007a2c24516943513de0cd44fe4063800a25a428387bb0d7a088c46b8899105a22b446788cd0eb6171401d804110c210ec21b89e5080e1a1c0038ad128c62b52003c06300ca01a40338041007a134c26885370e4a22dc44680070912191431648618ade160c5688ad50a821e2c85194472c611eee35e822311ae22b444c88cf119a1d6c4b4803b00821eec430840913ca5f24b2184390ade190c237946b0a8e15344a0871915d921863ad86bd0446235c45687bb113220b43018aa1152a161c25485470ed213acb0293de905b00ec020840b0af610ea3ddc041007a20b2305c5070eb61af411188d7113222b446c8857119e2334020803d0c161eec416c58333691eee3c683512e061d6c416460b8c161e341a897030b8a1eec416c9ff13c51eee031806500d2019c01d80410b0610ec4f284d30d0e149c29b87bd116e190c003862c8c171e341a897030e4a1de43bf860b1602160cbfa460b8f1a0d44b81804130de025c54d8b1f15a2160c3dd4507905a292c28387631415141e35e803f0082183446b88ad0a0e151c3058afa8a0f1af4020803f0c1a236442b8971119e23343de864301a2271c283934915f62edca1a886111d1141e35e8041007e18344688bb7119e233446c885712e21ef432188e907aa235c4568041007a23c459584ff0a0e133a4b8c03f007a0cd44fe8a0a91a300fc9a49737138e23445cf482d807e0d443c6970315f6249c3b088cf11ae2334456860b105a5a1c5db482d86a21ef4321878d0f7223a41ea85c1306a2caa305c041007a149c2a084cf09422caa002c96912e2279c5448a0105164d24c658bb7173e1de4359860b119e23644668857272220b4525837f000920b65009349176e632c5cf86450d66182c46788cd11d21de446c8857219217d44168a0a90c3280c595482d87aa00fc01e876305c2208c17c8507066a2cac2a088f0800b086c002806500ce00fc01e82fd06a20884abc8a0b105a0b7c3b1886106920be2500c9c714022d2c2dc8ac294070f745614a0194022edcba585c11655280601f96452a2a12a4b9b838115f62e7c525876111a127f617082f892c70d641ab8963131e17ba4b8cbab0d76088c43c892913fa25c24ffc03f007a62a24fecbab264e2812305c03f00821914305496992d22e524fdc03f00821d8c30649f5ac224c6a4f8c4a32fe927ae17d93cb051125a64ff89690d8600ec01f9327125620e4137828893cf1aeca1187c50445279601d80412f65277e1ac87bc844700fc020875b0c1901d607182430c9201d200dc01b0445276600d99548197006c06549d780364fa24e9c01b32ad273e00d96a69393006c9ed49c180364cba4dcc01b322d26ce00d94e28e33006c38c49b180364e524d7c01b317d0f1600d83c49353006cbef49a380365d8225ac01b0969267600d9764932b006cbc8498f80365d624c5c01b2ec5261e00d975a9307006c82f497b80365c6a4bbc01b27c50c9e00d832692e7006cb26496f8036592a4b3c01b2be90b4e00d82d292c7006ca53495f803651324aec01b283d0d4e00d835292b7006c5274959803650224abc01b27b9255600d938c92a7006c9ae495180364d5a01bc01b006d023600d808c929f16f415b441d82a6408a12ac3f304a902ae055841c92931d2499a8008928f1d2439f87450e6e564249fc385325524f600d93d6924b51840e581b923ed24863c590388f4f014c3d340a181c20282484c6c31ba10a4617182909063091441849058e9a3cd2476c6bd301d23162e2904691371a0cb1c488b8ebe3bca287c75d0a1d025e3c8809687531a841d4486f8c023bda436c7613005216635e8fec909b1af4bf5484b8ea642e2422c36b3271049e0a6812680e30fcc038483b8da63b1a410c4e72e7920261bf82d104520aba25ec6c909791e5e3cb9770900f1d8c42c47f38ec652823f2c75f2e711f4e02096928f771adcbf640fb8036099407d4127820a049a3d3c0e9109907463d3925703a2459a3d3c1bd0376463a3a3c7e3263e0b8caf9868306bd1c6e90e919f036649a2348c1ad229919de33b85750ae22bfa33bcad90afe2d3a325c4a70a7a08da31bc6370c772dc42d68ace8c6f16bc2e18aa88c5f) (ReplayFast.packedGroup 6 0x321a526c3fb2d8d0c9608683251d5e0c7c0774a4b899a0502192c3252d81291e76a90e6948b291495a824924f92916125824f24ed29065208a4504a2090c9514a4594824a6c12392b694830914129824f253d28f69528243257128ee5b1847d08ee37c251cd1e7244206cc8a9494b929607140d781c12289252e63881ad03564522266c51109990aa615494dc868f0d1c0e38f68868f45440e691e2802f441c87a90ff221644140a68307048a0bc41a3400f9296131c00780170e49136e3a784db29b128ce5198a39226610ac8924a39885a10bc9794a33a5de44b4218930088cb44c421692f088bf119422f919693af092c127927890f719cc9b2977c90531d0439c87b70cde0232103c2070926256425c82d907391ffe3af93328d4709bc498465f881a1b54c9a43e18d863722106c6ad0d46197a105c05513ad049e1cf887b110256bc1f0406d824e204c3ff8829041a082c036940c8f3f1014129879f2db528be0f98210945b1ce43a684ea945305bc2a84a278dda5e82511c08b2ff12886018802b04f128762f985f510be198c62648d18be60b8c3bf97a711a127f601689fc943704cc1c781ab0366455250bc2e305ce3432508c281025528362ec923694170b9c67d49df88fa277a503c36b06e63642502c5d923b5280e078808c9403495496b85d925a927fe02b8059065127f601582ec93f3016412d808c932725a4bcf83cb132527d62cf8d2e93e30864b0783570f7907d60fa821684ff0b8c13f49ef988a664c78849e98f4a0ee44fa49e784de4df24f2c7610eca35ba4f1ccdb08e6329a4efc473182d241e24e8907263527763c590aa939b48bc91b86fb247902066a08081185d271e1b68d90937f07240e791ec928317442e792fe926b24d44a049ad935a37341b58ce0935b0dcc1b78c88933707c410c82d10561264e0fa8622931b1afca4f498587121ee24c0c2e333265834321887310e21ef48648853066a3dd24b8c5ad0b5239823d5c5af0f551896a05862492df0a54a4c4969806600d417649658b4216dc60b48c581161542312c625118a3c324a6c2a928921aba4a0cc0106d62f5249ac37306de2f0246cc78d12c9217e42f88d918b909061b987e483cf106420d803683cb079c0f282411392178c38c424183ce07944b74207892612e43de870d073907ae0f58241040e5624acd491b82ea63a21bbc21f0dba0ddc13882e728b24caa46fc0d501a600b4044823490bf217ca008bfa90bf535c62b947f17961b7410f88df18b61e1ca8a87d506d2306435080c704e20b9c150885f107e30d498f88db265605d4c2a8c4091bf51fc5e594d718ae087c36e891b2c36232c61a836904e20b9c46f491ba8fe2f2ca6b8c5718b21934c5988e112365d045f148df91be217a474c78f268d237e0638c1891bb1d3c27583af001123662e18c1891a3191445744fb8eea237c46495310c5a13ec3d048cd9bba364423e8dcc915708d412c825b0f6d2266251840b0772249c45388d70b9a226421a48a7877251e449348a58d6e11f4621489582ee53f2430c36b0521215e76e820318252146c008b92874f0e9c1e7482d820e65aa411c6b711a65ee447347bb81ca5ae2392d6bb085a56f21b1c26f31b221cc1b146878bf61d9c3a746638f12199430bc7670f6d17de39683608bb7198c2fb4523afce5f02283c40b18a215ecb2044d383ba05ca04fc09f017d08ae115866924dd133e15f97a2889f00c41084439807600fc020803d237243dc22791b2886f077c0ed89c885f34a64946862924e50a163b485470f0e1ee2034c0f90931019eb9885e680cb124ca614007807601042bb840b0d6e176c4f8400592d20014003806517021d9c0338bb726921e1c56189c700d21ed43dc8a0b0c860cd41a88a4b06ee10da034c5410b7e2caa033c0650b862b0a032c007000a01940348067050a2e1c3b382f928322cc217cc5bf15910a164b4804100121f049a4878711560a143b38e570f6a1edc293854129f20fbc26882f909a6266a17cc03d05f22a544c98a2107ba087c8de42f98efe17d4020803d0eba128426788a50fee0be41738a1a85f300f41ee91d6850b0be455585bf1621019e03489690c86019c5c38aab05f22c442dc828516762b84a4483d58d424f7a17cd349135a025c4fc852314710a163ae8aab2c86237442889ff13f1019e32189690da21d9c1428ac90a0e2c043ae8041007a019c46e88e1114e214417c8a5106a21e343dc85270a82133c2508b3085f31d742fa87810872208c17c84a11e3a2cc2033d643166215043c587b906a229443c0862d07aa019c2dc8b508a0f0a1456486430d6a25a436885472a4a29443c084390a0e590c3168b3107aa50d4033948f05f22d445478855112e20b2283c8dd10a20be4a1a85bf16610be601f803d066a283c3af82f888730b8450742858ece25a40208009050a0fbc3c393490f821d9c32186b52a2a0e0421c85470a0e266c2df898c8c171e0428745078082002401f803d09a2134c28383dd236a185c8e745079436148c4ee44d3944e148c4f444d182265e5221cd51507020da43c393490f720cd41c885e90ade134421c8a1b086e2772268c03d130a26043af82e128e510e62df8a2713d210de170950c850b1e1c3e084d080d325a42fa8041001201a43e08787050a10dc3b3866b087213462a080973082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3a085c4d503c628a206fcb9101be10bc05a88031126042c22f848498c306dc8f64b938202556406a802d3021135637994d70f0e5454a44854709aa1da435086930b322c2cc4c83c9071255643db44d5aa2a2e4c26a9413269252742a386f3092a0e2c61a4b93830e13563e094890d3a1e1c3b48c6109aa1d3c9a48b471ac250045c94d61834231865d6951497cb27f406a4bcd97ca2f34a168c609a8f2f245f0987d18a5184e22d86cb0c2660acaa14cfb8b2e16642a74a6994d249aa638c38b15a1317655a968f16591bee5c38a6915221bec55546878d0e0f3a62dc10b1f4918461308ac32ffe550c30882132a21316699e849a81b7036c07090f28dff579437f885e98af0c1c9094c518b0215cc6694c4399be33242bd8c9c8dff1bfc9844c41a32206cc9064c35986a2aaa06fc0e501d6037c8774c358df22a42555caab24c930661c887b697f71eb42684be3a4aa47dc183924a97970f3c019979497831d9c089973d0f6d2ee65b6867904c25b4a5d9c14d02ae48125d2cba525912ec613f8f2e975b0e340d4495f8e6a1d2c3a4895e90ff21fcac14babb2e23e4209cc0e702712e9e90f92030df648625d2d2a10c524b025d0c6fb25c92a8634998de95032a845404af386a20e045794ad7939a2e5c56b86fb243e06fc8d04af58b362bd25cfc1c125bd2e6e5cd8a8d0ae62d3a5cdca7716d615ec59c4b97a33648dc0df9218854f0a9c48c40f781ee01125cacb87139a06ac53e8ad50df6487a5c6cb8d244a47dc0e09256972727f406a838e9723446c89a86fb22592bce1c28af2971b2e3491981b523d92e360d794be971301f42aa4b2d965a470a582cb05170d2d76a788554969b06a4ac2838e965b478437d91da960b27345828b4d035e1bec96f4b219bf216e46f24af59daa286e98092c70df64c224c9caf50351136e1e9899309b51a469478b2123b1113e5968261089d0e3e1a3838f22ae06cc8f6438f835a06ac8a7429b81e20112061cb5d14361a441c740b9818602e414d92ba970f4d549284b4d969a48c40d59208813b027405f444dadce11325c1d6e716f92e0622d802f082e539a1d4d329275a07c41d44b7f809e483a5bec6950d4a11425bcc6950d4a116214dc29b2539047e3a58749023d2dde03e855094e7013c5394b7380fa154a5b8c0870aa52db633c8b678116154a5aeca1b23d12d4ebae8afc828b059c0a2435b82e20d6a5a3c167168d2d460ad87d284cb09945014b4d835e06d48f540c3818602e25a5c4a92eba520cc704b499bd639b46f584731c412d1e3e0814329f61e4caed41098eb242440844ac58ca619347164aa7954e2b125a2c5f30bea3d2a5a0c1f3042d029e2fe808904b6033c06986ed014d2cf6369996c96771dacc90465f84de197a561d69d15852cde37782b29667347468a85751a2d2cc66e584771b3d2cb60fa969b0d0d181e3b1860730e6233a595cddf1a1261f4647480582aa2012593c5750b02386a402c15b10092c960aa815b23892c8617892d2963f1ff4b684b198d6a1ae4c764b13b1ca217a588c6b52c665b7a587cf511eb63d22266d5db099a4dea585c59908b2114405e849a8633055418c4b0980a601440269174960300f4020803b21f12ab65568b0094e7014c5394303849e0c0a562cac5234605448d44b05960a06bc0d59200960b48b40da91e496071bccc31847731ad0036218800c955b039c5564b01955a03ac071910c807f00f401f803b21ed2bf601797b6863b07dc18e82ec95f75814c2b4af7b31e65fc42f406d85e201b2085c3f502152b26b32894a92931cd44a44279959209e237cc6f913c60afc4ef8c1130fa2f6257ad58512952bce3c982a495df093c1219248823f047c4aa494b92960d1a576c5ff27d92b96511855481d301040748ae495c7013c5714aa181ce2a82540ca8115412a9e0aa8aa686070c0c4164ae98492093c9204a8181d62a02006c00d15d2004e02087f10ffa10c4b4a801329612ba63fe95ce83eb07d410b86010e9d2b961fd8fa4900b46fc37d91c8878300fc30283ff07810c5618a88052b0d2b8e029805123f9095e02c82570119028621780a095ab2b549174ae18de628ee51d821c95af461491781bf24052b5692881ab24052b46492918f24ae06cc9054a9d953a0872565c02d159300c40c04ac582ae05540a691ee95875a640c04abda11642243a74a0380aa280a51cd699017d252e4a58a39037206d48a14abb83be126a55bc36d19252ad655a930307f24bda55ac40307ea4bf2558c0d901ca45fa556caad01c203a488c4aada21203949274a9b9536456c06c91089557466c0d99218954f056c0a791a481db0154076808c95474d1cb324aa1aace55948bf4a9d8c9a3ca254dc0e101b643ba54ac1dd03c202323f3c6b50ea61f9a548d18524a206cc90143a5874a63cc33283ea95171a5c35484569513508c3ad9568950b277c605847718052a0e127834a94fb48dc53e92648697055cae8834a814f09dc05382b293c71bccb2a89e319392a0606e916294fb06ac90c4a79850202da539c04d229504e606e80e321d50416082813894df53241f483ab875613ca20ec04f083929a690f81b32341202e0aa880a828b04540a24355901e0d52530c7672661017ea0b82d500bd296e28981670aa9294ec7d859a94a30104a584a4f8b4662e21b7c36f06e6) (ReplayFast.packedGroup 6 0x12bc29246778cee2b7c5b5857916712ba6398984295cb1d4cc944ad78f161cdc98a8524958b19945df83ea958703cc24d4ab18c7a0faa551caa30b5616846524aa399aa167c6574a73836e4862511ca230ae215fc6694a23999215e466f49fd8ed21eda024d261235e4954932922507ea0122181d1df25b24b1c90e92e324760c0c94b4865965a27345c88bb32b1a10bc072886492db0ca44fc8e569287315415f8ce08cc3100c330489fac06182244ec76b2bdd20164028b248df72ba491f824b2499196e587865b0ca619147ae828f19d5196e32d864d19c60a3c7a5465b9ea60a3c67240df958a037a30ed7810c3a16dc2d98e5c8c3b399c2de8ed88c2f13944a181a889b31a4c34d82b089ab05548e341e783ce5aca242c03d2871117e35986b910bd0a9e15381b1036e47a2153d223038647d208cc119244a070c8fb423d81e64fea08cc1b118c1037e6b58e308007000c11e845f0a9e05ac08c98c7031e058406f82a688bf000c0b0848508be56140c5445f88be121600184e109ca1bcc1538119090a1874550838b0fb51216379823d15ca0a9e11e800302d6154c00182a702c256140c582a708bf065c00142a780061384272823d02c251fc153845b2d42519c16e42a78006058411e86f3054e5a840cd82dd831a0e3a153d47f00060584270823d29ae1bcc15382dd0bd64c1c06986fa854f000c27384e5047a535c379845f054e1a4c1c687da88bf51fcaa7800302c2060c56b42ddab760b0c4b642a7aefa19ca11ec23d0716545211ec003034608f20c5c18b071d08f600181a50006063400194890d3a1e1c3e0823d054e2a845fd8bc117950a9e08c94890d3a000c3e08787047a1a842b4816126922fec5c985eb28ce0e3a11ed4890232000c0b0869d26921e1ca6b87c109ce13643a7838f01a603540448af313f904660cc800389aa000a06fc2a7071d000e08c80df054e08ec0014193837606dc8a740df8232000c06f958503260e3a06fc45f000608f408c80df29ae1bcc1f795850932126c5398a911772111c2e28a69153631046b0825100820b7454d445f800608f408c94d70de617acadd86fb28fe599216ec0e71af23e9211ec0030f0e2a8c08c823b83220e3a08cc1190726052ea8a8ab08233535ca3f81192d42000cb3286f3030a078cadd8ad682330e34a8a410b88be4f0a06fd30701f217aa001c7c101be000c085816729f65e243c981170faa1a745a385530d3a135c26f8aa08217037c0018cfb000651fc06f81190a9e2cac24294d707de29ccc63814b31a617145b386f317722d74511813918b20e0411d8a41152229a48a38a9b0dee3e9432d83f902150466a3f8119047a0b74242d4670bd50b7608c823d01be51fc98382dc847b08f408c8c70847b046400186f301be535c5dc9471290651fc24285eb0a922b44247838103522b2c5618389042e08f2242c11900061bcc06f94d717724c1c24d86fa8233000c25b947f0de6037ca6b8bb9083e5a84ad983ef2a9e1f6c1c994e117222cb450d85c50c2e2ad408c845f090a227c44e881127ca566cb6a914e96bb00f401d90fc8007000c26ad40129f50b769fd81a8800751fc06f86f3000613545ae859516ce2dc416e4b5d8de62b96a3f8ae489ab135437980032f8651fc06f85eb15c913561cc8003a9ae51fc06f86f30006153c5b88b6d01a62d744b684d50df52d7606f800316572dc45b38b7302de0232001c0df29ae1bcc62b80032b760b0c2ca896d893217aa001cc5701be1bcc00184d5032a2e52001cc57096e51fca6b83ef01be1bcc0d4949d027229cc58c86fb16ba12642e2808918b20e041c4823b154e29045349147153625b40ec8003103e3e94b4f865b0217042c5954c59ad4a0d6c1ce4c5781be2ac60b781e30aa92a6e8fb81cd22cd25b60ec881d101e04a40dd9140854f0a9ca3e89188c3b5f0c2f5461781c62ac226ac5dd16b9046690c81cd2335042e62b92aa81bf54541c584d52912037c0859349023252740698dc903510466a6b84d501be1bcca44810b1536545408c838907021a84349934906d21e1c6ee844518b206a42a6817516a6608430b87670c3a190c337898f152225b4515ca2b0b7e287a4b6d4fd10e623844b68991133e590c4da496d857e03444b64ddd8de6522426a80df02162a6c08c86872b65185e1e7959f0c2d37262cb933c95371a843498aa108aa177462c4687832a0e3a09cc139153504663c387c102ce050c0198119022e1a1a085ca290bbe178cad940dfaa2a0e2c085819501bd36c62ee84948217037ca099349293a042c38d80df26925454a4e810b29ae0fbc26a941307122d4c1e59147154e2c043798dc90b8a17ac24c80d71bba076440e93e514e62a44620824f1f4a36c41f984312da2465a6eed7af2272458421884c91ba337dc2df8de49b931bcc24a8c349b6331041f991289af305540a791a69ac30ffc1fc92ea81bf54541c580de89b705540ad91ca81bf037c26a84db29121a8439b856d0f5a54545c9838129f606a42ee8b9497271bcc24a8af481bf136c26a876707a61eb4a8a83932692553cb9f94d707de28a45c889cd0b8a177c0498a1b01be071c8cd44dbaa2a0e2c08581a91af21774a6b854d09aa522434e86932a2a4d243c387c10de60e041c495dd0f6e136c5c98d609af3042c26a933d269215440b38d6181a6)) (q (ReplayFast.packedGroup 6 0x292cac9839c80db1bcc00b80a108a653a42ab9833011605ac0b881670c0619e40d4879516a611d403684ad30ae1494a4586ad0d4218d41598c3488a70444c9d853f08a6044430b84950ed6129c9948b47276e0984a68951884b756ccb00867b0ce6096c320406d95963b54108921d258e44cc8ef92d9252e0a040364475951656cc3094453831a2e52227c45b09ca145429f84a708b62a2c44e84e3149656941ce432594e64992050c0a1033a02840c88b7f18c10286050838d030e114c4e68ad703922e8218ed013039242ca050c44f063a129c050818d1d5e139c2b38325073a564c164c2c920790c9675783250702439c5fd903c8143005c2278a5b063a12dc23a8a1b17222e1c5568b2d0b96055410e8c5d03b2197440e80a1260511d6227831d0a7e06a49e08115002e296c28a86f3172654840e8837f06460e0431f84750929120e93481bb233d11d6a38845f0cb649ac5fd9308889f0c7425b844f071a0e5c23a8a1b0332061c4e68ba710ca2e7a23ac44f08a71bcc55d444f99c60c7400b86f3092a1bcc5c9947115861c6c5348a9b089e535c5fd444f8b962a721d3c3a71a8e0afc62143a798a215cc2c08b5c863b005c18e81670aad0c7618e801719662e1c0b78556863b005c176c6f3327507a6256932c822356c433d40178f1614f42a282b5002e04443d687b3073a0bb402b819d0332061c0ef9361011a08fc13081e91daa439c84f82fd108d07a64fc87b32b6657240f482b105fa211c5118ad685db005c08887b3073a1eb415a8545033a061c0ef896d05da4b8c90e81c124750bb63c5853d0a8a07a49b08ed483d31eb4ad9845b15161f7431b808d0cde0e9c57683ce8223005c15a853d02220e740ce818703be27349b08af5038e07245c080cf231d044608881e912421f0c1764111802e151429e878b033204c41ce81110f625f9417641e9856a005c3c581e9072e1ec4176983d2fca18dc4378b0485db1ec41cb82b50a7a1e2c57a8c6103222caa0f4c2b50a8a14f43c5839d0f6e06740c381df0e6e1d9c2b389cd165a286c57a86772bca107c22d808d24b60f3c11f8035042e2e4401e8ba71766552c55a804f01ca19243dd4017856a14f43c5879b07120e3440287ad14821f0c25698672fca578c2688a47032205f418e845316320c741c682b5155a1eb41c483690a8a14f43c5879b08ea5274145837f089e0bb457681e9079628cc00b8483243a4ac441892d8802f4944b5186fb002d120e29e83cb14661e2c29283eb0cc629cc5a48b030bae09fc6054475863a18dc3cd8101228e2a4455586ab011a20a437c826107a60dfc51986fe88a72ab455387c30c860da437984152b66116c22986132e12190457183cf2a2200fcaac8969047e522c17e837f228e2a445559369090611d41fa8943271e39ba523d32d2f9e0e3a520c8050f5a0e3415a853d0f1629040c88b2b1daa439caf1811d2a421c6a520c78b0a7a0ad41c688050f5a29045238ac52bc5291e1c68b4c9483068c2688b2b148d20161c68389056a151429e878b14361edc5c387370ece31840c68191165a2014556803d18ae338c9e0851315f60c8c1bf85cb03762904a4e8b0918b6466a671cb87196706dc5d34c5798ae2bd2630cb870362273262bc19115fa5f625e0c9a9065913363c887c10999292eaed8a4a9677274c76a486f82fa21ba544c6bb1511133e35c84ce829b1ad47d84105829a0412558c4ab16750eb620983ac88db038423642d78ebe0b5a25ac7c3096926be3ca89ae90df12b43e1856513165d74350886f03ee2ac44824b2b95162e0426897b503510ad629e86f3056a1254adb8b2a974b440c1409228961f072496591cd105a4a0a56bd2bd039248ba562d03d0362404a53cd269036248ea423d2d923be48ec41692968e67467c93481ad24750b260d881bd200d0ad63798b930569005e16480173176211a37fc38705da0a2c0f486fe8d571aac92546ff906244048d3914f23f602441788a788d5747fc0d9917c856b1bcc24a8abb2b6e2b0c3c585450a7a0ad43e093491a7a1f6455083810dfe2b5c26886ab0e351bfe84f937b0ece00cc1e746ab8352288cb418a90856b1bcc24a8ac32b6e2aec29e86ff0e661a7c3558745168e315c5d28a2305662b141c482b4958b1e2c29e839d0f6e0dfc5e081a926da14945628b0e97832bf4b418bc098af315c81a4a23abca0afc5114ba5a03a06ec7ce46ff8de62b0c55d86ff0712074237fc6f315862aec1ce86ff031a0c941c746ff8dfe1bcc55d839d2bc62b0c0c9c19315351bfe29e86f32b6e2aec1ce81a915fa56c43c587b70ece318428982192d060f3c191837f2e421bfca818ec314460afc5d24c618f161edc3b386f3157656dc56181392b6214f45878b0104321c6c553914714d22a6c02e89d718820ffc2e58fa497432e8496f4c599daa4392490c7b10a8a2484189909e98af4d8cc224a4fb08a16bc5274bfb8b9661125e5c967004e5de2599c54500ae427c28889c096233cdc59982bf13c62c4464f4bc18c6a14925dcc6f315852226930888924b92e56b0084949447288c6598cb90aea32c25c9ced3092909565b691df25b24b1c8cf92fb04aa4bca5bfc6f32b6d2db6029804d232509560ab80dd04a92dae0298b7e96bb0afc6244b478d2e1aa422c4b2badce2de2592c7670cde1eda587c3cf24b6) (q (ReplayFast.packedGroup 6 0x31542bc82b487c70f8c3db861f09710f8e3a88767010215fc1f186c304de525c1d9892b1a5e35dcc148d5887c7217c5ea8bed0d760a421d3c6430ce219ac4e4999127de664c50a43479e4e4ffc7a24255957660fc12a42b19e7e35f47b18ecb18ce09bc171857f2792551212ac0010a7a09541d383e306a20ac41a38f071abe3ab46278dc70ebe15e44844441959606a21f1c78b0f6e0e743b383690562548c1a38f071abe3ab4627826f0af20eca1a3c5a10b563992158cf3d0b463c7a12ac5450a7a1e2c3d6825505620984b84960f29a2084436586652fca009c0188bcb011a5e5435486a10882511c07e861103510ac655d82550f6614f4000839d05622e4c2238347074f3c84c738f3e868f0d1c73885b71e0d0d1e1a395e50b965a8a1a3d133252e4b1c1408325983a167c62242b18f5a3eb41b4864300022e4c15842558f661eb4321841f0a8a1e2c000856f089210fc2228195034a069c0d0859116020e741b482b1164a19945df86232ef2082ca6881f1145e00b409c83eb16120c9437882550d5e40747de8f932056409c810901915de055c1f9896e864b07c43d682b30d3e2ccc1c74255abd61bc4357831d0e8a136c9c78abd20263e1c85e83f304aa11b218eccf31afa3d8c63382b58d860a42158c2b1056a16844f78d5286073d346bd999318c90ad66be8f4f3326319a158cd5f189e664c79542a9b33e2dd212ec25d29a10a6e02a829a81cf12b4c2b400181ce000402a8399291a246419282d284b7585c2e485cb24c906fe35a93891ecd04ae1cc8c7081cf0004066c38b07320742064c78b0a8a010a036c6b52dea3d9a00bc1c722bd000600b8001034201b40ca9011207606ac7fb406d80020334ca2801703421bcc004804109ba13dccba81a5092a107c84490e920763f4c86380e7019235840aa806c819b005c0ca86f3002e00042fe85172ffe27e42fd869d222e56b40d281a7214241c482a90111fa665840954001802e0684000409b813603340e081c5229d03368ab81cb23d9026e8c7920b037e48ca000c017032a005c0d381190a2a005c00084df019a296c29f84a7158a026a027c21d06ba37ea000c0cd0aae059ca7482b100020f2c01780cf071d00060008017019a59b437982b13066096c2ab8171073a059ca74841f009e0e3c22193fd0552034c156844c8563096c00080cd0aae1bcc0b3983329d2005c158859b095a0e3ca21985685631b2c22a9443071d096e06682ec84ab093c51e4223910e0f8a093c6f32b61044606a8100819b000400b80cd0f161eb40ca87b30a8a2b14525839c819b005c0ca8118814f5344bf2404f954e03349329251235e4954888922523ee1eec127804f0ffa2934408925d2d16088a050c3870739026eaed8a4b0e9e2414189839c809313343ec40018002005c02486f31b6264ec224843f088a2c2a024c017032a06846304001802e068400b86f30092144c0008b87092a1bcc5c388a1083e111404d9259222249ac930925d22ce11a40938b1e81372ee45c3406d80a61fb403b887d11220282000c6f300da1254379801700da22840248513034a13dc20f8445014e026c088800103762b0c8c2411183762b0c8d040019ac2000204dc15509b63f54490400184a2039c0298b012d3e1f843f6881f0ffa221c43e80a1224a026c05a85ad0001029e0dd8ac3232d02861cf95af07c501b600b819518c1012600b81950de601245c38ac3068d01263798c61009206ac0d98ac322ad012637991ed035a2b0c8a740178de6005c2fe85fb0092651445186730a7a00241d78b7d00bb2cec8724049802e00241d786f3056a01240ce8b792e01012637990e5207633642e59598802f01240c386f3002e0284024805d02de06741cb838d0c864d840cc81df13f201b4088867b0ce65efcb0786cd05622b5c18e80a704a904464fc93610aae129c379876b156213cc41581110562015c28a825b047e0232158d2c72266477c91d929725b22844958425b9e862c6456b831d2bb6050417e89c1011e0ac479b83a70516277c12d42b1961e2e9212dd12d2a96589a12acb19055e20ec1d38b10822326fc90581c3246501b64fc93610aae129c22d95c92b66227441582b11a7a19cc069879504b6144c5cb83030b92611202ec19902de155c2539701113a0442024c06d0322095403680a1002e1bcc9b0844f096e14fc0d181190a2a296c229957715020174a2b8ac514f2074452583890ed60124a628bfa88a7296c28a853f017a58044fc86732b4a19041ce869f2f4a138c525444f8aae0c960b3811884ab2dfc036c0a1002e1bcc27b845300da129c29f8475031a2d4c227832500ae145452d93c104aa1f0cc2b988b13161a844e0972b0ed619ca12ad3c1022a12dca9681810202042cb4c823f04ce0984404839d007e0c7c30784e31466095444485cb1bd1183e3a78abd0df24352192c6f3002e0284229806d08ea06342278b1916a605d425386430c1e619cc2b988b02fa18dc35686a1006e0c94581819305c65274a2182c3045e575c4dc83690de62c0c51d875906c2531c4388b3111925d02307c6130de6064c307867b0ce61b34053460f8c26129c379876b09e6183c30b87950586139a30bcf992a8618cc43d4613a07a06dc7fc444f8a7e5804227867b0112139ea45819288eb14fc25381a909ce046456285151d5e) (ReplayFast.packedGroup 6 0x136e79f84fd1b8d13365038ca0892b0bc41408bd889230024218842b1ef911d698d8d9d05f5029607980a488a7484c90f862923fd113e361826f0fd511361fa83fb25cd0b3e79198851e4d095e00483ff07e64312120c3710fc907d61718d0b30de35ea068c4fd1b9503263ac87571a7d029e56f8b59077229da024cf2b07723892022c0490e921e2c7a18049014e274c068853d2dce15143c5804518b1029e02486a501ce029a022c6a50d2a1cd406496510089032634e86950e221c5416795e6814f034429e80492dce1a7435286950e6a15142cd8a530922032405340d180921e2c00080d10bf61d243a187352a7a07d482a40d18a7a0124b73869d0d4a1a5439a878b00020904213946d071203443db98fb2ffe126a120c0490b5e0aaa024c5450092090422682bb072a0e2c16d895705aa27fc12b8a37135649c414e8b5a889b090400080490a8a2d8415d838b05a660f466d8f3f06fa09c46af888f10e6210ca838e70888706041c7431da5f657c49584241848201241c5983c84830904024854505a30e641c5895700ae015456842418092151429e800107320e2c168824108850b4616882d31406015c5684241800209042bf85af32860c72221cecb1d922bc41698cb707c230aa120c2411ec50f8e2d183b38b5a39921bbc75f1a690956a6f86bb300e24aa053c9c90e2101263c580a700924ecc12a432585ce0b8c6814303818e0dda12ad3490a7a0004068c0d130ce0654c3240d19daa0344606830304aa16e472543039aa6333c13fc371052103460688ec88093029c3c593b30a7a00040248ead0b5a392a024c0a7307e0124000825584fe0954c1e427f9ce216e478342558afe0da41c0890f05ce0c943ae89f68093029c2a2853d000201247648aff0dce1b24420871509222722024c0a726920004024983f01a21b9c42040d199e23cf47448f1f04e20dc42b881770a4501263c586430f5a1ecc02493b3269233c46bd8371263a0c0c4398663164a23847ab8af301a2376a11cc6bb10bd0866650941119d1044679e8fb9189d029e2a2853d0f16149c10c80a70e2e593c32187ad0f660444221839d06d208e412a827f076634d461399931d510ece1d9846d18150ece361826f08a6160ca0883b31ab509fe7148d6318a61b145d842558e2e1ecc1ce83690a7a15143d681110cce190cb27827f04aa0f8c6028bdb0ffe30a21f1c6c304de0f84351844d0db216041d98d3884ab14f4b2787170c86199c3d6854502221ecc1ce836904fe1d742bf896b12464c4499d93a10b4216ac12d81a704aa306a13fc78b07c63aec69f8c2d2e8609fa1f1c44f18220f8c610444f8b5634b4cc98e7c85631afc13f423981020ac411c8f448563113c1588c1308db504442f44438c6e10da1f1d83110bd0ac64f286c304de27dc1d9872d1a3e23fc6b742399c8663dc7aa4111ac9e1c5c3648715276a1a84c7d82b5079e077c05e802f0221029e29e80010472029c2d78d5f1d5a3cf46278e250ebe0b8c2c18fe0814f08e429e80011e7e35f47b18ecb18ce38f47ed8c0d0afe09bc7a795171256248c44b8e8b0ece3d8c2bf878b081264242cf97e3075e3c8499186630cca0d5c0538620847308e415880011ce216dcc1f8f06856308e400085a10b5660fc73242418b563a2211cc53d00023cfc15881752bda639c79042198482125422182190e7611bc29e878b092e5cfc04483e30b5e11b469a8c271bf63924754826f0dbe08e2236c46d182e302c42f858311da4e2ca6f446d88a6160caa2892b1246225c99d846d1a4a23b46ad446d8eba160c4848fdb111e370c32c8cd688a7345c71082e30406509499d91bb111e363432c8c9c80f324ac03c9924889b37f464b875b0cb25e5c6c342558e7614f43c58255095a039cc6787b32bc20e7416f836913ed09562cd82551a45086612084970886090424a873b0a7a1e2c04483e30432113461085ab18a5113629e844d1cea358c7148eb11e5e1b7c20486c5077209bc2f987f52635113629e844d0b56393a226c26f089a34746968d6d0dbe23ca226c53d07a611342d58e7c889b080c89d85ab1be5110e12084950e7611bc29e878b092e5cfc3d7808901e60f8c0408443089e11346118c1318aa217ca6f938b0f49113e2c1857f1c55113629e80812a8a24ac44b844d1a3e34bc4768d6e889b14f4040954512464cec13786c30f160ecc12a8369032a0e74490894a8887360c7a28c6d1da2390c04483e31d2227a47aa43e380721d9c30d94d129b5095613786c305c60ecc1b2836902ea0e740d487b109a109062a2853d0f160954248983f04810d1e101933b28490ad6335970b13910906364907b056a4dd41a3941704820f8c6648b391d3630fc7828d5106e6223c25c808d0eba1b0c2fa877905c60a444398871164a43249fb8f03097e4c6a1f1c9650d860f8c2db8e4887c715e42db8ca71a4a0e9e1b98290848316841d395e5178e09045ef43a787c22a8a1a3c6430cd6272433b8347155216dc59c43478b422cfc4f98f7b12c10ad6364907b0a4e0d1c15a8369074e0e741f18841282e1edc93f87510ece0ebc0408443088f0dc467044438afe110c6ac8c4b152e3c5a221c57f0946132c45489290b3e537c73f43e393922b3c2dc8b54874f1ecc1a884b9282e27441b58a56856b0d1c1d3941707c63acc7868ce11aca)))) (q (q (ReplayFast.packedGroup 6 0x3b54819900d03563fca3f6c1a5001d12560d1800e81d743842ea90d8801f1254075800f003e184c39e87350f6a417434a87ed00120ebc35285fb0322116405389d31daa435c7e784c7176a662461348b580f6125a075c0eb0c26125612f8d1914c21cf42fd85fd0e6a069c1c483950f6a5294379907100a2422451e842700120104cad8495334252622e9d98f1eb23ad2213c0112036038c7b740eb803e1a7468c835107125e1421389ad14a5003e3f6801f00120ebc53280eb16fa174c45a8191001e12446fd8a03898613247e648b581d64f1400483af16fa1fb400f879b1daa280a075c195072a01accc58a650f361cf439a87b51412099c28b97ff1a32254412f8331148222d2035c011205a03ac80d401fb2fa007c0358169116d1efe00485fb14da2b4c1dc8b16803f1cf439a87b914b61efc0b4873d0bf617f439a87b504ce52942498983003e015443f47bf8e7a1cd43dc806b8e9200241d787bf14b61cf42fd85fd0e6a1ed413394a50926656cb78801f31d601aa24ac495001122de08787430262063c13c48b594c21e6c004804127763e9445b902f14ae22d2520c009147a4204ca48fc084932904cc182492085291e5238d67205d0136029804d1f45299600483fb07fa432a4afc73d0e860164104955f12bd2986b39966a801f1e6c00490d7219a3f3c0078f8094b717bc0d285ef0b8a069c00490dd07fa1e6c00490dd21a63f4c0078f8494af00241d78abe94a71e6c00490ad1f8a59648024a4b84c219d2523c15f02ba407a520d98320e901ae39a873d0f7212e40358ad2947b0924121903e92eb08741ae8974947718a458e4a37843a2d643238b5a94676664cb0885e945f01fcc984a25944a407c0a88fd8944b053c0ad8fe494371b9c50a4a0da2464a0c14092bc9297105450646f982820e3a1e6d2df0bb24b82199c753129506e636386c90799036e06d8a3c835f1be40dc81af22ad0cb6199832c8f631ec491c444b88961eba50ac7172b861c5224ac3f307fa4302216c42d092913c6000800282871cc427841178286051c01881172c5128465d5901a853f1b8414f47a58f4a44c2506c49709c513ce25384f289ab28340ad84d4941b494c0ab91ac8fdf1fbc67c4a078e621cdc28f4a0380123f3c806965921ad27fe10796cc93e7259c6aa48cd97b62fa419d8bd6899b13344d688cd08fa0dac67949ef82ae056c8d545458a8a02324efc66514c1274610e8d6509fa34124e6c261042126fe65c833b192126e6253956d305925be25484ee92db05c42a844f989f260524b5c76509425f2a4b4c9691bce11f472d496988ee55224b3cd330676340a4b2c26f2fc5252e32698bd270e053244fd7ef10e501b615f806c8c6718cc61746318d66227a2d9c6310b6e16cc72d46319cca16f476b44fbb0d616cc2db8ca286f3193427d4311843e0de436c85f505c21dec848863110b6142c18849438ea61d7c6a549418ea662f222bc48d0d92115a490c7531b021d7c7b249199b563a4c19d8ed892233c9419d8dc0920b3a8c27e8da2850f1ae415f826d050d23ce733833b1b2d23b660f84fd17e12376138837327990d9e38e836689e31cfc27848ab8ea61e82395c77f0e53128441943678e521c8c39583670ac1228676684fd1b4d20ce17187652add1fbe64884fd19e918b6c2f8e8c88f33a3c728833b1b4111763b8984e84e732bc65584fd190908862fa86b50ea619343b999290fce24ac49488e111a62324bfd862d0dfa5fcc3d0824307b211e422e815f0fde239c030883304e209cc19d822082130b8c084489d8ed6624a062c2e1018917de2fb97dc89f762ccbc584ce85ff5fcc17f84fa91231b2c1e4876b2ef10ccebc783329113194c45742b98836106415c803684f31cf413c487d994e4a146cc48658ef6508c495892911c22324432487b8dd20b54b5848658c8e2194c55486f8c9a1f9a432c4ff0f41211e25095a090771d7c94a43778eba0dda418c7532c7a551a415c78305ce4fda414c3c912cd207e2d88e7083ef07dc4554315809a0c52402c6990d421c3a3ffc7370e7e1eda3abcba125790eae1f889110755024604882950ead1fd64ff8bc081b7091412792a081b3036c06c91668fdb1cd43a4998700111d1692991ad05e24912297c7450a5e5f5a3a2ce971d9909e639a874b0e922372054c0a904f11bee37d87448f63283491247a5a22217648964757849e589a37dc9410df51d164a0926683e707ccabe457d8e8a2bfc3a2857d15191d162bf858114c91bfe512813715a51bee2e692648df348948b381c524ad1bc608b831f02911b3669285bd1a891aae3d58ee90b7e39da354c75f16ad1a7e17d98250f8d10f635d875b087919ee3af82e30fd5198e26491dc8cbb021c24d44eb8e7e13aa32dc36d180119263c682a48c7f08cc194463586ea650a319c2bf1975188ecb999071da118863ae875b0ebe34da11cc6c30471187ec648f648c2f0d3c1a6808c8c27439486e85d5207518462f982e32f4e4c6a2e4c26f1a4d03e607c960a8a47148c2e4460f8ed253522e4d2690b9e4c122d5d2e10baa495a2cdd59305e50f0e3b483c281f3171c2e585c924c5027e07c809e8a47171c2e5926689c71a64350871489bf137c2bf85811c01137e71d857d1d910f0600483c10fa6412226ec009075e4154838995f33325a02068c0d11e89) (q (ReplayFast.packedGroup 6 0x3fd403a90c4819756e40078a2f00b6016402b80fb0bfa438483690c31f6a28ea056c00f0bf617f45438a7f0c8e29ea034c05b00ae003c517874301f609e4adc87bf110a01642fe8a8714fe0a6c2959562804340ec15982a904ca092403486950d3a1c4407b89570e7a1d2c2fe860102d6059cb3780210f9e040a034c5fd0bfe0fac034848f00120ebc07d8b79083e1a943a485650bf617f405684b71292152428c898f047e0c6412f8953333e4044ccc82aa815b1cf407d800f00120ebc3a480ad09923f4c0b585530a4a64dc065406980120cc421880691f090cc600780df19b10ace81d800f0bfa17ec339826532b2656cc98823f0d3a0ef4bb682490e9203ec2e280090bfe1cd415984b731c20c6421881a31f090c660088009218e2d4485042b38022003c8018fdd3262098411f808b2eda1d2439e8009008217c42a9852526da0c647d281d907e64124847800b1f8d037e00785fd0bf6037c7178a551c690aae2ad8f0e855303ec2f5429b801e17ec2fe95ca84cb03ec2f440ad801e02b2124c0fb21c9082602c85fb0c0255f40214169ab72003c517805b00ae17ec2fe8b2316f62e3c52a888481f7068407d41038012010481d90e920e21374008831907fe2094bb340ff801e4de207dc195207606c480840f781fe25da00fc01f20b2093c82d40ad99b2006e00785fb0bfa3ae400785fb0bfa3ada007c0f7015a006c007804501f6178c0248b7681f702b402280f70036016c02b800f00120ebc34e8b7d033a06644a487bf2912385c15584910b86297a053d5b900b6015c00485fb0f7e029c2be8fb480eb130c20e401b801e02b40b780450036178c2a880f7009306644a4401b8e7a1cd400d80490f6d006e056800f00120ebc3d980fb003603dc5be8199033a274c4a4807509222c842648fd281ef068400740ad809265f203ac009075e2df4841909b20a243347c0842d1f9d0136501800880930e5c007404380120ebc2fd85fd33320aa200dc73d0d3a17ec34a85fd0e6a1c5452587b6801f00241d78043009a01d400d873d0e6a0124007905d01fe03dc24d400f80361cf439a93eb001e01140248043003601340d1816b04ca15448728491031a27649e28a77173615d45384049801e01340b5873d0e6a006c14d8049031a1a9c35280ad019621fa026c01b00861cf439a8949009a2e0c82e93ea809b010c4a4800f008a01345bb805c81ef4fcc3db404d88aa006a024c54d0e7a1cd407b80232f61006e0218009075e013403a8043003601340d1800f008a01240b58551014300241d786a52cfe5bfc03d89d880eb068c5bc404d801e010c00d804512922ddc2a88167009a00241d78b79032264dc08f404d801e011400d804312922ddc59d804321c9012634a869d009a1c4c0218009075e2df400d873d0bf61cd43db994521ca097c0248949034612440b48e2e8093137c0248eac809b010c00483af16fa006c2fe800f008a1a742fd86950e2a145c33a855104c2252487281a30922013481d85d721a50136cb08c0a80371cf439a801b009a1edc0d1825f041101360078547003606342e285fd0bfe01141f8800900821ecc5da82490346109c9b68a2528f665a4cd6804d203640a47fd8f6f32fe405c1f98074809b51ec00480411f4a0fcc7f381ab2011006e007854d0a8e171402185fd0bfe01141f88009075e1cf42fd873506aa01343db825f04ae0cc400d966321ca3f4c26485d30012010400881551f49013634e800f06aa522402185470b8a011435387b3176a0134081867112b259dca2080a082072ed412485c50bfa17fc1f88009075e1a7435286a70bf61a5430088a32ffe65047ee8499304264dc01b958502060acc2438fbb0a7228442648c74890f004418c800900823e940ec83f3103a3f1c40784c92e510d5602185ea809b17c4819909b1f9e414426a801100160762021c1a5008501162a0804480871a74a44800f0086177402285dd0d4a1d24c2b8624809300242fd80488087013439e873500861eda18cc15502b63f0a026c319032a013218cc69d0bf61a542fe966f04c21c5433a404d8086003c18c85fd0bfe121c02283f1009a002481d90d320aa3f4c80890a104960d54b45448786321156007873d0e6a153414d903b03763eca18cc043001e1a7434a87150492145c18c80450aa212dc3cd873d0e921d2c39a8abd1fa64284caf8a828633010c5ce800f0bfa17fc2a083f11fba069c22a4043832a010a104c009075e17ec5194169801243b482a4043801e1ecc12f81710e7a17f42ff873502d2177400d804512da3f7c1f884b70662095c0d383190086015c00a820920750c667ef8009075e17ec2138af704133f4c18c901082d3003c3d9825f0bfa17fc0b4804507e20cc40d3820912be3f7c22ac009008240ec8698fd320223e140aa8a4c8413003c3d9869d0d2a1c3c00485fb0bfa651482a90e90c0a3d1c68c999e82d3003c3d9869d0d2a1c3c12f817100120ebc39e86a50e9217ec2fe85ff0e6a15043ea83f10ada0aac2d981a7328a257c14d999f0216666473c404d809a08247ee401f848a090c83a400f8e6a1cf43dc800f02d222dc22a87430fda09e4007936d2f9a00241d786a50d2a125422c93c502d2007c39e87350f6a121c76a80f301851156007818d001e007c00483af0d4a1d0c34a849508aa1fb413c93c526da) (ReplayFast.packedGroup 6 0x6f40e781d1244a54b48fb43c1b17a248c98883211ccd0d0635a83c30eba62f449588d307820d24321834131dd0f065ab83c087871b4c1ba801318490f062e18d968337162c1988f210b2a3a9c2cb83c1122217b46ac853319aa0dfc0cd81d08783162c2cb8e1f0b2a3a9c1e08dc10ade0eea1e0c78d06a20d243dc86430ece504478b43bb8eba644c625439f8b7237d21aac7772a6d0cc62dd833086930d443de43318b2a165c1988ed11c8605dc6c182e311fa31b2198c5950b2e15bc19883491c7a1ad468f801d82ee1d7417187cd003a248c34795cc86935eac198406d8dae01b21a0c46f29650cc62dc8e50863316d474c43178d7a1b1442f42ff99760cec64942bd894e60b2159d84d11f10ab69fd819285570e741b495528553093c424834880d3170403440d98b860362125d467055a092a14dc115278252a44994279847a064a132c4e70231002600495c6813f002404f425f80125aba12bc0092bb9092e004894c8493002426840a580120292077c00901dd091e0048ee4847f00244e0422380125f9210ac009213d08260049542840f002458d41ff8012563a08ec0090239075600495da835f0024af141858012135a0b4c0090ab904b600488ee82270024089411f80121aba081c0090e9d03fe36186c1182503ee72c8d950c163912064c0c916c503de7508d330d52368a07ac7530eba3b3a075c149028e00ac04380ce81d31d4c43240df9db616fc73440d98b82394a065d3a915a1032679084fd1b7502dec538e6a815f1d4cc5e892911921b4432682ff109502b63b986d1315d029e2fa864d021102861b88cee811f0dc467b40758d42106c4bd863c80e700242cd406b9b3e34b419c8e8c80d3170c72e401780d201ac00b922080d706c40dd915280d30da40d740618dc2237202ec7630c2101460f28206803715c400d40158b260052027c0af01b1013625583c2809313dc4a7404382be27ba020c753019100865a0899a803f1d8c468401b8ec2226200ac6cb1365004e36186a280231d84453400f849620b2004c00f01f6004400a807d00260024024855680130054065874301f609e4009801100120ebc053867716f206149e2401581f6004400a816f0026003c00483af0d4a006c07e85571292065cb3f401b81f6274c1248013002200241d78b7d00923b5200ac24901f6274c3a182790026004400483af1daa06745bc401383c600460078009075e17ec2fe8601002201fc02c805b145e004c7ac903716ea085481240138022015c00a800f145e01f402d8059009601fc00d85fb0bfa180400f8a3700261754010841f100208440208557096e07541e04041801e28bc02d8059001217ec2fe904f2ac618145ba40218026004400d801f00f603ec00483af0d4a02b4010967f09210086008807d00f601fc51c40138022006c00780cb002613dc5c4401f801e0044517805700aa3fd40d98fae8027003c517805b04ae015c00a8059009603ec00480411fe641b486190e1029e091c1cf862904461f82008c01b01f6003c00483af003e0044c9b8955002605acb67401381f6004400483af326e007c5bc801b001e25242ab81670322047a008c0130022006c124805d01f602844a4401184920044321869d0d2a004c248870f01bd004e07d801b049201740d189488023092400f801b01f6002430085ff008612dc4a48013004240dc008812d006e023c3d78f83086202d43fe93e51102207402685cb00220762026c00900e6053c1dd8ff5073e65d486240218036004c07f84968027007c07d8043129205ac25b82490036003c00485fb0bfa18042ff804d206e40b4cac80ff004227e41fd842b00d65a4411f8261202e407c80a8051025a00dc04781a31ede65fc00980b70682303a026c0fb129212dc00483af0bfa18042ff804d216e433c0968037011e068c7c18725073e0fac862404d81f6252400785fb0bfa65640109691047e09840d18491009a175c15e404d801e00242fd821d14ea38846058d17330a0d0410180e92099010e124801f0036003ca749501004240dc0218497219d010e00780090856175c0274021801e64c200fc01b01f6003c00483af0e8617ec2fe8279003e25d40108b79008601842bf8571009a14649e2800f0bf617f47918ec30c8e3c52030c0430036003c2fe874301f609e42fd801f12ea01844e98ec30c8e3a7475d406181f6003c766981f13a63a8a02ec0fb1675010e07d801b001e17f43a182790bf6007c4ba90330b9e435a00fc01f0e8603ec13c801b001201042fd85fd21c240dc86c801101d60ff4261815d1d522b744e98e9b1d6215ecaf2804300c21f4c27b83ef2189010e2fd8601047e07fc18b401f8e8603ec13c801b001e00241d785fd0bfe008420f8b7d20ba663480183eb0c26291c00f821d06ba3aac72490c7073e1f4c1ee8011162a40ba010c74301f609e402e801b801e1cf43a4802100b2016c51782a900363d0c5b984b700d2107c81d88010632097c0214069855200840078a2f0d2a1a7403d805b09320824388401b801e28bc02d80570b8a03ec00487430bf656e413c80cb0036123403487bf110a01d42c183b9170901d60128023001e17ec4c38af90c8e2b9a00dc0cb0e8603ec13c800f145e016c02c805700121cf434e8169100201d400d80f50986558c428407584ae0054004804121b2))) (q (ReplayFast.packedGroup 6 0x150424840399106115c01c848d0d9215342a384510b1202f415a445188a2150412a44518f0e1b9c22887d688af123422b85930a8e179222bc0390cd6165c25e445187160ef201cc03903ca00e424688050b2e115c364845100521574b8e83cf1f52151c0cb95b48abb009c03f82108073123440285970d9211442f785470aba01fc0148027079e084401c455db18612342cb85ef0a9a255a29cc7bd073617ba28cc6ef0fb9145e3c18728860f45f4183914e8a1f14ec25d44e7826e0d5226ec54912ad135e0ea937a89a3150400144bb81be17a2258c21d06bb0d741bb44ab886e306212fd3a304bd125636193252e8a0a0a248c057287501cec0580732951123e0ea814886ef34d475897332be6248c99d837705c6309c137960d03921faa243c78b044511e61e485992981109e35b97da874f1b4443742c99c220e9c7098d13084e38341648e0f269214cc64c42c9884e38346f386d50d6a344c1d38e13059217145358a67044261f470588e91931109e6898c0704de1b0c3af83a71c26109c3c997571b11109e1d393b31c250eee3a9877130950e9e6f386df06ea004c6034331815e179a164ce09059216bc70942c98592344c7088e0930de383429996df193224ac9a488d31c1e379c0a686430c9a569c70542c99b123844689875f30c2301a15bc78b0ed2129c08142ab8bea1dfc4239642814f1dcc05342a38daa23aa14bd3270f8a22220c7c2e718dd023e13282a30776023c16c82db01420a5ca3389830c2e04f40b9818f071d0a5e132808f0bda02862a18956811f0a8c1dd80510ade165c2ca858b011e124c30b839d06d20a5c15b8331073a0da43b882ab0cfa1a1437086df2e5e20ec639408f8bda099429d805105460a5c2ee858b0b2e1c5c321852707761e642b783a706d20e7419a819505922e34288831302061db4b0e837501fe023c05087cd0ee65b0a1d3c7170c860a5c15b8427066316ec1a08330856f03fc3e6892311764cec15b83a6884f1dc441843bba7c20b541a6834f13064ed418c87172b5217b2169cb8d297a005a151c26501be150c2ee805112ae1c64151838705a50a8e32185dd276a1ac42c5853b0a4e15bc23c83bb0b760a8c21343bb890e0eea23cc75308f21dc4b1f4479877616e423c44878b7216ec747426584ca50042c5825486330b549da837f04661362132c0df00a216545b894fb04c90b4eb5f839c855b0ab408c40f78eb6644a028c051015e03dca0085470a82162c18c995100a202bc2a3854d01ee50041a882d30b2e162c2a08319090e1ad42c58597280215bc1d3848f003a320a247c1770eba1ad41b88291117e347a243c6351d9638f479081770ff6319a18cc5b30b821b4c1ba80130b7630c2169c2d3327d0c0e2da831881ef162c02880af0a8e150407b94d700064d244878455090e32dc72583031d7d121e778850e88ab3b5c18cc5bf1cc903de2c58051015e151c2a0856f08aa03dc1dd848706320db43ae82e70b6a27dc61e44878b6a36da07bc56f0b7603dc3ae8b570b8236aa22ac051015e151c2c585410ade115477d85b50775115602880af0a82162c2d9442da4ae06dc905442b86e22ada20ec7390655014602883f18a82162cb9b8254856f05dc2fb425581b20ada028c0df0f1a50fc2c585950b2e15bcc37865906a20d24a5987b90ce211bc2498051047202340d28369286204f406c808104aa0e9a06cc5bb01b10e9e6ac827f19a90cc67928d55074e334207dcdbf06763c8a06fc0af01ea03ecb0d858b083a037a07dc0af01ea0fc42ca82972c3603ec19885950b1615bc21640fbac36165407d858b0b2a586c21543f1815e5cdc07ac0f507e2162cc7c8f2687e316ec07a858b318103d622a8595090e0fc407a856f1b52644c6174487890e11541f885950b2e15bc24799970d820cec00e8d0c891f16e474744878b1611541f8859512223a9a22ac3f10b16165422a8905090e13f42db8d92890f16dc726445587e2162c2dd85c311e5109e6de8909188d09562138df5194238ccc998254884f1b049cf892b112e5bec1dc8ce91cfe64ccc0343f1815e162c2ca85970ade0fc419283bb084e1ba416a96b10c4210b47f084550c861c5c3de846d8712014222ac46d181110b66d199131849109e1c3805112e50eee75383bb1b810fc605785950b2e15bc1f885ed09261ba416a84b92d625ba42dd862101fe285c04087cd0b72128c4948e852a1636821f8c0af070e01442f643c18e761e2cc2083c102ca1ef4478944700110d0636186c118110bfe64d8ccb178e3f6c63c419b85fe33da057c19b068202bca00859707e2162c06f40af833650041a0819b015e243c2cb858b1c321b042ca8ea10ade109c19d8b62884f4d246a98861199d02be1a0819b0b2e0fc42c585950ade109c2b785950b1602bc215c9190b7e23ca057cea31b463a4c05794d71d3d109e35a9349084e10ac21686b506e20a442df8d42885b321c25d8cbc8857365c65288611a45109e9a48da319622184699434183360d0421380970839109e2cb83f1083b16e41fdc5b51cbd0d060cd94010336165c1a083f18f22535c2f69731078312c41f5942930810d060cd859501f7535c2da85b901f50cc62da85b91c89066e2c5833103366304793419b8662162c1a0962303350d060cd83310b1616542b783410546170c1e083690392) (q (ReplayFast.packedGroup 6 0x125c37382cd2926081c13582dd07ba119c235993516e90b7655789e10d7620ea166cb4307ba2a920e5c05b00ae4be42ea94ab00aa00f402d81cb071a4b6a150c4f7227a015401e805b00ae2bac54c83dd018e484c4cc83850dfd075625b85290afe2ddc982410b821618dc02a805703a7078c0c9410b8216015418081d3059a015c90581d50702287a0ead13d1566016402b920b23fe0e0c10f899083a7042c180805b00aa00f417782dd03aa074c063839107060e0483282a08613016c02c805725fa245c2828452860344f402d805500fe0c04184879b0cf20dc44de89b50c9a00f497e930308c22642184c301227a015c03f8371138a0db4579898886030da489e805b00fe14643c887870cf20c045d18b99158e2cbc1898bae860344f41b485190f0e015402c82af05760c2418043138c9a5172184c36900aa016415785190f0e0aec1c2913d06120db4524430986121b6c1894309947e0bbc18481d4862721bc1b68a4286032ae455983a715810b360e6803c83ab015401e805b00ae541490941d3a5be118496d419f8b2a46c2085c05b00aa042c0cf9737159e07540e98aa883ab5cdc56781650685067e02a805b02162b1c01e805706020c4c54c819f2c362b3c18d82cd039a07542c1921c8637162c166419f80b601540858a99158201f40148a9f0aa60cf429585ed0bca297c1e592ff033e1192189c3010b2a5f82180c05b00aa042c55485a9153e586c31b42ef80aa00f402d80592556118495642dd80aa016ca5d803d00ae2aac0d9846124250a8696a846125a109de02d94df25f62c5ca018b7484eb160c1bb42638d86038a122c5bf166907fe317855683b3015402b80250046110a0eac05b00ae5c5c256974b0a4a2a1c27e87991431074e2d385a1153e18bc55241c5b0a614a459441c18a7612420d8d86f0dce44f402a807f05aa0e0ca514073a9061e4425687c30a7a1da409689dd05de075403983a50b1e183a0c1d5b529e613b428d876b31e5014e2f4818300a5065e6209160831f170c2dc8f268317495c0d89232830b0b8c0c74163925e5b7a0aec7590eaa35b20abc765303905562b485670d421cfc3ea41519afe053e9d38d55029e51fca0094d718fe34246b9827106e21b7410f8d2b018e16fc1508d4b107e24dcc32414f9b0234ac1ba86df00262fa2094c5492a39043628e8a07094e6354a60410786ea10aa082c4d70a2a53ea07ec53d0005038ec8787c681c301e4af940a58f325d4c119930f0dda09d413b83e7135e26a409f953a80e30454a75404f8e6213aa01ec03d23120e5c8b3803d2312015c8a78389036a463a01ec05900ae453c18380a500e2013c01e9140809f01c4052805900ae0c1c8be8245229e054419a805b232e27544f697cd06521e6425384b70a4213942709191233e0fcc07090f3001a038c02783930015038602b8197031501c6013807f00e2015c178914103320b72052c057229e016c285919680e308448b9403d90320412007d4e9008a4cf2005c00b24a2003c901803d245e07040c2403d8016494401e96e5230900f60059251001e480c0e58184801f061c0cc91c3001e055c01e400f801e00f695c922f0722053c96180fd00ae185c070400fa45e04344068887029e4b0c07e816300ae00f4845808d02aa4afc007812909ee144c960807108d202948c2400f82aa4afc0b18057029e4b0c07e808d245e043440a8869066a06648e18107258a40c41fe800f05fa554427b8535289e27e40e292a082ab058c02b814f258603f4046922f021a2054434819923860554962815d028e0bf4007c00f13b649e413092c882bb0554917810d102e231c0cc815d0342129c25b92c5258e56d4a79855b0b8e146c3b58585083e63ca0e2c301030b0e3495e415d82c6053c9618335258a00f40ae84b10b8e4b1c2229615079600cc9af415d8f161ee498a88f082ab058c02b814f258603f4046803d211604a4077851521160614af48ad682535384462876903fd04360cc91c3020e058c01e8129096e068496395610219053e0cc91c302c600f40c3922f020e0e5c95c8157033a068488d92c7085e1eec3fe88110252558425b810da58a28a4077c0450aad03860b1814100564af40ef81c5019e4612029c4a729ed00f60f192510017002c0db92028017002c0dd81b1037a461491792bd031a0454b6e91c3258a173c01e8191032a446c96380e1098a202a01ed1c32572045496285cf03a60bc493c81952a424b1c2f484c506ee5204276896f0c325812005c1bd257a053c0b3908b037606c48c2922f022a4f04a5a9597063e0c8c0779585223603848e180db257200f49608053021a421c0aa81d91f4a002c1fc83f324f24b24b8492be82ab06c491781bb230a1744961837f0479053e0de92bd22ba06c4917410da11605740ad814f02aa4b1495c920323863abc086816106360c4c41085110205085650291dc82db1c342f741658a821e2c0b294190e6e55d43de816d08da1c5a0b6c16d0a8205943de82630f16506439b957506920d6406f89830a7105b62a081650f7a0e6c2a081650f7a05b438b99270926254c248927106a60f020b2c2b50ce215040b28a07152a17b425d813d1305059615a86710f16150439d87b902ca12bc54a82b50ce2199c2a085ed0976260c1f5916482cb1e2c2a081030a3e05941898214856b) (ReplayFast.packedGroup 6 0x2234102824d8b721222102c6f303db078c19840959a3e0e4c6a080951256244c6c140959a821af42bb83b90816432444b8927086a54fc12680e50806081404a889b104e07b2102cd4107721af444b953f081615dc21a80e50b8a180c4f28a0f142617cc69386f508c641cc6c1815911524fe20acc4a30aee0ee44368159099507b60f6889b04090e4e4fa8d6486e7128c13782e30fe60d9443988752192230498d84c90ac1089e11381f886b353ec75795b4829f1d7c3a9814e86a70584a7d8149128e13bc276803329e90d0e2cb813530560d0605e8058854b0d443c6873b0ed250d412f962b11aa0a92193c7312dc50c7e3b0947709950c7623b8d848627381418086b50626325cc3e8d108637466caa788e5293a29f2189c313063d0b5e3bc82d6862b0dd400943018636325c18e8e031c0a0c9c70383011bfe1dcc36e8314864f3804b0d8dd086370c6c18fd47f1c0d0c6e18d8e04863b380470297371c0e0c6e1808dff0db21de418ac2d71a210c0670083011c0e0c4e2e18de48603586c1808e0730de30141808e070f1e344417c8e031b0e1f5c1b4838b11ee63746fe43019bee16f46f242f99c0a206cb5e861b1bfa344435d8a632be601e460242dd83ca1c5c2f782db05b201ea166c2f9059a3a9c7528d3305ba368cc378ea12dbe248c99d83012c1a3092180cd3305f23a941668ea705ba368cc378ea12dbe0dc41808cb085f30be475382dd0626368c1c2837119610c4e612826f05f23a9c1898ea11a660b74b068da310e60e144218cb130ee391a189c3151d4e0be617c8312862b61bc189c2dd1b450c061668ea7184a4d24491933b1256234c1bb86b51d46391c7d883012a12368a180c6430c9a569c74f42f99d4a0be41e18ea085f30be47528d3306023a8c3b8875f2ea10c261ba94268603079432c42f99d4a32c41b982f91a66223c9ea893b08ba170475181651d250be613886e106e63a8435a893085df4f5449795f285bb3a94699875f30c23092166c5af06ed0b2e06e8a14856b1d643b88cdc814b151c3c482212e05008e01180a48543008c26e42998046143a13dc023095509de01184ba811f008c04740f5804603d2050c0230141037e01180de84cb008c132405180460142135c0230a890916011882883cf008c0f3424380462a520f2c02303c908fe01184368443008c4b14207804624f20ffc023139d07ce01189c883b3008c11f4015804600520eac0231361072e01183c4838b008c4d441c18046268a0d8c0230969054e011899c826b008c4c7410b8046262a06ec02313050236011832680ff008c4b9407d8046257203dc02312b5016e0118958806f008c01b40598046023202bc0230971015690d91f70bb24862025d63326fd00f636a822080531b9c08f4023804600a2013c75f029d008e02b805503a6016c02b851d00fa008c02c81fe8047009c01140298686008a013c5bb0b5e2ce2011c04b004600f2012c58b02a9008e03f973700fe078c085807b0932165c15a80250046009c01485e909a22c8c2df8f4080ff01fc373986f0362586c085848d227a037409a858b0e5e055438881750c86054c55985bf1639054e5158939133e16fc4c84135a27a04d42dc85b5153d04d65a78b4312c22a9453883411462269c136988281bb01fc1c588ca80ff042c03d84990b2e078c03e85e900fe497ca41855280ff078c0ec403d80aa2ef401e807f160e015c1c7892502ea55744bf403d8096042c2f18491166a016c02b803d09fe140c909403d80aa00f4025810b00ae178c0e6921a80ff012c56781c104890166085807b2906125a025c10b0c76012c03d97370935012e03d810b092e126c02584450b321644225913d00fa12c42ab807f07da002cb0d80dd00b2167c54c405980aa00f402d805900ae071490d92af25f2167c9789131052a090c1f98a9f026a0c5206ec05b15b22d0c5868aa50a5238da03fc07b092e126c36486e70f8210fc08f8445227a009c420891f03e601fc1c596f880ff01fc5a1859f156501fe03e855700b6016448b807f038a2b4a03fc05b00b2245c260830905f214b43028f2c8097012c02a803d021601ec24d8ac7018e06c44e5404b80aa00f4085807b0096126c55480c7036226aa025d13d0216072c03f815316ee2b4c2bf93050a6207143c3805b25f64c141fb805925622c74314862b063a17d44a28055007a01ec025849b153e0fb4379943f08ce002c58b827701ba0a5412182cb0d763b7413d892a82a701ec3c893b3093501fe02d805700fe1e447cc407f839644f4085807d00f62c740ea855516521d4c14c849b153e1b9c03f8575161a524c9de8207162e05d413589ed05c61aec3f5407f883e12dc02a803d00b60164025805700fe4ac490e92fb063a4c141ed83d907da17840a9800b25e603741218a50853322d408541d5821601ec24b810b00f6126c0e5810b0dce582458b86bb03aa15d458693bd040e05d4135867b13d90756b048b170d7644f458e8a9f0db617d402a803d00b6016495892fb063a075423383ed1256239c1358299166e267a0e5c1cb00ae487402d850b25f50756b0482768397042c03d81cb22d6126a0e5c57509ee0754150805b00ae072c909921b0baa47dc89e810b00f6125c16681872779072e2ba84f703aa0a8489e8055007a042c03d81cb0a12143428290db0936))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec37983510f1a0bf43cd800f0ed25494a95854b13fa0a9446a827b04be07cc100960f01ae1c2402180ed023212dc005818d032a2a9c01f98f107560d1415489d70696475c43396a30f4e552a021c23b0201003e03d824d00de09ac2e2972d0de60d4417e879b001e1ef44f88671047e010c38482088087002c07c8a01032a06940d38043068a1ec455688630552203cb5197f70429003e022800f145215440b382ac80df171403d835100de09f4126972d2e6e1e342d7827f9ebe3d546368371263a0b8c158898110e21da40228ed102ae3c0213ec24d0b8a5cb4b9b878d047209f43b495250a960a9446a827b06d20804364828f05224c7417185812676304c4c68e3284fb0934b968239051e5cb4b9b80812e5a08e42bf827e84d71714128c07b06a201be33386e52dd201bc38b8841008a4fd2126d72d00f65cdc1a882510cce1b94b15907b2dd201bcc6787ff10821d443588527049a09ac13e857f0b020be213ec7cd125624a486488a904fa265c65a8079178909f6171827d19d22f546508901111509f62d0985705fd09ae6738bd31972327c4f48cac84a35cdc12885af19f10946b96973704a216bc6744251849a5cdc3c685af19de2f541018251198e1dfc1298cbb0ed20a941b482b084a717cc3af82e309421fdc0084251ae5a5cdc1a8952b008a02043de857f0c863dea126d7370b5e320a112cd171ab650446b1420986a207dcb799737041223c4a239857149d0826b9b82058d561eac4b841f780f60d441ce878d0e760a2c02281f70402021c1564201808a01ec39d878d06a20e740fb82012cca08ea100c04500f601641a8878d0aa227f43b4972d0e7608040c6949d032a04045a5870504110806022878d00f61cec1a8839d023207de0b381af28b5060e415887080ff30fc6a889811e0501ee03d838b284101ee1cc82db05aa01fc03d838701a6065400b41738e7207da0b6c6cb068505a63ac8470828b1a2c1b3411585d600c408a832c81270c1c8c4407b85aa024c1cc838b032201ec16881671591045e2a58058812701ec08b807f01260e640d4814507160b6c16a93fb15a1024e03d816b05a101ee1cc82db05b201fc1ca807b05aa1ef438581f30e0e045c1c596f30e76024c0b9816901eb4ea400b409387160634049407b80f603d40b687bc822f0e5416c82db04d65ba408b819511e22d4c1f5411787160b6416d826b0f7a1c2c383873b05aa0e640b4801680ff0e2c1a8839905b20b5416d811703e61c343338649027a059c03f818283df3d540038f2683071bec355411786a21e3416c82d505b6395c3de832702ce01144a8881b022d05ee398841c82f30e0498641598f1601143dc411d823a0602091c2770bd202bc2c5986f04a903be05785e881cb4f9447140b58166178c0b780ee8167178c51440b1894e060a04ac6f3015d024ea8a85670c4901be3c4866713f90176369847e80a714b496e403ba20243cc0d991108037194c10186308033161c9b0975d00a5001e003801b0b2e00640f198188037156452740198032006c6be8bed04de1acc30189e50be6360c2bc87cd124634bc20682a280370064251860313ca17cc171801b18ce59745d486bf04de3d8c2bc87cd1ef62a5c44589f7002224ac49483b704a61fdc41c88530f3a0c14c34848505f5006e00386b30c0600644f2801b003a31b200dc2e3083e09bcae6826f04061acc17188cf106a213ca1289fb115e61a417d8bbb0caa195c092805c8033180c040401185c65092003c007012a1d8c30185f30102128c0088a93151e304c35f820305c609bc01d806f287a61a4144825100ba006c05a81250ffa0bec3f9882f10aa213c0bc90c926761fdc306960d076200640f7830b0526024a037c2e304061afc3b18837107221e4429892b0c1a0bec26495171c85017613782e304061afc25187630fe21ff402e806f051220dc41a885306f64cec17a960d0f3a0c1424240938c4e0892037c01b0169017613782e304061afc3b187f313d605ec05a403b894610141ff831f0af2390a00dc093081e0dca008c6030102128c00380950ec60ee42bb801b0b8a01bc1018fdb0ff2213400888d7007602c4456815917760b8c02e89070a021e7a037c603010215dc1dc86bd0816001c04a876312f225f40378c6c8037006c62a859f1845006e10186bd1fb6006c7a2406f8f9a4dcc49589292192225c454892708765bec0ac82010126100c0728fe2800f001c1cf401d8af20072003c5b5049a15dc04a8763081601bc23782050de6128c47f8527000e07b4c294007894621642bb88ff0ec6102c03780e508fa100446188cf11765eb446b88ad10da05641dc8123012611cc23780070be614dc45888b3110e4f9405983370fee0b9413e83e507462b343ef427d9186233c359827c866f230c29b88b9119e1acc3798727100e0cdc3c2827d8da25bb413e97a8866f149c19b96db03da2dba126c2050d6602543b18ed10af662f449588d32fb63942102c095040a0c4c768857b1ef630ba102c205012a390c2bc8856840b02544618859119e22ecbd68577094623fc205876300de173420080e5040a59c440188930499081604a8577118621e4494951731f102563018d1f1a82102c2bb89e509460e4c2e2809510b2230c47f806f01ca233c46b8527080211bc45d88ad2f5a21b40ac97f71026) (q (ReplayFast.packedGroup 6 0x12c405682e309421d9413294d705421e0c15c95f310763fc449142b98d6a4d043288b628543128427b8dd70bea1dfc41d86c10d6a363c19e8b6284cb02b417184a10eca09946f0877b06ea6122132c0ad0eca2b6c0e740b58d86019a056c151015a0cec67e80b50b7e340205ac151015a02d4258833b0b5a33f210ac5a3096102d60a880ad034a27cc19d85b919f902b669f815119fe0104c3088cc8133519caa785ee80cf02b404c8bf900ce2ff4059826517fe02d45f98583067a2fba05ac215180202645fc806717fa1b9c0f18265015a15bc5ff82a117de0d4c2bd8bf702aa51fc13c80b48543078ca4a82a10779019e0338c01042b0854132c09917f2069416340ad84ca2fdc5f880ad0b6e3002132c0ad180202645fc81a5042b17045fa40ad81322fe45ff81e300ce2ff4b0d8265015a2fdc012947f05720852033c09917f2078c03382c797ee02b62dc8bf0813316b45f840779192234c47086c304de1fac36887730c9a0e9cb769531015a5fcc3d088a5058a0b1c1d080990abe0fdc0af841100ed01be3b5806e866350cc7a285a91e010bae0038d6e822722bc13d410382265a6c08142e98d9a359212bc16704ad010e2c68042848f259449141e78b1e091c17582e903cd0c1e1839992865f16d46dc432d83c609da18fc26d1072208c143430b838a091a0f4c48703d205fc0e2430784061afc3b1826f05c621cc43890c91072214c98d943d30d2127417d83ff049e1212182d48b0e3501be9948bbf00dd0bfe101887910a611d217cc18d0acd04c609898510cc64bc2159d6f70f7a58b4027422b8da60acc37e422788361ab439c81a50a860374115944715d204fc113803684474d840f08222845f6334b0f822f13290bd6097813485cb54e40b081a881bf0fc406f418f831e39a42dd8e9085bf2b54a4e8a9085b312b4a31815331165daa13ec409272e244a11ac1e301dd00860a38149011600cc01882350041019e033827c85a31cfcb2241e18e9a0ba408d81c0839f378463598611ec906962c593610572162c9b081e3034a5ff2038c1cf037a47da033c58b2fc21bccba5806703c21262033d4632892064c379858b2e964d84038968300ce4f0215cc0712d0609da023c7c90f961c7c3908683008e0d92111c7990445071e29d800280971ad402541c38386071c8a640b19d5e02c41a942b196c630ac19d8bfc855b1bcc19840018002153a154c1210fe50a961b684e685470b8c444826f313d0a4e1998c8c85130ae42b6427f929615b213dc27f1b5e09ec6e7961b2ebe375213fc5bf1b3509f6001827684f709ec6ea8dd328fe322c1da987d1a0d09ee6e986d3062a217a135c26100b106ce0d9917284d30634325425180ae1ef2126c6f30cb909161749890847f33e40638e90839b45540e691e884771dac9a94225ae6e535caac4219ab0a0aba10bc5830af60b3210ad49d0e35082e6ab8dbf06723c8a006c4c907fe00320dbd139037606dc89b42099142187a014c7c10051080603d839c83ef07dc732859d1cb507de2d2859f1dad04c60989850835f1704164405783ca04042498056816715bc0f280b30bd104c6262990c816717ac0b28547016604c4a0981a5ae32064a098c1650a8e0fc405981310352059401c8547016655dc1c7800f29f504c62a3936d0a9a124c0b280b3071e033c0158130820317bc06fc00f01bd02d613285ea80ff0f2436593ad2b6e1162037c1f10041010e20a82450a96524a010c3e90c81003e1a8973700f65cb4010804300fe0da4037800f02ca02d464185c118ed02d62a3803902ca0da439d878d02024f5405a98f504360b7c19781af2f121c5c018805b042e09a2080c92f020217046a68d3112260b22080cd411b06244c68f40b584e2606c05a85c11b06347c07f951b1a5d02d61388d4d059208e4a8d8d20801f01fc1b4806f0042010c00797371aca0114366407f80f6010c0108351073a011415281e5145101be021807b06a21e3403786430e2e27f403f80450aa202d4b44907a81db0b8c1a3960c816b0d443c6806f0c8627f4010800f00fe0ddc021807b0e2e5cb4b9b80b30aa2231405a80ed0b8232fa076d68903ed02d67748b451e721cac670407f80de190c03d83510ffe633cb9b816530ae0952037c0432e5a01ecb9b807f02ca151c076806f016903b6333822b00b61c5a05ac0b518da170461d40b585c6664cb068ebb1e9225ac776407f8042003cb96825100de3cbccc98c5280df01ec0218021001e5cb41a8878d00de08fc38b89fd016901beb9b804500de01fc66b9993179101fe01c854701da17042e18ca280df01ec02282392e6e0a442b7806f0bd6016c3388255319e1ffcc2b406f80de1704ccd406f9866664c76f404380425cb403d973706a21e343de96e9047e0e741b4804302ca01bc02f807e81db08e4040821905c60a4498e85831c7221c203fc07f04fe33e203fc5c118762604776406f82ca5cdc02f8d830b82353202fc0510bd1010e1a8807b0f7a08fc1ce836900425cdc33886432a4a5bccb74800f2e5a0ddc021805f044a1b24104405f86ee017c7978239052200742c1807f2c8a388202fc3770be626046268c5318aa1de411c8291106612fc303404399ae2f2401fc98118f50086374865906fe5cb403d835130e208fc010871700be65ec105400f80de09ac2e2873b2e5a) (ReplayFast.packedGroup 6 0x4440fb8175004a043422a41f78222043407d8369022a557418f41d9821a04542da801d1a91048608683b6805f5d3c98782330f2e1bb4017410d824204340ec85bb1af9076608a801d82ee007417186830d020d9443b9782821b048408881f71e4235f4086974b0c6a076471e41f784220dd40fb42118b8634a20fbc11103b207dcba585c31bdd07de62282e3316e04520ecc2e3022a1d742c1863913ee05d4bce8c44824304440728b63012e0cec48741118242044425b9687096104860ec8121022a1d7466d8dc706d6045417389f7189d076625b84b12692044679f81111abd04862b781150af23c1c2c18e251da60cf208bc5bf1ce1040ea8a84b0817b1d9c332971d2f321a4cc06406f8406094a021c04302064ca4a388261079201bc2c98eeb09da151c2a493b7026a0ea2037d471265209841088043079201bc0ec84150b3213b49db8117017a116c55d844080df040c021806f0d420762037c3c905b601ba021c103290607dc02181030b264ca4a388261079219e4090804f02d60052090c593265251c413082f50751010e021946f0242040ca388643265207ec08a82f10d8609bc1cd8d491aa635c469485f50db6590c206890c87371b0c090932903f61d7c171869e85e304545f38c5f183a30dc3af82e305f63694b2142db8b323baa081c4a7020507662cc807e82071dac365932928e20f242cc847904c213cc29e853f276e01643ca80bd08b22d1c20b841303b2040a08ac2db022a3c7a16dc39b32363cf40d280971ec6170c744402fa99200bc01a87392ef21a6cbbf41bd837a0fa216ac3f5259e4a2417891d283db0e2c0f6412b8ee21dec12e40a181420e2c16a82db0732034c00b40a180e206541cf80a105aa504cb88812a873f01c41cc85e8853f16542f442078b560e7a0d9c1b323f507be14f916683db03ec038418b9cc6007469241439eaa31b41018d8281e31d9c0f740e7808a1ef2066c73f0e6266040a1407181ce03341c5839900e254e40c540e7810e0e2c1cc818b29160742066c3990716062c066838b0732039ca9681d081cf0e2c1cc8070819b0e2c1cc807103da0e2c0668399096203c40e840cd877e03343cc813d027e0e2c0738399083610642b1803704b64ce410343bf895a0e2c1cc83be819b12b41c58399019a0efe2b6841b277e005a066c1ed019a0e640ca96830a4507b61ca838b073208040228159077e07b2066c4b1019a03c6078948b31d105be10e8b271e4615cc71f414b83c605bc0a58551030e63a4312414b871a052a1dbcf3b328d0ed629784b0839f078c7b2815105c6248463581cf089e0dfc0ba818a8763053cc3043ab8d5a52b21a0c8f70cda0b2a02bc7b300ad0be62c782f9046d090e121827685375004c3294d705350b4616887d4814b164c0524015868200521b9ca4f31d2163c1b940758d5a00c401a88bd0c2a01d21d0c6a10d5a1e64292944704622d92135c26b0f7901c6038842c83db1cdc0f6839907161beca8a984531164efc0e84225844a1ef21bed61b046b14ec11a43379ce60624c4d431f983a16fc61b429fa33a17648cd42879ac631ec6b283e117c107f6a9980ce839b00b410841c3838607320bdc9df29925332072c541046902be0138c6902f62f42030c38b0015009e01380af0d7201847b28069b0fa0542030c0690d7203942d785bb00c20874791840728c503961be815104da1b5c15f86b9264e1d7cba3892b29a6125441c884311a61c8c3bc81fd050e0a7c2678703063e0392057c02719ee109467a4027804e0cdc057821d0b5a32aa072d6d101ca198219bc17b02a20dc4b068873108661e4746402787160e0400582bf19ea323c013986084bb3bf461c825d1dfe0c5412e8eff0dbe3972181c26f0d86349c2bd8873125663d4390949684bf0dd4a63425d84be0974661425f9dfa0e1412f425d9dfa09745b1986f04bf36cc61c894330c1097677e817b8a66054207dd47d015d032e07d82cc815f60f405786e7261a0ec4472949d2a9e2e32057c17b019660f405783ab08a902bec1e80af0bbe09940e8417bb07a032c2ac817b0606396a0bdd83d0196156419b41158b723a22065d83d00064f643e083a3015e0eac0658793261a078c2f7801715a20454713953902c2022cb988afd1596060449f80bb09ea05ec12f8aa107424eac12e86792e4d032ec1e80030746032a1d8d83d0197078c06543ab8fb21f6c39f85f8815f0e8cc1e80af2d4a062404d43a38132553c05743a183c602bc1ce809915a2389c00b439fa4d25864971425f84be0b9471387672db10e6e1cd8ef884f309e408c439b8b7e3a22065c0cb002d026e00b955101350e4ec5a934b319d0dce0bf84ad02165dac2b2407b80f65ac21b3c5a905910b6649596de821b06941bf82d8816302c40864223844606921adc59503510d2e0f1808e868f00cc015813f0fe90d16a198f4484eb188c71582751e890d0e7128e190aea38ea0fbc1f71e0e207c771433d9ce216fc77143378b7e16e476b4333b00a386c2c182cc85df1b9c9f342c782620dda15ccf391e8a3ba47988d650efe094a0dec7c309662bb20c5c18b037a072491242a1827e12b42b698170511096612c835a84cb2394a4e8b8c816b02b417184a10eca09943ba833b05720a840e480b505de0d7a15cc6830d1a20ea150c7eb06ca19fc8ac42658b52))) (q (ReplayFast.packedGroup 6 0x1e4c3a08731095207640508383009e3c242c3872f03c64f7c2f4820d2eba04a409683930a92009406e98e104c2043c0fc81c0809f0ecc1c180a10532520c3c787910f0e1e4c3a0858f02165204356836b07520e4c0fc96a93216155402743f3a44e490c0d591f883e72f8cb51806683bb07740f9825087e30224069424b8f82092c177433386663c8c71f85771d990fb66e6986118a9012e368864d00950fae11a824a81a3034410e43e98f0e03f4b7b43e78a8203ba1f2cf451aca315454b8f3087c73e3463641138226019a1a0c4a905f108ae11586b50d72170c61042118de60842090c6f3024100961a0802480af015c01240a1814200921c9c39300490e8e37983a286970d2c01243ddab3a0092072c6f301c90bbe177802481df1bcc0774227844e0092023c047004902ce0598024805300a4012407f8de601fa100c20100490406080802484ff09fc012425184a200921edc3f10049003e007802481b7036c012404380860092165c2cb00490f6643d8024807300e4012416582ca0092047c08f00490f5e9f0802487ab4ec40124319863200921e2ca1b00490f0e44e8024837306e40124009801200921e0ca1500490efe37997d2877b1bcc26643b78de625a21d9c8cb004901ee03d80248753138c01243a58de661b21cfc6f32f850e6e379939c87171bcc274406580ca00921b9c5db00490daec67802485871bcc1614359b24e00920ffc1ff004907ce0f98024868f21040124343877a009219ed3b500490cdec508024863f61bc012430191ee009217ad8270049037606e802485e35cdc01242e7ab82009216ed61b00490b6ea1f8024856341ec012405b80b60092150c73b00490a6ea0b802485334ecc01242938de619e212fc66d004909063358024847319a401242378cce009211ac70900490796382802483c31ba401241d98dce00920ebc6e50049074e3648024837b1b1c01241738ce200920aec48d0049056e37986728297124c012412d8e2a0092094c7110049045e38b8024822b1d643a98c80822332246488c850526323a086c39102961ee200cc53b0031037e3b5847881b7011c16e40c98ea60572063c1e3053102c62ca812881271e641a3404783ca037a021c0a13185009606d8093004a16e47454025812615640128115008e15d42bd8043284602c41bb829b068502c608a80432846024c023857b004a032405880c7264e08d46154043812605dc491933b008603ec1b4838129fa243a021c093022a011c2bd85750ab200945af83770686010c7958c4f00f2357a023c09302ee0454023892311764cec2dc85f70b460da407d8e70819316d404940858a761654253878b0c963abc290853b0b2a1da4a6080c9074a021206dc5bb012503262a385950441031e08a8d49264e30da058c02505e234ea049c0b1018e07640498b63022a1d4cc308c4e8163031c05881170219031e06381d905fa024c0648b63022a03ec1c18ccf04e20da43a9938127aa24bc17a40c783c202c4063858702aa076417e82db06b251fca4e81d2818f024c08a8b630ea6076417e98610561024e0f09515071207840ec82fd02224d24a8a838b0f0e1f0c05880250016024c65b8cc1195226ec4db876905b604b4b7b8137091e336c0b9814b240a036c5f1815b03ae06f4a4c83d72425024e0f081110f0e02c40128093018e08dc2df8e4a846f02c408881e10f0e0b6c19e40c7804a3a5416d8ee2812707840ec82fd02224d243c387c3016200942d48e951cb61da409680c7091e05cc5f2809283c302c41db41119aa607640888f2115b60452088c3b31e0e00941668285066a03ec1b480b11dae076409b878305ce0c3c42d931f022102c6058831e8223542462240b183b2078417e81a5004a02c40888376816307640f082fd034a02c429e8b6305fa136c2d7990081630bf4a41858f016107860f082318b1e619a0f0c2fd034a00941bb81150f224d1c65b812103c205d4b9a8d3b09be09020f0c11516c600943c89347196e0bf40d2837711b64f5449794ff307e0c020ecc23906d6097c48787990b1e076446c8f090a76518c0a9822303c260d435686a1288e08c40fc876b2e4507662c78337022a0e6c11b837f054216bc6be875f03b2090211bc58f066e04541cd8237029e0dcc31a92e303b316042d78d7d03b238f21cdcf3f0b8639c21b9c58f066e0dca11bc58f095a079c29e818d046d0cde1c0989a854333cc2d78cda84bf243c012825f03c60ddc2d78ecb07020cda12fc115004a12b4b2283010d82097c1c0837f1d960a3c65b425f804a34ec25681152c8a622c18086c10736097c0ba82a101aa005a12fc1150d820b8c3af8025012e097a1cdc0251a762e340ba8097022a0b8c3af802504bf097c765436b84720c7e01282cd046a0f8c78342f5804a0b3408a94230f8e3c4436080431c310bc668d80431ad10b6e1ea87d48537010c79541178b52045a11cc90f28020eda108c37f261e00bcbba96350c7e058453741f782ea159a0ecc2e3022a4ef40218175089e04545e7823930f904462d78eca804b07640888115004a15fc6be82e30eba07dc633826f292e248c99d988683ef07640888115004a15fc171875d13ee319a0ecc5af0049048614d80451d8104460888791268e00942d681150afe34a41208ca8822300942d4810d8b5a396a012c12103b2) (q (ReplayFast.packedGroup 6 0x545405385b9015502665f58c8106f235d2006c00d013264547144099801a006470e85b91be501962a3859500ca07742f4400d81fa078c09c80190012003404b84d101ca048a006c13901f60e0c1c083690012078c00c80c70b2a071c00683530132054c01383890509054e35a875331620e3a09cc1391a3e0b8c3af81390032387c0bb844f182500be1bf802e81fb054c07e81391826347c13786b52dbe19ec491933b01ff0724b0640fd8272055470f816b001e03f468f800d02f2328407f942c82f304e468f875f001e36441ec8e331826644ca84856f04ea21c4254817882d704e40aa8e1f1c821d4c0b582751a3e0b8c609891b089d05ae09c8e411a3e304c3a987c912464cec17194e5039227da0aac1390b4638aa0a9c1530b4616e46f4415382a60554178831f1c36362c3a9816a82ab34540aa8d8b0ebe05aec308c0882ab345429983851935054e0aa831304620d9c0a9413786da04dc9034153804a05541898d170b1e01cc1648153043a2b9402585331252388c64e885d04220a946c64153804a000c3c3815282ab009435a84b702aa12c4a8a934906d23274a168d1682ab16b401285a905921e449a386b51a1e61f464a4139832e055409c816b001e1b4c35a828f062a2f0a0b5c189003206940b58d14834b062400c8197034a16ec64d41a582720f84c518c0e832f06240aa81e3032e06941f381ae834b05540c48197003204e42dd83750776386a0cbc37f03c6078400780a1021e61c41a680dd06320f020c4c5af30b105e63b482fe82ab04e40aa8adb1a1e1b7c6e28bd882d716dc687415582aa16bc6c641558b7600646c54139827200642dd8e1c827316bc71440a7814e39a2081c6b91bc63a4444f931681fb0dd44e340cb98a6337c6b1916d1e5d01de0e9833c80e701ccb22807308de1644b9a873f032256cc3ea4073804a03f423e80730ade01dc570813901960e04081802508fa11dc6f98941125223245c593d91bd904e607e8073004a01dc570833b0207163c09c407780ee009407e847d2d0e032a03bc02501fa11f423b8df300e61ad42b787cb12464cec942807681fb00945818025074a1ad407e807512464cec081858f09522a140fb94e481fb040c012878701fa054ea8a83892ded040e01283a50d6a0ddc25881030eba15bc58187cd12464cecc568077a692278a039c02508fa11dc6f98b030ebe01cc012847d08ee37cc35a8a5d14b2040c09c82e32dbe61f449589291246278c0a9836906da032ca8a821115c2300c03b8dec82a7009423e84771be65b7c491933b2c1a2a12039c02508fa11dc6f986b5020604e4254989b00e60da45818567029e05d4a65413986ee11f41894103804a12dc0818153095a2c0c2b3876502ea04e423e84771be61ad4a654153896e00940a984b1074a1ad49a489e330fa2c0a081c3693136040c0a9c0250b520eda09ccb0305c60ddc1d287652705043e050839c82130cd415940ef970e2e9c0da875680eb053c3e340318e3654e4399401983c600c42c582232eba518c0a9974b0bd617a400c85410a861db403a8227041e07fa03ac0310b1617a42a1946302a606943cc82230a825d2c00c876d095a0e8403a85eb289211bc203979d02ea24741cf970d167a0b0c0e8800b06d20c8c1d58b19015e03bc5e68363057e560467740ef8c9a012c8d0822b047d033e00180ee8063162c0188153005a033c07985ea8063064c0a980312f12162c2f440cb863a363205ace4f0a52397a056c1270525029e04b83fb06fa168c73a4097a9ae010404b80a7004e16e47278e831cbe128c2fa864d0efe14ac0848d2c8153393c19d8d9e814f025c7348027059a010476d94af1e321bac0bc80ca812f010404b9401059a02d448c4097804e01042dc80970b6a391204bc33b0b6a50046ca4041804e025c0bb80a901f634f40f180ef06d21bac2938041014e1ad4a6583810159029e2dc8e4f1d0634b425180a68153085404bc0a9012e032a055c5ad1e1502a601382cd067602a404b8d968153009c05485ad096102a627b85c528da34f437580a9199a26944d0803c81531ad4c3e809712cd009e01385a3043a03ec1c180ae804f02a4623802707620e146de40a99d1a16e4791404fa85a33da004c1e3001100a625b82170aee032a006c2e31415002616e8025063e09dca7d8009001a043ca908192801b0c7c13b800902d60b74a7d94d705e207641c780a128fe0fc4165400980120b7418f827729f60e3ca6b82f101f60284a3f966506b62eb45b385dd0789002616e831f04ee53ec19b80fb004a1f0457e80a128fe06540c883890bd602a4553949d05be02ac0148009036e1c6c01d91470272093c0dc8a69001a065a012c04f03c6013ca3f80a129ae0bc418f82dd03b20b44012827729f62d9c2a983c102d61774a3381b702aa5d741e5871b0322065c2648313086200ea096c9bf19e9013e0ec812d031207e41c081d91a7a0764096818903f25cd4027838f128e051c2b6990b0d320bba027c1d9025a06240fc802505e212c4027838328ce1bea0fcd4ef261a07065c680eb002d0626096829901421cfc0ef827e825b0ecc012804f05e212c409681c10706062413c86fa8383009417884b1009e0a64050873f0a46159420a965b075104b616e83812751013e01281d91a7a0bc42a7402585320ecca41878f0f0e) (ReplayFast.packedGroup 6 0x9c3ac801b0006002418f8dad30c230ca016c79100060a62013c0030012006c01298748037000c01280c7005a000c01980270496074c0068581003500b60018033004e092c0e981bd063e0bc400480250059009e00182f10b52009c16e825c804f00cc1b4947f00060c7c012801b007e1d4c2c08575001a0c94013864300aa1d1c48a9741190e098c03340559a0661845ef403f807e16b4696403f8006009418f947f0066026c1c481f506d204dc1af887110ba02ac19c987b06a9006e2d18003004a0c7ca3f832500660da4178801b001200fc1058d57189236fc669884531ba3c641b98f14807f1d4c4fb8bdf0fca2f1a019c003076500c63969528805b05bc01685a3188e3c8c07b8f12805b168c6de40278006076405083468043581c006401b8006002400d82f10961006e00182f10b4616b40018025059a0c7c479400383da026c001801b01f60e041c1949d01aa0e8c015937b0231006e0f6800309e2006c0138031096200849ec802d0f220af49a387dd01a64d9434982c3292100b627880270062008404d87c103da000c00d84b10ed600b45c68033070a0992016c0a3032a0634016403389e2009c0188021013603d2018c7872a2a1d9c4c24027803613c40f68003004e0874a8a9349071208940694027804e217c00d8c5317c213c41ae86530a662a245e483af019a4d1a013c01b09e207b400180c10136009c258821d004200fc398873f0f261e4406683af006205d45c681491d5e00cccd2403f803607b400180c1004e00843ec403180622b946b182a31e5d00c6495892321924cecafd94e51ab500b6ada896f0239009e278951507121ef4321934902721d9c065845f0ea20fa41bb8369007e1b5c15f96ef107e1fa43f189030f9a1c042bc80730061008600d8381070601840108be118a614cc5e44021843a0afc08a8cdf30c2322200dc4f103da000c04d9585003654549a4838907025274a3380d301aa1ef446f87b1010e00b401589cd0041006e0f680030136006c0138055049a5c6407981fd1719015600d802709e207b4001809b01f209940ca83850381009e0f6800301360e041c1949d01d6046200dc1ed00065614278809b00360e241c08383293a237ca3380d301aa1ec4044808700560734010c14103e606ac02a401b89e256fc2d6801b0d6a01d4491933b0b46348c60a9509315a365c1c28ca48037009c3e88041014e04cc04b80df0daa11dc6248d570192006a001c09b03a20e24010800301ce0e0c04d80af013213c4a4d81bb2971000e010838307020e241b4809b0fa2000c3de800b015e0244329864d0dee02b4be3821b03e20314572804116264ca409682bf00ce0cec61640c592464cec494885d07060e041b480cf00ce03144968bdc819f0afc137818506bd02b65e682bf04de045467697571919024653493a92241008604d80210122033c04cc01906fa025a048c021070213c404884b1013202b475794d713721dac0ad40ad8136064a04cc09b03260e040a386f1128e0efc11d808b05250246278802100160e0c1c083890136535c05798b5015a03e450081ef0ade06540d3922b0f4a0a5404881150222618419c80988043190c1c1838107120da404d83e902721d9c3d68021065a04840a9810d032a03e412693c100c2288c38d410d86d20e0c321838907d204e43b387ad00420e04196812102a6026c37d8381071204e43d6832d07060fa43b3809b0f820934b65812716fe65e408686eb087e112408f8a210df1054e22f80cb06ee062c2dc8c3f006300fc781916d1aa100860188191004100c60188021871204e43b3878701360e3c1c18381028e0e2c3758020821b2eb49b6838e80630e2409c87ad0ece27c41f4864307060e041b4809b27520654018801900e61c6c0a9810d02aa2f6c5e29923185905562bf85a91875054e22f837702a600fc36b82bf0e0223ec47c931f107a50dc43e403f807e335a0a9ca1d00ce2f846198517179100c61c481390f5a1d9c4f8818d01360e049d49431032a0fa41c18afd15960f3ca5b80cf058e60ec01885d503e504e63c3815900061ee200dc01b1e29026e0c3838d28fe5004c1e954f013504de137827117a504ce2ac859f014d048e084800304a9043601d800b050206ccb5141098006006410240f581d603d207ec7672b8903c6a37800c802b4ca4a3883c904c202c400a404d8b224ef4026817f061503962f9963b05c2233c4278109093902a62cc800c80d71da4078404180d60104c7f406b80823d140208019031d014e00c934e8083010405480b501520394039806b00820e04b658385000654542d68e5f195a3a341b8805280d702a40358041016b3b9c2df8e7480d702a4b6580b5015203940208073000601ac07e83b50b1e0d4c2e3921681fb48549d4955101d648d493181ad233101ae039800325fe04cc039806b01fa36d41b692de81fb04dc2968dde80d7000c1da858f00e603e41c892d50b5a01aa05ac78701520394039804100064d24a8a96cb25fe0c6c06080fd016a5b846628529197103f62c78769021a03e2072c0a90082039478599031db50396054804101ca16c42ce8e7481cb3b9c2cf8e5e8153010400181e302450106054801906fa039402040ab9b7e16e46cf40a981fa02ac1c08121046212c42d680a91d1903f6c3a80c78b5a168c73440abab7e)))) (q (q (ReplayFast.packedGroup 6 0x2d1209cc003167904ce00189348103000c040412d8006285a024c003009104ae0019950824f000c12a4121800625e208fc003177504760018f548233000c5db4115800636a2088c0031a1904360018c928217000c6ec410980060e1a07fc00319dd03ee0018ef481ef000c66340f58006353a079c0031d0903b60018cae81d7000c67b40e98006320a073c0031ab103860018cd481bf000c78d40d5800639aa069c0031da103460018de2819f000c67c40cd80063c02065c0031ebd03260018e90818f000c63640c580063c9a060c0031b0502d60018d2e815f000c6bb40ad80062fb2055c00317a9029e0018c4a8147000c61e409b8006318a04cc00312f9025e0018eee8127000c73f4091800633a2043c0031e2d01ee0018d6e80f3000c7a5407380063502037c003185d01560018ec4809b000c65d40338b5e0022009c013005b1d7c993892326760b8c07f844e804f16b40044013801216b400940258a7a0132009c0030025006e00d86870e35006e0c381a10385004e2d78c228023000c61140098006293c00180270012004c043801b0d7e00446e58dcd1b5a28d43bd806f01c100460018027010e006c1018009004a0ddc0168ee91dce00448dd402d800600941bb8027010e006c101826f0ec617cc3c184a104a6122c7a24025803609bc04382e3004e1d8c01284a90b1e1da417f8871279d009600180250027000c0048345000600b4009800f2c8e009c35d807500662dbc03c8c548067009c35d8013001e01d4491933b262200b4171800902560dd4b12402d8006004c00784b1004e08742c780a1001235946b18d45050e03a41bf8d5d2bb2042a009c003002600b46b280731ac500b600480b500060b8c013821d0ca61d5435980090be601d414b892918aa30cc464877109f222aa009c009024601c41a0837700660ddc0138013010e0b8c03d9425267662b40168003004e0b8ca12933b0012180c62a8055057233847ed94e506d21bb4006817509b206c2019c0270c06084c009808700f600cc21e408780060024174407b804e080c00d4033804e0ee4006859100261d84004803329be4a4c49484c710a662a4c1b4033896e130c26491b726da06340cc83f2805b1b4c01387610012004c1ba984b062a1dec619401b800600240198c548027000c1a28009800612b40138603001212c41bb835d0f16006c17e800f06a201ec1bf8087012609142b78591001a0ee41f283750da600b46b1801317c100b6171802d06c205d4144407b80060a1c03d802d2c1a62b45e4402da7aa00b40138b69060e314a043c01b001212c41a8878b06fe0914085407b80060dd4223402d925e244cb22800c8037000c857800906ba0ddc013801b00aa00b451a8d0500ce0c1cc52402d80120ddc00d80270ec200b202ac003004e35940768c54805b000cbcb83ec80131f0c01386030b1e002415b853d0c9628b4b02818d2d69002600184b7004e00245b78f451aca315435d80e08013009c10e87550ee20dd4c2d86bb284e534c1718008804b087401390af004a37344e898dd18a900960018027004a1aec857821d0eaa1dc427e88f51b31009e00d8027005a003c35a807b0ebe01543e3892326760a3c04398a51791021e01680870036009c007807b00aa1b4cb75809105ae3132048c027005a01ec00d800f0d6a1d7c02a87c712464cecc5240878036009c016800f0d6a01ec3af80550f8e248c99d98a510bd01ee00d8027005a003c02a80738da60c545f040558006359400180551e1a006c039801d06ed01ce001801b004e00b4798800f2dbe24ac02a8f0d0d6a1e341a8807319c20dfcb7582451e72224462a85f50da217240064073804e00b4039801a80ab000c0138d65003600b400780550a66338202ac0031aca000c013802d001e3cc4b758f390da217d400d8c5504de1ad417196df0cf624a40ba81e706ee055c77495ed00a901ce299800e80ab0154006402d800612c40168d6505c6006c10e875318aa4c9c137844f124605d499d952931d23c32016c003003608743a980730d861f1c491933b005a6294143402d80e6009c016807b0da61b7c36c82f51cdd01ee18a801a80e708743b8801b0ea65d445f0402d9ab60b8c00d821d0ee21d4c18440278036009c016406185c20ce43bb885310ba05a417b830f03d60c32016c02d043a000c3a983ec805b000c4e88003043a1dc43a982e3215e509a013c01b005a009a01fc4a9007d015613e8e76805b000c02a8d6518aa00b4030960d27aa058a030c003215d01560018055005a1b4c030875f215e5cea030cdc517c101560338003005a10946e6403f82120be2016c003014206f403d83d905621a844d6802d007e15bc02a80611aca31546708f391cee1b0c136821f0f020a32030c0330d9a1b0c3be80a105621d7c0308ee1197e3954136821f0519018605082b10b7a329c7378311094212941bb94811cc501560019838807f000c4d6983900060ba4001875f05c21eac4fb8c548067305c2de8c32805b1e2c02282da804f000c13d8f311ab62b6c00d40258006034200dc00330b9004699d801080131b7c69240038006002400d802505e20872012c01b000600240128027006600b46a882a510b64c7ca848c3e8067000c18f802700360024012832e805b16d4013c003004e006c00480251aa216e46924027805a) (q (ReplayFast.packedGroup 6 0x1c743af8017022203a4056836d0dae0a7418180f1009d00d602486b500260074025812d00021f344958923267600bc4fb8023009e1e243328fa90016012435a8013003a012c000946f001206642cf806d01d9008e137800b0d6a17d436880231a4e02a2017c0ab026663d2011c6d10bea002c35a826f31b2349c203800d002a01fa00ec00b0af21d7435a80490f9a248c99d80130079002e000800b008a048a005c0130d6a0124000800b06a24d6ca9283492de61d9c3218081003a00d4a088a89001a0ebc2c88e15031a04c200ec0130092038405380e722da021a005c01d0032004c02480010046076c0ef8399001605ac0848017072e648c0ce826b141a02aa011c0090026012402f816b005e008a02fc013021100be004859124ae5b2c1e6402381f20424a338206803b004c02480e1014e0afc00e80710015007600081e300bd004e00e801303c60004022805e8027002401180490026168c07340238002007402280490d6a006400480630f9600bc495835106fe234c00980b50daa05340118643015e03f4322807a80c7007400c8009009200042b78581001a5cd41348062805f006402486b50f96248c99d802e803b00740c24069ac1a029a017c013005d018e2e2857f002601ca030c07b04f62184048404f8d6a012407f80af10c2042a025c073022a218402640498b5e002400c80010012078c1f380d8803b078c0008051003900de69698a5184100c6000878b11b20214b81401d83c6048c2f44017815a0afc0744001803a005c0c38375000100760a781868003018c00b80010b860c842dd80191ccd005e00b8187029e007408898610159007600b801d000206440c3814f325224a4491933b311223240a9806706760182017c1112a1202b200ec187029e005c35a812d020e007401780e301d100be00b8107030e1ad4c3e95f30e8e064c0868929122a12dcc308060803b013c0a84017830e1ad400b801d00d203aa00ec1870ea6005c000992912464c4400e800d003200bc205857b3252248c99d892b02ee4c4c0a2803101561a24c6c401d830e1d4cc94892326764c4400b86b50002006400e86430ca600d4a38802f007a01ccc3e804c805f005c0c386b501ce61f40bc401d8002061c00b80190ea664a4491933b262200bc01b87e70dae03a4026801d01c100de00b8187032e00dc01ec01d262603a201bc0a7057e05e2017c1e3005e1b2c3b5948f0792595c09180b1027100be3a9992912464cec49590c90d6a00bc055987d015900d6048987d00f5005e0c3800103221d4c1458017001a64a4495892911a6232401a8121013202b401b809b0ee6193402583a72fe622ac240847b02be0cfc4354037ab4e190c2138010806b00343a999291256248c99d88d3006e00d4ad38643084e09bc018801901a900c60bb80310a0d00de0068753325224ac4708923267600dc49488c906fe0bf40f185c50bea1dcc368864d00960e9cbf988ab05760b1429382af012a55dc24098d90842108c88789c3277100de10d82332ff6026c01ad889015d005e0008191002e01240c3814f3252248c99d8929119224ac46990c9006a00dc040890b007a028a024c6432b4e065201ec0f51112025a01bc001030e06441bf814f325224ac86488d312464cec00b8035024624a401b802f030e053cc948923267624ac47080010b2e4ef4108817529ca03d403d80b52f9202ba01bc8c90b2e02b4051885f0eea16d432995fb06f61e8c05383af093e0cd420a856b29aa02c4a9c8326806b0dfc35a85c509ee006401780110242026436a803d0046026a017c26f005e0b8c4449529010d00be073807b0cbe02d200bc6cb00020dfc2cb81e3005e0064a47808926da04f409f8037009200d457e81cb2b16005a044c001291e1b2c1bf8089069e18fc0794089800200641bf81e301125f145c640898002165c1bf81e3132602eca46948b2a425c64044811b2a760a4c07740bb86fe078c56840378f3200642cb837f03c64db409e813f0092060401b81a9045a09141ca82188093165c0f180bb272606a409a952d101100be000818706fe053c365802f07de03ec09d804901e504ee09181e3069a0d3c09cc135055903ee5df8737075903ce193832903e20e6a024c597005e64a449588e103c6058409c8049017606a40bf812680930dfc12281c50656086c11480372ff604ec07980fb02da012209cc139325224a4464892b11a6165c35a81e30ede0064a9a864d01be16e407941878002052600c816e80c35d343ac80608003052400081a1030e1644004948305da148a0c3c1870001068600081a10292061e0c397348343002400081a1034a1bea0d0c25b00110006004800d2d9600041e885af008100060d08009034e5b2c0a4858f00021bea0d3c591029106962cc800082f333440708375064101ae652942d1a4500a610b802902f1000e001806a80a7000c02941038006040a027c003009d066e00183e28333000c1de4197800618ca0cac0032f25050e00181428327000c0cd41918006073a0c7c0030695062e00182ea8313000c1984185800608120bcc003041105be001818e80bb000c02e40078006001a083c003020d05ae001842a811f000c04740b7800602da0b4c003059d058e00187ee82b7000c139415580064daa0a9c0030cb505260018a4e828f000c30e41418006) (ReplayFast.packedGroup 6 0xa9a008c001000e02840f18011021e001408b8043001a0d6400c82770bba05c412c83d505a608f4009853b005202e40b1815b03261b0401085b706dd004600e8001000e078c13b80230a76007c00c8369000a010c006816305c61d7c00884fb13ee02aa00ec00703c609dc011853b003200740a380070002007c00c8369000a010c0068759004a1b042bd80b70dc60b0400a4025800e078c13b80230a76014a00ec007003200740008007000a0da4021800d0d820a42011c001000e007c002801906d2010c0068029003a1d7c36087cd12464cec98e80218ebe056c0c982e313ee1b7c1608bd0803f001c00081e3000a028408b82770bba0064021800d05361a5c0de801f0eda00a4082801b2e320a9a00fc00703c609dc00c853b024d00160038005003e05c41a782670485007e0038001003e078c047801f000e162c0b7401f800e0004002826701ba5f82007c007011612a409781d4800b001c00c816f000e049c0f1800f001a00147f48216802b50b4070401182c613ec2bd80e0801f001c00081e3066d00160038001002a078c05080050b2e057403b834303ae56ccbd2966503465c249b28b6d1502135421c87450d22291416a8fa4800b001c00c8001000e00340f1800f04be0c5c0878369000a190c0b7875f0f9a24ac49190c9267600441bf81132a12007c44a8068803f170c47640118002001c0f1800d001e097c18b816f0ebe1f34491933b021e0da4b068001000e078c006800f04be0c5c0b7875f0f9a248c99d8239021e0da400893a51799004603485b90021007600181690b6e18b2007c0070002005c00397e10002001c0f180a10296079411a80dd001e0b9c0b38305054d003e0038001001e005e2c5818f02dd003e00381e30bd10016000800703c6015c0b280390542003c0b98047040200140f2823500b6037404f83eb002e134c9d48bac802f001c0008065008e02cc0f1936d031a030a002c001000e005405980470142015c120960f148a1e6c11b800502ca0fbc0b9800f054200e40f1819f020201f41e987ad0f52092412b80d709aa1a443a28b6b089a3e9200ac5c5000d004eb1b8ad0801709bc0554009b15a02aa003c007001200cc2d680b5005a0042003c0090b5e000e06480030032009a001c0c50b720322000c0490016000c06280070002004c01f80d28027002c02480c704de004c30181430082000c06280c1000e033435984a1003e032c00a883710e2193c141960d29ca033c15d836902ea1bb40d8869b2f0e0db406840158092002c06080c7000e033400984a1003e032c137860302860b8c3b186b30be6047c000879b10f2214c41588af05f6127406886430caa195c24295a730d2033c41a933b3159000e00580490182031c00980490002002c2ac8003000e033425287630be60b8c00a887910a620ac457849d01a2190c19a812305e5005613782e310e254a2003c00b00920054062801302ee001c0058049002e000400a8003002614f4253955701820aa4063401780160124020401580160124020800b0092031c0058049002a03441b680190012032423b805d2bda05fc0be817500261acc4f388731086234cc3c80cf0dfa004c301800b0092190c1178154802b57b40ba800b0092004c3598603023e0464000879b05fa009406080d305c61d94063814304de1fcc1b2812510e621c4864883910a618241419869093a1954a2f40138092002c020811d00264ca406980c10eca0b8c00080bd01961b2cb8e8643002a033415580c8802b002c02480410002047436580132e3a190c3b39653018e008400485a3018a16440f495ed02ea040a009c00b0092030400580490082004c063826f000204743b382e303e2289c065801729a2007400a80d300420334091815726b621c49e780d08043002c02480410b2e000408e87670f16150411087b8803b002c0248001023a1d9c004801d090e168c062401d8016062200bc0010016012408e866f06ae1d9c00b941902461ef200bc0490016047402080010cde1d9c4ff8bbf0012168c0628591082a02342b440138016012406780c1018e066c1b886b90016012436b811d00821b2c000931d10e620e4469808303f65dbcb8e400b8092002c00b801d00260024010859f0125008602480210016005c00e80130012167c01197470021008e0058049002e007400980090b3e02d200ec75b0ebe01ea009c0490016007400b808100022364018812d0042004c017826d0046044403d80f506da00d49c0402f90be019c051802f006b17cc252818280470124005801d002e020400088d90042004c35a82bf0046018413d857b053a003405280788047008415f826d0092007400b80810002236409686b5040645b4a0e8643066a5212010c0490016007400b808100261ad400080ab01d231f404880210012078c02888d90062151c08680f7094a0392010c0490026002c2cf80ec802f007400580490002005c010806f11b200242cf80108043000400b87670042199472b4021803a004c024802101d2013407f802305b1008600b802100020d443b3801d0016156402481590255008615f86d7002e002c00088d9001215d403681bf08fa008200bc04900021d9c00e800b0026005c2ba857b0012003400a86cb032e013408a829d00aa1994a0c817a802f012400e800b00261ad4000804b006a))) (q (ReplayFast.packedGroup 4 0x1aa004c00700020014021800d002e10cc0f180a10036043c1b482e300124f541af8689001500260038001000a010c0068017086602840f1801100360f5c059892f001201d4c624009800e000400280a1001204a40de8043001a005c219842903c6006c08783690166002c47385f30b86217c73e82b51cf5002e000800703c6028400d810f06d200441eb8017016604dc985875f058100260038001000a010c0068017086610a40f180a10036043c1b4801107ae1b3c0eb82e30012000c09b835f10e6239c2fa85c31d050026003800105c6075c36780050086003400b84330852078c050801b021e0da400883d701661d7c2c1800905824c2c1af887311ce17d42e18e808013001c000801f03ae1b3c0028043001a005c219842903c60044050801b07ae003c004887311ce09c400540098002001c0f180a10036043c1b4801107ae5834004400f8002001c00280a1022e052c1b580170ade17d40a080df00aa0f0c00783c700b20f74107808d1f29007e0038001000a010c00680170af616ec0014017800e000400b801d0036001c0f1801d0026120a00ec0010141006e0038001002200141a7834d01ba045a009c001002200141eb9467022d00460008007000a0044059825101b6004cb4197190035004e000800702ca078c1ed80b329f6) (q (ReplayFast.packedGroup 3 0x160f180068007000400380050142045c0a58043000602fc015809d03c6006c009800d002e15bc00c85e9071e003cbc440038002001c00280a10036078c0098043001a005c2b780090006002c1ef80190076059c172800f8a76085c0b7400b8002001c0f180050086005c05980190b820ccc7f4825c800700040038009000a028400d81e30026010c00680170ade000c2bd85830bd2001c00c803b059a059c7f482e48013001c00080a1000a006c0f180170022002400183d700860034219810f06d215ec00c801480130004003800910e60014021800d002e10cc0f180a10036043c1b4801107ae170c01b80190b76) (ReplayFast.packedGroup 2 0x6170c00040038006000400380190b76348a000c003016a001c001800100e6001429d85bf01e900160028003000e000414f80728003000c05a8003000e002400085790015000600380030002002e00c80e6800300740008003001212dc0c58301015e103405695450d86091a004c149000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38542 : (runProg 6 (evenMask 217) (s38542,get4 s38542 0) p38542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h100 h103 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s38542 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,Z6246,(R u1 Z4 1)⟩,⟨Z879,(R Z4294 u90 90),Z7229,Z879⟩,⟨(R u4 Z1836 4),(R Z5101 u86 86),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5668,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z164 68),Z3635,Z6474,(R u68 Z164 68)⟩,⟨Z1088,Z4498,(R (R Z7521 u64 64) u128 128),Z1088⟩,⟨Z2046,(R (R Z5206 u90 90) u126 126),Z2046,Z2046⟩,⟨(R u53 Z2724 53),(R Z5744 u103 103),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z384,Z3830,(R (R Z6763 u64 64) u128 128),Z384⟩,⟨Z1346,Z4585,(R (R Z7839 u64 64) u128 128),Z1346⟩,⟨(R u47 Z2195 47),(R Z5318 u90 90),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z2882,(R Z5816 u126 126),Z2882,Z2882⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4189 u90 90),Z6978,(R (R Z651 u79 79) u93 93)⟩,⟨(R u96 Z1586 96),(R Z4685 u126 126),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2362,(R Z5416 u90 90),Z2362,Z2362⟩,⟨(R u57 Z3014 57),Z6014,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3472,Z6308,(R u65 Z23 65)⟩,⟨Z938,Z4329,Z7298,Z938⟩,⟨Z1926,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1926,Z1926⟩,⟨Z2610,Z5687,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z208 65),Z3692,(R (R Z6530 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1155,(R Z4521 u103 103),(R (R Z7577 u64 64) u128 128),Z1155⟩,⟨(R u57 Z2086 57),Z5257,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2744 117),Z5764,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,Z3868,Z6850,Z440⟩,⟨Z1381,Z4606,Z1381,Z1381⟩,⟨Z2239,(R (R Z5364 u90 90) u103 103),Z2239,Z2239⟩,⟨(R u57 Z2918 57),Z5834,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4221,(R (R Z7036 u64 64) u128 128),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u1 Z1672 1),(R Z4714 u126 126),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u47 Z2404 47),(R Z5463 u103 103),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R Z3073 u64 64),Z6070,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3539,Z6354,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z4354,Z7400,(R u4 Z973 4)⟩,⟨Z1954,(R Z5166 u86 86),Z1954,Z1954⟩,⟨Z2665,Z5706,Z2665,Z2665⟩⟩,⟨⟨Z281,Z3739,Z6634,Z281⟩,⟨Z1189,(R Z4544 u103 103),(R (R Z7672 u64 64) u128 128),Z1189⟩,⟨Z2145,Z5281,Z2145,Z2145⟩,⟨(R u53 Z2761 53),Z5780,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3934,(R (R Z6900 u64 64) u128 128),(R Z540 u79 79)⟩,⟨Z1410,Z4630,Z1410,Z1410⟩,⟨Z2274,(R Z5381 u90 90),Z2274,Z2274⟩,⟨(R u121 Z2938 121),(R Z5850 u126 126),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4242,Z7112,(R u15 Z717 15)⟩,⟨Z1738,(R Z5058 u86 86),Z1738,Z1738⟩,⟨(R u47 (R u15 Z2420 15) 47),Z5487,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6122,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3581,Z6418,(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),Z4474,(R (R Z7473 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1984,(R (R Z5185 u86 86) u126 126),Z1984,Z1984⟩,⟨Z2690,(R Z5724 u103 103),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z345 4),Z3789,Z6694,(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),Z4565,(R (R Z7790 u64 64) u128 128),(R u57 Z1239 57)⟩,⟨Z2175,Z5297,Z2175,Z2175⟩,⟨(R u53 Z2821 53),Z5797,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4160 u86 86),Z6938,(R u68 Z574 68)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z4660,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R Z2320 u61 61),(R Z5400 u90 90),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u57 Z2954 57),Z5870,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4272 u90 90) u103 103),(R (R Z7172 u64 64) u128 128),(R u78 Z799 78)⟩,⟨Z1788,(R (R Z5081 u86 86) u90 90),Z1788,Z1788⟩,⟨Z2495,Z5507,Z2495,Z2495⟩,⟨Z3321,Z6186,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3385,Z6266,(R u1 Z8 1)⟩,⟨Z888,(R Z4303 u90 90),Z7263,Z888⟩,⟨(R u53 Z1874 53),(R Z5130 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2582,Z5673,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z169 68),Z3644,(R (R Z6490 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R Z1101 u30 30),(R Z4505 u126 126),Z7548,(R Z1101 u30 30)⟩,⟨Z2055,Z5215,Z2055,Z2055⟩,⟨(R u53 Z2729 53),(R (R Z5748 u103 103) u126 126),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3837,Z6781,(R u1 Z395 1)⟩,⟨Z1358,Z4589,(R (R Z7851 u64 64) u128 128),Z1358⟩,⟨Z2204,(R Z5324 u90 90),Z2204,Z2204⟩,⟨Z2897,Z5820,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z682 78),Z4196,(R (R Z6991 u64 64) u128 128),(R u78 Z682 78)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z4690,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2376,Z5445,Z2376,Z2376⟩,⟨(R u121 Z3027 121),Z6030,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,Z6322,(R u65 Z27 65)⟩,⟨Z948,Z4334,(R (R Z7319 u64 64) u128 128),Z948⟩,⟨Z1933,(R Z5152 u86 86),Z1933,Z1933⟩,⟨Z2623,(R Z5691 u126 126),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z218 65),Z3710,Z6578,(R u65 Z218 65)⟩,⟨Z1169,(R Z4528 u103 103),(R (R Z7611 u64 64) u128 128),Z1169⟩,⟨(R u121 Z2115 121),(R Z5264 u103 103),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2749 117),Z5768,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3876,(R (R Z6868 u64 64) u128 128),(R Z462 u14 14)⟩,⟨Z1388,Z4612,Z1388,Z1388⟩,⟨Z2243,(R (R Z5369 u90 90) u103 103),Z2243,Z2243⟩,⟨(R u57 Z2926 57),Z5838,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4226,Z7071,(R u78 Z700 78)⟩,⟨(R u65 Z1698 65),Z4719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z5472,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3086,Z6078,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3547,Z6374,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4360,Z7412,(R u4 Z982 4)⟩,⟨Z1964,(R (R Z5170 u86 86) u126 126),Z1964,Z1964⟩,⟨Z2669,(R Z5710 u103 103),Z2669,Z2669⟩⟩,⟨⟨Z304,Z3756,(R (R Z6652 u64 64) u128 128),Z304⟩,⟨(R Z1203 u32 32),(R Z4549 u103 103),(R (R Z7687 u64 64) u128 128),(R Z1203 u32 32)⟩,⟨Z2154,Z5285,Z2154,Z2154⟩,⟨(R u117 Z2782 117),(R Z5784 u126 126),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3963,Z6908,(R Z545 u79 79)⟩,⟨(R Z1419 u32 32),Z4638,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2281,(R Z5386 u90 90),Z2281,Z2281⟩,⟨(R u121 Z2942 121),(R Z5855 u126 126),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z4246 u126 126),Z7126,(R u47 (R u15 Z721 15) 47)⟩,⟨Z1755,(R Z5066 u86 86),Z1755,Z1755⟩,⟨(R u47 Z2456 47),Z5491,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z6145,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3586,Z6426,(R u4 Z151 4)⟩,⟨Z1018,Z4478,(R (R Z7485 u64 64) u128 128),Z1018⟩,⟨(R u47 Z1995 47),(R (R Z5190 u86 86) u126 126),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2699,(R (R Z5730 u103 103) u126 126),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z352 4),Z3800,(R (R Z6710 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u121 Z1276 121),Z4570,Z7801,(R u121 Z1276 121)⟩,⟨Z2182,Z5302,Z2182,Z2182⟩,⟨(R u117 Z2836 117),Z5801,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4169 u86 86),Z6946,(R u68 Z586 68)⟩,⟨Z1553,(R Z4667 u126 126),Z1553,Z1553⟩,⟨(R Z2345 u111 111),(R Z5404 u90 90),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 Z2975 121),Z5958,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z811,(R Z4277 u90 90),Z7184,Z811⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5085 u86 86) u90 90),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z5656 u103 103),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3339,Z6208,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3415,(R (R Z6290 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4310 u90 90),Z7276,(R (R Z911 u86 86) u90 90)⟩,⟨Z1893,(R (R Z5136 u86 86) u126 126),Z1893,Z1893⟩,⟨Z2599,(R Z5678 u126 126),Z2599,Z2599⟩⟩,⟨⟨(R u1 Z176 1),Z3651,Z6508,(R u1 Z176 1)⟩,⟨Z1132,Z4510,(R (R Z7556 u64 64) u128 128),Z1132⟩,⟨Z2072,(R Z5220 u126 126),Z2072,Z2072⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z5752 u103 103) u126 126),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z3856,(R (R Z6792 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1367,Z4597,Z1367,Z1367⟩,⟨Z2219,(R Z5353 u90 90),Z2219,Z2219⟩,⟨(R Z2907 u128 128),Z5824,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4212 u103 103),(R (R Z7015 u64 64) u128 128),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u96 Z1638 96),Z4698,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u78 Z2383 78),Z5453,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3037 121),Z6042,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,Z6333,(R u65 Z31 65)⟩,⟨Z958,Z4340,Z7368,Z958⟩,⟨Z1942,(R Z5157 u86 86),Z1942,Z1942⟩,⟨Z2639,Z5695,Z2639,Z2639⟩⟩,⟨⟨Z244,Z3725,(R (R Z6598 u64 64) u128 128),Z244⟩,⟨Z1177,(R Z4534 u103 103),(R (R Z7629 u64 64) u128 128),Z1177⟩,⟨(R u121 Z2125 121),Z5269,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2753,(R Z5772 u126 126),Z2753,Z2753⟩⟩,⟨⟨(R Z490 u90 90),Z3880,(R (R Z6877 u64 64) u128 128),(R Z490 u90 90)⟩,⟨Z1392,Z4617,Z1392,Z1392⟩,⟨Z2255,(R Z5373 u90 90),Z2255,Z2255⟩,⟨(R u121 Z2930 121),Z5842,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),Z4232,Z7082,(R u47 (R u15 Z709 15) 47)⟩,⟨Z1720,Z4725,Z1720,Z1720⟩,⟨(R u47 Z2412 47),Z5477,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3094,(R (R Z6097 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3564,Z6386,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z989 4),Z4365,(R (R Z7433 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1971,(R Z5175 u86 86),Z1971,Z1971⟩,⟨Z2675,(R Z5716 u103 103),Z2675,Z2675⟩⟩,⟨⟨(R Z330 u103 103),Z3776,(R (R Z6669 u64 64) u128 128),(R Z330 u103 103)⟩,⟨(R u96 Z1213 96),Z4553,(R (R Z7717 u64 64) u128 128),(R u96 Z1213 96)⟩,⟨Z2161,Z5289,Z2161,Z2161⟩,⟨(R u53 Z2807 53),(R Z5788 u126 126),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4126 u86 86) u90 90),Z6917,(R u4 Z554 4)⟩,⟨(R u96 Z1427 96),Z4645,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2290 u100 100),(R Z5390 u90 90),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z2946,(R Z5860 u126 126),Z2946,Z2946⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4252,(R (R Z7151 u64 64) u128 128),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1763,(R Z5070 u86 86),Z1763,Z1763⟩,⟨(R u47 Z2463 47),Z5496,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3211,Z6162,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3593,(R (R Z6446 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z4484,Z7499,(R u53 (R u29 Z1038 29) 53)⟩,⟨Z2032,(R Z5196 u90 90),Z2032,Z2032⟩,⟨Z2710,(R Z5734 u103 103),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z366 68),Z3806,Z6725,(R u68 Z366 68)⟩,⟨Z1302,Z4576,(R (R Z7811 u64 64) u128 128),Z1302⟩,⟨Z2186,(R Z5308 u126 126),Z2186,Z2186⟩,⟨(R Z2857 u103 103),Z5807,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4177 u86 86),Z6957,(R u68 Z592 68)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z4672,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2349,(R Z5408 u90 90),Z2349,Z2349⟩,⟨(R u57 Z3000 57),Z5974,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4282 u90 90),Z7193,(R u65 Z840 65)⟩,⟨(R Z1817 u103 103),(R (R Z5091 u86 86) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2507,(R Z5660 u103 103),Z2507,Z2507⟩,⟨Z3353,Z6217,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z6300,(R u1 Z18 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z4324,(R (R Z7282 u64 64) u128 128),(R (R Z916 u86 86) u90 90)⟩,⟨(R u117 Z1914 117),(R (R Z5142 u86 86) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2606,Z5683,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z193 1),Z3677,Z6517,(R u1 Z193 1)⟩,⟨Z1141,(R Z4516 u103 103),(R (R Z7566 u64 64) u128 128),Z1141⟩,⟨(R (R Z2079 u100 100) u103 103),Z5249,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u117 Z2740 117),Z5760,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3861,Z6823,(R u65 Z428 65)⟩,⟨Z1375,Z4602,Z1375,Z1375⟩,⟨Z2235,(R Z5358 u90 90),Z2235,Z2235⟩,⟨(R Z2911 u128 128),(R Z5830 u126 126),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4216,Z7022,(R u94 (R u78 Z690 78) 94)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z4704 u126 126),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u78 Z2392 78),(R Z5457 u103 103),(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨(R u121 Z3041 121),Z6052,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨Z35,Z3531,(R (R Z6345 u64 64) u128 128),Z35⟩,⟨Z967,Z4345,(R (R Z7391 u64 64) u128 128),Z967⟩,⟨Z1947,(R Z5162 u86 86),Z1947,Z1947⟩,⟨Z2659,Z5701,Z2659,Z2659⟩⟩,⟨⟨(R Z254 u14 14),Z3730,Z6622,(R Z254 u14 14)⟩,⟨Z1181,(R Z4540 u103 103),(R (R Z7642 u64 64) u128 128),Z1181⟩,⟨Z2137,(R Z5275 u126 126),Z2137,Z2137⟩,⟨(R u53 Z2757 53),Z5776,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z517,Z3884,Z6886,Z517⟩,⟨Z1398,Z4624,Z1398,Z1398⟩,⟨Z2268,(R Z5377 u90 90),Z2268,Z2268⟩,⟨(R u121 Z2934 121),Z5846,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4238,Z7091,(R u15 Z713 15)⟩,⟨Z1729,(R Z4730 u126 126),Z1729,Z1729⟩,⟨(R u47 (R u15 Z2416 15) 47),Z5481,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R Z3101 u128 128),Z6106,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3572,Z6402,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4469 u103 103),Z7461,(R u68 Z1004 68)⟩,⟨Z1975,(R Z5179 u86 86),Z1975,Z1975⟩,⟨Z2680,(R Z5720 u103 103),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z335 4),Z3783,Z6682,(R u4 Z335 4)⟩,⟨(R u96 Z1226 96),Z4560,(R (R Z7729 u64 64) u128 128),(R u96 Z1226 96)⟩,⟨Z2166,Z5293,Z2166,Z2166⟩,⟨(R u53 Z2817 53),Z5793,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4146 u86 86) u103 103),Z6932,(R u4 Z561 4)⟩,⟨(R u96 Z1439 96),Z4652,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2295,(R Z5396 u90 90),Z2295,Z2295⟩,⟨(R u57 Z2950 57),Z5865,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4266 u90 90),Z7159,(R (R Z784 u14 14) u32 32)⟩,⟨Z1771,(R (R Z5076 u86 86) u90 90),Z1771,Z1771⟩,⟨Z2472,Z5502,Z2472,Z2472⟩,⟨(R (R Z3260 u111 111) u128 128),Z6174,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3613,Z6466,(R u68 Z159 68)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4490,(R (R Z7511 u64 64) u128 128),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2040,(R Z5200 u90 90),Z2040,Z2040⟩,⟨(R Z2717 u100 100),(R Z5738 u103 103),(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u68 Z373 68),Z3826,Z6740,(R u68 Z373 68)⟩,⟨Z1312,Z4580,(R (R Z7826 u64 64) u128 128),Z1312⟩,⟨(R u47 Z2190 47),(R Z5312 u126 126),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z2875,(R Z5812 u126 126),Z2875,Z2875⟩⟩,⟨⟨(R u29 Z618 29),(R Z4185 u86 86),Z6967,(R u29 Z618 29)⟩,⟨Z1571,Z4678,Z1571,Z1571⟩,⟨Z2354,(R Z5412 u90 90),Z2354,Z2354⟩,⟨(R u57 Z3010 57),Z5994,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z859,(R Z4289 u90 90),Z7210,Z859⟩,⟨(R u4 Z1828 4),(R Z5095 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5664,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,(R (R Z6232 u64 64) u128 128),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,Z6250,(R u1 Z5 1)⟩,⟨Z882,(R Z4298 u90 90),(R (R Z7237 u64 64) u128 128),Z882⟩,⟨(R u4 Z1837 4),(R (R Z5127 u86 86) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2560,Z5669,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z165 68),Z3637,Z6478,(R u68 Z165 68)⟩,⟨(R Z1098 u30 30),Z4501,(R (R Z7538 u64 64) u128 128),(R Z1098 u30 30)⟩,⟨Z2047,(R Z5207 u90 90),Z2047,Z2047⟩,⟨(R u53 Z2725 53),(R (R Z5745 u103 103) u126 126),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z387,Z3832,(R (R Z6778 u64 64) u128 128),Z387⟩,⟨Z1347,Z4586,(R (R Z7842 u64 64) u128 128),Z1347⟩,⟨(R u47 Z2196 47),(R Z5319 u90 90),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z2883 u64 64),Z5817,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4190 u90 90),Z6980,(R u78 Z679 78)⟩,⟨(R u96 Z1588 96),(R Z4686 u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2365,(R (R Z5417 u90 90) u126 126),Z2365,Z2365⟩,⟨(R u57 Z3015 57),Z6022,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3477,Z6314,(R u65 Z24 65)⟩,⟨Z941,Z4330,Z7303,Z941⟩,⟨Z1928,(R (R Z5147 u86 86) u103 103),Z1928,Z1928⟩,⟨Z2611,Z5688,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z212 65),Z3696,(R (R Z6532 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1160,(R Z4522 u103 103),Z7586,Z1160⟩,⟨(R u57 Z2089 57),(R Z5259 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2745 117),Z5765,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z450,Z3873,(R (R Z6855 u64 64) u128 128),Z450⟩,⟨Z1384,Z4608,Z1384,Z1384⟩,⟨(R Z2240 u111 111),(R (R Z5365 u90 90) u103 103),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z2920 57),(R Z5835 u126 126),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4222,Z7038,(R u94 (R u78 Z695 78) 94)⟩,⟨Z1680,(R Z4716 u126 126),Z1680,Z1680⟩,⟨(R u47 (R u15 Z2405 15) 47),Z5465,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R Z3074 u64 64),Z6074,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3540,Z6358,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z4356,Z7406,(R u4 Z976 4)⟩,⟨Z1955,(R Z5167 u86 86),Z1955,Z1955⟩,⟨Z2666,(R Z5707 u126 126),Z2666,Z2666⟩⟩,⟨⟨Z291,Z3741,Z6638,Z291⟩,⟨Z1192,(R (R Z4545 u103 103) u126 126),(R (R Z7677 u64 64) u128 128),Z1192⟩,⟨Z2147,Z5282,Z2147,Z2147⟩,⟨(R u53 Z2762 53),(R Z5781 u126 126),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3935,Z6901,(R Z541 u79 79)⟩,⟨(R Z1415 u32 32),Z4632,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2275,(R Z5382 u90 90),Z2275,Z2275⟩,⟨(R u121 Z2939 121),Z5851,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4243,(R (R Z7117 u64 64) u128 128),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1743,(R Z5061 u86 86),Z1743,Z1743⟩,⟨(R u47 (R u15 Z2421 15) 47),Z5488,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6126,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3582,Z6422,(R u4 Z148 4)⟩,⟨(R u68 Z1013 68),Z4475,Z7474,(R u68 Z1013 68)⟩,⟨(R u47 Z1985 47),(R Z5186 u86 86),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2693,(R Z5725 u103 103),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z346 4),Z3794,(R (R Z6697 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z4566,(R (R Z7793 u64 64) u128 128),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2176,Z5298,Z2176,Z2176⟩,⟨(R u53 Z2822 53),Z5798,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4162 u86 86),Z6940,(R u68 Z577 68)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z4661,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2330,(R (R Z5401 u90 90) u126 126),Z2330,Z2330⟩,⟨(R u57 Z2955 57),(R Z5871 u126 126),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4273 u90 90),Z7173,(R u96 (R u78 Z800 78) 96)⟩,⟨Z1789,(R (R Z5082 u86 86) u90 90),Z1789,Z1789⟩,⟨Z2498,(R Z5508 u126 126),Z2498,Z2498⟩,⟨Z3331,Z6188,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,Z6270,(R u1 Z9 1)⟩,⟨Z889,(R (R Z4305 u90 90) u126 126),(R (R Z7264 u64 64) u128 128),Z889⟩,⟨(R u53 Z1879 53),(R Z5131 u86 86),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2583,Z5675,Z2583,Z2583⟩⟩,⟨⟨(R u68 Z171 68),Z3645,(R (R Z6492 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1129,(R Z4506 u126 126),Z7550,Z1129⟩,⟨Z2056,Z5216,Z2056,Z2056⟩,⟨(R u53 Z2731 53),(R Z5749 u103 103),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3839,Z6782,(R u1 Z396 1)⟩,⟨Z1359,Z4590,Z1359,Z1359⟩,⟨(R u47 Z2207 47),(R (R Z5325 u90 90) u126 126),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z2898,(R Z5821 u126 126),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z683 78),Z4206,Z7005,(R u78 Z683 78)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z4692,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u78 Z2378 78),Z5446,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3028 121),Z6034,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z6324,(R u65 Z28 65)⟩,⟨Z952,Z4336,(R (R Z7331 u64 64) u128 128),Z952⟩,⟨Z1935,(R Z5153 u86 86),Z1935,Z1935⟩,⟨Z2632,Z5692,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z219 65),Z3712,Z6581,(R u65 Z219 65)⟩,⟨Z1172,(R Z4529 u103 103),(R (R Z7617 u64 64) u128 128),Z1172⟩,⟨(R u121 Z2117 121),(R Z5265 u103 103),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2750 117),Z5769,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3877,Z6872,(R Z466 u14 14)⟩,⟨Z1389,(R Z4613 u126 126),Z1389,Z1389⟩,⟨Z2245,(R (R Z5370 u90 90) u103 103),Z2245,Z2245⟩,⟨(R u57 Z2927 57),Z5839,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4228,Z7077,(R u15 Z706 15)⟩,⟨(R u65 Z1700 65),(R Z4721 u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u47 Z2409 47),Z5473,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3088,Z6082,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z88,Z3548,Z6377,Z88⟩,⟨(R u4 Z984 4),(R Z4361 u126 126),(R (R Z7422 u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z1965,(R Z5171 u86 86),Z1965,Z1965⟩,⟨Z2670,(R Z5713 u103 103),Z2670,Z2670⟩⟩,⟨⟨Z310,Z3762,Z6654,Z310⟩,⟨Z1205,(R Z4550 u103 103),(R (R Z7704 u64 64) u128 128),Z1205⟩,⟨Z2157,Z5286,Z2157,Z2157⟩,⟨(R u117 Z2785 117),Z5785,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z546,(R Z3967 u126 126),Z6910,Z546⟩,⟨(R Z1420 u32 32),(R Z4641 u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2284,(R Z5387 u90 90),Z2284,Z2284⟩,⟨(R u121 Z2943 121),Z5856,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4248 u126 126),(R (R Z7127 u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R Z1760 u100 100),(R Z5067 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u47 Z2458 47),(R Z5492 u126 126),(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),Z6146,(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3587,Z6430,(R u4 Z152 4)⟩,⟨Z1023,Z4479,(R (R Z7488 u64 64) u128 128),Z1023⟩,⟨Z1996,(R Z5191 u86 86),Z1996,Z1996⟩,⟨Z2703,(R Z5731 u103 103),Z2703,Z2703⟩⟩,⟨⟨(R u4 Z353 4),Z3801,Z6716,(R u4 Z353 4)⟩,⟨(R u121 Z1277 121),Z4572,(R (R Z7802 u64 64) u128 128),(R u121 Z1277 121)⟩,⟨Z2183,Z5304,Z2183,Z2183⟩,⟨(R u117 Z2843 117),Z5802,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4170 u86 86),Z6948,(R u68 Z587 68)⟩,⟨(R u29 Z1564 29),(R Z4668 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2346,(R Z5405 u90 90),Z2346,Z2346⟩,⟨(R u121 Z2980 121),Z5962,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4278 u90 90),Z7186,(R u1 Z814 1)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z5086 u86 86) u90 90) u126 126),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z5657 u103 103),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3341,Z6210,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R (R Z6292 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z913 u86 86),(R Z4311 u90 90),(R (R Z7277 u64 64) u128 128),(R Z913 u86 86)⟩,⟨(R u117 Z1903 117),(R Z5137 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2600,Z5679,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z180 1),Z3670,Z6509,(R u1 Z180 1)⟩,⟨Z1134,Z4511,Z7557,Z1134⟩,⟨Z2076,Z5221,Z2076,Z2076⟩,⟨(R u117 Z2737 117),Z5753,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3858,Z6800,(R u65 Z422 65)⟩,⟨Z1370,Z4598,Z1370,Z1370⟩,⟨Z2224,(R Z5354 u90 90),Z2224,Z2224⟩,⟨Z2908,Z5825,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z687 78),Z4213,Z7018,(R u78 Z687 78)⟩,⟨(R u96 Z1640 96),Z4700,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2385,(R Z5454 u103 103),Z2385,Z2385⟩,⟨(R u121 Z3038 121),Z6044,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,Z6334,(R u65 Z32 65)⟩,⟨Z961,Z4342,(R (R Z7369 u64 64) u128 128),Z961⟩,⟨Z1944,(R Z5158 u86 86),Z1944,Z1944⟩,⟨Z2645,Z5697,Z2645,Z2645⟩⟩,⟨⟨(R Z249 u14 14),Z3726,(R (R Z6600 u64 64) u128 128),(R Z249 u14 14)⟩,⟨Z1178,(R Z4536 u103 103),(R (R Z7632 u64 64) u128 128),Z1178⟩,⟨(R u121 Z2126 121),Z5270,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2754 53),Z5773,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z493,Z3881,(R (R Z6880 u64 64) u128 128),Z493⟩,⟨Z1393,Z4618,Z1393,Z1393⟩,⟨Z2264,(R Z5374 u90 90),Z2264,Z2264⟩,⟨(R u121 Z2931 121),Z5843,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4234,Z7087,(R u15 Z710 15)⟩,⟨Z1723,Z4726,Z1723,Z1723⟩,⟨(R u47 Z2413 47),Z5478,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3098,(R (R Z6098 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3566,Z6394,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z990 4),Z4366,Z7440,(R u4 Z990 4)⟩,⟨Z1972,(R (R Z5176 u86 86) u126 126),Z1972,Z1972⟩,⟨Z2677,(R Z5717 u103 103),Z2677,Z2677⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3778,(R (R Z6670 u64 64) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨(R u96 Z1216 96),Z4556,Z7719,(R u96 Z1216 96)⟩,⟨Z2162,(R Z5290 u126 126),Z2162,Z2162⟩,⟨(R u53 Z2808 53),Z5789,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4127 u86 86) u90 90),Z6923,(R u4 Z555 4)⟩,⟨Z1429,Z4646,Z1429,Z1429⟩,⟨(R Z2292 u100 100),(R Z5393 u90 90),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R u57 Z2947 57),Z5861,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,(R Z4254 u90 90),Z7154,Z758⟩,⟨(R Z1764 u100 100),(R (R Z5071 u86 86) u126 126),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2465,(R Z5497 u126 126),Z2465,Z2465⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6166 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,(R (R Z6448 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),Z4486,(R (R Z7500 u64 64) u128 128),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z2033,(R (R Z5197 u90 90) u103 103),Z2033,Z2033⟩,⟨(R Z2713 u100 100),(R Z5735 u103 103),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u68 Z367 68),Z3808,(R (R Z6730 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1308,Z4577,(R (R Z7814 u64 64) u128 128),Z1308⟩,⟨Z2187,Z5309,Z2187,Z2187⟩,⟨Z2859,(R Z5809 u126 126),Z2859,Z2859⟩⟩,⟨⟨Z595,(R Z4178 u86 86),(R (R Z6958 u64 64) u128 128),Z595⟩,⟨(R u29 Z1568 29),Z4674,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2350,(R Z5409 u90 90),Z2350,Z2350⟩,⟨(R u57 Z3001 57),Z5978,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4284 u90 90),Z7194,(R u65 Z843 65)⟩,⟨(R u4 Z1822 4),(R Z5092 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5661 u103 103) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,Z6218,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,Z6302,(R u65 Z20 65)⟩,⟨Z917,(R Z4325 u103 103),(R (R Z7286 u64 64) u128 128),Z917⟩,⟨(R u117 Z1917 117),(R (R Z5143 u86 86) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2607,Z5684,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z202 65),Z3684,Z6518,(R u65 Z202 65)⟩,⟨Z1146,(R Z4517 u103 103),Z7567,Z1146⟩,⟨(R (R Z2081 u100 100) u103 103),Z5250,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u117 Z2741 117),Z5761,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3862,(R (R Z6828 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1377,Z4603,Z1377,Z1377⟩,⟨(R Z2236 u111 111),(R Z5359 u90 90),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2914 57),Z5831,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4217,(R (R Z7026 u64 64) u128 128),(R u78 Z691 78)⟩,⟨(R u96 Z1649 96),Z4706,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2395 u126 126),(R Z5458 u103 103),(R Z2395 u126 126),(R Z2395 u126 126)⟩,⟨Z3052,Z6054,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3534,(R (R Z6346 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z968,Z4346,(R (R Z7394 u64 64) u128 128),Z968⟩,⟨Z1949,(R (R Z5163 u86 86) u126 126),Z1949,Z1949⟩,⟨Z2660,(R Z5703 u126 126),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z263 78),Z3733,(R (R Z6626 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1182,(R Z4541 u103 103),Z7656,Z1182⟩,⟨Z2138,Z5276,Z2138,Z2138⟩,⟨(R u53 Z2758 53),(R Z5777 u126 126),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z522,Z3886,Z6887,Z522⟩,⟨Z1403,Z4625,Z1403,Z1403⟩,⟨Z2269,(R Z5378 u90 90),Z2269,Z2269⟩,⟨(R u121 Z2935 121),Z5847,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4239,Z7093,(R u47 (R u15 Z714 15) 47)⟩,⟨Z1734,(R Z4731 u126 126),Z1734,Z1734⟩,⟨(R u47 (R u15 Z2417 15) 47),Z5484,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨Z3102,Z6110,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3574,Z6406,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4470 u103 103),Z7466,(R u68 Z1006 68)⟩,⟨Z1976,(R Z5180 u86 86),Z1976,Z1976⟩,⟨Z2683,(R Z5721 u103 103),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z339 4),Z3784,(R (R Z6685 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u96 Z1228 96),Z4562,(R (R Z7781 u64 64) u128 128),(R u96 Z1228 96)⟩,⟨Z2167,Z5294,Z2167,Z2167⟩,⟨(R u53 Z2818 53),(R Z5794 u126 126),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4150 u86 86),Z6934,(R u4 Z563 4)⟩,⟨(R Z1444 u90 90),Z4656,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u47 Z2299 47),(R Z5397 u90 90),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨(R u57 Z2951 57),(R Z5866 u126 126),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4267 u90 90),(R (R Z7162 u64 64) u128 128),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1777,(R (R Z5078 u86 86) u90 90),Z1777,Z1777⟩,⟨(R Z2480 u64 64),(R Z5504 u126 126),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R (R Z3261 u111 111) u128 128),Z6178,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3620,Z6468,(R u68 Z160 68)⟩,⟨Z1077,Z4492,Z7516,Z1077⟩,⟨Z2042,(R Z5201 u90 90),Z2042,Z2042⟩,⟨(R Z2718 u100 100),(R Z5740 u103 103),(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u68 Z377 68),Z3827,Z6742,(R u68 Z377 68)⟩,⟨(R Z1313 u30 30),(R Z4581 u126 126),(R (R Z7829 u64 64) u128 128),(R Z1313 u30 30)⟩,⟨Z2191,(R Z5315 u90 90),Z2191,Z2191⟩,⟨Z2878,Z5813,Z2878,Z2878⟩⟩,⟨⟨(R u29 Z619 29),(R Z4186 u86 86),Z6969,(R u29 Z619 29)⟩,⟨(R u15 Z1572 15),Z4680,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2356,(R (R Z5413 u90 90) u126 126),Z2356,Z2356⟩,⟨(R u57 Z3011 57),Z6002,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z864,(R Z4290 u90 90),(R (R Z7214 u64 64) u128 128),Z864⟩,⟨(R u4 Z1831 4),(R Z5096 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5665,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,Z6234,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z6258,(R u1 Z6 1)⟩,⟨Z885,(R Z4301 u90 90),(R (R Z7247 u64 64) u128 128),Z885⟩,⟨(R u4 Z1838 4),(R Z5128 u86 86),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2576,(R Z5670 u126 126),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z166 68),Z3641,Z6486,(R u68 Z166 68)⟩,⟨Z1099,Z4502,Z7544,Z1099⟩,⟨Z2052,(R Z5211 u103 103),Z2052,Z2052⟩,⟨(R u53 Z2726 53),(R Z5746 u103 103),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3833,Z6779,(R u1 Z389 1)⟩,⟨Z1348,Z4587,(R (R Z7845 u64 64) u128 128),Z1348⟩,⟨Z2198,(R Z5320 u90 90),Z2198,Z2198⟩,⟨Z2891,Z5818,Z2891,Z2891⟩⟩,⟨⟨(R u78 Z680 78),Z4193,(R (R Z6981 u64 64) u128 128),(R u78 Z680 78)⟩,⟨Z1597,(R Z4688 u126 126),Z1597,Z1597⟩,⟨(R Z2370 u14 14),(R Z5443 u103 103),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3024,(R (R Z6026 u64 64) u128 128),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,Z6318,(R u65 Z25 65)⟩,⟨Z942,Z4332,(R (R Z7306 u64 64) u128 128),Z942⟩,⟨Z1929,(R Z5149 u86 86),Z1929,Z1929⟩,⟨Z2613,Z5689,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3707,Z6574,(R u65 Z213 65)⟩,⟨Z1161,(R Z4524 u103 103),(R (R Z7587 u64 64) u128 128),Z1161⟩,⟨(R u57 Z2095 57),(R Z5260 u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2747 117),(R Z5766 u126 126),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z456,Z3874,(R (R Z6862 u64 64) u128 128),Z456⟩,⟨Z1386,Z4609,Z1386,Z1386⟩,⟨(R Z2241 u111 111),(R (R Z5366 u90 90) u103 103),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z2921 57),Z5836,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4223,Z7042,(R u94 (R u78 Z697 78) 94)⟩,⟨(R u65 Z1689 65),Z4717,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u47 Z2406 47),Z5467,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3075 u64 64),Z6076,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3543,Z6366,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z4357,Z7407,(R u4 Z978 4)⟩,⟨Z1961,(R Z5168 u86 86),Z1961,Z1961⟩,⟨Z2667,(R Z5708 u103 103),Z2667,Z2667⟩⟩,⟨⟨Z297,Z3746,Z6646,Z297⟩,⟨Z1195,(R (R Z4546 u103 103) u126 126),(R (R Z7681 u64 64) u128 128),Z1195⟩,⟨Z2149,(R Z5283 u126 126),Z2149,Z2149⟩,⟨(R u53 Z2763 53),Z5782,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z543,Z3938,Z6902,Z543⟩,⟨(R Z1417 u32 32),Z4634,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2278,(R Z5383 u90 90),Z2278,Z2278⟩,⟨(R u121 Z2940 121),(R Z5852 u126 126),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z719 15),Z4244,Z7122,(R u15 Z719 15)⟩,⟨Z1744,(R Z5063 u86 86),Z1744,Z1744⟩,⟨Z2454,Z5489,Z2454,Z2454⟩,⟨(R (R Z3179 u61 61) u64 64),Z6134,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3583,Z6424,(R u4 Z149 4)⟩,⟨(R u68 Z1015 68),Z4476,(R (R Z7478 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨(R u47 Z1986 47),(R (R Z5188 u86 86) u126 126),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2694,(R Z5728 u103 103),Z2694,Z2694⟩⟩,⟨⟨(R u4 Z347 4),Z3797,(R (R Z6698 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),Z4567,(R (R Z7796 u64 64) u128 128),(R u57 Z1244 57)⟩,⟨Z2177,Z5300,Z2177,Z2177⟩,⟨(R u117 Z2833 117),Z5799,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4164 u86 86),Z6942,(R u68 Z580 68)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z4663,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2342 u111 111),(R Z5402 u90 90),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u57 Z2956 57),(R Z5872 u126 126),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4274 u90 90),Z7176,(R u96 Z803 96)⟩,⟨Z1790,(R (R Z5083 u86 86) u90 90),Z1790,Z1790⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5653 u103 103),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3335,Z6190,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,Z6278,(R u1 Z11 1)⟩,⟨Z890,(R (R Z4306 u90 90) u126 126),(R (R Z7271 u64 64) u128 128),Z890⟩,⟨(R u53 Z1885 53),(R Z5134 u86 86),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2585,Z5676,Z2585,Z2585⟩⟩,⟨⟨(R (R u68 Z174 68) u100 100),Z3647,Z6498,(R (R u68 Z174 68) u100 100)⟩,⟨Z1130,(R Z4508 u126 126),(R (R Z7551 u64 64) u128 128),Z1130⟩,⟨Z2070,Z5217,Z2070,Z2070⟩,⟨(R u53 Z2732 53),(R (R Z5750 u103 103) u126 126),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3841,Z6787,(R u65 Z415 65)⟩,⟨Z1363,Z4592,Z1363,Z1363⟩,⟨Z2209,(R Z5326 u90 90),Z2209,Z2209⟩,⟨Z2904,Z5822,Z2904,Z2904⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4209 u103 103),Z7007,(R u94 (R u78 Z684 78) 94)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z4694,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2379,Z5447,Z2379,Z2379⟩,⟨(R u121 Z3029 121),Z6036,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z6326,(R u65 Z29 65)⟩,⟨Z954,Z4337,Z7334,Z954⟩,⟨Z1937,(R (R Z5155 u86 86) u126 126),Z1937,Z1937⟩,⟨Z2634,Z5693,Z2634,Z2634⟩⟩,⟨⟨Z225,Z3713,Z6582,Z225⟩,⟨Z1175,(R Z4530 u103 103),(R (R Z7622 u64 64) u128 128),Z1175⟩,⟨(R u121 Z2121 121),(R (R Z5266 u103 103) u126 126),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2751 117),Z5770,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3878,(R (R Z6873 u64 64) u128 128),(R u78 Z473 78)⟩,⟨Z1390,(R Z4614 u126 126),Z1390,Z1390⟩,⟨Z2248,(R (R (R Z5371 u90 90) u103 103) u126 126),Z2248,Z2248⟩,⟨(R u57 Z2928 57),Z5840,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4229,Z7078,(R u15 Z707 15)⟩,⟨Z1706,(R Z4722 u126 126),Z1706,Z1706⟩,⟨(R u47 (R u15 Z2410 15) 47),Z5474,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3092,Z6086,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3550,Z6378,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z986 4),(R Z4362 u126 126),Z7423,(R u4 Z986 4)⟩,⟨Z1967,(R Z5173 u86 86),Z1967,Z1967⟩,⟨Z2671,(R Z5714 u103 103),Z2671,Z2671⟩⟩,⟨⟨(R Z328 u79 79),Z3763,Z6658,(R Z328 u79 79)⟩,⟨(R Z1207 u32 32),(R Z4551 u103 103),(R (R Z7711 u64 64) u128 128),(R Z1207 u32 32)⟩,⟨Z2159,Z5287,Z2159,Z2159⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z5786 u126 126),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u4 Z548 4),Z3970,Z6913,(R u4 Z548 4)⟩,⟨(R u96 Z1425 96),(R Z4642 u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2287,(R (R Z5388 u90 90) u126 126),Z2287,Z2287⟩,⟨(R u121 Z2944 121),(R Z5858 u126 126),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4249,(R (R Z7144 u64 64) u128 128),(R u47 (R u15 Z723 15) 47)⟩,⟨(R Z1761 u100 100),(R Z5068 u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u47 Z2459 47),Z5493,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R (R Z3183 u30 30) u61 61),Z6150,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3589,Z6434,(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z4480,Z7493,(R u53 Z1027 53)⟩,⟨Z2000,(R (R Z5192 u86 86) u126 126),Z2000,Z2000⟩,⟨Z2705,(R Z5732 u103 103),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z361 68),Z3803,Z6717,(R u68 Z361 68)⟩,⟨(R (R Z1282 u90 90) u93 93),Z4573,Z7806,(R (R Z1282 u90 90) u93 93)⟩,⟨Z2184,(R Z5305 u126 126),Z2184,Z2184⟩,⟨(R u117 Z2845 117),(R Z5805 u126 126),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4172 u86 86),Z6952,(R u68 Z589 68)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z4670,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R Z2347 u111 111),(R (R Z5406 u90 90) u126 126),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z2998 u90 90) u126 126),Z5966,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4280 u90 90),(R (R Z7187 u64 64) u128 128),(R u1 Z817 1)⟩,⟨(R Z1815 u100 100),(R (R Z5087 u86 86) u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5658 u103 103),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3351,Z6213,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,Z6294,(R u1 Z15 1)⟩,⟨(R Z914 u90 90),(R Z4312 u90 90),Z7278,(R Z914 u90 90)⟩,⟨(R u117 Z1905 117),(R (R Z5140 u86 86) u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2601,Z5680,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z181 1),Z3671,Z6510,(R u1 Z181 1)⟩,⟨Z1135,(R Z4513 u103 103),Z7559,Z1135⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z5247 u103 103),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u117 Z2738 117),Z5757,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3859,(R (R Z6805 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1372,Z4599,Z1372,Z1372⟩,⟨Z2225,(R Z5355 u90 90),Z2225,Z2225⟩,⟨(R Z2909 u128 128),(R Z5826 u126 126),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4214,Z7020,(R u94 (R u78 Z688 78) 94)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z4701 u126 126),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u78 Z2387 78),(R Z5455 u103 103),(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u121 Z3039 121),Z6046,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,Z6336,(R u65 Z33 65)⟩,⟨Z964,Z4343,Z7383,Z964⟩,⟨Z1945,(R Z5159 u86 86),Z1945,Z1945⟩,⟨Z2649,Z5698,Z2649,Z2649⟩⟩,⟨⟨(R Z250 u14 14),Z3727,Z6602,(R Z250 u14 14)⟩,⟨Z1179,(R Z4537 u103 103),Z7639,Z1179⟩,⟨(R u121 Z2128 121),Z5271,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2755 53),Z5774,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z500 15),Z3882,(R (R Z6883 u64 64) u128 128),(R u15 Z500 15)⟩,⟨Z1394,Z4620,Z1394,Z1394⟩,⟨Z2266,(R Z5375 u90 90),Z2266,Z2266⟩,⟨(R u121 Z2932 121),Z5844,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4236,Z7088,(R u15 Z711 15)⟩,⟨Z1724,Z4727,Z1724,Z1724⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z5479 u126 126),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R Z3099 u128 128),(R (R Z6100 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3568,(R (R Z6398 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z999 68),Z4367,(R (R Z7443 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1973,(R Z5177 u86 86),Z1973,Z1973⟩,⟨Z2678,(R Z5718 u103 103),Z2678,Z2678⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3780,(R (R Z6672 u64 64) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨(R u96 Z1217 96),Z4557,(R (R Z7722 u64 64) u128 128),(R u96 Z1217 96)⟩,⟨Z2163,Z5291,Z2163,Z2163⟩,⟨(R u53 Z2809 53),Z5790,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4130 u86 86),Z6928,(R u4 Z557 4)⟩,⟨Z1430,Z4648,Z1430,Z1430⟩,⟨(R Z2293 u100 100),(R Z5394 u90 90),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R u57 Z2948 57),(R Z5862 u126 126),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4256 u90 90),Z7156,(R u15 Z765 15)⟩,⟨Z1765,(R Z5072 u86 86),Z1765,Z1765⟩,⟨Z2467,Z5498,Z2467,Z2467⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z6168 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,Z6450,(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),Z4487,Z7506,(R u117 Z1062 117)⟩,⟨Z2036,(R Z5198 u90 90),Z2036,Z2036⟩,⟨(R Z2715 u100 100),(R (R Z5736 u103 103) u126 126),(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u68 Z371 68),Z3809,Z6733,(R u68 Z371 68)⟩,⟨(R Z1310 u30 30),Z4578,(R (R Z7817 u64 64) u128 128),(R Z1310 u30 30)⟩,⟨Z2188,(R Z5310 u126 126),Z2188,Z2188⟩,⟨Z2865,Z5810,Z2865,Z2865⟩⟩,⟨⟨Z599,(R Z4179 u86 86),Z6964,Z599⟩,⟨(R u29 (R u15 Z1569 15) 29),Z4676,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2351,(R (R Z5410 u90 90) u126 126),Z2351,Z2351⟩,⟨(R u57 Z3002 57),Z5982,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4286 u90 90),Z7198,(R u65 Z845 65)⟩,⟨(R u4 Z1825 4),(R Z5093 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5662 u103 103),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z6226,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,Z6304,(R u65 Z21 65)⟩,⟨Z924,(R Z4326 u103 103),(R (R Z7289 u64 64) u128 128),Z924⟩,⟨(R Z1919 u103 103),(R (R Z5144 u86 86) u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2608,(R Z5685 u126 126),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z206 65),Z3690,Z6526,(R u65 Z206 65)⟩,⟨Z1151,(R Z4518 u103 103),Z7574,Z1151⟩,⟨(R Z2082 u100 100),Z5251,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u117 Z2742 117),Z5762,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3863,Z6833,(R u65 Z431 65)⟩,⟨Z1378,Z4604,Z1378,Z1378⟩,⟨(R Z2237 u111 111),(R (R Z5361 u90 90) u126 126),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2916 57),Z5832,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4218,(R (R Z7030 u64 64) u128 128),(R u94 (R u78 Z692 78) 94)⟩,⟨(R (R u96 Z1657 96) u128 128),Z4708,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u47 Z2402 47),(R Z5460 u103 103),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3061,Z6056,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3536,(R (R Z6348 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,Z4350,(R (R Z7397 u64 64) u128 128),Z969⟩,⟨Z1950,(R Z5164 u86 86),Z1950,Z1950⟩,⟨Z2661,Z5704,Z2661,Z2661⟩⟩,⟨⟨(R u78 Z269 78),Z3737,(R (R Z6628 u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1185,(R Z4542 u103 103),(R (R Z7659 u64 64) u128 128),Z1185⟩,⟨Z2140,Z5277,Z2140,Z2140⟩,⟨(R u53 Z2759 53),Z5778,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z529,Z3907,Z6895,Z529⟩,⟨Z1404,Z4626,Z1404,Z1404⟩,⟨Z2271,(R Z5379 u90 90),Z2271,Z2271⟩,⟨(R u121 Z2936 121),(R Z5848 u126 126),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4240,Z7100,(R u47 (R u15 Z715 15) 47)⟩,⟨Z1735,(R Z4732 u126 126),Z1735,Z1735⟩,⟨(R u47 Z2418 47),Z5485,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R Z3103 u128 128),Z6112,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3575,Z6414,(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),(R Z4471 u103 103),(R (R Z7467 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1978,(R Z5182 u86 86),Z1978,Z1978⟩,⟨Z2684,(R Z5722 u103 103),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z340 4),Z3786,(R (R Z6686 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R Z1231 u86 86),Z4563,Z7782,(R Z1231 u86 86)⟩,⟨Z2173,Z5295,Z2173,Z2173⟩,⟨(R u53 Z2819 53),Z5795,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4154 u86 86),Z6935,(R u4 Z564 4)⟩,⟨(R u29 Z1461 29),Z4658,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2302,(R Z5398 u90 90),Z2302,Z2302⟩,⟨(R u57 Z2952 57),Z5867,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4269 u90 90) u103 103),(R (R Z7166 u64 64) u128 128),(R u78 Z797 78)⟩,⟨Z1782,(R (R Z5079 u86 86) u90 90),Z1782,Z1782⟩,⟨Z2491,Z5505,Z2491,Z2491⟩,⟨(R Z3263 u111 111),Z6182,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3629,Z6469,(R u68 Z161 68)⟩,⟨Z1079,Z4494,Z7518,Z1079⟩,⟨Z2044,(R Z5202 u90 90),Z2044,Z2044⟩,⟨(R u53 Z2721 53),(R (R Z5741 u103 103) u126 126),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3828,(R (R Z6747 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1341,(R Z4582 u126 126),(R (R Z7832 u64 64) u128 128),Z1341⟩,⟨Z2193,(R (R Z5316 u90 90) u103 103),Z2193,Z2193⟩,⟨(R Z2880 u64 64),(R Z5814 u126 126),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4187 u86 86),(R (R Z6970 u64 64) u128 128),(R u78 Z632 78)⟩,⟨(R u15 Z1573 15),Z4682,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2359,(R Z5414 u90 90),Z2359,Z2359⟩,⟨(R u57 Z3012 57),Z6006,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z875,(R Z4291 u90 90),Z7220,Z875⟩,⟨(R u4 Z1833 4),(R Z5098 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5666,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,Z6238,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,Z6260,(R u1 Z7 1)⟩,⟨Z887,(R Z4302 u90 90),Z7259,Z887⟩,⟨Z1871,(R Z5129 u86 86),Z1871,Z1871⟩,⟨Z2581,Z5671,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z168 68),Z3642,(R (R Z6489 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1100 u30 30),Z4504,(R (R Z7545 u64 64) u128 128),(R Z1100 u30 30)⟩,⟨Z2053,Z5214,Z2053,Z2053⟩,⟨(R u53 Z2728 53),(R Z5747 u103 103),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3835,Z6780,(R u1 Z392 1)⟩,⟨Z1349,Z4588,(R (R Z7848 u64 64) u128 128),Z1349⟩,⟨(R u47 Z2200 47),(R Z5321 u90 90),(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z2892,Z5819,Z2892,Z2892⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4194,Z6990,(R u94 (R u78 Z681 78) 94)⟩,⟨(R (R Z1605 u79 79) u93 93),Z4689,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2375,Z5444,Z2375,Z2375⟩,⟨(R u121 Z3026 121),(R (R Z6028 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,Z6320,(R u65 Z26 65)⟩,⟨Z945,Z4333,Z7315,Z945⟩,⟨Z1931,(R Z5150 u86 86),Z1931,Z1931⟩,⟨Z2622,Z5690,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z214 65),Z3708,Z6577,(R u65 Z214 65)⟩,⟨Z1163,(R Z4526 u103 103),Z7601,Z1163⟩,⟨(R u121 Z2112 121),(R Z5261 u103 103),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2748 117),Z5767,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3875,Z6867,(R Z461 u14 14)⟩,⟨Z1387,Z4610,Z1387,Z1387⟩,⟨Z2242,(R (R Z5368 u90 90) u103 103),Z2242,Z2242⟩,⟨(R u57 Z2922 57),(R Z5837 u126 126),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4224,(R (R Z7052 u64 64) u128 128),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u65 Z1694 65),Z4718,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u47 Z2407 47),(R Z5471 u126 126),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3076,Z6077,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3546,Z6368,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z4358,(R (R Z7410 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1963,(R Z5169 u86 86),Z1963,Z1963⟩,⟨Z2668,(R Z5709 u103 103),Z2668,Z2668⟩⟩,⟨⟨(R u15 Z301 15),Z3749,(R (R Z6650 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1198,(R (R Z4548 u103 103) u126 126),(R (R Z7684 u64 64) u128 128),Z1198⟩,⟨Z2151,Z5284,Z2151,Z2151⟩,⟨(R u117 Z2780 117),Z5783,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3943,Z6906,(R Z544 u79 79)⟩,⟨Z1418,Z4637,Z1418,Z1418⟩,⟨Z2280,(R Z5385 u90 90),Z2280,Z2280⟩,⟨(R u121 Z2941 121),Z5853,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4245 u126 126),Z7124,(R u47 (R u15 Z720 15) 47)⟩,⟨Z1746,(R Z5065 u86 86),Z1746,Z1746⟩,⟨(R u47 Z2455 47),Z5490,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),Z6142,(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3585,Z6425,(R u4 Z150 4)⟩,⟨(R u68 Z1016 68),Z4477,(R (R Z7482 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1990,(R Z5189 u86 86),Z1990,Z1990⟩,⟨Z2697,(R Z5729 u103 103),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z351 4),Z3799,(R (R Z6700 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z4568,Z7799,(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2178,(R Z5301 u126 126),Z2178,Z2178⟩,⟨(R u117 Z2834 117),(R Z5800 u126 126),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4166 u86 86),(R (R Z6945 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z4666 u126 126),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R Z2344 u111 111),(R Z5403 u90 90),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u121 Z2974 121),Z5954,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4275 u90 90),Z7179,(R u96 Z804 96)⟩,⟨Z1805,(R (R Z5084 u86 86) u90 90),Z1805,Z1805⟩,⟨(R Z2502 u111 111),(R Z5654 u103 103),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3337,Z6206,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z6286,(R u1 Z12 1)⟩,⟨Z894,(R Z4309 u90 90),Z7274,Z894⟩,⟨(R u53 Z1891 53),(R Z5135 u86 86),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2598,Z5677,Z2598,Z2598⟩⟩,⟨⟨Z175,Z3649,Z6506,Z175⟩,⟨Z1131,Z4509,Z7553,Z1131⟩,⟨Z2071,Z5219,Z2071,Z2071⟩,⟨(R u53 Z2735 53),(R Z5751 u103 103),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3854,Z6789,(R u65 Z418 65)⟩,⟨Z1364,Z4594,Z1364,Z1364⟩,⟨Z2213,(R (R Z5352 u90 90) u103 103),Z2213,Z2213⟩,⟨(R Z2906 u128 128),Z5823,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4210 u103 103),(R (R Z7008 u64 64) u128 128),(R u78 Z685 78)⟩,⟨(R u96 Z1637 96),Z4696,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2381 78),Z5451,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u121 Z3036 121),Z6038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,Z6330,(R u65 Z30 65)⟩,⟨Z956,Z4338,(R (R Z7342 u64 64) u128 128),Z956⟩,⟨Z1939,(R Z5156 u86 86),Z1939,Z1939⟩,⟨Z2635,Z5694,Z2635,Z2635⟩⟩,⟨⟨Z228,Z3719,(R (R Z6597 u64 64) u128 128),Z228⟩,⟨Z1176,(R Z4532 u103 103),(R (R Z7626 u64 64) u128 128),Z1176⟩,⟨(R u121 Z2123 121),(R Z5267 u103 103),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2752 117),Z5771,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z479 78),Z3879,Z6876,(R u78 Z479 78)⟩,⟨Z1391,(R Z4616 u126 126),Z1391,Z1391⟩,⟨Z2254,(R (R Z5372 u90 90) u103 103),Z2254,Z2254⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z5841 u126 126),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u15 Z708 15),Z4230,(R (R Z7081 u64 64) u128 128),(R u15 Z708 15)⟩,⟨Z1712,(R Z4724 u126 126),Z1712,Z1712⟩,⟨(R u47 (R u15 Z2411 15) 47),Z5475,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3093,Z6094,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3563,Z6382,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z987 4),(R Z4364 u126 126),Z7428,(R u4 Z987 4)⟩,⟨Z1968,(R Z5174 u86 86),Z1968,Z1968⟩,⟨Z2674,(R (R Z5715 u103 103) u126 126),Z2674,Z2674⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3775,Z6666,(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1208 u32 32),(R Z4552 u103 103),Z7714,(R Z1208 u32 32)⟩,⟨Z2160,Z5288,Z2160,Z2160⟩,⟨Z2806,Z5787,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z551 4),(R Z4122 u86 86),(R (R Z6916 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u96 Z1426 96),(R Z4644 u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2289 u100 100),(R Z5389 u90 90),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u121 Z2945 121),Z5859,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4250,Z7145,(R u47 (R u15 Z724 15) 47)⟩,⟨(R Z1762 u100 100),(R Z5069 u86 86),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u47 Z2461 47),Z5495,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6154,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3591,Z6442,(R u4 Z154 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z4482,Z7494,(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2030,(R Z5193 u90 90),Z2030,Z2030⟩,⟨Z2707,(R Z5733 u103 103),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z365 68),Z3805,Z6719,(R u68 Z365 68)⟩,⟨Z1296,Z4574,(R (R Z7807 u64 64) u128 128),Z1296⟩,⟨Z2185,Z5306,Z2185,Z2185⟩,⟨(R u117 Z2847 117),Z5806,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4174 u86 86),Z6953,(R u68 Z590 68)⟩,⟨(R u29 Z1566 29),Z4671,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2348,(R Z5407 u90 90),Z2348,Z2348⟩,⟨Z2999,Z5970,Z2999,Z2999⟩⟩,⟨⟨Z833,(R Z4281 u90 90),Z7191,Z833⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5090 u86 86),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2506 u128 128),(R Z5659 u103 103),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3352,Z6214,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,Z6298,(R u1 Z16 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4322,Z7279,(R (R Z915 u86 86) u90 90)⟩,⟨(R u117 Z1907 117),(R (R Z5141 u86 86) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2602,Z5681,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z186 1),Z3675,Z6514,(R u1 Z186 1)⟩,⟨Z1137,(R Z4514 u103 103),(R (R Z7563 u64 64) u128 128),Z1137⟩,⟨(R (R Z2078 u100 100) u103 103),Z5248,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u117 Z2739 117),(R Z5759 u126 126),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3860,Z6812,(R u65 Z427 65)⟩,⟨Z1373,Z4600,Z1373,Z1373⟩,⟨Z2230,(R Z5356 u90 90),Z2230,Z2230⟩,⟨(R Z2910 u128 128),Z5827,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4215,(R (R Z7021 u64 64) u128 128),(R u78 Z689 78)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z4702 u126 126),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u78 Z2389 78),(R Z5456 u103 103),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 Z3040 121),Z6050,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3530,Z6342,(R u65 Z34 65)⟩,⟨Z966,Z4344,(R (R Z7387 u64 64) u128 128),Z966⟩,⟨Z1946,(R Z5161 u86 86),Z1946,Z1946⟩,⟨Z2658,Z5699,Z2658,Z2658⟩⟩,⟨⟨(R Z253 u14 14),Z3729,Z6606,(R Z253 u14 14)⟩,⟨Z1180,(R Z4538 u103 103),Z7641,Z1180⟩,⟨Z2136,Z5273,Z2136,Z2136⟩,⟨(R u53 Z2756 53),Z5775,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z512 15),Z3883,Z6884,(R u15 Z512 15)⟩,⟨Z1396,Z4622,Z1396,Z1396⟩,⟨Z2267,(R Z5376 u90 90),Z2267,Z2267⟩,⟨(R u121 Z2933 121),(R Z5845 u126 126),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4237,Z7090,(R u47 (R u15 Z712 15) 47)⟩,⟨Z1726,(R Z4729 u126 126),Z1726,Z1726⟩,⟨(R u47 Z2415 47),Z5480,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3100 u128 128),Z6102,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3570,(R (R Z6400 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1002 68),Z4368,(R (R Z7460 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1974,(R Z5178 u86 86),Z1974,Z1974⟩,⟨Z2679,(R Z5719 u103 103),Z2679,Z2679⟩⟩,⟨⟨Z334,Z3782,Z6674,Z334⟩,⟨Z1218,Z4558,(R (R Z7726 u64 64) u128 128),Z1218⟩,⟨Z2164,Z5292,Z2164,Z2164⟩,⟨(R u53 Z2810 53),Z5792,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4142 u86 86),(R (R Z6931 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u96 Z1438 96),Z4650,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2294 u100 100),(R (R Z5395 u90 90) u126 126),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u57 Z2949 57),(R Z5864 u126 126),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4265 u90 90),(R (R Z7157 u64 64) u128 128),(R u15 Z767 15)⟩,⟨Z1770,(R (R Z5073 u86 86) u90 90),Z1770,Z1770⟩,⟨Z2469,Z5500,Z2469,Z2469⟩,⟨(R Z3259 u128 128),Z6170,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,Z6458,(R u4 Z158 4)⟩,⟨(R u117 Z1065 117),Z4488,Z7508,(R u117 Z1065 117)⟩,⟨Z2038,(R Z5199 u90 90),Z2038,Z2038⟩,⟨(R Z2716 u100 100),(R Z5737 u103 103),(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u68 Z372 68),Z3823,Z6734,(R u68 Z372 68)⟩,⟨(R Z1311 u30 30),Z4579,(R (R Z7822 u64 64) u128 128),(R Z1311 u30 30)⟩,⟨Z2189,Z5311,Z2189,Z2189⟩,⟨Z2872,Z5811,Z2872,Z2872⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),(R (R Z4182 u86 86) u126 126),Z6965,(R u29 (R u15 Z615 15) 29)⟩,⟨(R u15 Z1570 15),Z4677,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2353,(R Z5411 u90 90),Z2353,Z2353⟩,⟨(R u57 Z3003 57),Z5986,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4288 u90 90),(R (R Z7201 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),(R Z5094 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5663,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,(R (R Z6230 u64 64) u128 128),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,Z6306,(R u65 Z22 65)⟩,⟨Z935,(R Z4328 u103 103),(R (R Z7292 u64 64) u128 128),Z935⟩,⟨Z1924,(R (R Z5145 u86 86) u103 103),Z1924,Z1924⟩,⟨Z2609,Z5686,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z207 65),Z3691,(R (R Z6529 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1153,(R Z4520 u103 103),Z7576,Z1153⟩,⟨Z2083,(R Z5256 u126 126),Z2083,Z2083⟩,⟨(R u117 Z2743 117),Z5763,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z436,Z3866,(R (R Z6838 u64 64) u128 128),Z436⟩,⟨Z1379,Z4605,Z1379,Z1379⟩,⟨(R Z2238 u111 111),(R Z5362 u90 90),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2917 57),(R Z5833 u126 126),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4220,(R (R Z7033 u64 64) u128 128),(R u78 Z693 78)⟩,⟨(R u1 Z1663 1),(R Z4713 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u47 Z2403 47),(R (R Z5462 u103 103) u126 126),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3072,Z6058,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3538,Z6350,(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z4352,Z7399,Z970⟩,⟨Z1952,(R Z5165 u86 86),Z1952,Z1952⟩,⟨Z2663,(R Z5705 u126 126),Z2663,Z2663⟩⟩,⟨⟨(R Z277 u86 86),Z3738,Z6630,(R Z277 u86 86)⟩,⟨Z1186,(R Z4543 u103 103),(R (R Z7666 u64 64) u128 128),Z1186⟩,⟨Z2141,Z5278,Z2141,Z2141⟩,⟨(R u53 Z2760 53),Z5779,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z535,Z3915,Z6899,Z535⟩,⟨Z1409,Z4628,Z1409,Z1409⟩,⟨Z2272,(R (R Z5380 u90 90) u126 126),Z2272,Z2272⟩,⟨(R u121 Z2937 121),Z5849,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4241,Z7107,(R u15 Z716 15)⟩,⟨Z1736,(R (R Z5057 u86 86) u90 90),Z1736,Z1736⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z5486 u126 126),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨(R Z3104 u128 128),Z6118,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3577,Z6416,(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),(R Z4472 u103 103),Z7472,(R u68 Z1010 68)⟩,⟨(R u47 Z1982 47),(R Z5183 u86 86),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2689,(R (R Z5723 u103 103) u126 126),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z341 4),Z3787,(R (R Z6688 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1235,Z4564,(R (R Z7786 u64 64) u128 128),Z1235⟩,⟨Z2174,(R Z5296 u126 126),Z2174,Z2174⟩,⟨(R u53 Z2820 53),Z5796,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4158 u86 86),Z6937,(R u4 Z566 4)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z4659,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2313,(R Z5399 u90 90),Z2313,Z2313⟩,⟨(R u57 Z2953 57),(R Z5868 u126 126),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4270 u90 90) u103 103),(R (R Z7169 u64 64) u128 128),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1787,(R (R Z5080 u86 86) u90 90),Z1787,Z1787⟩,⟨Z2493,(R Z5506 u126 126),Z2493,Z2493⟩,⟨Z3317,Z6184,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3633,Z6470,(R u68 Z162 68)⟩,⟨Z1082,Z4496,Z7520,Z1082⟩,⟨Z2045,(R Z5205 u90 90),Z2045,Z2045⟩,⟨(R u53 Z2722 53),(R Z5742 u103 103),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3829,Z6749,(R u68 Z379 68)⟩,⟨Z1343,(R Z4584 u126 126),(R (R Z7836 u64 64) u128 128),Z1343⟩,⟨(R u47 Z2194 47),(R Z5317 u90 90),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R Z2881 u64 64),Z5815,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4188 u86 86),Z6976,(R u78 Z634 78)⟩,⟨(R u96 Z1584 96),Z4683,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2360,(R (R Z5415 u90 90) u126 126),Z2360,Z2360⟩,⟨(R u57 Z3013 57),Z6010,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z877,(R Z4293 u90 90),(R (R Z7226 u64 64) u128 128),Z877⟩,⟨(R u4 Z1834 4),(R (R Z5100 u86 86) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5667,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,Z6242,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38542 ok38542)
