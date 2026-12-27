import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s36132 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227973) (lf 990873288056487956) (lf 155653)) (node (lf 2617548835) (lf 1144050653720461432) (lf 2617548835) (lf 2617548835)) (node (lf 44535523106831) (lf 9150611980239078457396) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835916005) (lf 1022431475360464928) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624254603) (lf 3506547) (lf 8117450182627737239578) (lf 13624254603)) (node (lf 12550824083) (lf 1026933971449659420) (lf 12550824083) (lf 12550824083)) (node (lf 990910679371776148) (lf 9150593979034708475980) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 130857723298000) (lf 138003473989694) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 84023517438318590189256710) (lf 102263641554988) (lf 8191201146618365050936) (lf 84023517438318590189256710)) (node (lf 1548349) (lf 9298122870339612098590) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 1135033558256894042) (lf 53332555817037) (lf 53332555817037)) (node (lf 8121032761) (lf 8191048000041778364428) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129505521677) (lf 1135009369739460666) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466157489704943750) (lf 1144052852273938476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332689952801) (lf 1022435872199081998) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260685) (lf 8117261024846317568014) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3490127) (lf 720658407912374294) (lf 1204363)) (node (lf 1026919682161262724) (lf 112155286667292) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131406606491791) (lf 927843783860142138) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958125) (lf 1022425978070679588) (lf 1958125) (lf 1958125))) (node (node (lf 112159649513604) (lf 3441023) (lf 747685503234785312) (lf 112159649513604)) (node (lf 101716973625493) (lf 1026943867054456860) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 9150548944137946316878) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007219) (lf 1130522267685158992) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 102263507337262) (lf 8117504244514963456060) (lf 2214797335)) (node (lf 34638576082975) (lf 9372080983420424912926) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826911) (lf 9298276031209849946212) (lf 1826911) (lf 1826911)) (node (lf 1007675) (lf 7231862344203410636812) (lf 1007675) (lf 1007675))) (node (node (lf 34636831121431) (lf 1135020364721520718) (lf 34636831121431) (lf 34636831121431)) (node (lf 14027399365) (lf 1135020364117164078) (lf 14027399365) (lf 14027399365)) (node (lf 123710025179297) (lf 1022431474555158548) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227927) (lf 990869989521604622) (lf 3227927) (lf 3227927)))) (node (node (node (lf 122887) (lf 3440987) (lf 8191327228716233981974) (lf 122887)) (node (lf 7046897705) (lf 125351036829724) (lf 7046897705) (lf 7046897705)) (node (lf 14027448525) (lf 8412724206189379584058) (lf 14027448525) (lf 14027448525)) (node (lf 8389501029) (lf 1022420481854636088) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 117656804573212) (lf 891800691847708704) (lf 2214731791)) (node (lf 135252279705750) (lf 1116979577059901470) (lf 135252279705750) (lf 135252279705750)) (node (lf 9076798001593970114710) (lf 9371981930616901648462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 5460875833932270125068) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 138547525812270) (lf 7969930296323065118788) (lf 12416458905)) (node (lf 8338874188302428700867) (lf 1144016568389681196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451359) (lf 1022418279878557708) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523800639) (lf 936825693676224524) (lf 8523800639) (lf 8523800639))) (node (node (lf 88521357615255) (lf 125353386082394) (lf 88521357615255) (lf 88521357615255)) (node (lf 927853687049044106) (lf 1135032458745249838) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1876195) (lf 1022435872735952918) (lf 1876195) (lf 1876195)) (node (lf 3309861) (lf 6125012668180596998164) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3457383) (lf 6936804518712649908250) (lf 598057)) (node (lf 34637770743847) (lf 1035930175722176540) (lf 34637770743847) (lf 34637770743847)) (node (lf 14832836819) (lf 927853679464792140) (lf 14832836819) (lf 14832836819)) (node (lf 8523735119) (lf 1022425979681292348) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 810734803405406238) (lf 8191345248612301635616) (lf 14161207443)) (node (lf 16711622809) (lf 9297996769550045495326) (lf 16711622809) (lf 16711622809)) (node (lf 15101272265) (lf 9298185951520720978006) (lf 15101272265) (lf 15101272265)) (node (lf 8121147479) (lf 8117234002149041668108) (lf 8121147479) (lf 8121147479))) (node (node (lf 102265185853578) (lf 1135006071204577332) (lf 102265185853578) (lf 102265185853578)) (node (lf 98531217785703672605851654) (lf 125351037190188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202699514015) (lf 1022398488803180558) (lf 140202699514015) (lf 140202699514015)) (node (lf 3195139) (lf 7674512145478718750734) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1144037459715145824) (lf 1318945) (lf 1318945)) (node (lf 121510062301387) (lf 9298086853637220974644) (lf 121510062301387) (lf 121510062301387)) (node (lf 108203214782563847118798918) (lf 1022435873004388378) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211577) (lf 8117288049742616723476) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 8191345242015231868948) (lf 548871)) (node (lf 11476983971) (lf 86864505847836) (lf 11476983971) (lf 11476983971)) (node (lf 100949364644900102929465358) (lf 9298194940028278063156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638241481) (lf 1130524463487221792) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 3187075) (lf 8191291202118238208026) (lf 11476885643)) (node (lf 29140480991253) (lf 1144027563506122780) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269854576788) (lf 9298185946023162839116) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 958515) (lf 1130517868833275972) (lf 958515) (lf 958515))) (node (node (lf 10268893331) (lf 123154228576300) (lf 1044936275599540280) (lf 10268893331)) (node (lf 33539064438813) (lf 1134993975838195742) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398229021) (lf 1144052852273938522) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905775456473) (lf 6789122472035066576908) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51131384569877) (lf 1008918475643289676) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973286983) (lf 1135006070465789998) (lf 5973286983) (lf 5973286983)) (node (lf 53332555800609) (lf 1044959917650018318) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244303) (lf 6936696425724523053070) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3260753) (lf 8191075027137100775446) (lf 1597587)) (node (lf 10846892702916925472774) (lf 125351036813340) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8781650092566125297806) (lf 9371873833230728282170) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941675) (lf 1022438072698765348) (lf 1941675) (lf 1941675))) (node (node (lf 43432789794827) (lf 3244417) (lf 828750296527601696) (lf 43432789794827)) (node (lf 9002857885867424759956) (lf 1144037459110920220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 1026933971449757774) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 1044959922079203408) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 117656670355502) (lf 8560280145480326545468) (lf 3825410069)) (node (lf 1432179320012783646) (lf 138546786975788) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332690034719) (lf 9372081023002843512934) (lf 53332690034719) (lf 53332690034719)) (node (lf 2072701) (lf 6789149493632830849036) (lf 2072701) (lf 2072701))) (node (node (lf 52231030448159) (lf 1008923973335646294) (lf 52231030448159) (lf 52231030448159)) (node (lf 15638077641) (lf 1117010363385823278) (lf 15638077641) (lf 15638077641)) (node (lf 123709890896033) (lf 1044959918052671508) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 8117459183229922230286) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1171591) (lf 3195229) (lf 6936696432321592819738) (lf 1171591)) (node (lf 3959791659) (lf 139646432821276) (lf 3959791659) (lf 3959791659)) (node (lf 14027432137) (lf 9371954898024021098554) (lf 14027432137) (lf 14027432137)) (node (lf 8389500973) (lf 1022431476971077688) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436088337) (lf 125353251864604) (lf 999887084515213344) (lf 5436088337)) (node (lf 1515577) (lf 1116979577059917854) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1008923970718351446) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712114405) (lf 6936615359831718608908) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269787) (lf 918833288956182580) (lf 8191345269503022563398) (lf 1269787)) (node (lf 11953940559313576148996) (lf 1135019264605519916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69825364353055) (lf 124803965501452) (lf 69825364353055) (lf 69825364353055)) (node (lf 115457101795695841518534718) (lf 7969885229540465754124) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122606352326807) (lf 138547391594586) (lf 122606352326807) (lf 122606352326807)) (node (lf 42336231399437) (lf 1144050653250650158) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731139018789) (lf 1022405086678351898) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 7674539170375017906196) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3342697) (lf 8191183115727181119514) (lf 1646727)) (node (lf 11142328850567594852390) (lf 927853678659469340) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14832787605) (lf 9371873843126332932172) (lf 14832787605) (lf 14832787605)) (node (lf 2089199) (lf 972880880249536572) (lf 2089199) (lf 2089199))) (node (node (lf 1220629) (lf 86870479028254) (lf 8117396144929766834212) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 9298077834343338311710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711884953) (lf 9298276023513268551766) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 7969669056758351577100) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537319477275) (lf 918836587625283642) (lf 33537319477275) (lf 33537319477275)) (node (lf 118210990497987) (lf 1026943867054456876) (lf 118210990497987) (lf 118210990497987)) (node (lf 1144037465621381278) (lf 1130488178395004942) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3482023) (lf 5903633721598635327502) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777241) (lf 1117018059967332359) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724033677) (lf 9150548929844295155764) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608413863) (lf 1130525562596212762) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 738671706910261268) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 7674539171474529533974) (lf 548883)) (node (lf 55528357437477) (lf 86867458637852) (lf 55528357437477) (lf 55528357437477)) (node (lf 122609573945543) (lf 9372080995515052818484) (lf 122609573945543) (lf 122609573945543)) (node (lf 893003) (lf 1022408385884373028) (lf 893003) (lf 893003))) (node (node (lf 15944059559947) (lf 3416479) (lf 8191345245313766752282) (lf 15944059559947)) (node (lf 33538661720085) (lf 1117010363385823260) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775720983) (lf 9371981929517390020684) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 1044959921273897028) (lf 811091) (lf 811091))) (node (node (lf 14429659287) (lf 136348368306220) (lf 8560289150480558047288) (lf 14429659287)) (node (lf 68723570810925) (lf 9298167906335885885470) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057693) (lf 9150621011627589025888) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521802424) (lf 7305631306099873546252) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85837127663780156267462668) (lf 1117004866834595916) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7047028805) (lf 1116994970222805038) (lf 7047028805) (lf 7047028805)) (node (lf 6510288977) (lf 1022407285298987028) (lf 6510288977) (lf 6510288977)) (node (lf 3178773) (lf 8117288046444081840142) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3178841) (lf 8117414151631694954518) (lf 172037)) (node (lf 10847144907794593103878) (lf 139646432804892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535523156041) (lf 9150548933142830039098) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958059) (lf 846767996055027750) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723237347941498886) (lf 9060073500) (lf 8560118000500578123808) (lf 81605370723237347941498886)) (node (lf 12416606359) (lf 1117019159478976540) (lf 12416606359) (lf 12416606359)) (node (lf 135804653068487) (lf 1144027563506221134) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859795) (lf 1022439175700070488) (lf 1859795) (lf 1859795))) (node (node (lf 5973155865) (lf 125353251864622) (lf 990906273405468734) (lf 5973155865)) (node (lf 1548449) (lf 1135006070465789996) (lf 1548449) (lf 1548449)) (node (lf 69825498701903) (lf 1022398488668962828) (lf 69825498701903) (lf 69825498701903)) (node (lf 114852565098911132447113276) (lf 8117396131735627300876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636696870927) (lf 1117010364258517078) (lf 34636696870927) (lf 34636696870927)) (node (lf 5167996995) (lf 136347495645230) (lf 5167996995) (lf 5167996995)) (node (lf 1013431976714764448) (lf 1130491477466808342) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522845) (lf 8191327224318187470862) (lf 3522845) (lf 3522845)))) (node (node (node (lf 139271) (lf 3514795) (lf 8117288053041151606810) (lf 139271)) (node (lf 12550758539) (lf 1026919677798285340) (lf 12550758539) (lf 12550758539)) (node (lf 6107619411) (lf 9371972912422530613306) (lf 6107619411) (lf 6107619411)) (node (lf 1941709) (lf 999900278990553144) (lf 1941709) (lf 1941709))) (node (node (lf 3422724115) (lf 136347495137287) (lf 8117450185926272122912) (lf 3422724115)) (node (lf 1405189058262794264) (lf 8412526032412612132894) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101272279) (lf 1135024762163773526) (lf 15101272279) (lf 15101272279)) (node (lf 2072821) (lf 5682263784414951669772) (lf 2072821) (lf 2072821))) (node (node (lf 50031738724379) (lf 98965106933812) (lf 8191345275000580702288) (lf 50031738724379)) (node (lf 13758963909) (lf 1144027563506122796) (lf 13758963909) (lf 13758963909)) (node (lf 140202833862871) (lf 972854491970469900) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204511707358) (lf 8117540246923703418892) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 122606218076303) (lf 1026943869269082208) (lf 122606218076303) (lf 122606218076303)) (node (lf 51132727140365) (lf 9150422829054728552500) (lf 51132727140365) (lf 51132727140365)) (node (lf 134705812644005) (lf 1022418280818081818) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457325) (lf 8559982885914686996500) (lf 3457325) (lf 3457325)))) (node (node (node (lf 109961364422788) (lf 3457387) (lf 7969840201240773361690) (lf 109961364422788)) (node (lf 3557187603) (lf 1026932871938015260) (lf 3557187603) (lf 3557187603)) (node (lf 14832836757) (lf 9298122895628379537484) (lf 14832836757) (lf 14832836757)) (node (lf 17114718415) (lf 1130524465366270012) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182836931263069331460) (lf 1134993976576671774) (lf 8117450188125295378468) (lf 10182836931263069331460)) (node (lf 103916399648939) (lf 8265069173412979130398) (lf 103916399648939) (lf 103916399648939)) (node (lf 52233044189211) (lf 1035951066443415642) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783975) (lf 6051225687487578062860) (lf 17114783975) (lf 17114783975))) (node (node (lf 51129237069845) (lf 102263641817146) (lf 51129237069845) (lf 51129237069845)) (node (lf 118211393151171) (lf 1117018059967332396) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332690051161) (lf 1022408384407977998) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211529) (lf 7305586271203111387150) (lf 3211529) (lf 3211529))) (node (node (lf 10625756950164884652056) (lf 1144039658738401380) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8707854109071898132676) (lf 1116991671688183860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8781695141208057757862) (lf 1022418281220735008) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 7969822183543728963604) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3539277) (lf 8559982887014198624278) (lf 1335429)) (node (lf 125906229436579) (lf 1144001175226662940) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813078204559) (lf 9150503897146556252218) (lf 113813078204559) (lf 113813078204559)) (node (lf 811083) (lf 1130506871569350692) (lf 811083) (lf 811083))) (node (node (lf 80999653353768227677749252) (lf 3539325) (lf 738678303980027936) (lf 80999653353768227677749252)) (node (lf 93091568025198314593222676) (lf 125351037190172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232641372183) (lf 963883575995449422) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 1022439174492110918) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 139646903238700) (lf 1044938474622795836) (lf 14429708439)) (node (lf 16980091067) (lf 9298185920734395400222) (lf 16980091067) (lf 16980091067)) (node (lf 16980386013) (lf 9372063005305799114848) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 8191075021639542636556) (lf 2056315) (lf 2056315))) (node (node (lf 18144022454287) (lf 963883579015348302) (lf 18144022454287) (lf 18144022454287)) (node (lf 13490512069) (lf 1117004865827602478) (lf 13490512069) (lf 13490512069)) (node (lf 123710025212121) (lf 1022420479438716948) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293461) (lf 7305739393590442262542) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1220741) (lf 3293529) (lf 990874387568115734) (lf 1220741)) (node (lf 3825541159) (lf 113254932529180) (lf 3825541159) (lf 3825541159)) (node (lf 12396644407632502259728) (lf 1035930175722438714) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056363) (lf 1022435873809694758) (lf 2056363) (lf 2056363))) (node (node (lf 927828394254614662) (lf 102263507337244) (lf 8117414157129253093408) (lf 927828394254614662)) (node (lf 12013854871) (lf 1144050653250650140) (lf 12013854871) (lf 12013854871)) (node (lf 8191327264458147414166) (lf 9371954909019137376334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007157) (lf 1022439175968505948) (lf 2007157) (lf 2007157))) (node (node (lf 14563877015) (lf 136348502523950) (lf 1044953867785797694) (lf 14563877015)) (node (lf 13356277955) (lf 1026922976333217836) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451415) (lf 1022405085738827788) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548161054572732) (lf 7969840193544191967244) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 52228882882575) (lf 1135024762902249558) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758980291) (lf 1117015860944044078) (lf 13758980291) (lf 13758980291)) (node (lf 827491) (lf 1022424877619511318) (lf 827491) (lf 827491)) (node (lf 3244321) (lf 7674521155976508391444) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335889) (lf 3506533) (lf 8117306067439661121562) (lf 335889)) (node (lf 11068532865973856059428) (lf 1144013269854748700) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1728707) (lf 9298276008120105762874) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 138001326260284) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 139646903238684) (lf 8560226086891635212320) (lf 12013707411)) (node (lf 1515673) (lf 7600896314765679738910) (lf 1515673) (lf 1515673)) (node (lf 123709622509769) (lf 9150593984532266614870) (lf 123709622509769) (lf 123709622509769)) (node (lf 2007221) (lf 6936642381429482881036) (lf 2007221) (lf 2007221))) (node (node (lf 102815008776331) (lf 1026919680147488820) (lf 102815008776331) (lf 102815008776331)) (node (lf 8412634141899923931268) (lf 1117010363385823276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202833862815) (lf 1130524462145044492) (lf 140202833862815) (lf 140202833862815)) (node (lf 8523817057) (lf 8560280119092047478796) (lf 8523817057) (lf 8523817057))) (node (node (lf 999887088878043286) (lf 1117015861950873696) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 100344827939109294114947084) (lf 9298077846437966217268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9003056068993060733092) (lf 137999044558874) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457327) (lf 720657308400746516) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1812062219) (lf 3482023) (lf 972862187813453850) (lf 1812062219)) (node (lf 1532083) (lf 1144026463994478620) (lf 1532083) (lf 1532083)) (node (lf 16443482309) (lf 1135019264605634636) (lf 16443482309) (lf 16443482309)) (node (lf 15906709713) (lf 1044959920737026108) (lf 15906709713) (lf 15906709713))) (node (node (lf 810731505810817156) (lf 9060073516) (lf 972868784883220518) (lf 810731505810817156)) (node (lf 1126003273486450842) (lf 963857187716382750) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608357357895706) (lf 1117018059967332442) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023655) (lf 693631312589963276) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 1035930177802911802) (lf 18143888187405) (lf 18143888187405)) (node (lf 7896134315035445444742) (lf 1135033558256893996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332690018385) (lf 124804099719182) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 5903651735997144842254) (lf 3326217) (lf 3326217))) (node (node (lf 10805829785) (lf 1144040758115811430) (lf 10805829785) (lf 10805829785)) (node (lf 8707854107422429315212) (lf 8486511179185817124916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 57731273498665) (lf 124805307678752) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 8117414150532183326740) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 999880487445446676) (lf 548869)) (node (lf 11208532131) (lf 1144050653854679160) (lf 11208532131) (lf 11208532131)) (node (lf 52232238784527) (lf 9298185932829023305780) (lf 52232238784527) (lf 52232238784527)) (node (lf 16712016103) (lf 1130517866417356832) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403045515) (lf 3252619) (lf 8117459189826991996954) (lf 10403045515)) (node (lf 1482805) (lf 1035941170838618140) (lf 1482805) (lf 1482805)) (node (lf 1098999269854691476) (lf 9298167931624653324364) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 974965) (lf 138003608223806) (lf 974965) (lf 974965))) (node (node (lf 10256777027746147745798) (lf 117656804573228) (lf 882806686598283320) (lf 10256777027746147745798)) (node (lf 33539064504365) (lf 9371909846634584522782) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057755) (lf 1144040757645852762) (lf 68725987057755) (lf 68725987057755)) (node (lf 8120901689) (lf 8559982881516640485388) (lf 8120901689) (lf 8120901689))) (node (node (lf 51131384602653) (lf 1144016568860000314) (lf 51131384602653) (lf 51131384602653)) (node (lf 1646665) (lf 1008905279020367918) (lf 1646665) (lf 1646665)) (node (lf 6510338081) (lf 1022438071222370318) (lf 6510338081) (lf 6510338081)) (node (lf 3326221) (lf 8191048001141289992206) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3178833) (lf 7674566193072293806102) (lf 1335435)) (node (lf 125356406513796) (lf 113254932512796) (lf 125356406513796) (lf 125356406513796)) (node (lf 8781650092566125297862) (lf 8486430117691059191866) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941731) (lf 1022431475628900388) (lf 1941731) (lf 1941731))) (node (node (lf 13691363460) (lf 3473791) (lf 7969741125347505913888) (lf 13691363460)) (node (lf 103915996881045) (lf 1035951066443415580) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 9298122896727891165262) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 1022438075651555408) (lf 2056439) (lf 2056439))) (node (node (lf 3825410071) (lf 102263641554990) (lf 8117540273311982485564) (lf 3825410071)) (node (lf 69823216705583) (lf 123151745138732) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034775) (lf 9372063007504822370404) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072827) (lf 7969732107153134878732) (lf 2072827) (lf 2072827))) (node (node (lf 52229017165847) (lf 1135020364855738446) (lf 52229017165847) (lf 52229017165847)) (node (lf 14564270277) (lf 1144027563506122798) (lf 14564270277) (lf 14564270277)) (node (lf 123710025113761) (lf 1022435872601735188) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277079) (lf 999877188910563342) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3473755) (lf 8191345243114743496726) (lf 188423)) (node (lf 1400875) (lf 126450682675228) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 8486511182484352008250) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315693645) (lf 1130506872911527992) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957263) (lf 8926216220) (lf 936836688792502304) (lf 5435957263)) (node (lf 1107986675349635222) (lf 1134993975837818910) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 9298276019115222040654) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 5903597691702104670220) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563942553) (lf 139646903238702) (lf 8560226106682844512324) (lf 14563942553)) (node (lf 1613893) (lf 963882476215304236) (lf 1613893) (lf 1613893)) (node (lf 69825364418639) (lf 846753702403866636) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523735135) (lf 972854491232059404) (lf 8523735135) (lf 8523735135))) (node (node (lf 88521357615247) (lf 126452897726554) (lf 88521357615247) (lf 88521357615247)) (node (lf 1679437) (lf 1117019159478976558) (lf 1679437) (lf 1679437)) (node (lf 1892579) (lf 1022438071759241238) (lf 1892579) (lf 1892579)) (node (lf 3162407) (lf 6789095454835348815892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3506535) (lf 828746997992718362) (lf 79791760605869320014184452)) (node (lf 34637770743823) (lf 1116994970222805020) (lf 34637770743823) (lf 34637770743823)) (node (lf 14564352197) (lf 8265069198701746569292) (lf 14564352197) (lf 14564352197)) (node (lf 8523735087) (lf 936852083230507068) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 837756401169678366) (lf 8560280130087163756576) (lf 12013756563)) (node (lf 1531963) (lf 9371783745845017919518) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 9371972927815693402198) (lf 16711950553) (lf 16711950553)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679))) (node (node (lf 102264984453258) (lf 1144013270325116980) (lf 102264984453258) (lf 102264984453258)) (node (lf 98531217821732469624815622) (lf 136347495645228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144037465621446862) (lf 1022399588314824718) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260675) (lf 8117234003248553295886) (lf 3260675) (lf 3260675))) (node (node (lf 18144022470681) (lf 1035953267547095140) (lf 18144022470681) (lf 18144022470681)) (node (lf 121509793849541) (lf 9371873829932193398836) (lf 121509793849541) (lf 121509793849541)) (node (lf 108203214782563847118798886) (lf 1022438072027676698) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227961) (lf 8191075026037589147668) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 5903651740395191353366) (lf 155659)) (node (lf 12013854883) (lf 837756396002066460) (lf 12013854883) (lf 12013854883)) (node (lf 100949364644899552838074382) (lf 9371981916323250487348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136904835899593) (lf 1022439171941974048) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624369291) (lf 3219847) (lf 8117540254620284813338) (lf 13624369291)) (node (lf 33538930286629) (lf 117653784674332) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 9371972922318135263308) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 1022435875822960708) (lf 974947) (lf 974947))) (node (node (lf 118207768879251) (lf 123154362794028) (lf 8117504242315940200504) (lf 118207768879251)) (node (lf 68723570860077) (lf 1144001175227154462) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605853) (lf 9150612004428334268512) (lf 68725718605853) (lf 68725718605853)) (node (lf 136904835801273) (lf 6936696424625011425292) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51131384569869) (lf 1026932874287022156) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028807) (lf 1144013269854748718) (lf 7047028807) (lf 7047028807)) (node (lf 6510321745) (lf 1022399588717477908) (lf 6510321745) (lf 6510321745)) (node (lf 3260687) (lf 720654009865863182) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3342673) (lf 8560009908611962896406) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 126450682658844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125265038) (lf 963872580879171642) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958115) (lf 1022439172210409508) (lf 1958115) (lf 1958115))) (node (node (lf 43433863667727) (lf 86870478536732) (lf 7969822190140798730272) (lf 43433863667727)) (node (lf 9002839869819446395028) (lf 1117018059967332380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1035941170838716494) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 1130531063778312272) (lf 2056419) (lf 2056419))) (node (node (lf 5972893717) (lf 8926216238) (lf 8560289152679581302844) (lf 5972893717)) (node (lf 1432213954964701214) (lf 837768490630152236) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 53332690001999) (lf 9372081032898448162936) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389566557) (lf 8117315066942334484492) (lf 8389566557) (lf 8389566557))) (node (node (lf 17044242358287) (lf 1026938371710943318) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638143177) (lf 1135024762163740718) (lf 15638143177) (lf 15638143177)) (node (lf 123709622460577) (lf 1022401787874983958) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375389) (lf 8191246159524894654478) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3277151) (lf 720660606935629850) (lf 1237127)) (node (lf 3020251147) (lf 837768490630152220) (lf 3020251147) (lf 3020251147)) (node (lf 15101206733) (lf 8486529196882861523002) (lf 15101206733) (lf 15101206733)) (node (lf 7315497005) (lf 1022435875017654328) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 125353386082332) (lf 1044923081460006944) (lf 1204243)) (node (lf 1405154423310975000) (lf 1134993975837835294) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691900407449987498008) (lf 1026938369496268886) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2040053) (lf 7674485122781442850828) (lf 2040053) (lf 2040053))) (node (node (lf 32437673631771) (lf 963869285229969460) (lf 8117540284307098763344) (lf 32437673631771)) (node (lf 13490495683) (lf 1144026463994478636) (lf 13490495683) (lf 13490495683)) (node (lf 105784551419033653416149022) (lf 1022424876948422668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1148555360443678942) (lf 7969930265536739541004) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122606352326799) (lf 138547525812314) (lf 122606352326799) (lf 122606352326799)) (node (lf 51132458688525) (lf 1144052852273938478) (lf 51132458688525) (lf 51132458688525)) (node (lf 107598678076773038304280644) (lf 1130491477735243802) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326247) (lf 7969687075554907602964) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253509) (lf 3359083) (lf 846761396502233114) (lf 1253509)) (node (lf 11142328850567594852366) (lf 963882476215304220) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14161584277) (lf 963882476483821644) (lf 14161584277) (lf 14161584277)) (node (lf 1958095) (lf 1022435875286089788) (lf 1958095) (lf 1958095))) (node (node (lf 83417800140907063963435012) (lf 1008893187010068510) (lf 846766894060372004) (lf 83417800140907063963435012)) (node (lf 94905178124558541550600218) (lf 9371864810638310735902) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930377) (lf 9372062999808240975958) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130791) (lf 8117243009348296425484) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521691) (lf 927843786880041018) (lf 51129505521691) (lf 51129505521691)) (node (lf 118211393167559) (lf 1117015860944044076) (lf 118211393167559) (lf 118211393167559)) (node (lf 9371954918370892693662) (lf 1022405085873045518) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3514795) (lf 6789077437138304417806) (lf 3514795) (lf 3514795))) (node (node (lf 53328528777233) (lf 1135032459349426276) (lf 53328528777233) (lf 53328528777233)) (node (lf 121510062301325) (lf 9298122882434240004148) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407143297191) (lf 1044959918455324698) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 8117315071340380995604) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 7969687076654419230742) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1008893184392282140) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912858267791) (lf 7600977394952135344186) (lf 114912858267791) (lf 114912858267791)) (node (lf 892971) (lf 1022418281489170468) (lf 892971) (lf 892971))) (node (node (lf 42333143932939) (lf 3441021) (lf 8560280126788628873242) (lf 42333143932939)) (node (lf 64324987297813) (lf 1135024762163740700) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 9298276018015710412876) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 1022431477910601798) (lf 811059) (lf 811059))) (node (node (lf 10671546515) (lf 136348502523948) (lf 972880879511126076) (lf 10671546515)) (node (lf 68723570810909) (lf 9371954882630858309662) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718491165) (lf 9298194964217533874272) (lf 68725718491165) (lf 68725718491165)) (node (lf 9187586568371679461560) (lf 7674566187574735667212) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85837127663781805736230924) (lf 1135019265209892940) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5973352521) (lf 1135009369000722478) (lf 5973352521) (lf 5973352521)) (node (lf 53332287299617) (lf 1022408384810631188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 8191075022739054264334) (lf 3195157) (lf 3195157)))) (node (node (node (lf 303109) (lf 3211609) (lf 8191201127926667378710) (lf 303109)) (node (lf 15503515811) (lf 98959536537628) (lf 15503515811) (lf 15503515811)) (node (lf 53331750412365) (lf 9298122885732774887482) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859787) (lf 1022420480646676518) (lf 1859787) (lf 1859787))) (node (node (lf 81605370723245044522893318) (lf 98964972404764) (lf 846764695037116448) (lf 81605370723245044522893318)) (node (lf 12416508055) (lf 1135033558256893980) (lf 12416508055) (lf 12416508055)) (node (lf 122609976533143) (lf 8412724217184495861838) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 1130525566756962392) (lf 1859763) (lf 1859763))) (node (node (lf 10268893333) (lf 125353386082350) (lf 999913472794427454) (lf 10268893333)) (node (lf 1515681) (lf 1144013269854748716) (lf 1515681) (lf 1515681)) (node (lf 53332689936415) (lf 1022399588180606988) (lf 53332689936415) (lf 53332689936415)) (node (lf 139104664395965) (lf 8191183108030599725068) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52228882915343) (lf 1117010364392734806) (lf 52228882915343) (lf 52228882915343)) (node (lf 6107537483) (lf 138546787336238) (lf 6107537483) (lf 6107537483)) (node (lf 1013431976714698912) (lf 1022407285433204758) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408159) (lf 8191345238716696985614) (lf 3408159) (lf 3408159)))) (node (node (node (lf 204807) (lf 3375461) (lf 8191075029336124031002) (lf 204807)) (node (lf 102266058326154) (lf 1035926877187244060) (lf 102266058326154) (lf 102266058326154)) (node (lf 6107586627) (lf 9150620990736868098106) (lf 6107586627) (lf 6107586627)) (node (lf 16980484325) (lf 1022439173552586808) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 136348502523932) (lf 7969930276531855818784) (lf 1812127763)) (node (lf 11511308765289616048152) (lf 9150395795362336374814) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384969) (lf 1144031961552732246) (lf 14564384969) (lf 14564384969)) (node (lf 16980549813) (lf 5903624713299868942348) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738740763) (lf 1008905281503756340) (lf 8191345279398627213400) (lf 50031738740763)) (node (lf 125907840344261) (lf 117653784674348) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025162911) (lf 1022435872064864268) (lf 123710025162911) (lf 123710025162911)) (node (lf 1148555360443678942) (lf 8191327223218675843084) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 122606218043535) (lf 1026943869403299936) (lf 122606218043535) (lf 122606218043535)) (node (lf 51132458639373) (lf 9297996781644673400884) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108474179749) (lf 846761398985261082) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506477) (lf 6125039689778361270292) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1138699) (lf 3506539) (lf 8117414153830718210074) (lf 1138699)) (node (lf 1482931) (lf 1035940071326973980) (lf 1482931) (lf 1482931)) (node (lf 16443449541) (lf 9371909871923351961676) (lf 16443449541) (lf 16443449541)) (node (lf 16040927441) (lf 999902478013808700) (lf 16040927441) (lf 16040927441))) (node (node (lf 10268876947) (lf 1144001175697211422) (lf 8191327236412815376420) (lf 10268876947)) (node (lf 103916399648923) (lf 9150512888952648220702) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 1117015860944044122) (lf 51133398278219) (lf 51133398278219)) (node (lf 17114783959) (lf 6125012663782550487052) (lf 17114783959) (lf 17114783959))) (node (node (lf 33537051025421) (lf 1008908580172857402) (lf 33537051025421) (lf 33537051025421)) (node (lf 127007486173379) (lf 1135032458745249836) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332690051153) (lf 1022418280012775438) (lf 53332690051153) (lf 53332690051153)) (node (lf 3227913) (lf 7969669057857863204878) (lf 3227913) (lf 3227913))) (node (node (lf 10625756950164884652048) (lf 1117019160485757030) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8117504253868195217548) (lf 1135006070466101300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870067985174806694) (lf 846764697520144416) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 8117396136133673811988) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 6051252714582900473878) (lf 1138823)) (node (lf 98967120789636) (lf 3087368220) (lf 98967120789636) (lf 98967120789636)) (node (lf 122609439694991) (lf 9298077849736501100602) (lf 122609439694991) (lf 122609439694991)) (node (lf 811051) (lf 124805576114212) (lf 811051) (lf 811051))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 7674584212968361459744) (lf 81000833945388945089052676)) (node (lf 103915996995733) (lf 136347495645212) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151174) (lf 8265105228598277226574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 1130525565549002822) (lf 2056437) (lf 2056437))) (node (node (lf 7895918115861830975622) (lf 139647037456428) (lf 7969876248729490063420) (lf 7895918115861830975622)) (node (lf 139100906021045) (lf 9371972897029367824414) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218701) (lf 9372081019704308629600) (lf 139103322218701) (lf 139103322218701)) (node (lf 1024123) (lf 8560009903114404757516) (lf 1024123) (lf 1024123))) (node (node (lf 34636831121435) (lf 113258758094926) (lf 34636831121435) (lf 34636831121435)) (node (lf 14027399367) (lf 1135019264605519918) (lf 14027399367) (lf 14027399367)) (node (lf 123710025212113) (lf 1130506870495608852) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326229) (lf 8191183109130111352846) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1351813) (lf 3342681) (lf 999881586957074454) (lf 1351813)) (node (lf 7046766631) (lf 117653515911196) (lf 7046766631) (lf 7046766631)) (node (lf 12396644407632368042000) (lf 1116994970223067194) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1663147) (lf 1022438072832983078) (lf 1663147) (lf 1663147))) (node (node (lf 113259295359110) (lf 112159112134684) (lf 8191201133424225517600) (lf 113259295359110)) (node (lf 16577257623) (lf 1144052852273938460) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571222) (lf 9150611994532729618510) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389599349) (lf 1130525567025397852) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780629) (lf 138546786975749) (lf 999920069864292414) (lf 10805780629)) (node (lf 13624713411) (lf 1035930175722176556) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938719) (lf 1022407284762116108) (lf 52232909938719) (lf 52232909938719)) (node (lf 1139548160517701820) (lf 8117414146134136815628) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 52231030431767) (lf 1144031962157006934) (lf 52231030431767) (lf 52231030431767)) (node (lf 13758980235) (lf 1135030259721961518) (lf 13758980235) (lf 13758980235)) (node (lf 843875) (lf 1022425977131155478) (lf 843875) (lf 843875)) (node (lf 3277089) (lf 7969669061156398088212) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598033) (lf 3539301) (lf 8191093043734633545754) (lf 598033)) (node (lf 11068532865973856059404) (lf 927843783054671900) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1728659) (lf 9372062984415078187066) (lf 1728659) (lf 1728659)) (node (lf 8523735143) (lf 882808887701962812) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 139647037456412) (lf 8117540257918819696672) (lf 14161191059)) (node (lf 2039993) (lf 8264979101420431556638) (lf 2039993) (lf 2039993)) (node (lf 136904298930391) (lf 9298167937122211463254) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023543) (lf 666609714825691148) (lf 2023543) (lf 2023543))) (node (node (lf 837756402512576650) (lf 1116991672560844852) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 1135024762163740716) (lf 1630279) (lf 1630279)) (node (lf 140202699579599) (lf 999876089734742028) (lf 140202699579599) (lf 140202699579599)) (node (lf 8389599329) (lf 5534689832924518449166) (lf 8389599329) (lf 8389599329))) (node (node (lf 999887088878043278) (lf 1135030260326170720) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 100344827939107644646129676) (lf 9371864822732938641460) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9003074083391570215076) (lf 1022424877887946778) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424565) (lf 7305631310497920057364) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597722763) (lf 3391859) (lf 990876586591371290) (lf 9597722763)) (node (lf 1466531) (lf 963883575726948380) (lf 1466531) (lf 1466531)) (node (lf 14832672917) (lf 1144026463994593356) (lf 14832672917) (lf 14832672917)) (node (lf 1941737) (lf 124807723647038) (lf 1941737) (lf 1941737))) (node (node (lf 1237015) (lf 98964972404780) (lf 8191345251910836518950) (lf 1237015)) (node (lf 1126003273486385306) (lf 8265105202209998159902) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584816600607743361050) (lf 1135032458745249882) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2023639) (lf 7674539165976971395084) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477269) (lf 1035930177937129530) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486430125394151096454) (lf 1144040757645852716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510338137) (lf 1022424877082640398) (lf 6510338137) (lf 6510338137)) (node (lf 3178765) (lf 6789095451536813932558) (lf 3178765) (lf 3178765))) (node (node (lf 15100813471) (lf 1144040758250029158) (lf 15100813471) (lf 15100813471)) (node (lf 8707854109071898083468) (lf 9150593965840568942644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807751456828358694338600) (lf 137999447212064) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 8191201126827155750932) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 8117504222524730900500) (lf 90119)) (node (lf 11476967587) (lf 1144052852743716988) (lf 11476967587) (lf 11476967587)) (node (lf 52232104501263) (lf 9371972909123995729972) (lf 52232104501263) (lf 52232104501263)) (node (lf 15638257865) (lf 1022435873407041568) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 3424633) (lf 7969930273233320935450) (lf 11476787339)) (node (lf 31339638579221) (lf 1117005965339246620) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098997070428668052) (lf 9371954907919625748556) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 958563) (lf 1022425980218163268) (lf 958563) (lf 958563))) (node (node (lf 10256777031044749778950) (lf 8926216236) (lf 972878680487870520) (lf 10256777031044749778950)) (node (lf 33539064504349) (lf 1008893184392773662) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555816989) (lf 1135043453861691482) (lf 53332555816989) (lf 53332555816989)) (node (lf 66527500640313) (lf 6051252709085342334988) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537050976269) (lf 1144016568994218042) (lf 33537050976269) (lf 33537050976269)) (node (lf 4899528773) (lf 1026919677798285358) (lf 4899528773) (lf 4899528773)) (node (lf 53332555800657) (lf 1022439170734014478) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162383) (lf 6125039686479826386958) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3211601) (lf 7969714098252183502870) (lf 1597579)) (node (lf 1368103) (lf 6040158236) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 9150512904345811009594) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056429) (lf 1130517866685792292) (lf 2056429) (lf 2056429))) (node (node (lf 1171471) (lf 3506559) (lf 8117315077937450762272) (lf 1171471)) (node (lf 6936804533563976614036) (lf 1117015860944044060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 9371909873022863589454) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 1022439175163199568) (lf 2023651) (lf 2023651))) (node (node (lf 5972893719) (lf 112159112134702) (lf 8191327249606954909756) (lf 5972893719)) (node (lf 69823216705567) (lf 125351036829740) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034767) (lf 9372081021903331885156) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089211) (lf 8117306059743079727116) (lf 2089211) (lf 2089211))) (node (node (lf 34636831121423) (lf 1144027564110495822) (lf 34636831121423) (lf 34636831121423)) (node (lf 15638012101) (lf 117653784674350) (lf 15638012101) (lf 15638012101)) (node (lf 123709890961617) (lf 1022438071625023508) (lf 123709890961617) (lf 123709890961617)) (node (lf 3293463) (lf 7305793436785970806798) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3490139) (lf 6125039693076896153626) (lf 319495)) (node (lf 3154485291) (lf 136347495284764) (lf 3154485291) (lf 3154485291)) (node (lf 14027448521) (lf 9150593969139103825978) (lf 14027448521) (lf 14027448521)) (node (lf 7315693613) (lf 1022424879901212728) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 9060433948) (lf 972865486348337184) (lf 2214731789)) (node (lf 135252279607446) (lf 1144001175226777630) (lf 135252279607446) (lf 135252279607446)) (node (lf 66526963769431) (lf 9372062995410194464846) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852564533) (lf 6051171644292049518604) (lf 7852564533) (lf 7852564533))) (node (node (lf 14564139161) (lf 139647037456430) (lf 8560262135479863541828) (lf 14564139161)) (node (lf 55530505150531) (lf 1026932871938015276) (lf 55530505150531) (lf 55530505150531)) (node (lf 52232641437727) (lf 1022420478901846028) (lf 52232641437727) (lf 52232641437727)) (node (lf 8523735103) (lf 990868890009976844) (lf 8523735103) (lf 8523735103))) (node (node (lf 122606352326811) (lf 136348368306266) (lf 122606352326811) (lf 122606352326811)) (node (lf 51132727140427) (lf 1135033558256893998) (lf 51132727140427) (lf 51132727140427)) (node (lf 1859779) (lf 1022439171270885398) (lf 1859779) (lf 1859779)) (node (lf 3211559) (lf 6936669407425293664276) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1106053) (lf 3211625) (lf 7969822186842263846938) (lf 1106053)) (node (lf 34637770711055) (lf 1135009369000722460) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564352149) (lf 9150512914241415659596) (lf 14564352149) (lf 14564352149)) (node (lf 7449731119) (lf 1022431477239513148) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 927828393717252126) (lf 8560036937906308562980) (lf 14161240211)) (node (lf 34638710399003) (lf 8265060166213724373022) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272217) (lf 9298194958719975735382) (lf 15101272217) (lf 15101272217)) (node (lf 8523800663) (lf 8559955859918876213260) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 1144013270459334708) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 138546787336236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1008928926440472734) (lf 1130485979371716622) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326211) (lf 8191020979543525720078) (lf 3326211) (lf 3326211))) (node (node (lf 18144022470673) (lf 1035953267681312868) (lf 18144022470673) (lf 18144022470673)) (node (lf 121509793849485) (lf 963869282344288308) (lf 121509793849485) (lf 121509793849485)) (node (lf 108203214782563297027211302) (lf 1130524463084568602) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277113) (lf 8560009907512451268628) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 6936669408524805292054) (lf 548875)) (node (lf 1351717) (lf 927828389891653660) (lf 1351717) (lf 1351717)) (node (lf 114912858300615) (lf 9298276004821570879540) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712016073) (lf 1130525562998865952) (lf 16712016073) (lf 16712016073))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 8191327230915257237530) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 1008923970718318620) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775721031) (lf 9150621000632472748108) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 1022438074846249028) (lf 974931) (lf 974931))) (node (node (lf 10671562903) (lf 125353251864620) (lf 8191327247407931654200) (lf 10671562903)) (node (lf 68723570860061) (lf 8412724190796216795166) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057741) (lf 9298185957018279116896) (lf 68725987057741) (lf 68725987057741)) (node (lf 1121531563521933528) (lf 720652910354235404) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 85837127663781805736280084) (lf 1035940073541779532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5436416069) (lf 1008908577555300398) (lf 5436416069) (lf 5436416069)) (node (lf 53332555735073) (lf 1022401787740766228) (lf 53332555735073) (lf 53332555735073)) (node (lf 3293455) (lf 7674566188674247294990) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8117396137233185439766) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 136347495268380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092016033906830) (lf 8265105217603160948794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056431) (lf 1044959919126413348) (lf 2056431) (lf 2056431))) (node (node (lf 81604190059559036492267526) (lf 8925839388) (lf 8117396142730743578656) (lf 81604190059559036492267526)) (node (lf 9002857884217955877012) (lf 1135032458745249820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 1117005965339344974) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 1022438076188426328) (lf 2056403) (lf 2056403))) (node (node (lf 3825475609) (lf 123154228576302) (lf 990900775847247934) (lf 3825475609)) (node (lf 1548473) (lf 1008905279020367916) (lf 1548473) (lf 1548473)) (node (lf 69825498701911) (lf 138001326563388) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389501021) (lf 6936804511016068513804) (lf 8389501021) (lf 8389501021))) (node (node (lf 34636696870935) (lf 1026938371845161046) (lf 34636696870935) (lf 34636696870935)) (node (lf 1663051) (lf 1144031961552699438) (lf 1663051) (lf 1663051)) (node (lf 1013431976714764496) (lf 1130488178931875862) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473693) (lf 8560181040999756775438) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1368199) (lf 3318163) (lf 7674566195271317061658) (lf 1368199)) (node (lf 3959808043) (lf 98962086723612) (lf 3959808043) (lf 3959808043)) (node (lf 15101206729) (lf 9150611983537613340730) (lf 15101206729) (lf 15101206729)) (node (lf 1941733) (lf 1022438074040942648) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 126452897726492) (lf 7674728328156437577760) (lf 1543675923)) (node (lf 1405189058262892568) (lf 1144001175226794014) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 12691900403601495359512) (lf 1035945568885227606) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712114357) (lf 8117206980551277395980) (lf 16712114357) (lf 16712114357))) (node (node (lf 50029859676187) (lf 963869285364187188) (lf 8191327260602071187536) (lf 50029859676187)) (node (lf 13758931139) (lf 1117005965339246636) (lf 13758931139) (lf 13758931139)) (node (lf 105785658228184424664121374) (lf 1022425976460066828) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204511772910) (lf 8117504218126684389388) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 87421577519247) (lf 139646903238746) (lf 87421577519247) (lf 87421577519247)) (node (lf 51132727140421) (lf 8264979113515059462196) (lf 51132727140421) (lf 51132727140421)) (node (lf 107598678076773038304280612) (lf 1022407285701640218) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 8117261028144852451348) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3391851) (lf 7231970438291049119770) (lf 1646725)) (node (lf 1466419) (lf 112156226453532) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 8265105227498765598796) (lf 14832836805) (lf 14832836805)) (node (lf 17114718439) (lf 990895278759051324) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182728842672787832836) (lf 1035914784774340638) (lf 8191201135623248773156) (lf 10182728842672787832836)) (node (lf 94905178115550791936065562) (lf 7896134291938117009438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930329) (lf 9372081014206750490710) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130775) (lf 8559964867118130970636) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944730714125) (lf 963872583899070522) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 1135030259721961516) (lf 127007486189767) (lf 127007486189767)) (node (lf 1144036915261587614) (lf 1130491476929937422) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3383707) (lf 6936651389728249266190) (lf 3383707) (lf 3383707))) (node (node (lf 10625473221738958618640) (lf 1135032459483644004) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 121509793800333) (lf 9371909858729212428340) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266394310) (lf 1022407286104293408) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 6936804515414115024916) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 8117261029244364079126) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1116979577059786780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 122609573945487) (lf 8265060181606887161914) (lf 122609573945487) (lf 122609573945487)) (node (lf 909387) (lf 846766896543399972) (lf 909387) (lf 909387))) (node (node (lf 24740957921293) (lf 3473789) (lf 8560289133987883630618) (lf 24740957921293)) (node (lf 93091568025198314593337380) (lf 1144031961552699420) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641470487) (lf 9372062994310682837068) (lf 52232641470487) (lf 52232641470487)) (node (lf 679987) (lf 1022435875957178438) (lf 679987) (lf 679987))) (node (node (lf 118208171532435) (lf 138547391594540) (lf 990895278289043516) (lf 118208171532435)) (node (lf 68723570745373) (lf 8486529181489698734110) (lf 68723570745373) (lf 68723570745373)) (node (lf 12839366271999406604316) (lf 9371981940512506298464) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1121531562716496056) (lf 7969714092754625363980) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1302559) (lf 1135019265344110668) (lf 1302559) (lf 1302559)) (node (lf 7047094345) (lf 963882476215304238) (lf 7047094345) (lf 7047094345)) (node (lf 6510288929) (lf 1022418280415428628) (lf 6510288929) (lf 6510288929)) (node (lf 3227925) (lf 7305649321597894688782) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3227993) (lf 936831191234363414) (lf 565253)) (node (lf 126455045701766) (lf 102258474074140) (lf 126455045701766) (lf 126455045701766)) (node (lf 101553310987325458780586000) (lf 9371909862027747311674) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859755) (lf 1022424878693253158) (lf 1859755) (lf 1859755))) (node (node (lf 113810124955787) (lf 98959536390151) (lf 7674692299359418548256) (lf 113810124955787)) (node (lf 16577405095) (lf 1144040757645852700) (lf 16577405095) (lf 16577405095)) (node (lf 135804653068439) (lf 9150593980134220103758) (lf 135804653068439) (lf 135804653068439)) (node (lf 1728691) (lf 1044959922616074328) (lf 1728691) (lf 1728691))) (node (node (lf 10805780631) (lf 126452897726510) (lf 990910671452045374) (lf 10805780631)) (node (lf 12617973920) (lf 927843783054671916) (lf 12617973920) (lf 12617973920)) (node (lf 69825498701855) (lf 1022401787203895308) (lf 69825498701855) (lf 69825498701855)) (node (lf 1139548161054703836) (lf 846753699920838668) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 52231030431771) (lf 1135024762163740677) (lf 52231030431771) (lf 52231030431771)) (node (lf 6107553867) (lf 139646433181742) (lf 6107553867) (lf 6107553867)) (node (lf 1013431976446263456) (lf 1022418280549646358) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178785) (lf 5903633724897170210836) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204805) (lf 3424613) (lf 8560009910810986151962) (lf 204805)) (node (lf 33538124849165) (lf 1116991671687872540) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107586579) (lf 9298194943326812946490) (lf 6107586579) (lf 6107586579)) (node (lf 15906676941) (lf 1044959920468590648) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 138547391594524) (lf 8117504229121800667168) (lf 10134659219)) (node (lf 1515701) (lf 9297969747952281223198) (lf 1515701) (lf 1515701)) (node (lf 16711885015) (lf 8412724221582542372950) (lf 16711885015) (lf 16711885015)) (node (lf 2007269) (lf 6124985642184786214924) (lf 2007269) (lf 2007269))) (node (node (lf 85232590831888008332066826) (lf 1008905281637974068) (lf 8560289168072744091736) (lf 85232590831888008332066826)) (node (lf 15369576645) (lf 1008923970718318636) (lf 15369576645) (lf 15369576645)) (node (lf 140202833862863) (lf 990868890479984652) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523849849) (lf 8560262104693537964044) (lf 8523849849) (lf 8523849849))) (node (node (lf 720663361889681550) (lf 1035951068658057312) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 100344827939109294114947140) (lf 9371783757939645825076) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9003074085041039229124) (lf 1022420479841370138) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 6789122476433113088020) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1006739467) (lf 3539307) (lf 8191201130125690634266) (lf 1006739467)) (node (lf 12550840499) (lf 1117004865827602460) (lf 12550840499) (lf 12550840499)) (node (lf 14564237461) (lf 1008918473160212556) (lf 14564237461) (lf 14564237461)) (node (lf 1958121) (lf 1022439173821022268) (lf 1958121) (lf 1958121))) (node (node (lf 12147925139) (lf 1144001175831429150) (lf 8560280132286187012132) (lf 12147925139)) (node (lf 103916399583387) (lf 9298086841542593069086) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 1135030259721961562) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089207) (lf 6789095450437302304780) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 1026922978548154426) (lf 51129237069837) (lf 51129237069837)) (node (lf 127008023044291) (lf 1144039658134208556) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510338141) (lf 846754801915494414) (lf 6510338141) (lf 6510338141)) (node (lf 3260681) (lf 8117243010447808053262) (lf 3260681) (lf 3260681))) (node (node (lf 10625756950164884619280) (lf 1135033558861054054) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8707800064226900869260) (lf 1144013269855060020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 1022420480244023328) (lf 1908841) (lf 1908841)) (node (lf 3211583) (lf 846758097967349780) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 6789122477532624715798) (lf 1204359)) (node (lf 125355399856260) (lf 98959536521244) (lf 125355399856260) (lf 125355399856260)) (node (lf 122609439662223) (lf 9371864826031473524794) (lf 122609439662223) (lf 122609439662223)) (node (lf 614443) (lf 1022424878559035428) (lf 614443) (lf 614443))) (node (node (lf 9463480452) (lf 3383707) (lf 8117306070738196004896) (lf 9463480452)) (node (lf 99517816152213) (lf 138546787336220) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 8412679181188222074958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 1044959921408114758) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 98964972404782) (lf 8117459208518689669180) (lf 1253401)) (node (lf 16980091061) (lf 9298275992726942973982) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 9150621013826612281444) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 6936714439023520940044) (lf 1040507) (lf 1040507))) (node (node (lf 52229017165851) (lf 1008919575289135182) (lf 52229017165851) (lf 52229017165851)) (node (lf 14564270279) (lf 1144026463994478638) (lf 14564270279) (lf 14564270279)) (node (lf 123710025212065) (lf 1022424877485293588) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162391) (lf 8117414147233648443406) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1613957) (lf 3359067) (lf 1044917583901868054) (lf 1613957)) (node (lf 3825541157) (lf 6040174620) (lf 3825541157) (lf 3825541157)) (node (lf 114912858317001) (lf 1135009369000984634) (lf 114912858317001) (lf 114912858317001)) (node (lf 9224444023323630321834) (lf 1044959919260631078) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113260302033030) (lf 112159246352412) (lf 8560136014899087638560) (lf 113260302033030)) (node (lf 101167016493206) (lf 1008893184392396830) (lf 101167016493206) (lf 101167016493206)) (node (lf 9076770979996205891734) (lf 9298185947122674466894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 1044959922884509788) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416393365) (lf 138547391594542) (lf 1044956066809086014) (lf 12416393365)) (node (lf 13624729795) (lf 1116994970222805036) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451407) (lf 1130493675819008012) (lf 69825364451407) (lf 69825364451407)) (node (lf 9335178535360133824700) (lf 8191201122429109239820) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 52231030431759) (lf 123154362794074) (lf 52231030431759) (lf 52231030431759)) (node (lf 13893198019) (lf 1144037459110920238) (lf 13893198019) (lf 13893198019)) (node (lf 811075) (lf 1022431474689376278) (lf 811075) (lf 811075)) (node (lf 3326241) (lf 8559964871516177481748) (lf 3326241) (lf 3326241)))) (node (node (node (lf 335897) (lf 3408231) (lf 6789149501329412243482) (lf 335897)) (node (lf 90673421238057828838834188) (lf 102260621656092) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134467) (lf 9372080998813587701818) (lf 14430134467) (lf 14430134467)) (node (lf 7449927759) (lf 1022424880169648188) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 86870478651422) (lf 8191327234213792120864) (lf 10403111059)) (node (lf 12416622745) (lf 8486340030305348829214) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509721) (lf 9371954913417183887446) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523817079) (lf 7674512144379207122956) (lf 8523817079) (lf 8523817079))) (node (node (lf 86871821664394) (lf 1116991672695062580) (lf 86871821664394) (lf 86871821664394)) (node (lf 56630687948871) (lf 1144031961552699436) (lf 56630687948871) (lf 56630687948871)) (node (lf 122609976598687) (lf 1022439170599796748) (lf 122609976598687) (lf 122609976598687)) (node (lf 211114689232992) (lf 5903624714399380570126) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 999887088878010510) (lf 1135030260460388448) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 100344827939109294114897932) (lf 8265069185507607035956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1892455) (lf 1022425977399590938) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 7674566191972782178324) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10403029131) (lf 3424627) (lf 999883785980330010) (lf 10403029131)) (node (lf 1466515) (lf 113255738097692) (lf 1466515) (lf 1466515)) (node (lf 16443285653) (lf 8412724216084984234060) (lf 16443285653) (lf 16443285653)) (node (lf 1941713) (lf 138002668585022) (lf 1941713) (lf 1941713))) (node (node (lf 47830836371475) (lf 98965106622508) (lf 846777889176649784) (lf 47830836371475)) (node (lf 9224218816401005428890) (lf 8412679154799943008286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825607806998102042) (lf 1144039658134208602) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2039929) (lf 7969687071156861091852) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521685) (lf 1116994971229945914) (lf 51129505521685) (lf 51129505521685)) (node (lf 8486466154191170060422) (lf 1135043453861691436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690018337) (lf 1022425976594284558) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195149) (lf 6936669404126758780942) (lf 3195149) (lf 3195149))) (node (node (lf 15100813465) (lf 1135043454465704056) (lf 15100813465) (lf 15100813465)) (node (lf 1695823) (lf 9298167918430513791028) (lf 1695823) (lf 1695823)) (node (lf 13282196222757233557544) (lf 1022424878290599968) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3178821) (lf 936830091722735636) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 8117540251321749930004) (lf 155655)) (node (lf 12013838499) (lf 1144052852877934716) (lf 12013838499) (lf 12013838499)) (node (lf 100949364644900102929465414) (lf 9150620987438333214772) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712016101) (lf 1022438072430329888) (lf 16712016101) (lf 16712016101))) (node (node (lf 13624270987) (lf 3449251) (lf 8117504225823265783834) (lf 13624270987)) (node (lf 33538661834789) (lf 1135020364117164060) (lf 33538661834789) (lf 33538661834789)) (node (lf 1098999269451923604) (lf 9150611993433217990732) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 958547) (lf 1022431477776384068) (lf 958547) (lf 958547))) (node (node (lf 87421443301523) (lf 9060433964) (lf 999900278654746680) (lf 87421443301523)) (node (lf 68723570860085) (lf 1116979577060278302) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605901) (lf 1144050653250650202) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643491687329514818043960) (lf 6125039685380314759180) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237020685) (lf 112159112249420) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436416071) (lf 1116991671687872558) (lf 5436416071) (lf 5436416071)) (node (lf 6510321753) (lf 1130525561790906382) (lf 6510321753) (lf 6510321753)) (node (lf 3211535) (lf 6789122473134578204686) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3244369) (lf 8117288050842128351254) (lf 1335443)) (node (lf 56628003282983) (lf 123151745122332) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781587041621250719886) (lf 9298086856935755857978) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941707) (lf 1022435873675477028) (lf 1941707) (lf 1941707))) (node (node (lf 43433863553039) (lf 3539327) (lf 6936804522011184791584) (lf 43433863553039)) (node (lf 9002857885867424759972) (lf 1135030259721961500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 1008919572671840334) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 1130525566220091472) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 113258757996590) (lf 8191345264005464424508) (lf 2214797333)) (node (lf 69823216607263) (lf 136347495284780) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825498701915) (lf 9298276032309361573990) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056379) (lf 8191093036038052151308) (lf 2056379) (lf 2056379))) (node (node (lf 52229017165839) (lf 117656804606038) (lf 52229017165839) (lf 52229017165839)) (node (lf 14564335817) (lf 1008923970718318638) (lf 14564335817) (lf 14564335817)) (node (lf 123709890961569) (lf 1022439171136667668) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326231) (lf 7969885230639977381902) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3539291) (lf 6789122479731647971354) (lf 581639)) (node (lf 3020251171) (lf 138546786975772) (lf 3020251171) (lf 3020251171)) (node (lf 15101206735) (lf 9298167921729048674362) (lf 15101206735) (lf 15101206735)) (node (lf 8389501005) (lf 1022425979412856888) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 123154362794012) (lf 990879885126254624) (lf 5435957261)) (node (lf 135251876954262) (lf 1008893184392413214) (lf 135251876954262) (lf 135251876954262)) (node (lf 12691900407449987498056) (lf 9372081009808703979598) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980582645) (lf 6789041407241773760524) (lf 16980582645) (lf 16980582645))) (node (node (lf 7969822190145161576596) (lf 837768495663366196) (lf 8117504250012521594950) (lf 7969822190145161576596)) (node (lf 11953832472922519257092) (lf 1117004865827602476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69825364418591) (lf 76972458229772) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523604031) (lf 999876089398935564) (lf 8523604031) (lf 8523604031))) (node (node (lf 88521357582479) (lf 136348502523994) (lf 88521357582479) (lf 88521357582479)) (node (lf 51132458688581) (lf 1135043453861691438) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859747) (lf 1044959918186889238) (lf 1859747) (lf 1859747)) (node (lf 3227943) (lf 693635710636474388) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3309929) (lf 8117396139432208695322) (lf 1253511)) (node (lf 61027123585039) (lf 1144016568389681180) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832787653) (lf 9298086866831360507980) (lf 14832787653) (lf 14832787653)) (node (lf 1958119) (lf 1130517868296405052) (lf 1958119) (lf 1958119))) (node (node (lf 7748434236364146507923) (lf 963857190736281630) (lf 828752495550857252) (lf 7748434236364146507923)) (node (lf 94905178124558541550665770) (lf 9150503881753393463326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885001) (lf 9371981935014948159574) (lf 16711885001) (lf 16711885001)) (node (lf 7986798679) (lf 5903633720499123699724) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 918836587491065914) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 139646433181740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144037465621446814) (lf 1022401787338113038) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3416479) (lf 5682272792713718054926) (lf 3416479) (lf 3416479))) (node (node (lf 53328528793629) (lf 1117018060839911524) (lf 53328528793629) (lf 53328528793629)) (node (lf 121510062301381) (lf 8265105214304626065460) (lf 121510062301381) (lf 121510062301381)) (node (lf 135805726957799) (lf 1022439171539320858) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309881) (lf 6936714443421567451156) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 693636810148102166) (lf 286739)) (node (lf 29140078338083) (lf 963857187447488540) (lf 29140078338083) (lf 29140078338083)) (node (lf 122609573945547) (lf 9372062981116543303732) (lf 122609573945547) (lf 122609573945547)) (node (lf 1117020816129425608) (lf 1044959918857977888) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 3391869) (lf 8560262112390119358490) (lf 1155085)) (node (lf 31339638464533) (lf 1026938369496236060) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317923927) (lf 9298194953222417596492) (lf 65427317923927) (lf 65427317923927)) (node (lf 974899) (lf 1022439174357893188) (lf 974899) (lf 974899))) (node (node (lf 118208171548823) (lf 125353386082348) (lf 8560280143281303289912) (lf 118208171548823)) (node (lf 33538661785629) (lf 9150593953745941037086) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555702301) (lf 9371972933313251541088) (lf 53332555702301) (lf 53332555702301)) (node (lf 1121531563521933496) (lf 7231844329804901122060) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663781805736280076) (lf 1117004866700378188) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5973286981) (lf 1035930175722176558) (lf 5973286981) (lf 5973286981)) (node (lf 6510321697) (lf 1022405086275698708) (lf 6510321697) (lf 6510321697)) (node (lf 3326223) (lf 7969714093854136991758) (lf 3326223) (lf 3326223)))) (node (node (node (lf 106501) (lf 3490135) (lf 8191183113528157863958) (lf 106501)) (node (lf 10847144907794660253702) (lf 138546786959388) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1712209) (lf 8486466146488078221370) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 1022418281623388198) (lf 1958091) (lf 1958091))) (node (node (lf 81605370651179753903570950) (lf 8925855772) (lf 8191183119025716002848) (lf 81605370651179753903570950)) (node (lf 9002857885867424645268) (lf 1144039658134208540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976631495) (lf 1135020364117262414) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 1130524467245318232) (lf 2056371) (lf 2056371))) (node (node (lf 5972959257) (lf 123154362794030) (lf 999907975236206654) (lf 5972959257)) (node (lf 12685090977) (lf 1116991671687872556) (lf 12685090977) (lf 12685090977)) (node (lf 53332690001951) (lf 1022395190134030348) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389369917) (lf 828739301411323916) (lf 8389369917) (lf 8389369917))) (node (node (lf 52228882915351) (lf 1035945571099918422) (lf 52228882915351) (lf 52228882915351)) (node (lf 5302231115) (lf 123151745499182) (lf 5302231115) (lf 5302231115)) (node (lf 8302034753247350751392) (lf 1022405086409916438) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490077) (lf 8117504219226196017166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3342687) (lf 7969714100451206758426) (lf 1630343)) (node (lf 12550758563) (lf 1008905279020367900) (lf 12550758563) (lf 12550758563)) (node (lf 1008921229322191048) (lf 9298185936127558189114) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2072813) (lf 1130524465097834552) (lf 2072813) (lf 2072813))) (node (node (lf 1812111379) (lf 136348368306204) (lf 7969876233336327274528) (lf 1812111379)) (node (lf 11511308765289616048152) (lf 8264952079822667284510) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900407449987383320) (lf 1117010363385856086) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16980549861) (lf 8190993956846249820172) (lf 16980549861) (lf 16980549861))) (node (node (lf 50029725442059) (lf 98964972716084) (lf 8560262142076933308496) (lf 50029725442059)) (node (lf 15369543875) (lf 1135020364117164076) (lf 15369543875) (lf 15369543875)) (node (lf 123710025162959) (lf 1022431474018287628) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204511772894) (lf 8191291194421656813580) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 122606218076311) (lf 139647037456474) (lf 122606218076311) (lf 122606218076311)) (node (lf 44535388872717) (lf 8486340042399976734772) (lf 44535388872717) (lf 44535388872717)) (node (lf 107598678076771388835266596) (lf 1022408385213284378) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440941) (lf 8191048004439824875540) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3441003) (lf 7674692296060883664922) (lf 1646745)) (node (lf 3959857203) (lf 1008918473160097820) (lf 3959857203) (lf 3959857203)) (node (lf 16443482329) (lf 9150548943038434689100) (lf 16443482329) (lf 16443482329)) (node (lf 16040911055) (lf 1022438074309378108) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836929063844724740) (lf 1116979578067157022) (lf 999889283538468900) (lf 10182836929063844724740)) (node (lf 94905178124557991190806554) (lf 927828390697353246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9150593986187843141784) (lf 1026943867054456922) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2040055) (lf 5903651734897633214476) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025429) (lf 102263507599418) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023060679) (lf 1144037459110920236) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 1022407284896333838) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 675618013592076302) (lf 3178761) (lf 3178761))) (node (node (lf 87046200935750735069642768) (lf 1144039658604183652) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 130306960629901) (lf 1008905279020679220) (lf 130306960629901) (lf 130306960629901)) (node (lf 9076870068535266394278) (lf 1022408385615937568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 828743699457835028) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 8191048005539336503318) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 1134993975837704220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 122609439695047) (lf 8486421110491804434490) (lf 122609439695047) (lf 122609439695047)) (node (lf 909355) (lf 1022420480512458788) (lf 909355) (lf 909355))) (node (node (lf 42334217805837) (lf 3506557) (lf 6125057710773940551712) (lf 42334217805837)) (node (lf 93091568025196665124454420) (lf 123151745499164) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 47834326425623) (lf 9372081008709192351820) (lf 47834326425623) (lf 47834326425623)) (node (lf 111830139851395718072385586) (lf 1022438074980466758) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 138547525812268) (lf 999902477678002236) (lf 14429642899)) (node (lf 12685107381) (lf 9150611968144450551838) (lf 12685107381) (lf 12685107381)) (node (lf 15101305037) (lf 9298276029010826690656) (lf 15101305037) (lf 15101305037)) (node (lf 1121530463204868280) (lf 8117288045344570212364) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 18144022454295) (lf 1144026464464650316) (lf 18144022454295) (lf 18144022454295)) (node (lf 7047159881) (lf 1008918473160097838) (lf 7047159881) (lf 7047159881)) (node (lf 6510223393) (lf 846758100450377748) (lf 6510223393) (lf 6510223393)) (node (lf 3277077) (lf 7305658328797149446158) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1155205) (lf 3277145) (lf 972859988790198294) (lf 1155205)) (node (lf 2751782949) (lf 112155286683676) (lf 2751782949) (lf 2751782949)) (node (lf 12396576851988690042896) (lf 1008908577555562554) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056395) (lf 1022425978204897318) (lf 2056395) (lf 2056395))) (node (node (lf 86871016292486) (lf 98965106622492) (lf 7969840204539308245024) (lf 86871016292486)) (node (lf 16577405079) (lf 1135043453861691420) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571270) (lf 9298167932724164952142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9224480056518695862450) (lf 999920070199853148) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416393367) (lf 136348368306222) (lf 999917870841004094) (lf 12416393367)) (node (lf 4765294659) (lf 1008908577555300396) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938767) (lf 720652912837263372) (lf 52232909938767) (lf 52232909938767)) (node (lf 1139548161054703804) (lf 7674692288364302270476) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 34636696838159) (lf 1135024762163740679) (lf 34636696838159) (lf 34636696838159)) (node (lf 13893214411) (lf 1035951066443415598) (lf 13893214411) (lf 13893214411)) (node (lf 1013430876934635680) (lf 846759199962005526) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211553) (lf 675621312126959636) (lf 3211553) (lf 3211553)))) (node (node (node (lf 204817) (lf 3457381) (lf 6936714446720102334490) (lf 204817)) (node (lf 11068316684945203691532) (lf 1135006070465789980) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1761491) (lf 9371981919621785370682) (lf 1761491) (lf 1761491)) (node (lf 16980484301) (lf 103360737296444) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403094675) (lf 138547525812252) (lf 8191291205416773091360) (lf 10403094675)) (node (lf 16711622837) (lf 9371756724247253647390) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 8486511197877514797142) (lf 14564384921) (lf 14564384921)) (node (lf 16443547829) (lf 6789068428839538032652) (lf 16443547829) (lf 16443547829))) (node (node (lf 102815008776339) (lf 1026919680013271092) (lf 102815008776339) (lf 102815008776339)) (node (lf 15369609413) (lf 1026938369496236076) (lf 15369609413) (lf 15369609413)) (node (lf 123710025097375) (lf 1022438071088152588) (lf 123710025097375) (lf 123710025097375)) (node (lf 8523849825) (lf 8191345237617185357836) (lf 8523849825) (lf 8523849825))) (node (node (lf 8191075032088930599054) (lf 1117015861816655968) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100344237589254090412032012) (lf 9150503893848021368884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9003074085041039229092) (lf 124804905025562) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408175) (lf 6936696429023057936404) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1812045835) (lf 3285391) (lf 936833390257618970) (lf 1812045835)) (node (lf 12148170915) (lf 1135019264605519900) (lf 12148170915) (lf 12148170915)) (node (lf 16443449493) (lf 1117004865827717196) (lf 16443449493) (lf 16443449493)) (node (lf 1958097) (lf 1044938474623098940) (lf 1958097) (lf 1958097))) (node (node (lf 12147957909) (lf 8925855788) (lf 8117414160427787976742) (lf 12147957909)) (node (lf 1126003273486450858) (lf 9371873817837565493278) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 104576584825608357357961242) (lf 1144037459110920282) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 6936669403027247153164) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569883) (lf 1026922978682372154) (lf 51131384569883) (lf 51131384569883)) (node (lf 127008023109831) (lf 1117019159478976556) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332690051105) (lf 1022420479036063758) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293449) (lf 8191029986742780477454) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164750401552) (lf 1135033558995271782) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8707854109071898132620) (lf 8412724202890844700724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500755045) (lf 1130506871300915232) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309887) (lf 7969840197942238478356) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 6936696430122569564182) (lf 1335431)) (node (lf 1026919682161262724) (lf 102258474057756) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 131405532684431) (lf 7896134307331279798330) (lf 131405532684431) (lf 131405532684431)) (node (lf 109412288176133264657432618) (lf 1130511269615927332) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112159649513604) (lf 3408255) (lf 6789149504627947126816) (lf 112159649513604)) (node (lf 103916265447573) (lf 139646433181724) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 8486466157483194499150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 1022435876628267088) (lf 2007251) (lf 2007251))) (node (node (lf 1677910037) (lf 98965106622510) (lf 7969930291925018607676) (lf 1677910037)) (node (lf 138551150198964) (lf 9372062969021915398174) (lf 138551150198964) (lf 138551150198964)) (node (lf 138553499295948) (lf 9371981942711529554020) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007707) (lf 738667308863750156) (lf 1007707) (lf 1007707))) (node (node (lf 18144022421519) (lf 1117005966346223694) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638012103) (lf 1117005965339246638) (lf 15638012103) (lf 15638012103)) (node (lf 123710025179345) (lf 1022425976996937748) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211543) (lf 8191201123528620867598) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3391835) (lf 8117540252421261557782) (lf 1105927)) (node (lf 7046766629) (lf 123151745138716) (lf 7046766629) (lf 7046766629)) (node (lf 123709085573325) (lf 1144016568389943354) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941613) (lf 846777891659677752) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 113258757996572) (lf 882793492458749984) (lf 1140973581)) (node (lf 135252279705766) (lf 1026907583170314270) (lf 135252279705766) (lf 135252279705766)) (node (lf 9076798002144061472918) (lf 9371972923417646891086) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131061) (lf 1044959923018727518) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563877013) (lf 138546786975751) (lf 8117459212916736180292) (lf 14563877013)) (node (lf 14161600707) (lf 1135009369000722476) (lf 14161600707) (lf 14161600707)) (node (lf 52232909873183) (lf 1022408384273760268) (lf 52232909873183) (lf 52232909873183)) (node (lf 2089087) (lf 8560136003903971360780) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 125353251864666) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893197963) (lf 1035953265466703918) (lf 13893197963) (lf 13893197963)) (node (lf 811043) (lf 1130517865746268182) (lf 811043) (lf 811043)) (node (lf 3195173) (lf 5903651739295679725588) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3424615) (lf 8117315074638915878938) (lf 598041)) (node (lf 11068532865973856010252) (lf 1008908577555300380) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14430134419) (lf 7896134317226884448332) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 891816086956720188) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 86870478667806) (lf 8560262115688654241824) (lf 12013723795)) (node (lf 16711622837) (lf 9150422816960100646942) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 9150611998930776129622) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147495) (lf 7969660049559096819724) (lf 8121147495) (lf 8121147495))) (node (node (lf 102265185853586) (lf 1135006071070359604) (lf 102265185853586) (lf 102265185853586)) (node (lf 98530627489893313900199942) (lf 123151745499180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699579551) (lf 1044959917515800588) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162371) (lf 666610814337318926) (lf 3162371) (lf 3162371))) (node (node (lf 999886538786652302) (lf 1144037459580928096) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912724082885) (lf 9150512901047276126260) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273252903) (lf 1022431474957811738) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178809) (lf 7969714097152671875092) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11476770955) (lf 3473779) (lf 1044919782925123610) (lf 11476770955)) (node (lf 12550824099) (lf 1008919572671741980) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854691524) (lf 8486511192379956658252) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1908945) (lf 138003205521470) (lf 1908945) (lf 1908945))) (node (node (lf 10256524826167014998022) (lf 102263507337260) (lf 8117414170323392626744) (lf 10256524826167014998022)) (node (lf 1126002723126591642) (lf 9150548917749667250206) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810525) (lf 1117019159478976602) (lf 1810525) (lf 1810525)) (node (lf 8121032793) (lf 8117261023746805940236) (lf 8121032793) (lf 8121032793))) (node (node (lf 33537319477261) (lf 1135009369605242938) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466157489772093574) (lf 1144050653250650156) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338129) (lf 1022431474152505358) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 693632412101591054) (lf 3244301) (lf 3244301))) (node (node (lf 123156108132504) (lf 1135043454599921784) (lf 123156108132504) (lf 123156108132504)) (node (lf 52232238784583) (lf 9371954894725486215220) (lf 52232238784583) (lf 52232238784583)) (node (lf 15638257893) (lf 1022425977802244128) (lf 15638257893) (lf 15638257893)) (node (lf 3195205) (lf 972858889278570516) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p36132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc0ff5221981a2fec3938757181e487e3348750a437193c39b52178e4e09e417c445b88b2116c01651638e4e1d4a206c72705fd0dc690d8c0f06e22fec2938bf086e3103490d8c0f04a2093c31d86310a4225744ad921722c607ec5ef8bf10a722fa490f81d9022a0dc290fd21b181e256c4ae8521081a18ec1278251242e2fc429c8be922c62f7c318815706e300b41b884470845485e90d9217181d486e2068631243d103690d840d181e487e290921d8e4e1d4290dd21b17d21034607867117be14dc5f8521b881a303c29087270de61d3a206d16317be19ac20652198df60464163440d881a485a8dfc65117ad10363938521237e0bfc90c8be922c62f7c2068bf10a4e2fec90d921d09a212e290ec7270a4246fc17f921917d2458c5ef840d17e2149c5fd921b12b60dac37d91db058e0b648d9521b839a10662238428881b1c9c8df82ff22c62f7c90c8be90a422fc42a0852715a62fec90d840d083212ac90e4419a37e458c5ef852124322fa45f8854115a6149c5fd921b083207745f8854115a6149c0fd8bfaa43b07042da521b8e4e0bfc31784d10972073425fc447085512e625f86a7097146fe8df916317bd46fe8df9217a42e2b4a8dfd21b24322fa4140827f0a4225744ad8159005a2fc41b88527237e13445fd521ba4322fa4140827f0a4225744ad8bf10a4e2fec90d802d06e213448df521b8a422fc42938bfb242e2b4c05a81fb03b50ef61df83bd0059486629c8bf08bcb16ec2f252178a822fc290ac51717ad484e379874aa3d7193c8f5520d8d0a187a901c5c30b8e08d22f1cbf10bc6090c314824f04a219841da853d0e4e082c4ae895b240647f46068757241a2fec34082350c0a01c4908c1fd05b20cd28fdd1fb0c3d4836597853d12b61d5c5fd844b17ae027c283920d14a9483e41e886b09ea1a4430f520d862a025c79d859b1e79480e597871d0632303452a86490eae142c5fd9203085e112c5eb809724170f648ee88130d2248263b6886b0c3d480e38e820b12ba1a0490182350bfe3002902c5530b69178e5f88661076a2cbc2f18c0124021c74901c6450b720c0418c8c0d14aa2e1c360850b048a47e6398861f111a227443545e3a4022fc433083b50a7a1c74393820b044a1704326863d2406301c13c85bb0dc60bfc0a4808b240a17d42f1885d0ece20fc36a84f923f23034903c50b14a948165f883b524061934105868107fa257418c8c0d046a1d5c0158bfb08960f02901c64d06022cbc10585ff0d0210bc18c8c0d14aa2e1c32487570a1609145fd844b17ae025c1ec825b102e21443e952018e4e09e417b42fb8e4e0bea8ffc6a105ed47f63688736a3f721cc27a876b8ed621128fcc72709fe1cd28fbc891107d0ee61dd83b9005946568ca883ea3eb00a40ae51f3862a29528f8c27905fd47be2e285c70059205643c8814a2fb146c8be51ed848208fc87351eb8e4e47a636883190e6d478618c8c0ca3b71bec08c82c0a2c714f45f8420b970e082c3348c0e8fb3458c30f441f86ba1792105cbf123b6082c4ae895b0fb2148429e85390a4e15045ef8be917f62b4c08c86fb03f60774160841f05b212fc26c80708fb31f643358bde8fb32fc41da871f23b6082c32c82250cce301c2dd86e3165e09143ec91e117a2479e38f86590c6218b418c82ff181a29540a4850b0c9213e48f2c61f108621e443851e18602478452a47d9848a19648f18bd1064609a63a488a30ed21f6413451e38c6218b417b51e18e3e09341918151231b46343a451df8a321b4439a51dd89ea0f6441e889d1025476e4ae86670469476641e889d1119475e43c87d8a3ab0b4403187e50eeb21dc3ba51d384fa1adc07082c0855f0ce41bd421f8076080c10f42a5854a1a8415751d18f26473e44587b6a39b03140f651cb81b6036435b51c984ea0bda8e3c6fb0235471613982c0a38700e4139827d01f1470609681311f1d46fe35486b5096d46f625084a70d6d46ee01c813d00e146e6101821d04361b5c15451b7840608728dac6d90551105e2e085c506b10cf619e841706fe0df4208833907e1105e1cc839b07e10cf620b833ca367013403851b181ae03e2258c0d7027a03e2257c4b1095e1ada8d7c04f073e01c28d6c0e502b946ae06b82a101f1027601b809c8f7f222c3df4809911220228d4c71b0fd21fc43b6876b111a211427b84f90d0e1844398518b8e420ecc0a8918b0eda1fa441e91a785da1a5427d518b8f56204c8c5818ea34b1c8c32986cf0e6d468e1708070a34316dc388870d05c2467e1d48070a33b21f444387eca2f71c74192917b22e21d228cdd16f0c3a0f6a8ccc89d0fd1465e0fc810d03b946563b3889ea32710cc8c8c3af07b1463e1b8802ca2df192c8b7518da2e20baa8b5c5b90d8a19148b5518b8b2e0f628c4c1190975461e13a82aca30b17042ea51838f42220c3c451818df61ada8bfc20d04b145f632b873aa2cf05348b3517b8e3a0c940a5830904920baa8bcc2df055145de1d1870ca2eb054c17751738b820d5c2ed5171913e1fae44887eaa2df025c12e516d84de0b9a8b5c2130b9d45a63c288891045459e1d984f8a2cb187c44f9163912221b28b0c7250ea1457e38f815305d5226e44e889aa2bb1b4439e40a180fa02828adc097031d0cf619e8380a2b314ac1d7835d080d455e1268249164d) (ReplayFast.packedGroup 6 0x28420c923f05c21a8c34d871109da050c09f87250d5e1a6c1548bf700d61c9c1118d9b060e0c4459c4bf7980a1d5c5fb4d9b8d5e1a6c1548e431bee366c7338e190b2e0a3c5fb523f814201ac35786a30e4e1a6c62782e10e2204fc1548c0316e6088c1818e191c860a3c6cd441985c248fa050c6a30d360cb438884e90d361a8c196870f0c1a1c4420c80a1246f1c9491b8e7ea47f1a6c351867f0e1d48ee021879f020148de3ab9236938327044df8070a46f13a427189d113a601c2499c933126201c291ac97712ea01c2906c4cf0eeb018c3ba88369d033a043b95207872604bc2c991fd899e47c621d91a1906a3a0644188269cff27bc4f8807088331a8c34d8607065a1c3a050c727189e33ec3928d2506021c645568151014213fc20c8ce12342058220cc41919f61c9c6278aad02a21c9469286af1bb20c9458c82db23b51066393841902bd211626a84ba82c31b9429c845109ee211442887f1114a0bac30b874882bf0584010815e88333a048f88e7f19f61c9469286370c5a3a0c293853d1a1a106465e4e7f9d020284351869b038a37ec73f859923e70cb43884e7f8e4a343428f85950b2e39fc73e84d50882158a8f8ccfb0e4a349435686a303a2073474185270a72343467084db09753a063938c4f0e4a468469240a199f61c9c6278aad0e4a34940508d0d0a0a3a048d0c323178102864f689eb234202828f0c53d1945028667d8727189e2ab40a88c890a1237944f58b73012e02846ac51a18d4618b434d844b0d02183403884ed03fa46828efc24906160baa244c2eb237e13f2240c4810d3e12228dfc7f30ff6211a8d3c7250de219b43a647b38e46477a3a8d2370e9906fe3a88bd1037e303c31286210f65464e420849f105b221c416482190a22082600c14500e121ae39081510a12469a3a8c7510c9e3032430c7fb0fe51d463a88b2e907b21e4430481b8ab245823a8c751113a223418587210c7e19443268bd718021b04398850717e11d463a88bf08ed30c8c5c347518fd2092418586250c421d445698769181e1ece37a874c8ea320f439086250c421ecc60787510abe15642b08be917f62f7c28183b50bc51ece12487210f6621ac31f87450ca219345eb8c01076647ca3d9c86b107a1fa4124830b0e4218fc17386950d2619445eb83b30a0e187c3a184f48ed30c948af4767a33222322f1c4510a4613d220fc72102a614a427c4371913a206a17fc5bb083d09861ae85e0837f06fc5c3420b8a1e192c04b9192837f1da48f0866306e20bfc56991bf0ece227c13c82610e3a1d243728be917e21b6c3d9820b0eae2fec2a78a5517be05342f180ab058e03ec0df51bf94aa20fc3b482ff15a61c745f8814d063230342858757237e2fea8b3c72723e11da63b48bf0a2bb09e48f1476d862a2cba3b4c2ff15a6198c38e83710e4e1db49038c0d0ed21d9c41f886d22ce48348ae4769a40e30343b6921702920984331871d06e21c9c44f87490d1a13dc421876910e248348fe521d8882109a903c76d242e052413086630e3a082c1b887270eae2fec8df883f10861d9c3b4889f10e21d2434586e517d209e42a782f717be090c1da8b2f0c92187a8dfc20b06e213e427b83b508a22f7c2a78be88edb481c3b68c0d0a0e46fa3b6d2070cae1db2903c4ff0e4e481c39d8c0ca41f0e94038520d8c7e195c3298bd7165e30041d9824523e716e430f51678a3a2f5c8b38a54a3d3199c31e51e78bea1a0287dc7bb12bb1dd403147e391061f8a3b6cbd70a12295217fc2610cc61c741b882ff242e1db40a4895d17e22fa422886e509ee46543a442ff8cc60c646068a55165e091475b82fe84c309843b6831924753ade2858bf08edb13fc90086290eda48ea130c32715a6198c3938261048618a459782ff23d230324aec279041648642ae85e317bd1db639383190e750bfe38e820b06e21d5c32491f317f6155c2a98bdf17e22fa41da8451241e13d43b68843111a1da439888712419098613c832715a6198c38e820b06e21c9c90082ff063205240e78c0d165e2fc43ab8649048a2fec2ab8bdf076a178c27c82c710861be43b48c0710e216ec30f420b86e22fc44ae8eb70c62082c3358667170e2f7c60383b50b7648fc90e90fb04c209e490091e7165d48764ae8371247e44ea75bd21d181e257491a8c0d17e21c7c9108371170e198c91f8eb722760c9c56981fb0b6610bc225844717ae2f7c1d986470bc643ec13082650c3e10244368891103948fe91a923b981a481c5f8483990721f9e42687e6893b114424e522989a248a290ac4d10b6125764ae8b86a3f717a4307495da4424854393921f181e0c9c56981fb04f248ec4ae895b247e47ec19682c1021a01c28fdc727243e303c3318b2f048a48d4606864909fe2fc438f83710df61be45f48c0708a216ec9218bd7076647ea921c517244149063b687cca47f113427085b4a47b19443405215a4420dc45978a5512b648541e1809701463d1a91dca5506e2488491a8c0d165e256c18a851717ae025c0518f3ca4731c9c90f52378d520bda91ad221246714648ffc31923fd48c6438861e8e9719a43a551ff8e4e1cec39c862923fd48be1938b86911f1d9c447522d812e3d5a915c27923b548a622b84baa44f1a8435a8482a44b227441e5221a44a488439386d12435489618c9220a447)) (q (ReplayFast.packedGroup 6 0x28e01b80a28baf17042eb45d98b8217622f8c5c30be117be2e185ee8bdb170c2f6421b8076086a111c03b0445088601d822086b300f41ac42f78e4e0bda17cc72705f10bf639382fc8bb717042ed473d8e461cf239dc7230e751cde39187368e6b1c8c39a52998e364a624acc64d12b1480e0269202882f00f420b515f8616054c8d4915ea55f1c94374874c8ebf1d7c00952ad816e0214043c0870c794aae1be85c5067e1ada954c6b701ce4a92953c63504a2093c35b845d88ba117c016511fa23e42d42c890b6a23f165c2ca911ea54b18d4319808d23dd4a8e34e86a50e194a8636486070e194a7e322821304b14a7613c9218a5374a6c29a852716114a6e67a854116214a6638f871d1a114a5e02784b8a52b197c37187489ad31b2c6b452938dc61b9467251898aa646228bbd1770a6214b46515177996e150c66d45d58d9245dc2ea52918dda1b2c947c4d50e214a36331865b1789217e22b84848e2f1b2c42f47158e2a1a6438b528ba26616da800cf45200205e48635285877e02d404651e9873a0e8c1a0513389d63962897c16502f23bfa7b2c139026e1c42767c66b076e10a25fbc86f004e037411a82c692a7254c0be81811dc5254e80481791ead22767868fd9030e431a43ecfa32266100489748718b6e07142d6486f8096013416348579ef23b0c0b68f5c8fd33e0c7b2816d1d9d1f3e00d801d02b913ce335860d088a1a02032c86d0142215c945871b007a256400a801917ee34f4279891d12ae251c4b185b90c820934191866310de094c3e78895111a21e444e88710fd2187c17383ad04da0194377926e80cb019400c920323d208d23e7c03d12b2255c36086410e364a12279c0a11a7a215c9458bf70e3600f44ac86c312a61924279893112ea27bc19190450eae1fa494689d089e7028442b928b17ee254c10985b90c921b0c69e871b252224844a1826f04924a3c3a2874104b21f3c3ea88870ff621f444c88750d2e1cc430f84f312554a4610988570c922fdc12282590b721b0c3e7888710aa17342fa926aa51f00ec18f90ea92a723dc69e928b12a623fc191891892a734f49458952a51b22744469285a50a1cc25fbcbf7128e0c4447f528589fe00e401e9284a48349043f449538d861c6c01e8959007223dc47f890d208a19043f4889d111a254a945c06500324a2a4a9c73112a613fc942528b8dde09e493782352513180c93552878fba1f4643c87d0a50b138c2405283806e00f422583faa2db05b46e444bf8cd612fa822c24d22d93f4e8228f0702da3f4a940c6cb0e1d49fe228853909ed207e43c881ea4fb49dc785816d209149de0b281791ded215e42b895f10db1b34436485785b61bbc49e806524d6180c00c823524ee17d401e895913d616e436282bf04da09e44bf8721049a245432283030b9a214c42a8857113a221c43c87e90f9e1f74176825d052e05b446a5277807a25644f586ef05b60afc139927712bd49ee12c927990aa221c3e75277842624528ced19d0d2d21b601c803b04e621b293ac69d12ed49ce11b8e3ca4e319ac2238680a4df0b6c15f526b8d9625da70fc6670bdd1d2e2af874a9a7b1ba44fac6690e9927261d989c892ef0b6c377870e92b3170436486070ba902864bb867f01411f5e26a84b68e3321e442b40a192b200e401b803b007a25dc30185f501421c9438c86af0d5a18dc31687270d360fd43eb848510be1c2c15589f5132e1d5c4c449f5806e00ec01e872510de254c1098e251c3e0f3c69e495392321d5c484486f92c61d5c4a9486d85b60aaa42fc4e309091f5e2dc89c9140a25fc4fa89930dc6196c32183b3122a24f412483230c3e21bc438886d110e21e4448885f11461f5c935874904d60d6c29e80a5084e26823c2c04111121e14057526d808202bc19380b09cfb0c8c73e526b8cb61782934c43903ea20a443b87ba8ee7220c3b980628f7b20ac0f787f90f793a0621c8e8100c5499e42a8887112536b609b80709ad313a43884d659b5a361c6b484b3032e35926d6c19f033236b42598de89b6337dc93187109adb38346e58d6d096606ac6d8526590621e76444879ca4c70504038487b912221ec34b52618802497e2498998a46b07bc91a87a08f27222c3c9525d860e2cda92dcb3324b30c1c5a05257871e133a92ac7b903ed494e24c8405133149460668100a4971c94925924fa49e148c29285271949493e9278cb90a6e3372927c5390a7a326a925c725249633dc926cca70a863322925c725248e4926669852b1961491e29685311931473e68d8cf50a72336a3bed1cf0ef949163629243910e21f434b4835910620d291fc7b5246f22243c2523591061ee28f0d23523c2334291ac5390a8632ba4acc9590d461a6c733c2db0e21396627680709b37222c3be495992ee1c2c4ac86af0d46366c03889770e1604e4721c6af0d460b026fbc14300e1366e025804d05852fde185830711f525de34d86a308330b6c38740a192b21aac351869b0832028430385d50e1e175c01e8071003e0b7c10d40a181422566351862d0d3618343408933874e1c32050cd9b083202845fb87250e4e256491a89331cfe0c8c72c495985be25648d18975060e255a4acc977060e25626cdc4190d361a8c387860d0e2248dc5fbc9eb13da01c220ccbf70c0e10625fbc6a30d361c340a2870e8833) (q (ReplayFast.packedGroup 6 0x4d8e041815ca6c30c9c9afc6630e914d760d58f8aa6b70a3c7845359847e25729abc67126954d5613c934926954d4e17c82fb0d5218c43a647818f021e5a9a8c3b307b54d3e91287aaa69b037408d4bf797ee08d4011815ca58f0b5c963534b8dea1d329a4c63108194d1e04b8190a68b09e435b5343841a0d0c2ed53418db21ada134c66304d14cfe33786f706ee17b299ec2130d8a173299dc2d5267309cc8da52c784e64b1a99bc2d52635399e3778e66a66b0b5419a53338da61cda8f1c6d10e6d1d4618c91e30ea21cda998c6d3063a1cda997c27b0469222e190824d11154cb616d9290a65709cc16b82a6a653054c1764e678d96399a993c3b50cca102a992c3b3083d4c8e1de863ca643052c83e531f861a0544981531589b64c52976c66f25d94c2e361864926154c7603d802c82c305440b0531b862e0cd298cc317262f0b7c19a53158dda4c3296ec6c325b94c4e18691a911214c4622b84bca61f192418a8258a11f191c847530d8d9a0b7c388530b86221cc2984c27505f1475633291d4a60f094417d5037832e066c81b50fba1f607b28bcc6cd22f14c161da80ab0cca1022981d1a905d11d4631086290ea1478e34c86a123c61d32980c14103fd4bfe22b8482a5fb0d3423f52fb86e600b2820c27505513ec6820819f1f614be613782eca5ef092417552f584ea1ada979c24f04a2116a978c07f01394bbe28484f8a5db0ddc21152eb862e4722974c6f10cdb19b43a952e78a0205348ad46018ca6180439a870d08da4612972c76b09ed081e103821aa5c70ce41bc52c38a364b0a970c45708fd4b7e06e91c6a5bb0c4c39852db868e201c03152d98ca61b3c39a482190420982305cd6d084d175630585d486a719541a991848d2f1dac34b52d7810602da96ac6c724620eac38852d38d96139c38848638de61d3a42ec3af23f120be26a870c90430ed4228885d10c647dc410882f09fa102c0d5849ea5a3126c4168840a59f04f407c52cda11e13e28e5c3250fe622428aad1cb01f1444638186ff222144368aa910ca597145c2db508fa3b21cc2832d0650e02423a964c7610f0d4b1e36682a8a58b1b548c252c38cae1cd2960c08301714afe39891d910e94af637487528bc714041d985e2a5771404928515b83ce456a95cc6550daa0d5c8c248898866222295bc6530f654ad63389160a5671b4439c52ad903e210a909c67124254a568fb84f6a2ab1c048aa527f894a13ba93bc6570a3a1cd2937c4510a0e49461d984f4a3f31c6c126830d23f148c6363870ea4170ed427a52078c821cc28efc24d05dd47763388752a3ab091443444258c5e10928dcc33906f946ae338874ca31704b48ea51898e3e482a8bac50923151226390848884d31c74134515f8e3e47728acc24922bd35b602492ac97ef09f45fb4d659aca35b272cc44d1cb121ae1d9886a82c31c840b0512f807646e22eac5c10ba94116064920684c31b9c13047518e4a1d4219ec04f0679222e3909174911319748ac48878e3a4a52442c6fb2311220e0be912e910305ec93b487f8e42411243cc04324a11d2e392874a90ef09e493748758e3a49fa439c72123bd178e38f85e290a304f48d5482980fa46b2175c72105d5172e2dc85ca81d700c407545e18b76178210bc033042d08560198214868f00d41a34349806a0d2204cc02f0131026e017809a8207010c081410180860402082c043020903fe02180fe81df00c407740ad808202b2058c041016102be02080ae81670104059422b808a08aa116c045045908a602282288463011411840f1806203c2117c045045d03b601880ec86c3011c1b04363808e0d8a1afc04706bd0d9e023836686cb011c1b2476390ee1d8a401c87710051e0643b87808f1721dc3c5480d90ee20a2400c87710191fee44188008f8f220c3e347a191061e823cac8830f291f563fd87d48f631fec3d8482f90a220ba40bc851102d1ebe42887ae90d321e49184855910e22123edc8870fb5213e44388548ff31fe442748078ff2201a433c7f910d120ee3fc883a90571fe441548118ff22042426c84d10cd1fde42687f68f9321343e447c1909a1f023b0c88b0ec1212644588488fff222c3ff475f91121d7a3e1c8890f851a5e44086968ef321fc34b461f90ea187a3bbc8730c3d018e3bc80628ee31ddc031476f8ee2018a3b2c76f00c5004e3b280128ec71d8c00947618ec2004a8c6c3230cc61c740a8824d23191fce3f987fb114e1d22448c541064a054c17486950e3a0bac30e868f0c2e1d2441fc89f112220fc27e42e78e420b9a177c72105dd0ba639082e885db1c8417647318e361cc23a4c71d0e9113e638f84f889fb1c7c27e44f58e3e13d227bc71f09ed13ee38f84fa8b9b16e42e645cf8b72173a8f4c5c523d134f63928d3c93eb1c944fa4e1f8b86387a767c4411d9d4a0e328928281431c8c050521f8e4a487a90dc7232435484e3929212a38f012c8e342af809e0aba8bec72322f9472639391c8896300e425851b1807246c2958c07d013908d6026823486fb013c1be4381809e0e021bdc04f06f50de6027837886ff013c1bf474f8e4a1d3a3a6c7250e991d4e3928752843b00ec10e47398e461ce21a0c5c5068103e601c80f88177012405d45f38b8617ca08dc04b023502f602480bc816f012405b40b9809202e204fc037013d) (ReplayFast.packedGroup 6 0x50aea158e071aae05e40b38da52666378aa15d42b1a7205ac0be8d35266634c2a15c18102ea061c6e493331b1d508675e816b284150a6306868092671a9434e83a91265509e2a18af0a84b152464d4679824e08ec33c524d8e7e493c92654239be237b41478d8e87633a6475884931b890d16321834507620f6aa10cdeb1d7a05f40c08da91abe507e06b941d80fa47baa0dc69d0e695066423886105d1505e1da84f8a82b1b3c39e54138ce215848b054118a72149c6164c2b985614b461b51fb873e47ea3bac7750991503e168883909995036400883693d31c142e489e8a8171ee40fa54098406086a93bc6d124ed501e13c86f905812e1636186c117094ff613f93f9849e0bda9c0cdd31a8605b40b38d971be6415e09d80f89fcf415c78e816d1fcd4cce09f91b0916319f433b863c915f012c02481de85f70bec91c8a4927fa28fc95d88af1466291a457c2fb09c622bc4589333089a468c9a0c67f0e294cce2da81fd00e21834984c3330e2928ce3aa8a4485f70bec51d8a3314924ff451f928ba576291c3aa932d1489290e33386030d0128e62e186f70ab128de24283ed090528ce17d8a3b10e31bcc4fa46df8c9e0c6c999455988ae4d0217dc5210dbe282417d8a490ab2158451f8a3d147221c43a88a4690e31144281920b108220b42288d3d234e2914521835d27010bee17d93f88c031bbc16042fb8dbe282429088af11624aec2ab8a47147228f41da845125160bec0a481c509fa1dac44b8755148a0cd416f91332346286c519844d261613fc43842fba576291c17d8a1b06224c2451942fba576291c300908f146e112c32892bb148e22bc4588755148a07ec17d83350c620b8434094038c1a01c2945d2bb148e1804180908f251628da847d26f0a0e423a945d2bb148e22bc458844b0a2e1d5452281fb25154fe69fe8a3e97ef0c6490d46df891622bc458819527f24aec52386df0cb22fdc524856d0eaa196c5228a430c06500c37585ed05c20db40384bf78dbe4fe42aa8a390cba501a36fc8210dbe4fe495d8a47115e22c45248755148a0b6ca0148218cd24d2a36fc5f5147a4fe495d8a4717ee29143aa86df14922084a03d1a714852fde0ca86030dde21dc5fb8235280b093c8b35403a2661c52a00c80700254ffe328844b0d0109862dd8260a7f328fc9fc8a4927fb1d643ab8a45148e0c649fdc6c724354fe651f8751148e34f43ad8a44a7ef04d408d53f58ce215848b148218b7614842aa8559147228241ae8820a4ab1dcc92a53f38dde4d129f8c3af080d4fbe31d840ca7db147439d53eb80fa0bea9f4c31924014f9e3018976a68b1c9c9a251738daa45ca9f1c235057d4ba652392bb8c9e1eca520c7d104b11ba62ff86670d011b7e36f8a430dc21b7451d8a490aa24ba2300c6b90c0228fc3748a410d821b145238a330a321ce618e8738a55f0e941ac46e98dd2291c32986010f6628fa8d5c81f080d1ba63008a3f0d76291427186c31466188630393d48c03180452386c114824f8c52486bb148a1ba43618a330d720b7c303870e8c034f8c52486010c42194c52086bd255e2912300c601148a1afc8d546018c0246ae9988a328c034f8c52486e9147a18048d58a388c031ae493b8a3727c6292437486c514821a1c29292bb1086207c3008a3b09aa4a82300d3e314921ba435c86c5148249dc3008a371112290a9f2c2730d6d4f8e9f1875914894f8e9f28a410d8a28cc3ab8a470c9e4f8a9f2c757148e1ae4329873512b211b437792a0a7c71d5c9988a46a7c3092417353df8492286a9eec35712b14f6e2fa92b8a7b31be435b53d78d520a9a9eac2df0e294f4e37782d723894f461ab8486a79f0194038410b804e008408593748453099411453cd81c2037c35b53cb80f602729e4c1390956046a9e3c0cd01dd0fee310862f07e90fce1fd862707e54f161f783e50c791ef606487bd08694f0e07593c185961f9c3cc53bf81921ee441381ef086a06541fe938ea77b065405b53bb805e031c3b24679818a00bc02180cd0ede1e4c9dc46738cf219cc31e53b982f203b29dbc0cf02ca03b29dac8110f4d10ae0748484884b109421553b38d321a9c24153b18c4218bc1fb53af828613ba3c2c0790f094eb61c58772a75709cc9c553a98da61cf2162c23d0066010c091895c857b0b1435482bca74f04ac066849302054e9627786cb0dd61ada9d1c46308e61ada9d0c04f00e14e7e97184d1089d038e07186b6a73b0334076539b81da4d9c43c409981d6002c04c5399856e0ac435b484b819e05b4076478b8f16212a9cbc41109660de29cac07d013d4e4e044815ca7230804116478780ea02bc04d8d9b0f0d1ea603a80b082ab034c0aa81010f421ea29c7c07b01714e3635986a50585463e22e9375096e04548c7538b8dde0afa9c4c5070a1629ba9c3c19f02424de406993858f121e84080520f807a483a008c95d00c61e8c408810300220d7a9c1c3930b26032474053818dc21314291849aa6ff1b6422d8484a6fb499c2e5537b81a603fa9bcc079015d4dde1c98ea89c733a5471c85df1d6917f63b8884d0bf936fe75384911b7d4dd622e84baa6e71ad425d426b849a09aa8dcc399237108561008214a6e336a41488e2ca6df19043248b56a6db1c9c13c9180a6d7025c0c953698cde08cc2f953678f261e7a9b2c07d02b9)))) (q (q (ReplayFast.packedGroup 6 0x5322abac5ab29b152860e894a0a7570b5c9d542618cba0982374c64d0dd14e5e1cd9396a6d31be49b447a9817e1ea243cc11f10f11d2e379874a90ef1bbc43b48518072214251ac2fb14694fb632b93eca5c70e6497140a18c4a0282157c399055d46de01d91b69f37067c0d18f9aa60b14fc98243538c120d4aab9c53d09f155c68df82ecaadf46543a4556d8c0e1b244bb466d8df217ca265c55f0cd9131e263805f09950dfe1cd841106fd5036235847d0d6d0046a0684c88007011c24980018022000c00087a3020555ae02181250ee555a636485d6810f02eca4d8086aacf145c2b45565882a558e0e892c0aac3174c110555f82e203b2aaec579080610d2aadc2412ab304c43b94009806a1fec3b98009068d555e8b48434aaab0a3c078477d8efa07daaa9c3eb2729554604580890c79553e52b875514b15536015821caa9719ac1db86510c790f5632383b30a0e0f52aa4c13500e14bd639392f4aa8f19446b68eceaa8b1a7c3538710aa8717142e186b10d4a12dcaa0c39b06f554fea9f8b0315ee14dc585553faa7e329429f8cd2aa7f151429d8cb0aa7b120423f86d9236154ee91b879d015e002c07f54158ca65052a9cc6290e7954de13a831722f154d63018714aa670c2c52f552b84f254aaa98c2d5238954be18282e8aa5b194433f920f07e154ae16d82c0aa53199c2f64801819a200247ac38d066e0ffc47a5527823e4e72a92c4b30235548e32685d681cb522407f40e381ca038aa90c0752a4145ce32a9172845f09941175521817e026a2a5c57309e2152aa8fc3a700e1516ea2d809aaa3b0e74038551b80f25312a8cc6ff099d545e0e481feaa2b10740e5938eaa271c14266422f8bbe08baa88c403015d4e961ce8143094a16849d2837caa1f11041ac537f8042007400b802726fd5436081950ba76a0d8aa26c6f90c1d4e9e19b93a7289a0d22a84c143296d4f66013823504fa4f62a83c021013952d6a5a8348aa0b05b4a7f5503873e0df2a80c3ed013d52b636c94ac8f170fa4227454d8186100c2b984f1015e1e2c2a654ff80ee026aa7ec127034653aaa7dcb1316221d5458754f98242065c91a8100a9ef048c12080ff05a252263f387a49003047c4009488a9eb15949ab8566a69b07049a654f380ea53c605f80aea9df4f3408d54ed828a46ca1bcc39d06f153ae0669498a9d301ec04f54e787d2027a47ac49906bd23ce47a88f300e153961d385ab09dd538e02393aca9c3005c00e8070a9bf005400d8070a9bb0e1c1ff8434a977073ca5d40999b360262a6dc3d3013553661d3844ea9af0e9c20884a506f15356005809aa9a7011c19b92da8bdf19bc2f749a1934626846fb54d1853e4b3a9dbc127276d533e0728162a99b0a7c25854cb80fe020431e54bb895252ea41cc4cf10720b4aa64c5d306b1531e20181a7015d02b613280aca98b100405754c383564de2a43c031290d5306018812b0726521aa5fc3370bbe0d82a5ec519256552ee09c934c941b2834508853d143152e622b84c0a96f00dc03854b58ffe202a909c55b242552ce3269270a963073c9a646138926040212fc0cf051e03aa12bc2570c26097aa57c59d03fd52b62e8821ea95704e4254811aa9531dc4a53c7e7059552963e4822ca6b300cc0928043072e4d62a51c023016d528620e92c0a93f115c26a86cb09094e6e08f80cd035e05c49cd4801a6ce03b2001c80112ba000c1af549d889e19441fc549b810a02eaa4cc17d23a307bc8e880eca92f0e6420e92e2a92b08d401180ba9103220476881691db1282e50c8a0b06462822a40d48102fe05a469a54938926371aa48c12d059951f675a857d1d7d507604191eea70f03049c3538da8de5072720c04b009a4e32709d47d1c2639041488d94a91f03046bf548d8d621a741a18484a917047ca44c0cd01fd51de35286b3058e21bc08992a4a4e751dc748838d1d51384670892731c5908561488214a90f2574a42c79701d9520e03d80b6a90337540b38d44a8ff14741ac547da8fa36641458d90a8fb0a341478e16a8f70fac04f4e11847e08ec7085479806a00cc70e5477872a0e447435475a8ea05ec0b48d8ca8eb36640b28dd4a8e703140648d4e81331e4c04c547194e617dc5385469a8d235140bc8d98a8d305eca34546f8036027aa36c2a1288551ae03d80baa8d305fc6985439873a50e2a33d4671c0a382c2bc8e00a8cf519c74f857d1d49519e2c985811d6151966fe81651bb5518e75c816b1bcd51863158633085e108c6e28dbb07fe123464c8dab09e2370a932c10124ca1322a2fc837099d51768d88067283d51660999458a8b71df40f7545981aa03e2a2bc5c10b862a8c2fb8aa0a8ab39343828eaca8a7008404f54518b9237f2a27c1210201513640187a2a897011c0218dbaa89304dca23c6a50d62170c2e284bd097610441bd5445a88a1bfc3808e4aa88b39543818eb4a87750ec2c9858d1d5950ee75185891d3d50dea1b943a8c3b187427d54438b82171c110543da87a37f2a20c151287f148c22884f6882f49dc20b543d8b2e3a1aa1dce010b223812a1cc5c30b8a12941be54378b2a165c74f48b3916622dc038543587ce0e841ac541f8072507aa19c6a50d660b02a18c89f0fd60ba2a17cebd1c1e05ac0be94211bd636a403391b0a85b50b46ab81791b4950b60be81811a61) (ReplayFast.packedGroup 6 0x1242125679876614041ec56778bfe4ae2b3acbab178a0d745d05673860a0c24599495392a643847f181871e3159c632685ff2cdf1bdc333933f0d0217b41b7844ea7bf09349ef566d99fa59ae3748d02acd34f2c8dc95eeaccf2104423924310c2186c17656658ca254b434056638882108a39cc1392bf51b4e3698738abd3194caf45241a48245ba9d4c31d275157662a795d890c7154443142e7849a0b9ab24c6f72c91598619c8358acbf1e54a93565d8cd6109a9f8c43327e129c6323864114e14c8e3359322a4cb049493256538db211fc24183512ca554be0a8952eaac3080cab055cd8c8e5732b2dc5b90c8659663908663049a21a29a1d34322dd595e22385570b6559561d18486ab3f194422583ab0746567c9ff5195ac8e14f48ca565381ee01c2b28c1fd00e1593e368921aac9b218445387f10ed6114429c87490c2a13f28c8c0970c96464290ac1fb2429592e0a895a38a12568ab24c377098158963359624ac8f198429e8748ac8b19842a18748ac83198cb2050a79e5a429c0b39060ac870c145c456418cc22e822f8c6670be158fe30286f70cce58f61b785ecac77112c2d95639a24605fc7a85637815615247d156358fde58ce3e890aeac630544582562f8bfe17b2b16c66b2a8d58ae17387670e6158a64f0875513b94d8e0e89362ac4f012c02481d483e71a644fa41f183e2015c0f95625888248f2b11cc470eaa3122b10c721049240be1d7902eab7b1b3c2ed95bd2b11587e3228776ac3b55440b15279a4f24a7aaebc6f92bad586e18e91a4ac33117425e54318cc2052c192854928621d22b0bc30506122cb2b0ad55102b5584e4529360ac23084caad560fa36e0af2b06c27305aa0afab05c2611a25572e33283af24111d3e1da95ca8ce31bd43a6874f0ce215928ced19d05d958263269184ab8716ecae156078bee4cf22f2c65b0bc9581629c8afaac074ff411a558b8dea0c5ca9892eb242e562c06e81cf2725580612682ec84fb09ec13e55ff8c9e1cd2afec7eb2baa1f62ac0c1332b01509e2ff933e9993151c664487b8e421fac43d4e1f8df2387aa12d4250a8e509aa12d42515f546568ca920aabeb57d4afe85490a82329aafeccf70a7e32e2afdc1dd03b257e604180baabef0ed48ea55f596262c1429e8af0abe70bd431e55878882561a43dd5d510f556a632884412b5157c67d09039033e431aaf7c4412bdb0edc1fa55b9aaa256e2af5c1851ddd48ee3b0811f247557a601e803b0bb53ffe7a190c502f23ffaadbc2452b6e2252af3c5bb0cba0ed443455e58df20afa8bfd17f0bad578e35686b12a955786352827922ce0564437815723dd4a9e37d92a6abbf4f2c21355dd8f2a209aaedc0971e89576621f85aeabaf19bc2f655d58c361a4c17355d382a6052c54f55d182da3c5aae7c6eb0bd957361d7886890bb191c332885cab97199443445f3809a013c2f955c98b7647528b0c14922c1571e1d983d8a8b709148575349840608d2995c077018a059ca2d516184f24d248b046cd8d9a4caa36bc6d706a557162dd865d10d1570e32e9208ab83154cadfc11903b109f613e802cab7b502413d9218ab7701f40b155b981c6058aadbc7d104b556d60518f3aab67054458555b1848621a2244c15309114efe3b993beab5f054c1da8488ab5b052c0a98a9cab5710fcad4c3b707ed42be04b864b04b540ce7fc8f3b02f242e2817c64b10d13e3e81281b91f1d407e7c4901f037242ea80ec185030e42e27cfc33b07813e6e7cd9033034e3db27cdc1a3033e3e7a7b5cf6b215e40740dc8f869ed73e6c81781a71ed5569e1da84fcab4b419c85681671e61568e1d984faab43532c04f559f8c5e0fc2a9cd53905f956767ce90b9033e40c28fac02523e94006a65809c913b400444e817d03023b6aacdcff320ce05b47984375809e0dd40165599846a4a72acbd1e509f5565631886350c76182aac9c13902355646045807d07ed563e025804903b956366838cc50a6e33aa13fc27f2af21032ac5d2010c624582ac4c21b0bb5561e1db86511d9e4f2c1fb55858766187c4348861108621aa9ebc69927ad560e09b811aab03035408d557f8c821b042e6557d8c9e27d434c8736aaf7190c2dc8213048a0c3c90487cd22dd55e6011802702b94b361d9850725990bbe38e8663049a0c8c43487ef10860bbc34a84faaaab0c0caaa53eb812e0c3c78e407f813e01fc9f555778faa2262aaec44d00e14f86137830327c1556e36287ef0fda1c643ed85cd0e020a52aaac26f04920b9c3f787d1253d20e60988838a81f04c4a0753cf8c1a4f3a000c0430001463e2ae918ea3130ecc8c440038712000aa53c23d294d474609391d0a9d70484a7553a5a8724e92a69c38529a552660939498a78704a49e15383825e4e0a953c727254d456e287915aa557013c955515f8766457aa7ec3932ab953e61cb955aa823034ca7c422f847608ba2a6c0790a994f6690193d8a74f0e249d3539f8aee53f2615d4111855042e035810aa63f0e849cf51cb8a164c7a888c54123954436888910caa9304a4aaa551b8096552212fc12904bd531e061951aa98b030ca6254bf8186531aa57c391297d184e0928612a7730714a574215846e08529c6c03727194e2609393b88f0f02fc3c346f18a064e22265c6f1099553960a194e4a6ff03d49bf54c9874a)) (q (ReplayFast.packedGroup 6 0x476c58749d78b72190c1d78776910f195462281511549195632a921713ae223444d8655110e4d5468c49d7862e2fec18c95b11a2d221e5dc86630caa275ca028f2f19b2342c6889599110e2c3c2a08cf29a172ee43318f2f19b20c6468b8b6b048a192438d831717f62a944eb8cf30a164b7444a8719215232d499f94270bea4cf468550a9ac8e1a2c3a74f2f93ae1b943a4853919e5386e797816721511d4613c86d905aa0c5c153465599e617962f28d1902922dac39387511a2e45846408aa50a161954179831717f6386c9858895111a48948ee86990d4e4a9a8eec7511a2e142c5b586490e3e477458793ed27ea13ec1da8cb4a54f1bd435b46558ea2345cac5930f27fa4a9c32a83572b114c3e36c86d5254d45862f28d190ea2345c28383c313ae2dac55293950a3e576a2f2d1eb22c215045878aa50a72336429e8cb50a42345c28585e52b0e2a944eb8b6b19024e54aed45e59a2e147c9878895107a1792987c3b7154a2dac18a86490e621b04685865108820d5c95883f4a2c3458455252a79a164ff44eb8b6b17f60884188821321d5386e5fd89d716d6171c2e082211a16084c70d5161829245848f58d16a2c3275c5b58649062a142c4ec888d0e621a1c34184f70ed62ee4452935e93b3489444d84f909ee1854346874885ff197417f49d7a2c22fec9f48d17154a09d4679850b167605249758243062e1b645b589d913ae562c16a92a71a320a9c66c820d10ea210c3e8930ea2c3458458793571a320c9c5dc5357abee4d5c65a55f7a2c20ff44fa92390de61592ad8ccf30d862dac18886492d7e1cc28b0ccf3154a2dac9f48d170c921c6c285930b112a223491295b11a32504c9f68cb524160ed4290916109f556c65b5930b111a489444a86490e3657dc65a8661076a14f4ab984f502921a44ad89166abef2dac985888d244a225441e87190d860c4414185e519b214e443a908f029232048b39625049e17d410d933d22e6342a2f2c1190df64a7422b855d09820894b24835b0bca3442ab9c3b52ae54fb62288cd90d22484c5dc95f719694fa64ec89d706321d449fe8d190e3a2ee43318327161e4fa490b81590c52055c01686df17f64fb46798c8107662dac55282832af6342c367834f2b115b0e289864725b94776285814d23ba13e427b83b508a232d49098cd8a3bb148429f91dd19695b0603e802cad7f142c55247f38d2a1a3419187f323bd5af619285490e915aee10680e9052d5ae60ec808303b95ade36c803b00720aaa924d24f24912b761398adcacc70edcb31523d8cd248f2b58c5f704c15ab6445869509f95a961cf837a989716e4625556f840a094a9b4c14b05d94c5618b815ea5f70c5c17e52a1889e1a02934c1c3258114ce2998cb098af19ac2114c5583d60632629c12f019249a2625c64523a9310e8b2936098730c841754c2f864a591208bd64906ee4bb49b481170779308e126874e90bb144c42e4c178a7649ba5e7c66f046610a421180b525f52e3e33d863c96770c5c17c4add85aa476a530c123295125e629c956f10e9207627186cb0e2119c62118551873a0df226dcc390aa2310c3388c572d4a19c462b8979182e0ecc2a88c430a02136c56e85290d961d5c62a921b14c22cec180814d25ce4d3c27c467192f2305c1d985511886140426d8add0a5219c49098c23171e10cc982881d23ee13e40a68a608ce3136c33845d58c9a181c95085d512f7300438749798aa2310c93b8c550eae1d6cb588c568aa34aec62a855112f6315a2a8d2bb18aa312c5e786c314c225e4b56852109b62b742a88c2f1872057c0a6850b211e305c28b831f20e5312e53089792576315426d8add1042315c3aa8c5309c64c5416f8715185e181c62586c10c8230e495fc14d0a164afa4bcd2bb12f23152b5ac54f2b015ab6b56921f18ad5ab695d897b18a95a9e28496b489b7136c62196a72d5a1eca26dcc392d5a136ab5ac64b012e457ab59c6d10e695ab632796a689b7136c62987591042315a26dd6a709b649dc60b44db89b630bc2f188430fa25a9c36387370602298459d945b171d5a9e62a96ad18865a9c62a96ad18861d6cb58cd3d18a55abe2859688ad5b25ec62b881b8cd2206ab55c10d05b20b024bdc97b2d53138c7334979862a2cea26dc74b18ae25e462a84db0d9625ee3aa8c5289b7136c4bcd6a92576310a26dcc550e96315c3aa84db0dda314a26dd6a9188631543a58c570aa625e44bd875518a607ec26d87110b6a0b84aae56a98e96315c3ac932d18a5175e36a85d6ad4f1d5c62b56a58eb2314ab51c36b0849117e22f8162910b134422b8884a7634ec423683fa908b115c42256a18046009c0b1569f8c9e194460d569d8c9e5a6e3638734ad330e8c01e804918015a5e1d9864b012e0f641c69350ad2b04ec8d856939e12061c7ea56918dd234a2b47c3b72d1b11041f846978e3e178c2288696ad17166c374568988a214dc9055687871e0e4c1ea56858fde1fc440a876b0f5e59e62878151076659e427c8581031d505e0a885050a4a505a9a8c50926a15a0e29b908ea2ff19342ff917ead030334a43567f876621a2b03c6452c0d40760bc901c84ff093c13f54fd818653f22a6c1b30a99042e033810aac8b1b94b2245e58dc61792af7c6512bdd578631a95e0a67b191499e567d8c9e4cc2b3dd1af00e2) (q (ReplayFast.packedGroup 6 0x8bc05b8d7a845339ec3e280310b82171cb8897151d225c4c114822d1af6177c0e980bd083a3a12b8ace7b026e01143e295f71c3a08041148d7b03a602dc00a807b29be352c1c197150edd5c462e085c7046e5c42b8fc6a50d660b1ab8ec48b0b86171424884991d161544742571b808a08ec3b75719808a010c71a82b31b715c5e1998dfcae2b031c05f8e871af601248cf571384025c4610e8e1cae1f031c0618d4b279635eab86c5f71d215b8e1c196e307165c2e93a8e84ae131f7c1655703ae060b3ab83c3311cb95c0eb8197058dfa45841d587031d155c0e3808e90addf11c4b7754bf80ea170c2e294bf29e23a1c1fe84052a823a12b80ce8f2dff1d4cb7ec74705295bee0cf8d66adeb5bd4b7cc1970332358ab7bc6a50d3a1c3c388813f28055bd66d781ab1ad5574e01c85c70b8a020c06b802cab67574cad98a18ade75bcc189830518b95bce55d830714cd5bc6b628a30addf165474556eda342133ab72d6e51bfd5bae1fe82aeadd31ac434e91bb09054dde9bb8397072a3a7a9bbd3771d695b9e1c583891d6950d62e085c528695b966f785df1c1d5b8e1c883971d155b861bd8e84adbf514470756dd82ae05648f75453a59e145ca2956db8c461ecab6cc6a50d3a36c2b6bc30d16815b16b628c5d062a299ab62c30b06122aea14ac2950d3a460490d56a58faa09728c0c32d23014e0ea6f809ca6e33a4433f943ca2db45b492dc17902ce363292cc6230c561a02719ce231a760f3c70e4e2d9a960f447434295a3020a5435286350d6617042e182db05aa183c91596cf28860e7c1d59479065a4804716925b1c2e39947358e61008e480c1998e33058e37d411b938307fa10041ff8d771cea074c05e4e2da3020b5460894430c6a170490096c4852b460414a8e2d24b20b5419693711cf149668c082950c6a0b541968e792402496a716d181065a0a5431a86b30b8239e4b6a94431c5a4964a2e82fd24b65a94608525ba4b60c441858bd4a4b30a54a218e2d1cf218d46af825517022ccc9009258adab0b548c05371a8864dc460856cf8b82170cb6756d3946e0d62b68cd451cba0f3c73256cf874a183ab66cdab1ace067c6e4516da2da363ab65c3ab22c147668ec8d16ad8b5b1462e4611876a1842b63c6a50d3a1c42a24c3e906b14a7674b858d1d2549d62e185c509560df214ac29523031a9435989f1a4060afa14ac2c92d8e17d4352862b0d66170431185c324ea0b5416c832d06664604340929d240621bc14a89ef1a3e27c473f8b752aba0e9c1888d0f1c7216546fa4295a89217dc26d829516f551265bf8c5b052b0c4414a49f18b8227c44f786a50d661aac2e1869d073639fc600944925555b2628b8358a4eb17d493a56c78bea1a9431585c10c46170c34e8d25140e281469485f71a561a04387893323455146a288decad8b5a945c083031c2d5afe06a807b23dd5a966928213170159360e994aaac7b02d4214562b8b861714b52561f88ea0fc2b0cc6a50d3a138c38955f78b82171c10e429584de1b141248213253e4a1c14a55cf8d621a74ae3c3a30905507606e941cab6319bc1bb866c8bcb17042f255998c0a58f2500ca01140a1d6c4ef529d8c6a0cb4900522b875245828a5d22b0b2e16548a5522ba1b6164486a5181981e30142fb8c0a86eb2ae455785f71569006637d82792d56320400c929d245621bc08c918102ae0cb4038960309a60dd28c0c27924560cb417c4c8184a205648b345e588ae1b549b644cb9902227a1bac6fb04660dd4b0c401980324a7411a84cb2b3217948c08a050eb622144ef51818eaa1d6444289da8bcb566491582db00324a7411a84cb230227f44e28a010eae22142f25599a53a480cacc55a786220c54459559988ae1b449b65181a45609e408c82f9065e00549879151817607528a4c27d23013ece8a88fb30802452290ec66b009e01241db921cab17013c02686670cd954be3358627081e1a02a8ec39d074e108a9fac6032b9d4fb601d91aea7d303bc0078216a6af012c02784c0a5934b24057427b8df609ec35b535587a2100c3c3530f8aba076297cc04f2a394bde97b8b070a6a341a97bc5270a522c7a59dc27516754bbe137952ea54f0c2497b51df826e52c28eec3172676485c90080d72725475e1d992ee9f471b94b264d1984920c2438f964b0c961a44ac24d178c920c543984cf3844a0af265ac6a70d6a5aaa205c3b52d124ab42054c81a3ee55ca622c1791e6930e60cc8fa28c2f185c3a44bfb88a2569a5dcc81719b12dae1cd837c84d709ac6794aa58dca151c3a442ff8dce0bfa32ac6e30e9109ae32a8c4504d6345c5dc8b6b04920c045528151063a2fec13782ed0fde1f4493b90af19012ee6135964f1a2d2c3e08c9648910f0c140a892f88c2314fc27c426b96d62084b5f8d190caa31141858b0f0ed6221cab98cb50c2218541d98c8117720c8c43987ef2352475c290826b014a3b3a308c6490616092427d84f90d0e1a543a3962a87bb093461c43d787ba18441eb51618b86170430750a98c8e141cae34f2fa34e08d2688c6f50db20c7416a960d054e46948db4d0b8616192412487f1112e142c0a887310d120bb266cc5b90e420924b0f4b0f977222943f88655188a208468c8663064633cc587888723bd2c3e32a8c4504da1a3c137874917f614e42a082d519b2) (ReplayFast.packedGroup 6 0x3a345af83f91a96025c28e8c7487f3077c74682158a3a028a0efc1df118a26f454b84ff01323674319862319ea144c63a821507f1231627f86330c46077c462808f07f2297454cca9d0a1a29b252ec50f0a2231e2462c0991b3a077c6a588c50a22272c10ad41f1bb605ac0bb8214918b352c04c8d9d0c6a1acc462941f1bb6163c6fe8e7b081a29741729706949b188ca0d4a25944a170454c85c7149a08841098e1c83bf188c27f941a81d73a3c0758e8d2742376c27881df1a9605d42ba8a9683bf4f2c9d08ddb01d602646ce86a50c5618cc3588d7b28ca0ff4214842d073622d4245963d1b72077c25d9387027e07fc6fe563d8d621a74a88d27508fd51966bd80eb1d1e02646ce86b10d3a5194a2c847f2a22100c2028e871d0a0e9c93a55119d1e03ac74693a11bb613c43118ca714fa14449d4d3a9195d51969d08ddb1d1e35ec0d980eb1d1a13c435886a50b8617146dc971d03be2c1457c85730976130474383a706f5077e0ef93a18c661ac474780991b3a1a9431580d716d64e846a5941f00fa012c027935702c636e421691632e3a493c4d353a1813236745b5808f274218cc31180eb07f235ec7468e8f0c563a1c2148e2d0ae6100c63153a181323674a32813f074e18cc31180eb011e0fe45b580390c56113c9d0842ca92315dc0c0812103dd51960758cd78d621a7423f40eb8132367423880eb1d1e15ec7454b6b8092574a12fc48b091a22d474240eb84be03ac74786a50d622dac25d8cd701323674b3e945899af097c35886a51d1e03ac5b584b72a86104c767851e96d73a2c27f88b51d0a12345468b6b19b62d542e08cd50c821b042e18cd701323674352869d062a345c72e88950e32173c2e582130bea17dc5f3826b053e1c4a5b5ca8d0a3a028c1678d4a916b170c2e28b6a859f2d5404b8c6c84bf02642388d9c81d703ac7438e8f013236742bc82ce81d702646ce80eb1bfa04ec12f819503fd097e04c8d9d01d637f409d86a504be376c8d895311d0e3a3c04c8d9d007218ac319804b283a07046bd842908062bc212fc0991b3a3a1c7478039029211c474588b504be20c491b879d292236e402580d528ca47bc03d80731af6030ca88549181a65c740805465827600e402580d5254a071c0ff48b582620ccc72240eb813236740758799825e0b3a075ce8f1d0e03ac6ed819d019202646ce81f50f7220d412f82cf88e23a2a12fce871d1e02646ce839309925c7412f80d51b71097e74780991b3a00e431586330b861714245971d091a36e4742804b2b020e04b1e91ee81d7032404c8d9d0b8211c4745812f0726040c0fa87b90fc620d412f828301d63914b8c946d1c3a51e43b984cf099208dc11f86fd091a38d474891fb1d09097e04c8d9d28b236e4b8e84c8820702646ce80390346069c6dc8d7b00965072075c12f2e06090474897052921026608180eb0132352c0bc8185042b5c1c6fe409981321a9431582cf04be39eca199725026a3a1c10a95172e010b3e08180eb2562519212fc25f01323914afb8e1d051e040c094803128660b3c4ae87e52e050b3eb71970b1d2219fc743425f808a5c5a081c0991c8a08f4b9040eb8f320264722812904be36e4066971f01d65c3c06680431d0e026472281290062170c2e287910f2e1e744ae8383070e3a141be848b0205097e3cc8e870132391409480e900621acc2e1869d2e1622d43f287972e4a097c6bd80410ede1efcafb8e1d05560a3c075800f042e294c16797052e195b062e385c5006e5b0212fc8b50f2e026472295f71c3a097cb888ddaae4b030c06380c91af6352c6fe807b038e02da45ac7992e1e22d2b8bd2031c6922d601887991d0e5c2c04c8e45025222d44ae53c3a9d2352a45ac0451c6a001c04c8e450b824f0c10f8e1d051e22d29e1c28327855c2e1c18393070e5c2c745479981325c5c6ed80cf1c8a04a4b8f80eb0f321f9cb929702ae3f0264b8f8e44ae2f026472297172e3f0a3cb905717813203a4359869d2e3e352cafb8e1d05565c5c72e825514395c5eb8b9727866237f2b91c1c325ad5c7e07486b10d3a5c8ab8bd717018a08a2b8bc0991c8a04a4b8f81ed2e2e39eab92c2412e495c8eaa98486ae3f0264722971f2e4357dc70e571f8f6e1e4caa457178352069474795651af50856352862b0b465c0204cc0992e2e5c8c10a817902fa352caa98e8c81335c8c04c8229a562352a04cd7272e4208a4afb8e1d066637f4093809904aa5c7ab93c0c52e2d5c8e1999722ae4b19fc74857239bb6033c11487931bfa519409380eb2e430a0ca218e1d05225c7a10ac2152e2d49ce2ce93a4842b08546bd97211a9601d411492031c6a5c3c02292731d0e366c01881272bee05e470e9521046e1dcc3dc87892e46069473d5723815e10cc0f75721865a171c2e0821d1c3a08a43c98e5d0522027403e8ddb019e05bc07581272e2d08569e592031c6a08a43df95f71c3a352c10a971f865a397210ac25504295c3eb878e86a4e70e0c9394229a40608a2939c5c10b8649cc74357158c1e3a42939c39324e63a2c385860eae271a94315874c845338d4352862b2e3e39ec1149700ae23073496b56ff819207ba9d2ce8f1cf61a9431596fe845339ec3e286b10d661aac2e085c30b8a08a4093812b1bfa3a2c9d281c929563a1401097111d221c2c1d5860eae23))))) (q (q (q (ReplayFast.packedGroup 6 0x15340ef80eb0f521d4c14a825f1bb6040c74682290c663a3c1fc8d7b09a222d4742842d080a29f429c8a7a8f53097c6ed81031d1a08a41fc8d7b0a9a3a3c0d380991b3a035c31986231d0e0fc49aa95de8a9b02646ce825f1bb6035c1fc8d7b03be040c74680eb0c66188c2d0859f297637f41f88db90452067c9c687a884bf0fe46bd81df02063a34075856f0a9a16842cf94391bfa3a1c742816b0332097ca63454d82060fe46bd81df1d1a03ac2b785c30b8a3a3c2a68dfd02d628941d38a6d07fa1014b704a6d818206cc9bc825fa46e097a512c1030a9a16cc075454d82063a3474784f10c660fe46bd81df01d618ac311869d0b563a1c214873509c6100c2a68cad0eaa32ba3d4cd4b07f235ec0ef81031d1a03ac2cf94391d0e38b474284010f0d0fe60ef81031d1a03ac2b780991b3a0124ae98ddb0f5228946dc8a6d1d1e16846fe812107f238746a58e2d265538763d48623020618cc1f894e894db29b408186230c661ea41f8804901323674ae98ddb1d1a05d49e14a6d82063a3402480991b3a574c6ed84f10c4618cc3d483f129d238b45364a258f523a1c02480991b3a574c6ed81df02063a34075856f0072035451291ef1d1e01cc03d8d4b1c5a05d4063809b0f0620aca6e8e85073a49d23d4c1df01d61a94315859f1cf51e663aa8b0684bf1ed40f84227892650420efccd7020703ac08192731bf9040e07580991b3a170c2e284711d16040c1c1839307123a1c742844706f5040e04c8d9d03be376c2388e8b16d635ec3cc80eb0ade089c743859b2aa63a3c6a5810304be52fc3c488350991089e04c8d9d03be376c2388799085e02646ce8b6b1af6030474581e101d618ac31185b5044e36e41fc87a928be1a023d4c7a91d1603ac2b784c88f5320c43ce8104844f02646ce8b6b1af60104075856f0b86171c02581332962507c24584b31a9658f4742802f106210043ba8809246e0d943d48227046a38d20efc79901d615bc04c8d9d274a166c2cc8e871d160e4c064964d2d1a3914b8c946d1c3a51e47488db928b20a7c72e816924aa0acc0ef4e91ac9a03ac2b784cf09921bfca2f8e90ad1b3a2c743839301d615bc38184ceac9b03ac2b780991b3a00e441a87b903ee059c0fa8d4b07f206646dc8d7b00965afa73dce8f0ea60a543a38e7aa81720d4a05563d81d615bc2e085c3098e132437e86ff07065c523ccc0990f3236724e1c6a50d62012c02784bc8a07270c4ea850313ed4c76024931c8453060411455dfa71a352aa2fc5c30b8a122c24995031d094d669ac945ea6e30e9c277522b89b630c41ae8c24918b04ec0ff43f9813236740cb819f1bb62dac6bd42158e5e2a9a0efc2371c6903aeb898215052a48ac74680eb03be506a075d22b1d1a085407581df8c461a7439b80991b3a11c47458703065a3912075d22b1d1a03ac04c8d9d08e2147c74583f91d0e164404c8d9d24563a342388e8b01d6147c1fc8e87072618cc31183f507864dc410a86fd03be17042e1860f00d20e7ca0f8e851bb605440a688c51af651c606194c722d210ea462c0991b3a507c01c807b118a515e06a91eea4574dc410a86fd03be18cc31184ff149a1bc491583f0a8371d643aa8aa6a6e308540ef85c10b863a449b88e8d28e2506ca2b8503155a17dc559541b8b82170c282850b1a2617dc68646f18de25b8ca0d5471a6e22932a1ec5c10b8651c29d0c58d030229ba9b8c0991b3a11c474882150dfe3a2a10ac0991b3a188c34e963d042a4dc428f873708e23a2ca1e93a12c9a09aaa1ec0991b3a11c474580eb287a09ac2c885951d0e37f41d494470276545aa1ec69d0c461cdc1969290a6e30854b1e80eb0132367435286b10d3a50f4aef962b26e209ac3068471097a1c4402591baabbf18ac31195df0d014dc60758215287a15a4b1e962b26e1577e23883f8a6e317d407580991b3a1a943589371039211c425e543d81d602646ce855d2c4a487422095df04d64584911943cabbf00e431184f323765bda10ad63d01d618ac31985c30b8a158c10a96252bde1104a8195de842b02646ce86a50b82188c2e3869d0a3e1cdc2388e8b042a59341358aa1144e1c4410e829f1c3a084c527564d8b2a5c9a10ace8b0d3a188c39b964d0b2a0852b26c6230146352c74580991b3a1a942e185c50d3a09ac16784f30e220df414f8e8528b2124c6dc563d83be03ac35886230d3a3a3439a847f2c7a13542b1968d0de25934b71c5050a12320ab46c6330c465a32b26caa70a02162c53b84411d0d58f613594658a06141455b541b8de22a9c2808a7687f300e42e185c5089211041f585690ac60dec1fc9447009603540e792a4a7431a9434e870d0c461a742388734944b0354b2648c59d0a130c35286b10c6a1acc6dc84bd0926103461643f98d4a1ac42b4856303a612f20efc0991b3a077c74684711d1623146fe859507f233d404c8d9d03be3a342389713052a26f401c86a50d3a1d54135870d0e2204f4a0148c5813236740ef8e8d07f211c428f86a50c56188c34e813b0e9a231414a89bd19ea1d5413593cf0e19231674580991b3a00e4352862b0e9a164414a8e870eae272c224807087f3188c34e83f90e6e0c7451243f983be3a341fc88c5042b37f404c8d9d042a352c09d80eb2772376c0b99706a70f0fac05148c581325bbc6ce43f983be) (ReplayFast.packedGroup 6 0x12dc64d8e5d0786077c64c80990b8217141ac83a50366531c3c4878f106a1fe42638ead09e215cc0818ca6898f17042e1848d0af2152c64e8c9f098e17dc75e41df9d263a5474b85790206077a72ec6b10d4a12dc319862b014a109c73d8e931d2a39748b494fc9cf739ec64cce9f1d4612342788c989cf706cc06194c70f1e20aca7e94dd0ae63ab264dc6b10d4a12dc319862b014a109c6f08ddd1bbe378c24685730b5a326a6ebc0991c8e08a42a685c10b8a39ec74283a306b20f0c7438ddd1bbe378c0618573070e10d441192371d1653140de8dd69d1701cc04e4e8783663a1c74b8ea30186531c3c7882b0afe5372743c1b302e236846cf80c30ae60e1caab94c69d0b1a7435884829cf70264114862b0c4611b453686809c8f379c7238da702e23ae473ac3ed0145391e6f38e9904523a941c380c30d4a1ac4319862b014a109c2a6847508f612dc7588eb90b0a39743c7882b086a0f0c7234e5d81864de4a6181952b025182723ceb91d4a3ac42c285ad03bd1536114854d1bbe0cc4732816f02ee368423d8ea29c8b08a46ef83ed1d4605dc1988e649b3b1c448b0454d8b860ff415780c30802377405183ed1d2e05dc0b88e611b3e11d474a858506a2153437e91610dfe3a722a6ce95072604ec1e1854d1c8e04c48fe454da9c25342114c5c10b8a0e84a244001845200042a692b11b3938d675c8e970932370a716c3230529367604c86a50c5618cc35885c10c46171434e8d9d2b9e0d6424183f70b56050c3d487531bb6110470ec2950d4a1ac42e182af0982493c6fed2472499376e6d38eb9030e35726cec0a5013218ac31985c3286a10a41578d9d1b7303ac6d8cea508023a626cec09908da170c15786b10d4a12dc6bd83b1286a00f42e589990d4a18ac3118753052a1d6465094292db1172e04c943509fe326cb6d85ca876336741d845cb8c6a1acc65185cb061a0c0417b8c1e9b3b367424684911b75367674a84991b8135ee09a934c8b9718ac2e08623193a328c32086c10e62225438c91e70b9515360008229014a0264352862b0c661ac42e18e0b1b1e32cc2148e01055e100c6ff854d08da3814a3384b7091a16d464d455b80fa54022a6c5c3055e37fc6c78cb31c02382c70381870ae634e42a68d4b1b5e1264358869d09061344271855a9a97012c6a5454d8d4a1ac42a6899d0982352e06e96c0996717042e283a1286a0d6470383e91a95000611480990d6217042e2869d00020e84a1a835909060fa46598d8f1c0e352e0c38d389967167c0e285f8800300040e2815f066218d435982f698c7071435286b10d3a318c25e84830b3a1592631c5a10bf3050c0ff42c58d4a1a748b08db100ce07fc199881c8003026431985c10c46171400083a308da0b122adc5c3193e170464e8ca10bee5b3c707425f901a10da000ce01018608a46c780a5013218ac31986b10b82170c2e2869d1c0a04ac00083fd084e0e648dc8359091612cc2ad8a371b5e0a5469c80cd00ea37e493681b7270900067008e05072608a46c7812b18c6030c04c86a50d6217042e182af1bfe100412f96c101ba12f46d78493193a327c5368e0f0bf20002536c6b10b82171434e83a52da5097e70085c301320abc6ff84010452363c2e085c51a7206140c38e0714d251fc1ac8517286e49646598cb70bea1904360937d0e6108a604c822904be29b2631ce011c0a029431586330096013c4e18daf084e49846ff4a6d88f618cc2e086230b8a29a4162c2c506b129a61d29258858b4ac41fb425f88f611d42e085c30b8a0e841ac83e904be0abc1628eb91aba382c0c583311ce90b1602086a50d62112c2b882c51c0a34e47038dff091612f401780bf03160e24a2c8df5054653346f68df1047a04c4031883b14d10b162e085c70ae2381469c8e071bfe02fc0c583891bea53346f8813114da04cc07b82211b5e37b4b638493058a458441b95131c1d29b62b894cd1be204c41c491b129620a8c6d78ded09260b1441b8a69899a1c14512c67f1c1d15c609d81c503fd097e2e085c50742543a114c09908f611d405286a50c5618cc35885c10b86171429082291c0e097c09d83a106b215c421f842d0f5212ec8dc45718b8217141d083590a4211d475686a50b860abcaa18e97080a123464c844b13ea493a12fc5210c6611ec052862b0b8610a415780eb08ea1ac429086a50b860abc25b80d7007a170431185c51d46381c7568e97027615e424691b10a9a327464f899923de56441ac83a51d7a17dc65082d72c3108a629080d701321a9431586330d6208a4a0f807d009e4d5ca738163084603ac8b18999133614e414a4229813217042e2822907420d64225852108ea1a942e18a25055e550c12f84051d2a15c492689f5052928961d0852108ea029401e86a50c5618cc35885c3085a013c8dc84bb026601c23d4c1c103fd097e29080d72a8615342b8825f20ae38122a6c5210d4a18ac92683f98ea60a5212fc4ff0c46144428293a88453148431984ff013211d4052862b0c46170c21483f7055e03ac08181df0ae215cc74f41df98c6142465341038a4213fc2d640eb8806101474940998d4a18ac31986230132367407581031d1a077c1fc8d7b04be376c06b854d1d1e08a46fe85ab09a21ecc74383f108521d4c201938d052a38b48f08c610a1629a2114c6a50c56)) (q (ReplayFast.packedGroup 6 0x8a41ac8d39078600bc03a80bf01361dfc3bd9237016219fc3ca80411c1e0e2c1178e0508ea363ca938daf07f237c409482410ee50fe61598def04ca37e2117c38b0f8e0104358869d098653e42418df128da37b411f956b1b5e0acc6fc822f1bdd040e000842f0c660d6c31580a5084e040c1fc80991c0e11b41ad85c10b8a1e0c28a83a506b2145ca1b8a7e8f0738141ad86a50d6236bc25e849314f514562e18a830b822a04352869d1c1e5b942fb8a8505661c4a1fcc1030c660d6c31580a5085e109c061800101321a9428a878307f22b643a68a7b07f225b40e485630b42097a56cc6a50d62122c4b68195038a072425e8475183d25b63158623058a1a021fcc6a50c563ae453e8ad912da29ec2688a7f0a4e0fe24b6ca7d1d721a94315896c95b33ae41ad86a50d623ab425b848d14f51e0e236847b14da10bc92c451581320004081863306b618ac052842f084e1a943c1851508da296c0e2859d0e9a15a252dc6a50d6212dc6bd8849876229ea28ac5c10c5618cc31185c50a291e0e319835b0c5602942178427013222fc01e8623254a1e0c42483f70b95212604c835b0c6618ac052842f084e22fc01e92a50f061a94358869d0d661aac95480cb0186010423688490a9a12dc7588a7d14f625b629c83f88a9b04d42a64849813211b4424859d0b2229fa424ca230b822a041ad86a50d62171c25b8a7b091a369ca608211043a38aa3c1c35b0d4a1ac423a80d5097a29ec23d825f9d5a124c6e1410b86161cc2081c35b070e000404c810304be042a2e5c6b10b82171434e95c706b1097e27f86330c5610bc04c85c10c46171412f851587ee0d641d2868084bf026427f863306b618ac052842f084e028c21f88bf06a252da085c6330c5602942178427018617042e28dc90216352c6d788bf283e363c28a83a306b20f0ca93825f0f2d145627f8e84821713fc061842f0c66170431185c507ee34e41ac807507a2026c1d187831c0a20ac2c284348207162c319835b0c56029421784270206042c54396db14fd042e2838a7c82070d6c1c380c3086a208c91b94c7018610d441288490c6618ac052842f084e052428a81530c6a1acc2068a5a8003029404c862b0c6600040818dc9021608a470080c30b96381c0bb81711bea363c23a8e050b0a0e4c05183c30f0a109c6ff8401086a208c91b94c702960534b7a8c210ff30c5ca2c47858186029431586330b860abc8dc83fd085210d425988232dea1e122e5c22908da11ec263ca6d24b1042e6e48d3922da05d423d8e068207000404c8103021611ec04c80a50216172c26383310ff205bc0b68d448ff334c40b98d988b9750d401e862b0c661ac435985c3009e0abc8dc92a5085211ec25980e6898f026408594351bbe11b46f080a5007a1a9431586330d621acc35585c10b8a1a742138ddd080211ec26383590b9612f4954925f1b55172e28b8ddd0c660264a1a862b084e11b401e86a50d62012c95285cb096e04543a695668b970264a1a8ddf08da37842e58de7039215922e5c48d0af2172a263cddd0c660264a1a862b084e377c2368de1007a1a9435886b30d561a74034806f2552131c2a684b71bce12342e5454d8b3a545a263c56f0af2545c6f3410b82160e941d09258821710fc0858633007a1a9435985c10c4617141ac83f7098e11d42d581ff13ea546c038804d0a9648642b1454b9c3a376a263c6b10d3a120c31186330b8217141ac83f7087e170c08582af007a546c56c8071288e131c2a68e971d5a370c249854b134e05444b6454d82ee05d46a2829f1c81131e0208de11a6a37746f18dab071200bc05f818b024a124c6ea89a7053e0a8c2828dd11b9a08f43ba443f807a1ac42e085c500de019c0a18c9906b1042e2e085c50c6618ac052810b084e0e84ad48358821718d4319808d007a1a9435886b30d56170431185c30b8e171434e804f073246e4952835907ee10fc208810b03fe04548c784752551042e0a1810a8207029404c862b0c6617042e185c50452040c1578399237210a41ac854f0aba50e41f68c9b03fd040e04c80010a9a08a4052862b0c66109c0818e931bba028c06183c307da3a5c0b88d9f08ea3a541c985850ff210d40ca87851045040e0008103013239d431982290c560294213854d0b82188c2e2869d098e11d41d185a102860d64a8b81ff1c8a06540618c9f0916307c39a8c6198c2329c2858cb6983f378c6d28dc326f2460c43c44c78d6218cc114862b014a109c2a686a501460f0c72280c3070e131c60f8195039212f464f856f086a209c41187a1246e531ca628de11b56002c3094c9f8d4a18ac64ec74d0ac5326e01e86b100ce3266b298ad898c314442828cae983f18cc114862b014a109c3fcc2c50c461a7439a92a30ff20ccca2247f99986142c65642c5807a0b12263c0a31c8a00f46f18ead0ff2131c162c3a50589131e05184c715b31ac434e8351090604eca7080f8898f153431982290c56029421384c68ff306540e494c71b861e2406987a10c25152e31a86b325f5131e6f186350d664bec26386a50d62152c0a8814d097a072456c41df83be319c2858c608a973ab42638151029a307c56c84930392370a263cebd0b82170c6548cab0bee4f5465641df8a12144c65741038c660264114862b014a109c2a686a50d62391c6eb847508f6) (q (ReplayFast.packedGroup 6 0x4992075c6b10d664ac407340b383a6039a000c001013202cc6b595f701d619fc70786a50d661a7416284751b1e32ccb4c8df10e1e508c155870114a90b16075867f1c1e17042e283a106b250d47038e0525462552075d2590092188c1d29161082e03ac27493ce81d717042e283a506b20f0c8b086fd082e380402486a50c461a7470294370e220e4cb7493cf07da047469c84cf018e47c2059c0990d4a1a7407582c507f202ca28ac74d0acd10fe2e085c5074a5b221fcc0990b8217141d0943506b210fc1fc844b03fd0fe604c83a10d6203ac162869d286a120c2e085c506b208a41fc844b0a290fe6352862b1b0634bc0ba8d6707f21d4c6c296fd1af114563588099286a0e8434e84830b8217141ac82290d4a18ac5b581cb038e1d4c2208e1d1d7235740ba8de6858b00f4352862b0c6a11d423682c5045216ac53485150092072c0e381c312da1d4c2a5928523dd0b161d1862b0c462b641628a2495b3188c1d181430c5607fc2718a25a2c21a02162c5c309aa46e427183a3082e11b423a85cb007a18ac3198623058a0fdc5128d7f1ac2360c6be842702e231846b383ff1a96318c6c24a258b8e1714024807b14490b1623685c309aa46e427183a3082e11d401e8229058a29a402483a3082e050c31193ce94d335846c181871a5d0b16352869d0e1e0b148d14a5b88260aba512c02d12db1ac435981c70386039a075c0eb0131140e2c8826a855304d40ff422f838e5602075c03d0d6217042e2869d01d60e84a1a83590552120c09d8503045e4a8c6c08d891b06255637f85870f43112c135450381d60e8435894350d3a0aa4241813b082e17042e283590d4a188c22585031b02360c2c388c713ea4f3c135941b0529140e1d0803d0d6250d434e8483027608ba263c75915190aa6075803d074250d423a82a8858b170c024804d1afa36246c18d710bbe140a154c1430b560ccc03883312e260aa2117c04900e103ae3d086a50d3a02ce534925922c202c619987108003026400080b10166170c04c83fd055e1a9431586b1045e03ac6d884c708ea04ec1629517097a3272162c6230c561a040fd82c4898f170c1fe82af01d636c4358869d0f42120c2ce84c72e2615a2263c6b30b860ff415780eb1b62071435886a50392029401e86ab0d3a131c43792a8898f1e8426348b79d52100474e47a188da18cc2e085c507460d640a1862b2cca1a94359886e845f026411787a085530aa414a47a1a86a0e843d086b10d3a120c2d586a513ea0a54199833105531acc2e086230b8e1a7439e82a90442384c4b0875712a9212670988b68f431ac434e8483028600f4038457187fa14c4afa422f813208a42e183fd055e029401e813b045e012c06a87a1254908be04c84750b8217141d08359078608a42e183fd055e1a9435884bd045e1dfca908d4d080a35742d189f50ac508be04c84750b860ff415785c10b8a0e841ac8229286a00f42b8844b07621ac435284bd15162a342928e991aba08bc758457188ea170c15786b10d4a12f431585a319390fe62d18570845f02fc017883500820e24117956b07f20ccc6da422f827617042e38071009a08bc3c1c21d1c2108be02e83890b82170c30786fd099a133c2c3825e8167170c1fe82af0b8217146ff8401080a380470583a1286a08a41ac8d39078654843bf8795016611d47028d39017e00bc1178a2481671a9431586b10d3a363c24195270b3e36bc2548c9c8163000404c80b1016637fc3c185c10b8a0e641ac83c30b8646e4157804f014a18ac31986b10d3a38042149439096638146d7839310920fb451b8e07283e16143c28dc890930f0c31986231a720fdca90847b0efe597c6c747838b8217146ff839906b20f0c2e182af0452104469c8e0b0f0e06f46fc40b3813217042e280b3074250d41148359078621246a68787032a1e0a424c5c10b8a0e841ac87a98b86040e22082ae8167026401e85c10b8649641d28103009e02ca081c6330c56029421385c1013249641d2803d0b8622fc059d6d90c1d02c600080990c56188c08180b112da1a0435885c10b8a1a741d0943506b20f0c0598787032a212423a80b30b8217141d0835907861e1c0ca835b007a546c3d44849890616ac28a47a98742511c2e085c506b208a4a1a86230a2a56ac2d188488f4335ec35286b108ea12dc2d187a88f1b047cb40477b8f921e32059c2290742029401e8a5b1a6a01e456c80b300ae02bc3c487950f421dec699804b254a498c06a8d41025234c2059c2290166480c69f82651a910556278849902a9296e114835b0d4a18ac31986b114b607040e28d33098210b46ae849914f502ce11480a5007a34d456c807901661e243ca87a10ef634cc02592a5019603540768d3095b306c46a44a5b8b8217141d08359045250d43118ad92b56168c2d58a5a95b350d428a496d8b8217141d2835907860d6c4b6877f2a4219fc2e085c5074a0d64052862b0c662b624b6c5c10b8a0e941ac83c306b602943158633058a06543c3896d15b3109c6a783ed087e22fca5b496d832a1e843ca85c50b820e941ac86a50c5608a4225844112da34d43bd8d3303921d4c6a496fd1ab91deea9380d31a62184c3bd496d8d4a18ac0e081c51aba1d4c70e4783889614523bdc4751aa5145621f81fe87f30e24aac40b18b82171470083a1286a) (ReplayFast.packedGroup 6 0x163c751443f80960fe609c8070844f0264079846d08ea0004a1692b1013203cc236847507f20002079c001013217042e280f3286a089c1d2835908f60f0c1f6843f0f0626746d181791aa510fe04c80f3286a089c1d2877300020784a1b9161087e00f446391a28f07353c0bc8da08ee71a9434e8d9c899b17042e3878285a7059ca7f425f82ca033ca434227813203cca1a925881e70004358869d01e6120c3b982271b3206040b3817f1bc639bca6687bd0ee6000411381e903d6079c358869d0132120c2e1802f0302059c7568ebd1c9a378c1cb870504822dac6c1804100ea53e4031895d0f1220ec3f294f1099a0b4c1fe8283055e516412f42278ee61ac434e84830002089c01780c50302059c0bf8ead1bc639bc0978b6b299a360c72680410f7a3af41cb870504824832113c7730d621a7404c82270742120c2e085c506b203cc0008d5702d6060c69a8d45299a19fc6a08d530d4a1a746af87130e0a1e823b9c6b10d3a026411383a1090600f435286b30ee646ec038813305811dce3de86b10d3a089c241804b1c8232a4a3687728f7b19fc113c0f300020784319862307ee089c3de8ead1aa60f442db93a08f7b000411380c9013217042e2862301e618cc1fb835907320e941c1806f0b9650ec09787bd099220dc41a87b9104623444b6818102d6060c6a68d351a8a011c8d882a3196525b66ab8e97005e059c0bf80471bc639bc4ae94cd04823932468c0c903ed208e00080c9013217042e286230c660fdc1ac83a500d200f4a1081f68f7b00040978227013217042e2862301e618cc1fb835907320e941c180690b9650ec01e85c30916208ca108ebd1d3a152c64c958114e606541ae87bc9047188c31983f70d4a1a744118241047e23444b687131c9a06041e8943d14e925b6a368e111c42124c1598db291a334eca368d409047188c31983f7104650ec2e085c712da00bc60f946d0442350414187051071208e023944b1d2e3534411945903024f54468496d825e0324a1d895d106e5462411ce971a9a06041e8943c844f02642e085c50c4603cc31983f706b20e641d2838300de01a42e58001287600f47518e9f1a9e3aa4749812f005e06040628047044e25b43ba848b092612344118dbd1d4a52c4952496d848208fc724946d1c45208e2458493091a36f475281d32b01089e06b80d5044e377a079c001013208a40798a69009200f403d950723dd03ce358869d01e6120a21dc19912d90fe61fc8de302ca36921fcc16b02fa3632079d2b101e637441fc8001053e10ec3ddc82302d605a4737443b87f251b43588099045210ec9bb8001287600f463187bb1956012cb2980a28f770264114946d00021eec9018e1114da0124a748351237529b66b78a6d1ae1318e6f58de11b9a04bc11f8a6d2406373a536c033008a4952259c04b28ad0fe604c822908760004a1d84b30002318c04c822926ee17042e3821d013a01ec05183c307f229b46e044b3887602641148001007a027400d80a328420f0c25983f902d63a8c8228eac9ba3541c07c48239bc6060c6ea40f3813208a421d9377000250ec01e86b10b82171c2e2869d00de019c08e83592ca6120c07983c328b24b3ca2e8221005a01ec4118a6d1bd637063dd8d8894db4ddc00083f90f7635fc6c08d730e0a41121fccde11bbe0fe482248238002078404c803d285e12cc411816b1bc237349ac8daa90473ab471493591b8512ce1fc816b28a910ee04c86a5074a29b421d813d1ad2458221dc5c10b8a02641d28359078629b40008229287607842e1843b025e208c02782af2372507c1fe95d9091637047518ddf02d6504454b8dbd09e212cc7524dc1872610d48d084c89047000421d85c10b8a02641d28359078608a4411899d1d25208e21d85c10b8a02641d28359078629b400082292876078435286b1104626746ef8d4b283e12f46de84930b6e26a2411c43b000217042e28099074a0d641e182292876208c0b58ea3133b458437e90449047052400085c10b8a02641d28359078608a48b086fd1ba2012c907443b8b82171404c83a506b229b40008229287607844ce941f1bc2208c21d8e9490470004756816b03c202642e182af237257642458a97282213c46e084b31d6110ee04c8a6d00020784114943b074a17042e28359133a507c6f08e9f07860e1c21d8823246e375c9e58d809baf0664a63499d9d3e0124027921d1b023a5420085b7133937468228ddf1d26089e1138dbc9967307c6af8d531aae34ec09785891ba11dce00080c10b8602641d09447237232cc655944b0452307c3b98d5f1aa6355c6998d4d1a7616242498dd1847e1dd23b9c0990452307c00080c10b8217141d08359078654843bf8ad90ee536c60cb82c49953170c04c83a1288e46e4358869d090608a4000946d195201248dd4d999aa616246ab4cb3adce3a541cb8e9c995704bc0908dc09953307ca258d891b02360c6b78d2f1ac635f41cb812f0b1208fc0628c9f89261dd264dc047008a38da64ccea907a2357a12fc25f1d2d318e0978c21825a392a60fc033005e34ea3ddc041000202642e1819903de1ed43dd923726f20ff41578ad912ba00cc71194c71c412b669018e1094d30324a47496d88021ef24aac031006636422a5ceb529263a7220bcdc7071636ea1fccde11bd61c146e842c581a6)))) (q (q (ReplayFast.packedGroup 6 0xcdc0248d3107f2124c6a983a704bd105e00082291a9a0cdc5b595651a6235740d1849907f3542c43c435f818a03cca39867f1abe030469792031a7e08a46a685df07ee0124a0e835e87ef00042e085c30076278c2e48d3a86bf03cc06280c11a5e480c69f94730cfe357c1148d4d0bbe0004afb8d3b0b9234d4352862b0c6a1acc2e085c31a9210340cd84db162a074c3a98e2d177d03ce07993cb14d103ce2e385c1043a030400086a50d3a19fc0798d891ade17241fb8d7d06be0fe46c0842b009a35e421d8d4b0566359c3898d73082e066c3828cbb162e0d7408c8cde887735e46c08d7d03c2000435286b10b82358c25e8493274e06846b08afd283e0752215c0c101e60fe46c083f71afa000433f8d890b8e170410e8d6f0b921a942e1869d1ae2177c215870d1a3910ae33f86ff1b11105e6c08d890d4a17042e1869d0e2635cc3828d1c87f3030407983f71afa000433f8d890b8e170410e8d6f0b9200dc2e183a707f2105c6b885df13ca097a1fcc3a7006e10fa1afc0c101e60fdc2e385c1043a35bc01b835f009610ac1d383f8885700dc07985c70b8208740608d6f07ee0d7c025800106861ac434e844500e204cc2158d6086bf0ff40608d7d000219fc6c485c90d4a1ac42e08d6306be0e9c2218d81097a124c66a81eb151d0d7e0608d6300020cdc33f8d890b92016c21d8d81092652d41af443b8182000402c84171ae252bc2ef880f0f924e4220bc04d04bd0fde45a839b020610449c3804f00020d0c358869d2a2200dc35286b10976097e60094328453104c08140f381e61a74aa9800106860124a0f82278d62121a079c07b01e602ea081c5c30b8a5502079c07b016e01ec024803723de10540f0811303b102662bb81f080030264079846d08ea172c1d1803d0c66188c11483f70cfe040c6d484171b3e0004120823b1b2a53b46c940018002040c04c80f308ea10ec6ca812d045234c4062802f0c4611b42e5863307ee19fc6d4825f044e011c1c5925488770004114809901e611d40818d31018a00bc1d1862308da172c31983f70cfe36a411383c3007a5a646008d61009600fc02795211b16367c3bf81212759040e12f809901e6188c23684750b9618cc11483f70cfe000435985c30d3a040c06280c11abe34bc52d92032d32353469f95f7055635042ef8d3b051e112c5fc4103844e040c000812704be1df220bc09901e6188c23684750b9618cc11487a907ed040e311809901e611b423a85cb0c6608a41fb85c30f061e0420b81031a99105e3c187810cf20004093843b013203cc1d1862308da11d42e5863304520fdc33f8227078600f43b99521013601cc002800b290e1e149cf8417009649d48f780dd1bb9105e2e1841714b6358a3c2c0f30132170c3c38a5b0f0a37723c3cd7d287236123c2c5c314b6559474c478388760264079862308da11d42e5863304520fdc33f82270786000401e8d5f0ee654846f58d8900925594a0e8ebf273e371a3c0c0470002049c018809901e611b423a85cb0452089c1e183a3007a0e2c33c878d0ede521c3c9800b01e2026c1418d332886012c69d8c012a92350233cc09901e6188c23684750b9618cc11483f70cfe57dc56c443b813203cc311846d08ea172c319822907ee19fc11383c3000236946ab8ebd0f06049c0628e97008e0e2c21d809b0016480c266948688770264079846d08ea08a40008d57018a3694093825f044e1df212fc229013203cc23684750b960f0c000825f0f02355c06287831d2e19e421d8de28f070264079846d0452355c31184750b9618cc1fb822707860e8c2e182af14b650e493a83fd1b063ae46e181b90f0d19e6000809901e611b411487811aae031431184750b9618cc1fb867f1d7a097c0938031044e0f0c1c586791b0654843bf8d9b0f2a538cb8d9527048238ec6e182b31c9919e604c80f308da188c23a85cb0c6608a41fb867f0f023af46ab825f000200f40249203283a38ec33c8dc28f03163c0004773818a10ee9db878105a5097e04c80f308da11d4000858f1b4908a604c80f308da11d4000822904be10ec6d2858d1b4110ee12f92b1013208a4079846d000210ec3b9858d0b02360c6f18eb9276e50e43c8929d246e375a3b9c001013208a412f877301e510ee958809901e60e8c23a803d0d621acc21d425fa562026411480f308ea0e8c000803d0d621acc12f8a690877012403d91ef07f2039a12fd2b1013208a411380f308da11d42e583c30002078412f8da11b1a10ec6b081990f061e3c91b882b0f6a07bc02f84350f0a10046cf47838002066404c80f308ea170c6eb93792dd6367a21dc5c70b82087404c80f308ea097c6c882291b424ac44aa822708da172c1e183a3000200f435886b3009201ec901969923de364c6ca80e7008a08dc09692751b3e0e1c9df425f8132089c000803d04be012403d91ef01964ef48e8425fa562171c2e0821d013208a411380f30746000401e843b18021e0c12f87a11b560264079803d07460fe23d0c0cf0332474212fc001024e026407983a31ae6359c6bf8d6f1ac608f493a8d7d008e0e1c12f4783800203ec3d0443b8002049c025804f0f0610ec3d0c0cd23a25be4b7d443b813203cc23684750b960f0c0008dbb1ac636ac1c3843a8f070004534809901e611b47518d7f1b7a067ca75477388da) (ReplayFast.packedGroup 6 0x1c2114c015233e25ea0f9c64d0c0e55a2036c015009636b2035ca750a1631da032c6510cce112401ec6050d0100e601a83cf071a4b6a00ac229002900de31d83f4802f114427d401584560f24035803d00da00dc00a895900ca19444108039140a246473f89970e3609141e3865f0d964f9c4fc4015802a00dc180822b079201ac03688210072281448c88d9048a1ef473f8213002e265cb61803baaee45ba00bc22b0792005a01cc3c91042250a01bc3c9007100561e48015006e34f44b1403784560194328803d12b200dc01d83c9104224644f7899704264fac46c40158792005401cc82112c5005641081f300760f2401e8015240218a42ed825f13dd005e4118a00802b0f2401b803b123208ac50283110072005c00a88d90f7a27bc10981631fcd07ce30f81f3079201ac036825f0f7a39fa12fc03700760f2448c822b140a0c441098f1d1402208c12f89968c3f1a641e489f512c508ae30f8d3d0455187e11592bb0de627d411544438dc21a5a115c3c92cfa258c48c9277132e236411583c913de084c3228943048a4aec4ef80370076025c18793eb04ba0c643e687d3130648943d788172cf2273221dc71f2b090f2621d83c9122a10ec1e48443132627243de89eb127a198c38e822912be55ec46a44438876194403288230fc910ee21d84430c3e22b442789110eb24aec484484f8792243432185b90cc61c749fd8301063223fc126958512091cd6184821324824f82221c61f048a08ac1e486d10876192c42788c9137e4aec90d809713a20c0418c9175088510ee93b86d10c3e198c4c388bb0c9e59f495d921b0e6a252421d8301063213fc4b3832304de05443f98678909f19142dc86d10c3e0914331871d00d601b442988c32cfa486c1d988b306020c6443488b90fde213a429c6450b721b4430f82450cc61c74429885b076621a44218d192cfa2fdc4a3485bacfa253a429d277048a198c38e82132af60c3c8b783b30f9a23a48cc884f864621fa30fc22b007200f4498967d0b72247436292bb125a1d6449b93fb063224841378989293e49dc49589290d2e24921e5c6d9230d0f2645a83c90f7a1b643aa872910da1f944f3891111ca1b0446789b111a227121e4c755116a00e401e89570f7a0f2448e88f7126e0c44a4f897e87931d540358039007a01b41e488fb12b6527c4a595a711a2253a1e4c7570eaa0f2448896a912110f2633187550e3a01ac01c803d00da091418883c713ce527c4d588d113810f1e18886470b72084c1e5916b078e4c2c44a87d1079221a21e3c3c707a65a9430f43cb8622191c429885b109e48243ea889304ba0f2c98543c9879209724abc6c10d86255a4c4c039007a1b743728937293e24a24bfc92911a224aa4bac66727e922d639489750eaa22d43f249578f7a255a4bac7290eae019432896a9131125be08c82bc92db0b7c387490d922a08ac4864955a616499c8b548e9806e00ec4c3896f06324faa473c6c1211d239601c803d08ae134424248d18a72423a467c315119d22d64c788238a2e4a0a3f2c7e50eaa1d644ed47e584d61d5c4fe47bd807600f436a87a98c9a176a3d0c5b924891e5610993ea8de701ac01c803d00da1a64379478d9fbe3c540b6904e8de71a9c37984ef09091e1e32392cc8f0b06cc0d590288f073e4c0d78f688f031ad4243477da0964d748104773a13643642e490cc8cf3506427b45cb9fc2574482845779db23f5c0b38fc488cb04b47f8444392ea08ac4bf443b9312149c4c343f7a67a0c0c93c425f812e2362115c6cf2bd108a613982d52d6d089e026804b0d6a1a9c16342018402239c2a188e48403151c2a4899881d703ac2a08549133503ae472853d11d1029e1cc966080a30db411a401388ca11dc35b400f8886003c02880a307d6027400d8013006e00041a186b10d3a11fc1d38df680b3089c000405180a2004c0078001068618ac35886230d3a12140a1868107564e0a028c013001e0144a83813b0d6617042e3869d01f2087419882a680a30ccc009c00f01e60fdc07980eb1b92034c007950701e6372400780370b82171c1148d6b00f2087433f8ded2406004c02788b50736097c21d4013800203cc6ff83371c1e014402c80351bde5b9410080130ec220443e294af014e08aa075c00f01e600041a185c10b86171c0758e010aee5b04026804f043a19fcb6f96e513c915de00080f3001e03ac700955301ae089e1a1869d044d03ae00780f3018635ac1148b6b01d5040e208810287ef380406193cb1ad508a601b85c70b8a4c72007d20328660fdc33f8229087622d4079805700b601640008443066638146f796e51bfe0cdc24983632a1a203c00794a4888750cc07983331b5d10ee35286b1087612f21fbc3f7018e110a114c3f7018e08a4221c0f306be3802114c35f074e0fdc05f80f300020d0c2e085c31ad60124114867f24065b94a198c0100765b7c4f1443f80020d0c66b443b8736511a215d48d0001105eb89856687ef03cc69c835f866650ca079c05b0002031406080f328e634bc33f92031abe34fc1148d4d066e177c1af8d33082e34d4069819707ee10ac1b193b5289d10ae1148d4d00020d0c3198499092635746a984150b3e0e9c238949c87ef03cc062835f1a66016ca3980c11a5e480c69f867f1abe08a46a685df082e34d40cb83f70002)) (q (ReplayFast.packedGroup 6 0xbaa174c30d0a160544174832316490ba68d482e926060bac3b586950c3928ae0a89277168a0ecc28484f90ed60efc5158b69060252f2655c6b708fe0d0c0004ca984e60b5c1554c9f861e2d0264cc28102ae0be2631cfd902fe3b6a629c34b09ce1212611c71f2b2d307e291908e98030e3c1a44bf78eb633aa143c28705123fea5e7c35b12e92f0e2ff9608977f14b429c8cf4966b59542414b158df61be48dc4a8f8ab25162539c273054d29b60e4958092331c04a7b488b81a61244436485986464d7a30bc3b30a1213d21dfc757077d10661228776877f0efc9448617077e29b429388a50cc61d2436d8419265a4a4a30bca6d0a4e229432a8bc4877f29b429388a50eb219543f887571a4e170c5478ce9162a1d24347885918b2185c6618bc711160efc2ae8b1c8c2f0ff4293875914da1d5c42c8c590ade1cfc5478ce90c2e1fc448c8a73163a2b7460692ef156d29ce0ca8569227524663ac8a6d28c921662b78a6d0e7e149c45287590eae19546938a8f19d21bdc48c89ff0c2e006442c83fd0ad244ec2c3858f226e2624864485994da149c45287590eae2a3c32a8d270fe221645394a8f8a4e22943ac8b3514db193c30b96b29457054417446798d8e48c4388800d0669185e33c852709fe185c53642e9914a1fc41744617914a19543f893fb2cfa0c0418c8a6909b628ac174c2e90d2a185a534ca6927f519e65368527114a1d6432a87f110b215bc3278a8f2cfa1b4428e921b06020c645298bbf178630c457e86792cdd2f0e8ab815105d52efe5e184db10fe301a547c527114a1b943a486630eb229b43f8967d170e1b4490d8a4506324bbc5c84a6d8a4e22943ac865514da2a3c3ab8d26951f149c452875914da2a3c59ac6e50e92198c3ab8bc6951f149c452875914da1fc442c856f0eae33a457e8a8f1a412c563318bc6951f13fc53996470d1a482c4218a8f178d2bf6b3b9670951f0ed438e8c4b16f929ce674845719862f1ca13933f022e198c69085f50aba1d2458e868f111631648ee8b7d267a3032536d28914d9106630186cb08311c3637589750c060d6c38684c3093529b629388a50caa29b437287490cc61d5c5e24a6d8eae149c4528655265a3392529ca2d14aa4f845314a2b89b6054452993e1145529a63758603065a48c233ccbd1167a17d499e8c4c8cab196c32a46178cf20bac347861694bb3b3ca4195a88433086411a46738e46199c327863c8cdf5aac038445d8da212121dfc6f90cde17ccad88377267e08cc08b86ad08ba0efc976842d010a19ca08bc3770df219bc2f98117096e592409c894687af025c40a87d126860f5a52dc5e302a255c2520c0a31dbd28e60fc80709447192c04b81512d0a0bb2502c64b0fa2205404b919a94031c7cb3f49fd869e03d401649f988b60d024f7d3f3133248022a2c6070d010d4e1ae85451f550b86364860706a601c427682e093d722d494848d18d8623424f3c30d07b90a5e14b928704b90b86170871493c7035c0e8815a89671bc44948cf4802b005425949df802a5b724edc0152805274600a92f8939b00548a44117802a045a4e4c015179d175600a85d4938b0054b2949c1802a59ea4dfc015264509f600a827c93630054af049ab802a55724cec0151801266e00a9476933300549794997802a4dd222ec01508b9264e00a92a8931f00548994989802a37da4c3c01524c5260e00a8e58877b00541de43b9802a0ee222dc01508b525fe00a91b292f700548d7402d802a00b24bcc72702bd259e0928c9e92c7198c498495f8d521c424adcb35169e0c34511495781160f024a7c6c1240d252e0ca80bd11f525260a9832522221cbc4984947802a547a07fc12301fd15ce2018573037210d48b494f292870e4c629473584921cd21e3c71b078d24f60629490881714dc20549378ade4922498c6e512f124b638f8c22925718e448243f784920fda085c649021524a62828a5c8ae31cfc2b84925826a545a13dc5c704f51fce33187f292431984b5e491d8a125a5a48cc6672b31245637a9530922309cc688490d8db24102484c6d925e90a9e36c82a6855b1b6415646538ca656f2482c6292b2923fe38d95cc91f70c9cb1b474f8e3e1d3a001c125000500e601a94d2801b00541d58df680130a8ca044005879e00243bf809b000a003401c48f7a95a17a495542d3879e0b4a474c31506222962472c2c7057e0384ac143dd82960f7246cd1c3002523560d281b72045233e78b90d5079e4342464c3a506ae183a461c5e3255a222226fd62508820edc33585c50b860004a818343084e520caf74421802a5894220866b076e108caa3839f235e1a7435886a522c2137c7b284ba8837108420d863c85571b6415548bb825e05ac2c481ee917302f42108d6c8ab309cc2ac48b5802a468a459c3fd0ae257d42928b0a915b00548cf45598df61562436c197020101ae0358ab71a0a1424649406b80d6144c2838a9a90d3271c469850b13fd216e094828f0595214e19b83850691213e20980b88faf115c37687d6905f1c9c13a8a3890471bec25b84bd023215a23f2c0152ca11f4e15e932f05811ef68968fa1080244c2169c0c505a514362868d1b0a1e2aea286c50d0a262aa2379c6ed0d9620ba30fc3030492084c3228a4111290f26012802902c5097e0418162845704940804071802a) (q (ReplayFast.packedGroup 6 0x1047b444659b661192725d013034241e2723c38d069137766c58ddd034a06847b34155835e0552722ce451c96391a720ce411f19392e06380c31d85391e78980bf1f19391606280c901823b2a592c6ef1649390646a90c29b7f01240384d879b7e361c7ad4e37875613ba716cfdd1f72067c7b04e11824e3842712c04f073201c2710c0411ee10cfe19f848692cf010c4b34e118256047c8124e03824204bc7dd4dbf833e06947db4d8783423d7a688c129278203c266fc6512d1d01460288e02974b14b42918a9e9343344466f452f90f24d9ca93436b873a12ac154c13909dd0146028857f0552014431686250ade1644759836b275e0eac340436b80a2164475981430e4a18dc316872309ce01c4024804f0852361c74d8401134a1d5c4d042a985521ab435180510c5a18941b5852f08e212dc4bd86808b931ab435183ab073e12da297c56f00a20dac391851f05521ab435193570c6e189429783f506a201c2297c56f06d61c8c28f86ad0d464d5c34d8a3709a654221b5c58b1c210aa635686a3026a050c25d40518e4615bc75380510a5a149c29782a902320daa297cea70e4e30ac73e8ba485533a9c02886ad0d46130425d839d02861abc391856f05520dae3ab929a855325fc90c40518e4a1abc35186370c5a189434d8e21084610a415481c705820b1c0a0897f13a225ec028839906d63a8475582031d1246146df8e250b92338a154cea70c6e18b471084230e4a1abc351852f06d60aa416082c7028225fa154c56f0551388675387250ade38b471085338a5214ca710c7251c4138b6753856f24961a8c35786ad23b604640a08e2b8982274425d4e2191662bda701ce030b2e3882701cea70b06380a714c7250acd388e311863307e938862bf8e0c9c3b3c540b9904e9c2315fc75d4e01808a01047c24291a14a08e4856428d851a0a448734dff81ae58726fec13913a1184e0e784b686cb124c30993b506c937e6a4482ca9bef4c1c0164deb942a025c56048818aee05fc44046f78dee12f2244c3b30911377e0b781731da515de93e85769bbb403c825819f1efd362e6c581b1033606b47b44d8b8efa06640cb8f6e8f0b1e0c3c28197033a3dda6c0cd811b151e0e6ee87850f0537767bc900b0372414a002c38d0009140628093249bb7149c5454dd792ea136a659c34d00591b2622892d12d1115562aa92b48bab1b242ea4983930632ca6e8c6d90b861be49f24dcf88a214ec27b4dcd864e0c9451a4dc188ae134c2424dbd840a086a162c393058936ee35086b508fd36ce095812f02623f526d6c62d0c6e109a6d5c6330c56109a6d4c021022602da6d2c129051e4fa26d1c5d32a9a53226d0c04f073e46ea547ca8f2b01367e1f480a28f170e843c54d9d81ba560a6ccd3cd27ed1e160cc87849b2b05941764d9382a20bb48df88749b233f1c82581791df1363686683d31e25362e8298597211136062bf8583209935c6ad98ae2994f05ac0b2900896ab1cfc6bc8b54954709241d9845109ea210c65385bb0d2635c45514b5596aa2d7a6bfca8d0a722a5a6becba70a722eba6bccd790a4e14b45a94d7996ce148c5ae4d73aa8a12126b8c1512ae2592a6b7cf4b0b2e3c526b5c16d02ce3f62653c2490c9658845008ca69acf07e40a34d638726133a6b0d6b902c5353e6a48a132c622b6a6a4cd4914be053461b4d498296054c54b4cc98a5e33245898cdd0a7633da6a0c5d3044534ee7718f33051e3c9a52dc24914b534ce25e855d2c5534be025804d0579347622896a68ae315bc2b84d19830a05fc7f14b558a722d52688cd110a4e14b45f24d1197de14e45f34cdf97fe2fd42918bec9993337c6648b0499bf1504b024c63941a15042a48a7c94f714e429e8a7a988b311478690b3030a3f62622cc4502f6318a66bc5970b2a453257ccf3d1ff605e485d425584aa172417448458dda211221dc309087514be57c85350a5e14a46694af995f22c2c2918b0295f314b42938af896eb00d4019802f1e412dce0a895728d8f1dac3d786c696d304e40ea4aeda84a14d4298852d15d92d162d294d8921f493c4874b39a196172485f4aef82721f4a55fd0f90b2a42822b8c5710a4e14d45774a69a9be53840b1498fa02e067c7c1490f9bfa24dc67b46c7812e192cb3c443b8492192c21d45fd8b920e442fe467994d21b1c37782db12ee1f4c0258f6513b5137e22592ca86371b6413a831b2a71108621084df2c590ba64c78b452d3a19e459c882116ea243c55f832505d22d164108b75131e2dcc3ab8b68921f2d145b9898f121e335a5b4d6a916d1335e37782db25aa29a43e98b71821a01c25b0c1f913b52d1633c8b45167128ae87590fd051e3fd24c7c82116ea2dc45b0882116ea2dc43ac92bb16d119e613c882116ea243c5158b710dde19e45b9875716d221dc16d898f2a6a1c5411a860d0046009ca02866f02b919e65158b71121e1bbc16d83190cf131166228ff4945720845ba8a2b0eb22da25b0c75516e528ae515923316e528ae410875516e928a6a3581d484ef09dc10e42e985d22da44108b75145228ac5b042e990422dd428c8a2916c20ba45b94cbb83fa32ec2758070997707f44ed9308996711345abc8b526812d16514882116ea0ba45b04a2b8a4e28aa592c6d912d90ba617485410a4e14e455f8b69110a2d5a30ec24d0646) (ReplayFast.packedGroup 6 0x437284cc35d1a01424e67b850b155130ae6158c48a1131d6450a507fa006441c14790eea0af2f1c1918c58a0ab18d435989df0819182e33584410c1541364a992b1194d3fae28f846d2bdd3e4678084711bb509a636e82689bef37dc7c84fe39e563fac0bc90a49cf7469c73d4fcf990a025c5b74f019e023f8c78c816d20a537ee2c18dfa9e033c047e781671dc53c060bc81651e014106a0d8aa8a07b40f43ad8759157540f655b8757157128963158623144940b60d881b720293a9e8168ea6a06740cc0d0819f1f4140ce81c81a51ee940b681681a1032e41ea816d015033640e2811c387071a44fa787c3a31e1d407e0008391070a3a727b7c01d00360124025815d1a623dbc455501d9d46165c7035019864a4562809c049009e1092802c23300590bc614082f1137d3ff67e888d69fe30fec3404fe7875e55ea7f2c34312b13f764a78641125a22527ebd17110b13f463ab88c69f930d0c4aa4fc78c820ba27dbc32116253e2e1dd80ba9c1b134c26b94de9bf715fc86a41b383663e2a6c5c6250c6e0fd24c7c337070a0d8a3c2c80906c51e0e3c28783131e068c6c54dd98f6a1edc3ce8d9b29aa04020f6c12103d921b6069886c9b9737647068dcb036a37ea459cfb711662aa42a08a96916714a429a8a9e8d5f1abc0094571916657d42b88af6800b031c002494b87fa252a472c6b511c9250e2c989429f373e6c80f46af8d421aba754c16b1d51119609384648f0b05243c24fbf8e3e579a7ddc08b02c5314e22c8c52911704bc44549e38106278a436c12110d9216e11e885a846f08dc9c84e99823e4f1a214ce990851380e0938e028ce7170c3394e838cd6598a114c3a704512c3e2ae8b0e9bd340e483d81af227537666f4819d035237626f4ce83033637a27dcc79d10f13ede5088a190a4e284a7d7c16b02ce355a299d5f50ae214ca53fc1d50952076a214c6330c5610a253ec72705e6277c35b45319d86061c7ae452594fe1494544852714f914962928531153d29fe5548a7f0a7a2a5a759c58d2dfd1abe35786b31d6533c6689850b19e13eae4bf82bc9f2f2d546bc8b6e9ee31b549e84189a17643840c48fe294f73dc453d8a7d0a862a2a7b8ca95153e14dc5444f3fab1a3cfc29e853919413cfe6568543199d19c62e285c30c6618ac3384ef1990a31d429c8c6c919f3744a2c43cd879a233a6c6d409040e0afa1e6c3cd1b1909f613e95e49ddf049c0764ed18a2214145d94ddb9dde376c0b581811e01376e82981751e3135fe7688ef11de92e966bf8aa9174a2a526bfcd7f174a376a0bbcf3f02ee414c0c1909082ef05a40bb90e09e7f42ec83a816b224d3c767cb8f1d1e7e3f840b48fcc9e7f3cfc0bb8fbe9e3b3e5c7b8817b1e393e5e7cb8fd71e7e3fe27cbcf71217205948394f8d825a04848164ca79f1a329c82981711fc5329e653817d1f9d3e36848900902ca43827c2d4631c153bbe7ab909102ce4382764c0c1018a3b22441d2b11d21172e2e588831d523bbc0c38fbe9d5305d40b88ed29d2b3a547548fdc9d2b3a540bc817d1e9909de13b82229ecf05c47b34f419f0a3d040ce81a320293e168289027035e43827bbc0d702c53c6e06b93649dbb451c2028fae9d1b3c6c0b381651dad3a267468fc91d124132746ce8d1d12059c76e4e8d9d1a3f72787c3a707e50f361e883cd1e1d3aee75d90c29ee3062479f81712091264e34e86b30d62264a7b7d6f52d993bc61478ef09107220c2e5816b03023b427b4c59703ed3d9e0c381891ded3d960b6817102de3cea781cfd1030a3c0a7b1d12921260b9489e4f6189663aae7568eab21713d667ac8f030302424a7acc16702d63d62378c4b30de13d7e034806709dd3d6e361908e916f1b6414f870e8b9722dc2e54f41a122065c8214d879b0e31140bd81a1034a3db279fc17d030605ac7e24f33a04e06dc7c84e9b9d3641fc0cb903c9e43430c81181ad20993aee7a081791ff900de31480369d5b3ab475d8f3b02ce41ca77dc17703163bba756c16903063ab277ccef91fa205e47814e8982ca05e477d4df79d123d8a659c6230c660fc213bc27723692a661dc8cb313f124a69fe8c991bed09de13b82a48de31bc454c8a96896724a425985130a1631d278ec16f20a138869fe802c9bbf010c71048b791063f340b38ee0910322dc6c44577910215dc6ef95eb1f7d3c6e77a81791f853be60b281671dc934c68b68d3924b634c40b28d349d7706040b58ef69d67004c14d8e8a9d5b05fc77f4eab9e2e05cc8284ea99e26061c86a4ea7a04e431c0d690509d43381c6fa81771b913a6e0cd81a120313a66a1c8daa9d2b3b740c090049d273a4c74a8f3f03063d6274ac17f030244a2749cf1b217a062c8714e919d2a3a447498ed303163f8274ace9502fe05ec0c18ee09d2b40cc0be81811db13a4e0c4901d1e2d3a46785901d1fad3a3e7f28f1b02da4152746c16d1e253a2e09f91549d1305e40be8ecc9d0f08141104e85877a109a4fcc9f9005939fe1478d109cfb011c02280411f2d38860238e20841f083ca004e5d873a49fa6eece5d047a090487a477d9bba1df23c0c6a10f0139ee37a87d29b17069c7b3477d8efa362c7bc81b7201539d60cb81a1034641f249ec1a312793976874823f221d39360218e4c96732ce484c4e59a6b63c1266bc58319ad184e30984bc9c9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404c313951d00e118be48581430c5e34ec6bd89f9227a38da4fcc62f121634ec0ab81590286189c19893fd13a23b349d78f5f13f13b36317890b1a7635ec89e49f9874627e269dc143115e34ec5b08e369a77050c3138071066224a469d82f88c5f050c7668e3704d6242c198890f0c5e593c819462fa2561c0488046278c4e18bc3404ecd9f0235ec7664f819216050c45784e700e13c8636c91b50d521c3a69dc6b523d125ce04b8d3a9217050c29081c506623c84a7283a70cf234f433f807112164a044ee88c70d521b6c18a82f912e53cd68358ff502da3cd27bac32317753c860e581431eea3c8472e8e371eef54bcb2e4f75866207140a18f2104d638dc2b193532afa48f4819851f0de244a438090fe9e5b3cb47f6816d20c13c860e48ecd8286139c7d549bd99ee05446244973937a2784497918d12e50cfe2a891b9067d3b26206831e96af4b4c4bf419996ae06648644e7184be412c0dd900a9c97380c7088fde9c471b2c9f98dcd84f237326f4c0010686388a6e6c999081935f68568fe1051e42726a7c69d0d661ac465541f183e23c8266bccd71f4240e40d5907a99af40b47c081ad1ee9062e0c5904f218a06b481242879a9e335c1434d4f99ae43742bf90d299bf337c5c0875b16fd337e3ac875716f930e63048070840b081410e4b718cfa19dc6b64b57833240a2596d091208606b46f44afb8dde1c4435082c28b9f0824129456b8ad6066c61c456ba0fa06947c14199833239d480b81a9201d0a1e2c8857b21ad097e0d781b5204107c60f8819b032e40d20f8d077034240420ccc19b032e40ea0c5d0371c9506262cb9084813710fc959809b03122d5c90b8ba5239e062c9588f97062a3cec04b90a11de1062e04d818927fa3324378815908b6441c86183348313026c90b809b03322d5c0c5912703e2062406b80af0db24804044899927264bf48834189a24e062405741f1a1c2449c0f886d9272a3d5c4f7817f2299062613a912722f206248a641f1815e449a0c5c09b03322d5c37881f10db24ff412f80d7050e056403e8083221e062c50982159622142c582418b9f3608540c581831e310a1e22d92fd0059097e24083cb06ae08720f8c6f1013606645ab929921264ac489d84811d220d0c1a68357154e2a3454b82fb149e2a8437284510d8619040f893611426056488341f18b72228c450871924860a1c2e740afa27e2cb48a3409b83322d5c04d80af199230ac8e78ba5061a076c0f8825f20e6054467b83232229097e6158ba5239e0c3466f40af813606645ab8177154e02bc83a9127224a42ec0978a971a9e3524283932b1e7a038e9e581da815f2d5c819409b83322d5c0af81950136243c61591cf174a0ff4186825f13421b642b59123217239c409780af02c6035c9d980e28ad7243cac386f0815f01cc03e80831f3a3b34057923f03e9097e5ab809b18562e948e7830d121e05240cc826f1f2e0924176886111325b0cac38ef083e335f45de409b82be06540cc8b5715f60a0c8199127224a42ec2b586f1025e07c41e187b71b361e4c0788ffb01ae058c12f807300fa3b2404d8f3c95f74a640a4819916ae44dc8938e73212615ac5538a8d14be289c54b8a4f08a21b94124826f0d8646722b5d0bb224e05f42b58ffb00fa3dda2b5d1272176060479e42c588a2185a0ccd2b316ae2dc42b5921703324f2c7558aa914be159c2b181d322c60b120ccd0332172448c09790731f3a066406081f50f6a48dc57d93788ad715ac0e892d68ad72dc45ab856b039e44742b183fd227a37341359041165a0b54890d4072c060af288ed033039e373457dc3fd0ac515ae2b591df066915ae2b583fd16e22d5c8988b1114262bec55e8315224642e48188493223a10444a19120a2632dc47994b2da27e0c4c18a8b2ca0674554623cc47062a0c3459b4c4796da0c246234f33a0663cccaf84dcda24642e409790b920623e74ace80c11b9a07d2162c195082a1074898907b226a40e48968493058945a65de91538eaa2eea5b8d15316e1337e9e58ead1e152dc62b185670de2337c1a895a927962dc40ea5163864628fa849d0931a353c2e78581752091456616a960f14e5454e9589152a2ab2a9ca998a26a2a7158cad486f0a29b410413551498dc23372286c50d1909451e5278311144d44fe5b68aa7061e2ff289ec6ef2a5544ee2588334a26f44ec89b831124b944ee5fe8bcd06162cb289bcb6d0606311a5abd2b3213642945ab83350ac611140364b57a1362d5c2b381d5226e158a814d053035a40a289bc415214944ce3ab875919d1443e06e815f272648025abd09b214a2d5c2b18335088a46ea5abd09b0ac62d5c22090a496af42949ca8e9116ae158a883d3fd193200b287cc3b70cd6337c71284269d9b03140608ecc88ff1a9c23f500994ca295c1818a2e831306240bd9008a1eb2aec4748a30a1df5bcc5ea830d18213736a9d87b496af2d5c81e4a0b9b9a282a875c8b5066943a698686a922f14366b798a589f8f19247e34b57888a2d5a868c2d900e1432e18a8b2a94970c2c1888a4aa1874bf41a686d909621202859ca472c862e4a852d0b32295426e84d90a4a17b112403850a5a14a15ec2c190da8bfb08fc2fe50b38b16163c2c390d2a13715d484d50a5a2a6165487050a18a42561c487483f907e591a84dc5870b1e) (ReplayFast.packedGroup 6 0x1c740a4815702b202bc18b92eb0c6a1884135875522a6336c4ee8cf50e72473c2e84739862e4ff4040851f0e711886986862105be08149eb4739a5d60c5c0ac82d50ea24cd499d8d2f043a07e44fe89992a7902be39c80ae90ff1944393866b243a0edcb1284f320aa18f45b082f521d51ce600b815902ae0524040871d136208cc135875522a6336c4ee91cf19ea17465b6834d196e21fc0b08842869b1c9c220954b013a093c1a64161907a0ed46258d0d22e60d5c95c85d117860582057c081015e0524378851f272a27845af866312aa08cc13587550e722c8c66d4b5f975e2e0c5dd8b97166f1b0c3c34b239e8a24c404b8c7493c31d1c77895db16a926f6109825692ab2db43aa823304d521fe66d8cf517f632da05ac90f0a423b3c05a921d08820c5c9fe91c919324f2c1a6c02d069a00da339c67317ce336c32885211d9e4f2c30695ef1f9233523edc08f2bdd18361ab860c8ce719442908bbf121e14e44d08ecf08820edc9e583f506860d5c4aa8cee8c1b1b54ac4443b846a0b1a162c2791362388c377886e82c317d4b05401782c2005c6248c2b05890b3e27a816b09f90b1661b871d0da257fcb3e921b09fe147459b8bcd06023054162864b012e0ecc42188150fa20f6c5c683430cc60914abd916f188208343d44161802e0204306826b0ce6058466e89bd19ee1144b3e87db17fd058600b967d0c1a09ac00b86d12bfe1474aff84ff0ce621fcb0b8161134227820b0c26f1646198c1918c2d02c22d5477882cf0876028c6a34b2396462e9c1248d9290ff585c63a8bef175e2d7c12483232c6a21fa3f6c26f0d7e2ef23edc721060a09bc35f8bbd2c96321428e8b6f04920bb43f687db0f42343c1ab91732d7612025dec7212ccd27868c68b8293bf05445fd49c988a2592a306c679002f311c00b42338dde0b6c38887151a5e1a84306866e802f020400b96231cce09aa00bcbdd04d619cc00b8d1b1776473c11946198dfe1c048824233a31a33d2089c0f700e1005e00b8bdd04d61d545de8cdd16de044c68a85bb0cbe33dc6c8843b0a42243c64286511d9e59a4741411396de09cc66e89e10df226f467b95312c1a5aac2288113046636446858521121e1dac1de95a31392277c642401797ba09ac3aa8bbd19ba1aec3398bff04de1c844de8cf72126580422887ed0fe2490c3b58619002d2f760408e66976f1a946a74b4581d206424efc43d00e127061c8834886db0db4aeb47099d1a2702044c6bb211d020641080810e122e9404486d1155209ac33991eb2cfa486c52f8a4f0cb30c04317cc2d147d0226384826b2082020632c964f0cb2022431780810aee3c6423a84712bde3d82040c62f0e120224040465981121c24135862f13be47ac3178709011209ac4ef8aef1e3219ac32786d10e460cb4aff865908e204e469881d503b202d420d8aa38b9e0af24efc0811e320cb47f585cb2b5204fc3788e372b4a1c047ac90e292e7075420a81d88103028c9e5809d01023d7c0ea81db02720dac2b190bd2cb921f63aa8f748ce71b748a446599ebe0fee71b89470d010226044964f01121c249588f5f0c5e32d40ab815927fa00b422d83fb1d224ccc09f92eb09de18ec8f443fb9ebe147c7f58a990ac60dacafd408987f61c8c36895ff0c9e47ac23080890cd60cb48c0961d01ba4f6415e40898c5e1c241fd826b23d659f436895ff09fe147432796a1065a086c1e484710e460c049588b450ac6243cafd837912ae073406e816323020224aa886730cb221f44b989df19ba2dbc67b8aa31909277e36e8bb70b760c8c5cb8baf08762c8a4b9cb37179a25cc60a487d90fa41fc5ee43fb86021c2495881491ebe09ac3178cb50e4e277c18b82f526660fec44e8f972a961bc439c8d1b16de3f3c5de86bb0c9256dc68b47398eaa1d148a98cdb19062db467a864b012e091422883b31aaa308a1fdc46d0a3e3fac32885630e7257ec1fd81391c6e1a027a6c563121e329a78cc563121e3e4265acf830c5e4ac465a831f1e3132d638492b11f063d3478784ef0272051409f8273196a0af41558f71236d3d36384814904d6311cb118f4d1a3614347c04f978ac6243c8264f838e124ac4623846d04d63e0caf7890f1f2e33746c88b6e9f2f588c36e875519ea46348a94f838e12311c27f814904d6588c7a68d1b1f0332145b786bb02160924b1988949e9b588c623875519062db43258249012e096c5dd87cd2332187278cd3331d21397609f8e5c9dc72cec05747099a7a1c2276dc6512001364668d8cf7212611446c84ecda1aa421c0b38f4c9b2333dc62489bd25ca342a5fcc76b112e253a5dbc4db176e30b45fc4d3ba8ea37d2384c70909ce13a469d4d6b84920f1a69dc62f2c4e01c2616c3231fae21fa162cc2d182a0b1461b47098e12139c27488c700e134662868fcf272a3cea384c6790e12158ca5d862f1a7644f468c4d3ba5623faa68cd3d326660c7c441490b9216591257cce0b1b4e05e46ae4aefa4ee028a4fccd911ad63c340b28eda93833f54784816d208d05ee0bd8af8921745c430e417782ee329c7c286ae82f7346478c817b1dc51c26317958f24d61c241d5870b0c062bbc0384739ab1e0e9c39c80708c5f0ccc31783a70286242c6bd8faa921718bc1d3890b028622bc038462f9216050c90f862f13f20eac4e049f98cd6)) (q (ReplayFast.packedGroup 6 0x2d3a386cbeb061e2d6a36bc6bb0d2b303c3618d2a8c4333fc68187551a01187612490af0f9a48948cc886a8c1b0ed41d98c12816b005c95d80b48ba3054422887ed139113b61378b6305d211444ef86c517790bbe0a883b30a120bbc34289dc89d732c45fa8b671fce33f224fc6e118d231ec1e68bda891f1d1c780436d8382180219ec30506122cc217fc6a7090900de7418ecf2a9646e49e58036859f18141b640b5816a0a1600b84470aae07ec2da90130fb9089636e86e5186102d600b881b002e4a6405a822518ba30f48f081fb2c822e4c6138c33050a09cc59f8245059e136c1ae833d1836123c421876b103e20f4452932705fe0994b22448f88962604b4484ff0c3a16da19ec4510dca142424f9194859f260437c96ab0cde26ac03286e91836313c284864b0b721ce2142c1fb186611445c98c2704d2123c26d835d050a210c40f883d111d0a166198c27172659040fd826909b6127c60d969f06ba0ed4228968909fa0b3c27f814902e205d43fa833d1fb60a14788449f86ba114428486210c2d123e4c0848f18360194038831f2421123e1da8617091e313c374842f2d4e2cfa247c84318962cfa134c3b508a21b94b229195113e47dc27e82cf029205c40ba8fd9050a3c32112c0b5002e08945e58ced198e34240fd826906020c1499a8c1084d305442e8884710c208cc69586e1108620f450383cd2c02304434982d5125a2e043258645192e349422586d70dd201c4694810d19e60bfa112c01723c208940a8823304d2328c5d58ce9076a0c8c3f986dd107d09a611991e12c821b942288269076a174442188410ed620f441688a52c8a216482b82e7091e2e2485983cc891f1be44a082732d562ca44d58cd90dd22f02173d675178a126c37f85e084d32e84306918c844b478400b8cd1195e2ecc372848f09d6089418081fb2669089668286e510b2227c3f588a1105a0c8c12682e70d2a1b9416a8269044a0af4b0680fb0df2426424f44eb995e13ac1848b6489d71b9442c889f0fd6228441688a3107a1b6419182e70d2a2c9438685f504c2340205ac017253213ac05a84ed187e30d46148c5b0a165a2435d876b112e345c5a044ed849e255428586e508a214e43aa8c2517225a248ca88430ed6207c41e889703f6242c4a78c4d09da306422586e909b648ac447c2ff04ca4c9a276c50b2d12210c1da86472d061a148ea8b3c849f1d5461d40b5861a13b405a850b02a2223c5d68ca519d619941da86bb049e338c4ee885d136231ca4eec6910d161a4c5de84fa93631aec285844b0dd2339c2dd91f90c922d72447c50b061a223cb44853710861dac41e8d0b13622dfc37086bb2d062d2c22586e916f60d7413086ff0d9126c6186850b2d121dac44b894f1a160ba2447c50b198a1aec447810b16a1223e0fd845102a2142c446922509ee568c2908c690a2e58ea05ac4ed2532273c0fd80b509fe144c63d865989be1876acf8750816b341c35d80b502162d9a05ac30d19a6341c6588bb5049a199444a861d19fa193441e888d016a31ec32383af2b86340c33386f90bfe4b1497185ec816b334c658844b0dd202d4681461d907a1f444e785b92d6223fc6818c7b0df201943378b6704e64a7c5fa44ed861a13b428581510cb214f45b9875523521dac30e8d0b164d1966339830d0dca14e43aa918d173d13b694c84ed0cb21d5466746598cb21f663aa8bb08cb3150c3728661061a0934191865910b2228c44f87eb05ce575434488ff061a1facaea888f0cc207ec4d884ff02e205ac39687551fb21f6463b83ad0ca2112cb0f84de93631d540858b6289db1d5465644eb802e08ce11982db09da13ac697807092b71d5459e49558eaa30c2485c301062a0c4c99a8b2a8feb07ecac785b10fbb13843a8c4e500e119ce3aa8ca08cb30c8c48546219086102c41e826505fd1836184895a8ba314dc4ef448fa3c22fcc14c8bb2879b11440a885370fda277a197cc0d178e0a661828c2c850b5164514424f8b723f720b0cbf92d5d02d69ed8260802f208400b40af88a21b8429b835d24161b24421883d0dfe0982040c7610fe9005e04091eb010259f400b8a5f149e02043278aa9151a1b948f18ba50cb1020600b904117ba09aa00bc01723d6005c1278b3b0102005c0578cdd02c2093c849814919ee11445b78d1b062e02d4975862109ee09ac3b586bb112e345a127c0af1a362dbc324816119ba005c5ff8cf721264b7444a888d0e324894b448cb90e4e0a54aa5824f0ca22ffc5b796250bea4cf43068d0e82c3005c8f580af1a362dbc18a8fcf0a1a321466e80170102065467b851f02c22ffc18b8d191675058622883150c8e1c6c36196c3211e5a0c44a8893111a225c40a92250f5e42a49a895a3014610bc1a181491aaa3cec7a88943091e0f349b59243065e03a4142959a815f005c8f5871d002e02040578ee3167650142e886510ce62f74135875522a6336c5fe8cf516da183433182450d7e088468685b9042619143a88563196e416c87981610e7205c438187dd05311d4632282132c4a17d493d933c8e730ed48f296888ce7243c5aa90a109fe19ca2e8c017015e2cec04086f10a3e174438e823304d61d548a98cdb17fa33d45b68c830cc60914228864b0766185cb53957b108610bc6868a010dd216ec68945d181462782057c081002e) (q (ReplayFast.packedGroup 6 0x147c29686e507b61d5c218848f8eae14b437284eb091e56d2275cc1b231a2e6a247c5e3012e1dac5948b3f06460efa173c56f0a5a147c173445398f2025c5b2443197660a6461e433d87b60cf45e943db861e0c141898b3e86db09bc52d42e784f2320489e82db058a0db404f9459039e254a01dc2630ade0a5433c80a100760edc90e84410ca25894aa584f3148601c45b088b5006e4bc4af795a923723facb2e847b03a6051a01dc32904c60a1401d8ced17da334c5ae8c730e3619241d98097112a20543e883db068625644de8ce280770ca41318285091e114c01d852305ce0dcc98586c3111a423c9129441183900ee61f8d0916ce31ec124871b086200ea247c3290ade26846088bf516662f6c32580970bc6423c42186c1102a19cc602445388a62e046848c970c96025c2f18843102a1f449a8834312b211564de8d2488a70a1438d8895111a1f449128453287e0524162445396ce083c12b8431841a084c0f98cfc86e731745c0834584de09240a882ed237e50fa107c20f16cd0ca641f88e906262cca173cb811eb62d2a170cbbd287d0a1628885051a1109a6ad28269030205ac77a426984d2411a138c2711fe642b40bc8f3084e35a4c0be81811dad09a60ba8f0884c7005c0ef824ba46602d2123c48f13f1089e9e58ecf0145083e04b8c7a83bf0a1403f414f8df2575c2f78373200901fe00b881b016a005c28982e109d6005c03f8ced140e2f2c0a7850903bd053e6639689108614dc1da8451140e1c7c5c08245189634940a781df8cb2325a0a7c64b2d4e3efc217969080ff0b8427580b5002e4784b20807f1372328c5d5814f0a12077a0a7c3b513722fac4da89b70e3e1c345ad824504f2089c348845308aa1964638864b012e55ec81795cb2312210c3e68813086255cc8b783db0692053c1074227848a0ed44dc871f2416210c6258ce10c4233942dd902f03bf19646384081848a0ed438f80810d1a1a448b2964681030ed438f920b232a210c34591d480ff0b8427591e1016a005c03f85090102250432c8b9a810307ec040826909fe077c0fd83b508a209e4113884311fe13f2113c3b50e3e207c41e888f1206312c32c801d00ce089c4f680f91ee1077e04083b503f614242288c81013e077c42184fd02923aa48b39459293607520efc3b50e3e207c41e888f10d502064d1865903bd01fe00b80b509d60b8437284512c82478417181950e725a248ca884310821dac40a883d105a01fc5c48b2904662f1c17385dd0102179c5cd4081927e24ec38f80972d4e10bc3748bc113ae1e841a28329048e092c138808080ff5a24421883d103e1dac3728451232a0ed438f888f0bce21ac468830100fe07ec180833519324b3c0bd8e910b361c7c900915d2422090c314868113ae098c18789611872300a2f3c2790cb20134027886f13ee387c2f3866c9207245c4968b7891a31c7c1da968910861b942289195103e20f4447886b0ed62344131c91704c52346b4486059206210a131c2790e3e2de431086f905d2275c131932706b654a4302866e90d72d244ca8c8f04f2312c3108c888e7311444d18ba1169e1ce446884f5108621ac481c7d128b523464d183b310d71964633471ba6165b0c5a546739fca4d42170c0b5002e144c17044fb8d0a308a170c4eb016a005c17082950a161c7c39381fb0ce62fb46528bad16ba0ed4324930b048a2254446874f1f7e312c912869119ce338c90584fb0cce19342908149010e076a339c50b0e3e19cc5c58be316660ed4b57864910861dac44b886a8ce7142c18986c30ce65abcb41876b112e4c2c5a5891b0cb119ce0fd89a517462d4412286590a164c2c4469225112a1f4440a8649062631a4937809722de14848549351041a084c2178343197e16cc2da846f0f510b8627580170e3619cc46882e1129a1962170c75505c226cc32c42e18a16242c98592dd12060b849b7490b83f6142c44692252ae623fe0a496270cb1234646887552d522fa2468c53d0cc2142c3aa88d1112a2234912920b0d2208cc6378b591752091447f48d1ad864c2c5a14673846619ca38dc50b0e3e114437285390eaa1c6c46883b52d5e4654421876b112e2554119890a92ab112cb57876b112e210c41e881f0a160c4c985894f05d21ba41198b2716ee223e1ae888e91a31d54119899f0cb11c6e28587550e3e1c6c1da96af10861dac44b823311a2242e5978b870c9221ae4358d1691a35b0c9858b4690d71a148ea471b8eaa5aa46328bdf10d62342275c0b5002e13ac289890b0e3524b637c80650cdd242e4e586588e372fcc6578c79075e2ecc684866113964a6413c8b65061e55ec122864b19f6188468095c30f9a42ba310c6f90dd25aac4d544eb89d602d400b851383f64cda275c0170c4213ac4e7865889d731ec5fa871b0a26191cb618895102a32c41d78b67012e0f642178bb516ce32c41d78665048a13acae2966a8c4302d400b890b0c421d541198bb08c4318843aa8233138e19660fd85170cb11886330871b0eaa18845f28b53134e31ac6678649048a260c1d796c3078e225466595c50dd23332310c5430eaa198438d8c81013e5aa45f8806b18ee2d8c9858647075e025c12288952af657148ea8cf90c42356cb458d549217005c3aa8233195921ae18a8b4d0eaa2d4241fcc11061e2e0239ccbe1061e) (ReplayFast.packedGroup 6 0x19740738bf484c700dc03f8161020e01fc3ab826300fe2f6c2888b330652082c409881506e22254444894f18163014301828484c701fc130c75717c5058601b807f02c20b9c0b0803704c2098c03f8759091e01fc3ac8cc3058a0d145e387590a5a1b9438e8d05076a114c364884306ba349cb3b8b7d189634821a2c6610eb214b4372871d0b0e34145be83b508a6039c421835d1a4e59dc6908c4b178d0b16661807f19262df4187820b0c96025c40c87d5178e091412d42858c9a1b545e185d725c650242f8426384c2058401b826321de34ac3708cc718ba0f346844263998e01fc1428d2b098a14ac3708d0908a62104416849d01f6215435f80af0d9234a41ad82630e0e17d437c952884c70b24a034261806e01fc3ab803700fe14440b082610eb6341cb57876b112e4c2c66f42618eb633120b0c03700fe15bc131816104c20b148bb8c33068a4a4c14c8baa868b30cc4dc86eb0baa2d6c6708bab06465552162c161006e0d32130c16104c600dc03f86e50a5a1d5c13082c505324a24330852d0dca2eccb3a8ed101cd0b16330852d0dca30f428280e706b60d746eb42938d8a0a4a130c6e5184e32bc18282930d8a55b465e4161806e01fc0b08ced0a2232941318c3521de0b1467385bb068a4f7413043458d8631cc42e8bac858b14444dd86eb0baa098667182c516b9058613190ef006e01fc0b08c5d198e34241378151282e211c43096011795058601b807f050a15bc487826321de1b0c94483730d9612541a293dd02c21b9c1498cfd129e225441e826082c3340c0b08d1e892b136c61f86e706ba19740734373985232c466086e705250db6614944119610d16288871b112a205440f883d068a3244130c2610bea25da162c61f129d098e01b807f0ade098c1b6837322ee26e41624373806e0d34131436d80fe1b94296834d06da0dcc330849506ba125c28280e6892f01fc29689cb058912564fb82c5a0aa0b12229c5052d110f5e1ae80e686e70d344d1905500fe14b4162436d869a01fc29686e50ade1bac2b1836d0cc2199c4ba85f306b6095c051851f0de23d5c073845286db01fc2b78563069a14b44d18c6104ae319c051851f245a2d3a1a6c75700fd0d16444820b16f5098e01b807f126e0a5416242578dd6019413c866e81cf0ed4b4486c9108616448d54037a82600dc12b826305e2039c1a2875924ee2fc48f58bd717a20cbe184832e868b098c17880e723d62f54b398bf5065e49dc5ed432f8492025c325917485e32cbc3ac8b3284af00dc073826304ae0a5c18782f10eb2333c8f58c3104de09240a882ed0fde1fc440a86c724ee31ba178c29723d649dc27e429796b21d645ae4257806e039c1318257052e1d64372852d23d60bc493b819285e314b4372830f04de092414c8bb10a0a364a0c9cc19032630ea14bc03701ce49dc01b80e704c6095c18791eb05e21b8435f864f0cd60a54391836d01460b841978293139e31ec32586d123c657fc1a2834d066211b414b87a9230a56246de8c392d42106c5b44297849209bc35f830f19fa088c10982971e0a556c6ca434d8d7e131437083311aa20c3c1498c7b049209bc390836d052a35bc78a842f081e104431e8f49069a0f5c3f7877905da125c0b28ee928b229021a6ccfd1d0e084c791434584c6095c18780e723d60bc437086bf098a0db4327866b01460b8436895ff23c60cbc1498c7b049209bc3908345066211c4236834d1f225a8410d95891e4e084c67e434d8ade0c3c2c1857f1a6e3b4c789844509de04e40a28ee71cb2125411183d70ef10d167a9858306623c52197cc1d065e30fa149c50505250bc668385050689095e07382631af200ec3ac86e516c647ac59e8305231a2c9a01dd1eb04ae2d9c5bf8b410a0a00ea073c263020e039c173d13317ee33b2083c2e70eae1d6460640e784c6337c187850901ce0bc414283450eb60dcc68440e7ac4a487439390552a96094497895ef2b52483c1a6899908f6055c140810701cd14261318cdf061e14243ab87590dca14b4682819319251426284875b192e34245e586050bc514266838d2b0d2a307c64a44fd861e31cc61a8cd304de092451144f38eda3032275c5110a0a2fca247c5110a0a3412218c30d21950d166838c5b068a2dfa1b6c50f0a0a31ea170c20f05262d0404b8c1c85271144137815105c10a2664a8c0f1a0e316c5bf836d04af59cc64f419388a2141418785e3012e5a9c42188470b2e1f443d88193215e095c30d828905261a5a197c52308a2141435f84c50dc20c3c2f180972d4e210c4208847085e165c3e888550f621a040c985f504ae0a3c38342f18eae1d646748c590dca14b419742e798221d6c60740b382a21fb201dc4510a46054437087ed09ed00de131803b05ce487422087572c4a276c01b867916c20c7c19e84e9223d00deb1284410ca2290c33584f3014248741db905516c222d443f94050c7a00dc19a825125e20bc4af795a92372597454c899908f602ca162c6cb227a0b149f98e6728b235ec0e784612562254a173c03b04c60b9c33c866b0ade1bc4218848f0eae2eaa247c48f0eae31c2247c6630a4e1c741d9875716b609143258097231210bc2478beb2af63382247c64d0a8910c63ab8cd085cf19e4131803b0ade147c37882e7063e10c43ab8bf3067a123a218c56f0de2)))) (q (q (ReplayFast.packedGroup 6 0x2b9a22ed64f006e057c22e45ef861e0c1459e45eb8eb22c2c5718aeb065e2b122f3ce051bc2059c6a942ff8d320bfa2c3c5e70e06161c13545e78bce3bf40c0904e8bcf05ac0ba8f148baf054458345d58d3a532a260c42b2789037e08d802701be4f8a0b7c16f1e59117628f84b3067a02ca1bbc3770ded0a26af7847b2b510856af78568828b008496783e2828308542828511161101be42286f30fae0e7c0364037828a01bc0a0828908ba00da22fc92902b200b222ec1190df60e5622b8e2a86e70dcc815414580de0e5401b8289028a046437d801903b25ae44e8845f09810f6e5a68b7d165e2d8c5bf8b470a7a2cda1cac037051211741ed80830729125e801817921910f6e01b828907b5117614495bf006d0e5608c86fb00325a841ca43db803204541ed42898512006401b4289806e0a24269806f028a29a424b428980de0cb401b806f0abe154c2ae8497038a4ac42588e910512469422b845d24ee029c41142898a3e115c32882d910460a24534897b07363fc224bc06f0666125a2a2c50922d209aa24bc54500de125c19685768a8b01bc9678021006e51642ae915089fb1b4439191e30c46273224bc06f06664f2c2a2447789fa3c021cec47b01ae3eec1fa437186e21e320c4c5970b2a3d2c0b38188852f1c8c23b8471149a125a145cef91d1d01be0378119006d07e622b84d30c261a649d98dc106a2147a037c1f9006e0a2c999806f009e0e74247807080df01bc01b86fb29710a2e0378297006d01be0fc8037039e071419a85d7063201bc999848f09a629a2037c1f9038a00dc19a85d70632073c0378d670baa29a2037c1f9006e175c32787230e9646c422b86d100de0a2a2ebc1f9038a175a2eed0db0dfe438a291c651009e12946b38e2512f642f47f8451b8a3658ea0fcc03703f2012429181c70baa28e2291c1f9006e175c391864f0a46480c08c930f292a199c04345d7866a00dc00c831e83f300dc2a281f90a4604644bf85d5ac7e0ffa2a2c3db006d148e4b780368a2758a413545098a2614245e345138eb21d6c5e545098eae2f2227ec5830af61e32276c1671ea113ae710816282df05bc0b981851f8505be76b816f1de91316781816f02e63b9225cc035006643c224fc5e90469125e2538e8a892b06040be8ec0891f135c6b34465a1fe419c0b98f308863409c77581672029100e21884031e11114e442851e886305a40bf8ef4880705cc82343ff8df61f4a1f1c42b090a1a6ca6543db823207521ebc7272be5082e701820a879b0bd418f436d86da3f4a1cac4b9009e265a059cf3b016641ca1bdceab1d5a3bec78542e18cae4e52162cedd07fe100c7d44115ab1e046437d81148417384472581251f69011e17082c5229e0e448a04041808e01041058fa71f2a3e944f48fac86e73bb40bc8fbc86e30dc476f81671f950dc60bc81651df90db61b68ed502ce3f021b6c17902ca3bca1a6c34d21a60e3c866434d87260e3486742e187260b82178c4651b660bc208ad6b902290cf619e83db0861098e85b826320e10a5e37d8296868b57b47c583f485e342ac094812d1fbd0b861c6839522890b161c7839722850456b508997022a058a14cc04300823db214bc11926e6476a149d0711e7205b47fb428d87260e3488d428b839e15742a986fb00320af4a1988232b720f242f5837a85130b647128822850b52046fa426382ce3ce2130cf3720de059c85a425d851a3fa41458fee84af43dc88a82651f39082e02380411f31064e9fe96a081cf41d47fd816d1e7902ce0b68ff880ff120c1f184848077084c322825c806f01fc01b92bb002d00de410803700fe19e48f592770166333c618803b18dd02ce93b91eb0cf202cc3ac8bec81671d6427e829680770cbc5ac403780fe039c059852b0cf200dc01d8bf108a219e493b8bd704ae2cba01dc07f006e19e407391eb24ee20843ac82f117aa2fd41978bda806f208403f91eb00fe039c05980370c9e19e4295856f23c649dc180803b04c2098c14486610dca0a1410581931679082e219852b041611440a896a709d9082e1d78b6319f22ee4105428598ee30641498c8684c71b4493b803b0b86193c39186672b4257fc27f91e3060215bc2b1852b098a1b8435f82630eb210cc1708f5329b23d3a01dc6d12bfe13fc93b86790a5600ec14486e5050a10cc1a288c3058a0a6461d434599fe34745bb42c591862ec2142c6e50cc214ac63b83d7191900ee33c82630eb200ec1058813244a0dc422988891a05098e32791e3060249dc3ac849f18390986333864f0bfe1ba436792a10742461212bc4332d4d092e184861c8167208403f867901ce00dc125803701ce095c03f826123d61d6437084510a0a30a41b68305016509862828679198a47ac612826f060a364c1248b4c84af01fc073803704ae1d6465842578cf232b2125cbe30eb22f7a0b0d00721b605e47a840e7802e092c03fc821006e01fc0b080e717d61d5c5f640e782c200dc03f825718222f844b086e50a5a1984130810701ce1bac301806512ee1a8433740e798120d7427580e717e5098601b816104ae01fc5f08bd91822198429681071662082c409837111124fc45e78c0884af00dc03f8757006e01fc0b08263020e01fc130851104ae43bc5fa96af0ed6225c4a793dd1809095e4b2852b0a22095c60586e706ba) (ReplayFast.packedGroup 6 0xc7410281e7029e06241bf851f0ac2157c392802d0db227d4334865106da1a9c31e8087247a01fc0ea83ab05510dfe0e78915005907e61a88484829f0cb410281e7031200b418e814f2c4e147c56e837f021a158c03895ef074a58920a7c20503ce00b418b831d0db2147c0e881cf029e07e42b1866b076e3facb128427028e25ea0fcc1cf091e148c0fc8a6886ff2b747218251aa96158a102c1e7005a172c0e7832d03d709cc15e95310df24d2415541e790420fba0c5d3150059062631c86290c6240042578639005a0c5c18e86d907f60cb4281820505360a8c23484710d6e00b423484032c4e18c431c82830512526c0ea8133096a233c23d8071002e0e0c9a581890316079c28482651ef63e1c0b38ec6831306245ba82510ad207ac2c394a8831339f4700837f031115a6298867f0ad1161e09691c10262428c13285088ad308e411e8189212d07ae0f58cdf0a12025476182651e0d14c61208239047a4392128cb7504a22afc098804504720b2ca5487e11c8a07ac3ff867f06fe42fc8608b3910a50816016820504e60aaa102d627005a1b64102956f010a0754086850d8c6218a40388c390d020e84b0445038c6218e431495512d42094a1fdc631269612bc01686d90a060a7c14d850d04d2589c1fd858715ba005c8a58531026601c422285628a630754042853087f718c431c8629027e46f41fd453183aa25cc05d450d805a140c31886390c520c5c6ff4503895e18c431c8629005a0c5c2e59551039e0cb455144af8c6218e43149001095d13b60b38f2a895f12bc318934a895f18c431c86291ada00b41f7831d062e18e4547815f0efa0362201c6390412374411a43ef805a0c5c0af831d13f203642a283ef06420c9c62e83778eb6316a1b6c8b107c2147a0a7c44108920f9c2b18a6909ae217a016c14f005a18d43598029256210320a7c029029e00b439382cf814609ee3348eda829f00a40168727006e028c2b486510cd64002016c14f0d6600b4014863508190946862907902ce3d0a0a7c821029e00b490b802883e3100c85341e79e52427c0b3905c8317386c831414f86620cb4014831904f600b4393803701b2062c0a7856883175164238877d03162dc445c81f10cf60ddc2c8826b0dfe3a6c858414f805200dc016872722ce053c31488b8829f00dc18c80d90efa15144fc83270e12501410d872722ce09e43148251029e08d41b682bf04ca1bec42b860b03ce066c7e78d7f17fd053e02582cf00e204e40848371029e0ddc33f8e8884f700b42e59459006e03643be8ea700521c9c05e8b710a8a22e4ad4827b03e10dce381861285031d5c661423fa8d234e46fa81851b1d08561b9823f20350586045815c805b00b4359863500520bdc18c872702c2147c352803700020d0c4fa821482c30584b4a805882c350ac5db402d806e13b40b080292af247d43e787270be6140c3289551005a0a0417b863b25ae12bc32891a710e2182c2b244af8ad2159c22095ef095e5972281d1eb0a3d13b6276816106662494890802889fb0af4a03823489db058489d8e90895f11e425741618662058206cd4fb01b21d643ad8b2084f7162c135827b0a190f1675d8e2d11aa39040bc8eca82c300a417a83190602052439380370a420584a2c80d7266617cc9b1815d01165544328851f09663ccc1e284a9916242921e2cb0515ca2c4459b8ace84f7198c38e864d0eaa320c5b68bfd1a1a0f14abd4161806e00a417a83190e4e1594aa5851f096613b474a832d25ae09c41bb8161297620840148319096609c41bb8161006e159c254827b09a65382276c72705ea103c45844a9913a00a418c8037092a1514132832d04e20ddc27694fb064e12a428694ab02c113b6083858b0b2e3f8ca048d7c89533ccc193858b0a1912566fb84950a61129e0a88ade894b00e473044a18cea19ecaa8445d82964124806819f1ef90fbe2a2826b2c4621f47db43e38dfe1c0c88443bd89da436a1bbc7030a050a5e7b38ed902ea3f1213dc4d7028d036658e8757163d00a601b815f04f60ccc19682970aee0dec96780d908d200a400e80210ad2159c27e8288852f09ec196803706660a5c39280d92afa028c978803702be0cf469d8299aa96159206cd459259e009c06c85fe852f09ec1968333013a008496780a3006e057c78e83ed07de4bc404e85670ad217ccaf18e0d07c5098e2eb8ade82d3098c70e817f02d23bf213dc037052e0a6413d8331124a17e422e86510aca56a422096252bde37a41bb85671c52469c30543779192119c1bb427b90420a6414b803702be1c242bb831f0baa0dc469887230c9e22e42e587330ad2159c25384a5094212a469791d30fa609ec99f83bd0cfe59722eac15f0e0609ac2c88e890cfe0a2c12083971042159c245940e853300dc2f9809d0146194430e8331124a0a6439185d524350a6601b81ff023a17e4911833d1c864f2c1988299013a008c10d80a30ca2180a30ec0a30ca2027401b85f3066a0c7c39191812995186e7068a368c0b5b2c2154297806e5164302831f104253d42b4845707fe0a5c1bb46138e0241947aa816721bd182eaf783b72372182a144c2890a3d181601b88c50669180ea658001001e458470b8bb7144a50d473c9479288a17f22ffd4f50df63cbc16345f38cd219ac2b445658aca21c42b445f19bd6)) (q (ReplayFast.packedGroup 6 0xcb4155840c87df170c2e281c903960fbca818dab0ac5062e80f84270312062c6f64427884e090411d8e2e884f395411c8e3c8163109c16d86b3016210c6afb82a6816310c4033801d01f2510c16d8431084e02c442444319cce13a4352869d05b6276c3874427865a1a9434e84270e1d10a60ca90fa884f1a94315874d1cce5aa414a8679075602c42748ffd00e1106e9018c9a881b18d43598ec8845300042e0840c83cf00041a186330c460fd453790332da105de2ca8e6a828b106c6108e04821b00041c6838f1d3d02c60bb810d01621acc2e085c7028a23141998037043a0a9a0a2c177028a04340a180b10d6607fc8bc803682ef0cc4086c14502ee079c21e810d0d4a1a7433f896c83cf05140bb81e708e24ac43dd8ea083cf05dc08686a503ce19fc45b41e782ee051409f810d0d4a1a7407c801d045105de02c817703ce2be42e185c5028a02c426a8551021a0e9c3158633257a243c21684e91b7d079e33c8177028a02c426a86a50c561d347f5856282ef4e1c086c14509aa079c0a280b100020d0c319862302ee0fd408684710e761bc47378e0702fe355a086c14503ce05dc21e810d0d4a22da20bceb91d4616047034177828a079c1fd8177028a19c40f380b10c564af4238890f1f090fee000834301ae11c41fd4177821a1a9434e870f02ee0b7c01b43fb99664e320f3c1e7006e0434352869d12d9079e0a284d502ee0514058862b0ce2079c57c8aed257a0a520f3c177028a02c431592bd07f60a520bbc10d0de6105a086c145016200041a1862b0c461c2c0f392bd052a043494884712d3605dc00b8cb30de240720bbc4710c6619c400083430c4605dc57683f509663ae20bbc6a50d5619c457684711e3605da086c1450e161acc08681450c56079c95e82950162109c57c84d50ce22bb2213c1450c56079c95e8295016213541fdc5c30b8a1544338938f15da36147058da71d4a36e40b285971bce2bc46a583fa83cf051405886a50c5610c4247842708e2079c5b584291939123e0a2870b2521109e0a28431027e0eac000834308e232cc213443d88e250aa218c1450e161acc218810d821a00da218c14501621a9431584d50a29105e0588416884f51bc03843ef8d4a1ac4699414587de1a9434e87110856051416f84b0881b37b46fa8d3904aa383a0a2c6a50d3a1c440a2832d0509051600083430c561ac431182df028a02721f7c0b10d4a1a74388930d006e4c02058c4e301621034352869d0e2224cc09e94e1261a03e2058c3ef0d3a1a94058441b826204bc6f843fb833e37121f7c5b507de16641fd43ef8d4a1a74388840d027a0fbc98691b0881b00041a186b10e2d0fbe31a83ef0d6610321f7c6a50d3a0fbc1fd85990e2210ac986945287df0fbc20d81e70b320a14352869d23e50a16a4082851a7205cc6e441e783ce34e470381751b91106e0af84038ade154c05a43fb8d56138c5db43ef8d4a1ac435986ab0d3a16742d08caa85c30b8439e43ed805a019499a43e5a38a0f2615e86f904690e767ae81851d850e060af939323910dfe2ef89ae86db00b4032821985aa45645399531057a1be410c436b8a260dac3ad875714050dae503875913fd0b3e85e851e85530c2418a8ae085330b54539427b84d6274c2fb89d484a301a48b041e79f5e378c0c08d34831737bc0078001006a512c3b887c92dca08da0c4c1891be2048c6d74189824204b46da414f839e057a032d18100c90436afb82aa80cb0cc403240958dea471203fc66b1ad9019603f818b012a0434016814f08f603dc0c4804b03ce027401186a300e2019411a960c8313053c0c4802d08f603dcb1381d52796079e85e8d8a831300b418e847b01ee11c407a87250d46559c0c495252c1a25fc21e8d8b279636b20c4ce290e4a1ab43518521097a10746b280d8829f18dc316802d029e012c09990bd2cc9053e3519530821b20840868095031200b456e8250821b062414c8095831600b418e80950a3e12cc7048de502ce028c6ac4095805a0c7428f802d063a062403f829f0546062c05181e71042589c01684b315ba005c2b18cdf012a074c099814f00e254bc20783ab21490256016828303aa10c44b9841b083a010c8528ecd0cf6193423a8597204612e478b80950219079e28f81e6840b19d45c741e7951e00b42598ea7122a03620c5c02d00fe062418b831d03ce062c958872504f61c94102418b80fe035c01683170316079c0b1808b0abe0f240e78189256215844f182a3053e0c7436c82830a3e005c39291a711620e0472290a51bbe11d409f84ef16ea38dc1c185d90219079e0c5807f005a0c5c14f8189063a079c0e78e432562081413dc36d0ca20e72102c0d70ca2058cb0e86772b21079e016831d031601fc18b89e3053e06240e78e430a3e035c01681630116053c56e8562829f22c42ae965d002e3974254410d821a162c2c7850f0a221dcc644410d9bba04348568a61204d04367c685972952442a03fc07f021a1c94167410d829e01fc0c4810d2562028c01686d927960fb410283e5279607549c3802d0db2079c1b5965d0ac5081653f885e83cf158caf18a36821b053c03f93cb005a4ac405181d52c4e079c56e810d21f23d320f3c441217a043c7a6414f829e1c9403f827b014601fa0a7c07f0146027401686d90ace115c30d407f805a) (q (ReplayFast.packedGroup 6 0x13c02680011b8e3a7409080f30786133401c40f3811e02c408186ab000a2edc7af848b007e05dc29082510036000404f8d5f01e60f4c45e403f81620944027901f0096003c026803f000a000401a8dc31c763a5c75e812104760cdc2ef87850ec9023e047800500020d0c086801519660e9c09f8070821b001402c40f38162060c0c08d4500ca3572047c0050206023c52686f0811f005400280010686016409f808f128e32ca047c005002a016409f8947000a005402c80051d46023c75e8e07020602c400085c10b86051420b94391d2e03cc21983cf1aae0feca74810d1b562a0c54285f7150103ce0008337000a3a8c75e839101e60d1c3ff87fb104a1dfc21b83fd0802360cab194e91bc60b4c6ab4145800a3a8c75e8001028a0f3c0518d56828b02c413585c10b8631f42fb8c7e821b001405880650f75040e086844b0206043400a859f03ce062c31586a50ea60a540278633009210b43589357000a2934058800103120f4c11481451ab908a6a37810283cf18ac0278633009210b435886a526ae02c4128804b1b8e362474e92531d7d062e35886a526ae02c4128804f009a012c00285c31d7a38ec74b8e3506fd0436058810d0205062605885c10b8626444c685f71315040e00a8103074e1d420a7c08f002905168f087551e7d040e2548014811f02c4b654015887e001605886a50d620014034804900360134033808f002a169c9d79357277202744cd81fe802b0054081808f000a019c311814503fe4cc401b4103802a02c400286a50c561d341b5408f800a019c00d8069016200540bb808f031211c4277851d013a3dbc0a7855d29b2040a0c4c0050162023c00a81770c461a7439b80650289023e0028015011e05de0588251009e013402586a50d6217042e193571ebe0ec44d989a9135a26bc2fb947d2dc9023e00a8177000a006c047947b029d05de00280b111ae234c3ad88c6829f0054002806700d202c431a86b300ca0a1417b8a68828b270c0588251009e012c2e085c31182234c46588cd0bee152a081c049009e36ac05882510b82170c46988cb119a040c45f410d84a2496200ac51901620014027804b0d4a18ac358801526ae023c2d283b10ea626cc21d89b8820717dc440408f800a01a40588a24802b02c400280690b362892002c10d002a188c34e814f2302001409d87370a3e42f492c4005a302053c0a2810d000a005405886230d3a1cdc92c810302ee511413595f7011d05de311869d0e6e4964a3691bb011e0e6c0bb414f828a0434002801501621a9435986230d3a19fc8b0839f029e1cdc0bb9467066627c20bbc6a50d6212dc3158753052a02c413580172b020ec43aa8cda829f18cc33f80050c5602c48b0839f08461a940a286b1096e1d4c14a801506620cb4a33826b002e2bb425a414588e204360a286230d3a1cdc198810c828b053c0868001068618cc311814507ea11244c4842a829f040c92c8145016218ac31a86ab2d9613020a2c0150a3d0436311869d23021cdc0a29181002a001411f810d01621a9431586b30ea6496421582112bee46d470984ae828b04343158623270e1a02086c0b10c09040e00a83eb0a3d023e00085c1045205dc2ca8eb51aa609547134005800a15341af4005821a188c34e8737029e023c081841b028a00542388005031657dc0c4418b829e001404781030162051400a8471021a1a9431585c328da4e1c114874d052a506c901826b1562165471c414f8162005408686b3005a10c408686230d3a1cdc0a2813d011e00541674145821a188c34e8737002a04340a280b10d66053c8da95f71c26293c52b875b14a9053e04782110855051605886b30b82171c016821d0559043619895f7002a02c40328005000200d41a185c1021a0cb404784710206051420d814e831305140588001006a0d0c2e0814fa88a09ac55596df01e6165475a85fd1c4d0436afb8015016201940028001006a023c081841b203e04340f3832d0632480c56c815f029e0654007818921f6062a108c3a71339079e002808f0206407c20d93872bee00540588065000200d435286ab065a480c56c842b128e047409c800f1326062c20a84290179043604793872bee005400083430d4a1ac4359869d081a147caf78449085615944ce8a7d091d023e92c8005802a02c4b65867f22c20014911971307dd001605886230d3a001439b9161073e19fcb65810d002a18d43599437085612e417e90331cca39846ea808f050a079a047c0a327960f0c6bb8d4928e10016058867f0b825b2c00a80010686019419895f7286e2a840028aef0a3a289c5378e3304260c745274005802a02c419896cb00ca19fc2e0943708560cb40a2826b15420c042fa84ff000212e45538641129e225438c87d12afe289c10884bd04b6023c00284270e06392225ec245147d12e600a941f1bd2147a257c107149d005600a84af089a46ec0388133286512d675887031ca512be00a85a50855005600a84a98c4618ac05896cb0d01123e155831e88771d5414a4015802a10acb6a9458802b0d7c21d801508565164afb8298887b02bc559443b8b861a9435985c70875109e00085e71d3e00146a940158b6a10ac196801528661fe40a7408d879e411200ac42708560cb42da94330c6618d400a808d03a65ad405e44278a2e028a206d5f70d66) (ReplayFast.packedGroup 6 0x63c32383af0e622254446922506ca2d9c5da824518965714b36418f98f62d2c8ec836482d332c4634814d0f0d04362908d0716fe34ac64a8365029a03463c38097108e1ae43d88b4510bd02361b887030e11011e73384ff008e057c2da856d07fa148494c856f03e2043419e831f02d202340688b1d16122ba45808ae115aa06cc2e840d1867a034463c8c3d19f62fcc5b283250e6903460a680d1042a41c442188470e3221844488c59189e2cfc37f933c811b1d540468261160d0236051808c82d30cf40b48d2b164233b46848c1118ba1b842288365068e1fb20b4c31f067a148410580a3040d04362da856d07fa14842b7810d02d2063c5848ae91586092c570418f85064a640c7814d01a208543b588a503c61b749b08b9306122ca20f1cc5906122df20c7cd05187a2d9436e917b0cc62eca068c14d042a210c4208847102a1ec4430889118b230cc60d8c4f167e08942288097123a16e435e92432d4e063c0c881e503c6034407795dd087105a6290825f02d21e64130c755162e2b9c4738afe84bf0c54186895a849f09cc16141698a4205a412f814b049d097e29081690eaa2d8c67c8c3b129e0c943b392a682d305348d488910eaa306461888e7189902360b482610eaa02340a5814d1875023677b906d011a4122086c10d192e34245c0824b18b904362908221021a225444688970fa248948cc87af059e097c12d8b0b08a22c0a12fc22106ca30fc63d820f2b6609240c882ed22de03a4136820d05aa0aaa086c94f021a0ba43258c8a840f08841038c3f041e56cc77b420786ca0d1c3b58897040d088618a96d6840f09848368ef7129e0f3c64541f187fa15bc32686e929661b542ed80a30c124d24038811d040e0cf418f958904c215dc0b4802729460a349678e45087207c44138703106a358a103c0f7029e1212086c731129e1aec69140479cce06d4103810d1cce06d42da856d07fa148427f9579272a0d7c110804716122ba458c8b0115862b5404b864308a2084c8af8f0512863c8a023c1b5008d085627c8875076631c2023c001042a0bd4abc822102921c9c2da856d0cd60ff4290856f25ae0cb4722825f09fa03ecac080dd02c23a14102835b008e0bc41938bc717662eac36e84512326373a178c2f11d763ffc21c83e32342358a133c3e30c3244e212fd299192e34246928b8118222f2c1d98213012e55ec76282671e3d08562da856d24024844314892b12f649c2086ce67036a0434103c207242d082e585833715d504360868e67036a16d429084ff029255e49ca835f0442082c10a800105ea0c042da85210292082cabc81b50e4e15b419684fd01ba26fc31f825f112a1f443aa8ac1162e17c44de8ad2842b1d545608ae7162e1e54569420b96162bac19486d70f0d06d639385b50ada06d4abc91f507dd0436733810d242e06d4103c5b50ada0cb413f8dcd04f2459c27e86291256560493891fb090a1a6415f41b580021c9c2da856d0cd6193436a85db266e081c6de93ef0c79043673384ff272a0d7c2da856d0e4e55e48fa83ef021a15bc0da800105ea0c04abc81490e4e0ff429092d7065a391427e958101ba0bc40b089bf040a18fc023820b064e2e143ec8787257e2e52105cebb1ffe1d54b768438836b000417a83010b6a15b439383ef0a421b5c19684fd01ba26fc31f8731112a22343e8922506ca0b3c67e820f137a2fd2086c5b52af208845ba856d07fa15bc19a8d9d09624b5c622820b021a0f14722834d1c9a06d47409201242206dc10a897b12550fbe000866b0c9a1ba4a5986d52b1201fca81937f1d090fae18a8ac4866f0cdc36186c118090f4e1948337a11e0cdc3c343b1a40a077a1cecb3b062e056427543818d0e13ea1bfc14d1b9e184427c83b318bd0d96290814d1b9e184427c83b318d2153c639435fa6fe0c5c1c08b3a868f05346b84337829a2c0a17ec83524ad0b4e1928930859f2d745a5926f16cd0ab653c8a9f166e296214acabb14f22a5454f90d91eb62962142c27d152a14ec54f427d8a82151c545427b957629e454f8a5914ce4364ad98b3684bf4b744a78ad084b72c2c30b8aea834f096c7c781a703463dca12dcfb121b909565e4832118b5060e0cc81831ce239d4807425194c60c8c522423f8dba1b9454841b5873a3e220d9c6dd0dca2bfa0d8c1a91ce106760ce81b1036a06a40de8f78836306742b5905303623e4a0cec23f033a06cc825419d833a069c7bf423f8ad64322114c4971e8d079e350895e80df01bc948418b9eee10920c4cd6916ad040e1848102818f0f440634183833a097a0bbc5751bf5053e35388e4828b1b2c629410d83c2361a019c0330bf9040e40b86c681e70e7c47b40c7818e15ca058c38912cd023e372894880b3220c78e403f9a5e09f201cc0c91ed100561c48364801f1b2c6b94005847a3692000c0050002019c02c86a5003a012ca9880f88003053c00a80010c56188c34083a7131100060588001068617042e185c7011e01340278251001e5b9470789e5043a5142007c08f016217042e18039001e232c46985f71199003e047804d01620944000800502061aac5db8f5f091600fc01c85c30b8209ec07984cd0786012c0078177009e060c0f48065094903ce027804d003600042e18189013e143c1e98d3f1a9a177c4664039811e012c00780b104a2))))) (q (q (q (ReplayFast.packedGroup 6 0xb744d5407f885e13fc044808100fe114429c875515ce5a9c56040818eaa15048ee826d01010226a9f81b3021a02220d9d53f09fe0dfc3b5889703661b5c68b83d3169506cea9f859b062e11340899387237605ea0c9c447008d05a613c90d10df60afc160811112fd044e08980d0808f145c02341598eaa2a6a0abd5ad05a5045650c87551429042608a95c0812f0534989407f8eaa2bfa023c82100fe011cb5480970b6a13fc290854f0aa604241058a9d156e29945438a170dba0982084c52103662aea04bd6a9008e01fc2da84ff0a42025c11f822514ee2a745498a6508a249443b588a504b5025e1128aba808f011c03f809704fa16d427f852102d24a64084815714ee2a7454983b308a24944421876b0e320d0c59d8a2f14ae192c8b58aad0dd22acc17d928d0b7610620abc10916761d540a2ca9b14ea2a4452a82071eb5042654a8abb14f22a7c55c86bb211e2cec87a4097812e16d2057c285015e286204bc04708f2119c23d807f09fe148408485570aa600040ab8149028a05649a286f9012e0c0415581e5153a2a4c543843d156d025e04b9211069601c20acc317032505160ac8f9f0e4e051417a832d0002081438a42ab855a2aea084c0010211088631486310d01064e0ab83cb012e064c110407f904201fc2da428b861a0c5459e4221869e087203fc221008e01fc14542a995d62c845858b1f0d760d1c3c3408995d62c845858b0301122c7a03fc00104420a34023846708f24db400087270ada09e48b3934527de18a458a807f2cb90886000828d02be0426023847908ce4db4084418b80020812084d1f5044215b4abc897903161ba4084428d8ade154c0ef428b8ade11ec05185771d120dc418f839305060dc416a827305561c246d18373107209041454109800219ac326835500fe01c411a8e8505b2042415e427d8002011c23c846727e5062e8fa92af25ae062a0b4c00108ce11e49b64081829a1d5413e83db0c9202040b48c6484fb2ec45c38b37173109b618984f284430e641be86e9014d034618b890c808f208402385b4815f09f450785391421011e02384ff1cce02bc2a9854f01a22aec53b8221150d0986ad684cb1241088650b8a9d0a4228bc3258081148d034629082210a4206d40688755153628545428a2d148a020633083270101034653c8a890bca29245578a310cca09141e3835f14b102be0238e6701a229dc54e83b3015d096e42c8a46815f13fc54e85211526114427a876b114a210c55b929904b6155c5438a2f015e2acc3748aad1896291a12dcabb047e148450b9361148d034627f80471cce0344112c521044a155c12d8755047e2a6c12fca91150a1144128919484b72ae453c8a9f152a299c35d908f061628c2112c521044306cc105c755153628545319019145906d63248647144106ce50c8ab914f22a7c5338a3102a61aec185878681a313fc0238e670a424a640688557036a0894105822114e206ca112c6d926fe0c5c1ce931b2392116431486310c7612143408da10681088632686d5266e5624a02814903cb1d5453a8a9b166e29520dacab914f22a7c54a8a8914620ecc9378843015e2ad417d86e918962aba068c0471cce148427f81b506be0794068820b8eaa081e516831114a9079653881e5036706cc44692250eaa29d454d926f152107c65258a1f060e28720a2d31919320cd404b92cf028a22d20f2ca79153e2abc4738a948367253c39886c314a1034653c8a9f155e2a5451886c111d2423a023c56f0762011a04bd3fd08bd011e0238e6709fe16d42a7809701a204340d98ac305520c3c1af8ad483670c543aa8ac0821b0fac59040d1a532148408680d083231d545738b0715922b7c32382ee821b043457a8ac315d22b2c1d7864b0cc22c241778ae106be179456a957b163104363aa8ac115ce2bcc3248661075e2c1c56482ef15be0d7c2f28ad32af62c5a068d29915ee2c8458f8b0b15d61aec1da86470e622254446922504b61a4456691d51589025e2da92990a9e1484086809708ae06440d986dd01a207945b28c790c960ebc0f841e5829a18443b588a512424d845948b93061e0d7c5c441b380022df40f1830f0e4e156460641918eaa0004189830d062a2d8c5a68b3d09e6053430889090ed62c9c36d961281a332bc0d98c66812f148406881910dba025c63c8c67029a18443b588a526c22e6a04bc52103ca0ebc04b8b650c9607c65d9824526c2228c62595c519f61ba468040978cc214840a686112222210c3b587d1114a4d845948b93012e47742f28b89137a2f020f2ccaf036705341d984f90ed622949b08ba0832300046828b7d1926330c0a68611012e210c42387d110c2224462c87270ab2179460689bd1a41034629087550002115c0688c7718ca2d1c0a691a90c2222443b58c19112e345c35c936c81a3191c0b48661075e0344193818f16c609140c88d170d061a146214191912a22348ea889b0d164d820c7c14d0f0e1a1c341919481a32ec4593814d01a218420b4c647169a32b45cf814d0766198c12283810f0d04362da810d2532153c1948169198e325c6848b81075e192c1b296c5108620bc5e595c91a5105a600086d908ae4db4110410da532153c0868169192e34245c08365029a025c42188470fa21ec40c880e910be1b6436a8455182105a629086bb02d2) (ReplayFast.packedGroup 6 0x2814572421394260c544a7930b161a2b3c303895905be54dc23a871481431cfc1a080a1265a159a050c3410dde084c17182230d9a32a498680a105e10b8eab6834084470d048db93aa84270d04109956d0445084e56782e305de0c7c1a08abd1622284c18481f3161a084c8768e19068e2b9439f84212be90d1e3a18d6a86830bbc39f80d885df49dc55e8ae50c96284c1848b0505de2b1a01dc5b9048a1c643e8874f22d600ec57883430fb50cde00b8a12853b0a7413e4027804e086a194c16b28210c6e34c847e86270e4c9dd42fb98c6283454f853f15110bde3138c56859b1244082417582424dea0aac07702ea055214ac3a912fd0a361f4939485171044971427b81ae4d8a130c339272d097e2998570808f011c2db423f85b6012c0268afa82270cf4089423382a614fc1da96ac842b003c2d7420b80964a5a0c1c18303bd07de636820b18e207dc1058c7118da1d6c69e8c6e841f09bc1249368841731b433c8c6f041629ac33c8911005a487a105c75918e507de3ab8c7283e30c841938a66828b20845248145147e1d5c3ac8a470cf229120a2ca3d03e20bec4108a491416208452481f103ee28ec51a814525d23e8c4398a1a83ef4a2c4318a4883e307c440d8a4883e34ba41198a3281cb048c07282cc83c731643ac8c5c83670b541f241b1866634ba0c9c193006e072410c41a78516078a0c9c193033300dc20186df0519064e01b8191a62e0fb20c7c23f152a1b8455c4183806e0c6c05a41699bb646c44a941598d361ab424141578a2e0edc335921d27fe54b427281fd09bd05160a881531411044e0f89008821f136426e8070821b56cc5338347187d04262cc800e81f71f7400740af8d420afa047c1990362060a044c679158102068bf8ab480ff16ec32f8776801f1464007406f829a129a007c0470b36487c007806f153a01fc2b7888503bd01fe03f806f001e011c2cd8b09088e32bc4a58bb280ff01bc0078d0880df023c023800f010201fc2cd806f02b101fe03f8081808e0204087808e8103011c047800f0102166c03780ae8103023c023800f0b3613fc03780fb01021d540378447195a2c1c2a4808918760c9499040818896341c63d8b0b0d76191c0408c3f061a1cc4446919913ce2ed2040c4471962112c63d83af0c8e10bc0408bf52d86225440a820f07b103ee226816902bd02960d387031ed5023e0868047001e15bc04781df015d023e2cd84470896113486880a5011e1e6405e819c811f023c0af40a58cfe0292057c159153d0296683953f2219023e8fa89570cee19f4187833480ff003c54f4019865a0bda007c07f001e2aec02384ff0a2e11342238a87003227ac55b86dd011e114c50b408f84c205a45324019888e2a1c330853d089a29dc1d9871f0b3610bc27f8a9308a21b94b4491951086210440f882d1306102455b80a50032285c0ee80fb093a1c0c5178a470c9647548688e508033055c19382fb14c9003e28b80470b3600640478109003201fc02384ff001e111c3aa8983047e097a007c42f14f22a54533844d088e29ec14a926f10861dac40a889707aa0d0c0078ab90d76042c518400f80e222d407b800e811f006403f80470b3613fc04780af089a111c4f58c63041502be0af8a1914ce054c226844713d62a2455c853f036609ea047c56f015e111c3aa8983142a2a445428a630cc2023a057c0af02be10bc53c829514322a54533864702a6114460b9053211a457c421812f018a20540fb96870f7220d40d984ce803301fc023859b022600640c78447130629ec3aa93370289063e53c8a95089a111c4c18a7b15721aec8478301066a01b4afd411380fe011c2268169088e10bc53d811313061d548ee8144822729e450c8a89152a305c421881f260a0bea03fc517008e15bc089818f032201fc023859b09fe064c22686fb2452044403841938622057c22391e1042a1dac452844d130643440c98c59163a33a46178cc2862305340a88ae0832742343819068831f011c2b7811300fe064462e8047085e13fc5908193198e05440c7400180021282187c00107ad0c1e00088d885fb0004b0a42f180021aba174c00129dd0b760008d9885a7000454742cf800227ba161c0010ab10ab600093988027000400942ab800226fa154c0012aa109f6000940c810f0004043426d8002552a12dc0012995089600088b0840f00049d14205800235b20f2c0010c79069600086b6832301fc023842f034a0644223844d03ca2bd4102845102d22c02102c53d15d25a9c56141e5808e11342cd898302d2150421790d103ca19fc88641e5992633a468e8b7c834b020401b419180fe011c21784ff164205342238cc7031f1844421881f260a2f2a03fc517008e15bc03f811383be043e01b89ab012f043c07b82dd1acd01fe023859b085e13fc03f815f021a064c08980970eaa2b7c1868190812f05343aa854120a6025c60c860d184a191c27c86611086205440f83d9081205fc0d2818e8227044c22b80470b361bec91484b702220e6c03841b3a11a1bfc381909520d20b7445641138326043403f953f02262b8c18682a88227011c2cd807f02be0d1c0c9953f211a414c097810d085e15bc27f837f1086205422690d120d21c0c64a875d07aa0bf4454410d9306011a03fc0470326260c03f8089889a05a2040c44d0226)) (q (ReplayFast.packedGroup 6 0x64108420b80321432100c0191871026e00c809a83ff006485e41f7803243420f2c0191305075e00c8cba836300644a3400d803200320c9c01913b5064600c89c482b700644d5414180322672075c019115902ae00c920e80ff00644c440718032261a034c0190771019e00c845a809f00648dd404d803201c2025c0191169012669e8065243d0076154815c803715bca1f84f9076607da00cc0eb0032138c11f80198322056c02480eb00fe006c2ce85a1009a007400c804f00960c9c3aa89b300ce44d489684932071019e00c804d0eaa1ca44344049809a01a400c401b809a06440758019009e012425f8067003601a63aa893880cf06440ad401b80360b7c0a0404d803a019c0c880eb1042013c0248069128a26ec479804d097e2694055832f2b1627ea026c82100fe06c44a280eb00320134024859d03260cc412b83151235064e0d888210032142c4e7401d832203ac03f8821003206c400e801b0092012c0ad819303ae16740ae89cf0a16335a0ebc20b01d5064e0c8815b01d60064027801b00921d5449c8193097e0b7c4cf419380fe064400c8755066e03ac394804f0092153c2ce85a310d21ef44cf419181d607ec03f40eb80322084394836b0362019c03f81ff049e00da03fc0eb0362006c00e807f02ba00dc033806914d20c5c0c8958e81d701fc0d8801b003a057400c87290ade03aa0a0c755133d03ae0cc820b03bd01fe0d88049009601fc01b81d7049e06641b6407f80fe208400c80670092012c034877d028101fe03f958b10420064033804f009201a40758301064a23cc47688e302b61b8c12788e1047e237c26a8c2d0eae08040148521097d03ae410801901d6056c0c9897d0eaa26120c9c1b10092012c186845c82b7208400c806700d205061a088f281d706c4033801d00d2093c07c93830aed00a600b803a803f19a40f24019805247ac41081b1003e012c00c81b3006d006607589ff140e1b7401489410cc6245c393804f009a007c02588f1064e562c13c82c71a5e27dc34c86fb05aa26e44b0821b154a228c38c883d2c0e27b4a9185f50bc20dac16b8447120a0062075c02900ff013443b4029805219e44a08917049e01fa014c029122e007400d8163005203ac0d89627115e07ec032819281d725040d8801b13020c24126801d0092056c478814b06420f743f787d101d6265490e89a301563dfa075d0af036101fe0d8801b13020c2400e831f006e056c478814b064241aa014c1b100ce007400d801f00921c8c327967d01f200dc0ad809d04a62084ac5834701d6238c491898509b601fc4b5854901561fa495d802880ff1c7412281b1243a19ac4b481e50c960eb403f89710ed605340a040eb836200dc18480eb1272247c46f8945126a09bc36e87590cb650c4497917b124e1484223901281d706c4184803701d6259447081530cc61b74888895081d706c4184803701d6280c47789f30cc61b8c88889c681d706c4184803700ce01a41a588f301d61d6401d434b836200dc033804900964aec0ff836d0f0503ae02780490dba30b429084bf01d50d1e0d8803711f22374480891311fa246c18286630dba444448343418eaa23ba19bc939064e23ba16bc2d71345093e377824e865f013c024835285fb14dc228849a849f0134025824e85af0d744fb424f85ae093a0d8c01d00360bf40d881630092012c3be962711550bf617e91eb11ad082e268820a85fb208446d82fd1042236cb548fd0864b0124025877c85fb1d5446940a7a7664bfc24084b70daa029a162c2c51f650bbe6b081d885c7115c23684ba85bf0ff405c88fa837f52b40d2415382a630340df82df0f6609aa16fc2ef05be057c5f88bd115a629540a5856f0a5200b41778ad305be2f4483e8321170d054e5f8872902a609ac410810682a7054c1778ad282a70bf46078b870cc60c9416f8bd102a615043f9832f0d1e0b8a197c54102a61d24888889f0e5e4a5217ec2fd10c62fa2192c2df0ed22f4217ec2fd1042303c16f8bd1170e0c8c4b1815114a90bf63948821020e09ac60786e50a72114416f8bd10a0e1cbc395872d17ae055c5c38bdf064621641da88a3113e5964349887a85df00dc52a42e3a396295216fca5505be00b491042dfa3d6303452a803705be3adc5c38ad30aaa2f7c055886317d2469c603835d0cba102c5f842dfa3d6303452a803715a6303c5f8814d0a82142c16f888d170e0b8c44f91f723ae18445eb815717bd0b8e8f58c0d14aa00dc56993610d06345c59742df806e2b4c2a0814d245e2762084c59d02110b6661d8d07160e45ec5b142cf865e2b02155c32506422e72111d1eb144e088c5468017152e114493b8a6f104222cc554833714be0aacb3e8a4e8557092419283030911088e3918679104209ac55486dd0da2115c51391eb14be088c35482c3149e0c0c15582ad05b218bc29083948557208422b82ab1166149408c8b0f07fd0aae8f58a5f0cf2289c391882115520b0c527830304d61b74317422388ae1bec0d24213861e0bf20f9c7230c9e0aaa0a0c54123ad0286abb894e807700ec4108b1280771cfc01d80d9014247ac56d403b8cf22c4450981410d962b1c3318abd14260c540508adb11d6084c44a81f3161a00ec5678317059d00ee122864914260c541e38ae500762c120f9ca1312b207cc9ee8343041a) (q (ReplayFast.packedGroup 6 0x16f42dd8039100a1ff440387c910121e6c11682310476099473b8d751b7e0e7cb888e5f1ba60d8442583fd28d6350a022c0051c62001c73485bf0b7638fc11c822d0f8a1ffc03080451cb5018671f80051c6208e42df85bb045a1f140038e690f96219c02e8e7700c2365c99c87bf00d6350470a406b8b7e16e4147821680c3001c7348e3f0b7e16ec0028e31047208b43e5886700ba39dc69680d50266017c72d80f9074a29cc14e85d30dde513202fc5bf0b760014718822d0f8a1ffc0038e69008b16f42dc8c00800b001c7348d2d0b7a16ec2dc82b305720aec71f8005026609f472d838f069220143fe87ff109a20243db805d1cee0114a5681a508ae11a417480f31cda065472f8363091a39cc53694b103a637cc6e98d75018222ea022c2b3000a04cc06a8a7301f100161598e3f05760ae40038e691b2e4ce402287e110ca001472d805d1cee558442d8e1480bb16ec2dc870504820e5c2fd4005800e0acc15c8d971c7e39a42de85b9071e0d2440288070f821e6c002912f1c2901166cb8e3f1cd234b42de85b90f261efc3ff80051c2a087c36a81a5008a300472d40458daa38fc734835708ce174c73694151cee1c4c382806a807316f42dc8348801706c4731400780ba365c69685bf0b7601146f9800708e611b423182ad1cda38fc99c8e5702fa0184688828f1c2a002c116812b1c62558473b400b82fa1f143e187930f6a4edc6e994bb1ce606a404c4007808a37cc02e8d97027234b42df85bb0b72396c003805f05660ab40058e3108de39b40be8039045a1f143c987ff1dde214c06593c91cbd017e72d800700be01146f9805d1b2e38fc03080ad0d321a8436a846f1cda05f415f821f1cfe3852056ce5b000e018402e8d2d0b7e16ec24381290272014c2de85b90f8a1f0c3ff87df10a6391c1a482d11cbe398c1c886fd0956169471b8e7680c334b411c8241047a38c473b8e1505720aec0df400780be01146f9813900a616f42dc80e109461184ac98e6d032a00dc003806106921ffc0d887b71d66398a003c4a301c2564c005805f006e118435386b50d3e01146f9805d1b2e00c402985bd0b7202b41a487ff100e1e6c9db8eef1ba6001c0e6876f018235d2056c391070a39dc72f833f0bd20afa005c05f006e06540228df300ba365c09c85bf0b7a16ec2dc82b31cae38c401c822d0f8a1f1c3c987ff0f124edc77783491ba6002c02d81cd015a35d201cc0530b7a16e403083490ffe06c43db80391cc5017e0228df300ba365c0298d2d0b7e16f42dd85b905061b6499c82b3055a38c42308e6d02fa03c43c887970f86200c11680610691011602e8d970272014c696805f0db24b1c99c82730586539415982b7055a0b5c6bd8e631c62081c23081c71ba6011408f8e5b1cda35d40678171071a030ca43405f823a049c02e8d970256396c02f87fd100e1e6c09788091ba604946bd412f80a6033c076803702e217e42d38e6c825734b42df85bb08e6118c1568e3f048204a61168e3105720aec0d2412780ba365c02987c50f961e4c3ff881100be396c2368e6d001a39dc0928d7b1ba6033caaf41258b7a16ec24584ab1cbe0e2c1b1411f847604760068e7680bf04e42de85b90692391c42983830722398c72f8e770b5612ac0c993ae80bb017c02e8e3f027234b411c811c80bf516409c8d2d0b7e16ec02f87c3045a047671882bb060d017e02e82831c7e014cb84405d9a5a0172029cd2d00a637cc093812f025a04846cb8e691c7e36dc02ec2b1056e004a02bc1c10ebd015623a8e5a80a701742df85bb0b72014c734812b024a04c46cb8db71c7e0acc718822d0f8a1efca2c82830542017a029c05500a601742df85bd0b76015c6db811f0246365c71f811d1c6208b43e287bf02520d0215acd752796350a094c5bf0b725a544288128823b015c6db81231c7e047c6cb811d1a5a0ad418343419ba6034c3b081c180e601dc04e8d4282530a0c02fc2171c29015e02b805d0b7e16ec02f81950382071c6e98e571aea01e40948e31045a1dec0564129823a34b415982bb1c7e04a41838d9680bf0154029805d0b7e16f42dd83411aea017c06580dd01aa374c6cb807902521d8471f87c5056608b4718405f80be017408e8d2d0b7e16f42dd93f72792471c2458e5f06c6203c3e4822d068d0d0602f805d023a34b42de85bb1b524fdc9e491c70916397c1b1880f0f920d041a3ce3105660ae471f80130252365a1a0c5bf0b7608b2111c22310422aa2111c73f04462aa4a0d824d04d50cde25686ef26e10cbe278816b152d07960c39526808f0cbc19b8a930eaa2a443ab8a8d03ae138c0f28046866f19e454892bb098d0cbe4108a94864f16a40074325998a1d6c663431594ce00dc08642058ec6521208bc64f0cf21c8c335844724e2045c10296a30c1d0c360a691d685bf1a8434c82c085b71a7c34c8369096d0b5e13986d92b020ba415b91b4858f03ec2db425785aa583415e86fb2b0100f60268667089a00f2129c82114f1093e09092350209093616d86ef2502064c16d86ef1ad1045609c81b0821304540848a16822b208450c92bb007619e4844410990422864084875700750426b5488210229006600c8108847f00643ee421580320852023c019008d086e00c87e483e700640f9410f8032043a007c019001d03ee00c80fa8423) (ReplayFast.packedGroup 6 0x1f404cc16b01275404736407d807237cc0028db7032e398c06481ec80d7059c8e640398016396c022803880c700146db804300a616fc0b880d3006216f410280791aea03b43c8880900e616ec297939b032a39cc05c951500c30ff41b38e5e808b398c0058e5b000a36dc0228df300d6018406680fd00fa365a030c4c3008a37cc03580931cc60e4c0028db7008616fc2de80630132374c0568d75018616440308831106e1d7c40680a900ea10d46a183c3272902b60228df300d60264b918dd2813300146db81ad1cad01f603e847b1cd901f62c2813b0726014c03e84c8812706540058e5b000a36dc018802f1b2e350c23d93cb1aea06ac6e99695272a20a40c8406380d600146db80631aea06dc72b406b9cc6002c72d806b1b2e11ec0228df31cc601ac6cb813b0726002c72d80051b6e014c6968e6d0b0a024c0698dd32d2a11ac03e84c90916124c72f8dd1237101f61c9800b1cb600146db88311012019c03e4063800a36dc24880631ce5024e7318e6d0b0a01ac6cb8393000a36dc93280451be604ec0058e5b000a36dc249807d9c4a397a038c0c30016396c0028db70086014c2df85bd0ec202443cf83fd0802040472f848b25c501ae0058e5b000a36dc0218031019a01c4739807d0916124c0318e5f1aea4b8c06183fd012201d403c806b1a8502462df85bd259101fe0058e5b00e601d4a808d4280fb01c473980051b6e033401883930016396c02185bf0b7a16ec43c83f90f3e1e9c72f8761107601cc03085851cda54046a1807500ee35d4a508dd280e300146db80cd072612442bc9264808b398c1c980c90b2601146cb84c300ba01c424580051b6e03340f094991cda003c0144071800a36dc43c87a700a620ec2644045800a36dc02b804480c7002c72d80051b6e122c24994971cbd011673181e10986018c10a80630b2603241c9800b1cb600146db847b1cda011424584931cbe525c9718d7507fa155c03e878f246e20ac3da843511760f44038407d800a36dca6194f300e3374c78d8d42808b014c02240678b7a16ec249836280c7164c01d800b1cb611ec736847d0b76088c00b816b006e06046e980f51a8656ec170882f19e1002e2de85b90016018c6008e6880c7019c73183a700c601fc6f9406380ce398c0318035800a00d46db406380c6365c0338e6300be00144008db680cf002c2de85b91c8d018e00585bd0b72018c4e08e7680c7002c2de85b9069204fc1c680eb1cc500d60cb819f0346374c6ba95651ce5002e01a83911cee0e34731838f1cd2002c6f988070f3600146db805301d604fc0338d96806b00146db80351cd2018c6cb813f001637cc02e87fd0f3a20242de85bb0362398c0388d7513a2397c47a83611ce60ff4ab181751ba501c601a8e6900c6365c09f87fd101202642de85bb00e1018e0058df30ffa1e74031407188020d82033c05f2739018e02e8005291636da02ec0051b6e015e0d08e56806b002c6f988070f3600146db8053098600d46cb80cd01de3bbc9c4828300be05f46a180371cc639b49e58593001e35d40cf803a806b16ec0028db70ffa202403e8e5f006a201c0058df300ae374c402884d0086014c033813d1c7e017473b807100c608f411c8e151c62080c24f407d8926263a038c0c52562350a033c0350ffa002c6f980571ba61ffc419834300e2350c048807d098636eca9e806727f2533a048c07d01ae130c6f9805328f6003c7318593012206549b24071806a1ff40058df300ae374c26187fb0efe1ffc41987b7000a36dc02980711cda003c0498e73034615f404840938016130c00780051b6e014c01a8df30ffa015c6e987ff106609ec6ba819f0b2a0246264848b005101c606284c3068613fc2c4818129b654f40f78073032a46b202bc79d000a36dc02185bf0b7a21b4069888b09261d7c7398e5f00e601e46ba841d0175002e40287c9001616ec1c7838d07220e147348e631cee397c0a1829527da38c411b8e148017201c3cd87ff104a1ff44048035000a36dc02185bf0b7a16ec0058d97019a549c74c875f050601cc01b80571ba601c46a18075012602446ba926907fa0d8472f94a1109e39cc73184350ade15e42fc8e6880e3002c403879b000a36dc6cb95270b7a00d43fe80430b7e03343af805700d74ac46e940579b2e05b403c82b4801700d409d80711cd211c473680571ba64ac46a180ad0ffa00146db806b038639cc6ba80c7001502b646284e10435015e3fe80051b6e010c2df85bd01a6015a038c0350ffe20cc3fe80051b6e014c0568e7300d623142b784c924ae124c37f87031cbe39dc71f839f00e102b63ff8833000a36dc02984910af61322035c0051b6e010c2df85bd038a072c6e98d7501a601aa04cc9d11cbd01ae03c875e80c3014c264405f82f205940be8d431ba6554c7364045a816132201cce69074601fa003c4751b2d00160028e31008a04dc01c8e5b000e08ec0558e76800f011409b80071cd2017c1c983971cc603ac73b405f8b7e16ec0028e31045a16e402287cb10ce00e472d8137000e39a40558e770dfe17ea01cc0451cae04dc0028e31000e39a42df85bd0b7616e41c780391b2e035402f823b1cee0d2440287fd0f92202411882651aea36fc1cf8e5f06c612342458e7303a6046a01cc0071cd20e3c0228e57026e001471880530b7e)))) (q (q (ReplayFast.packedGroup 6 0xb4411c800909da0a42012c0150022004ca2c8037009200941bd4031802a0044009945900a6034c01b804901fe1e943f3812306f6015411e82d1004b1bf43818031077a0bc434c86f50dfa0b24012940509f900c601b869b0e4e1c940124013802a0dec00882830db20a8c14f82690026012402a823d008a014cac082d300721c940184055a13a059c79240539dd6059c81340499d4e066c70482d280631b6459d802580620432009c011002a0dec14f86d9002600942a9806500731bb494740258022005400981d3032a0dec14f82690506060c2b780650dfa00947668597204e034c0724025882a01242b1401386f60a6c6ed81d9023204cc0c1856f213605dc2c183371c12004a00ac0150396071c0128747006a00dc1418195066200e4069891901fe03943d287030fee0cac1728f63001a448a01cc0391dd5011606981231bf203fa012cf5702e60cc48934015802200540128034807305cc818403586620ccc2324025804a231401a810d0aaa02f201ac747059204ec8e1860105be00c40d6814d02962cb461d85a10e0640fa018c2630eaa00c4aff8310806357fc584402582762cec07c8021016d005600888c5045e516416988632d52134459d82d51d5e043472787030e8e1d043a2806f05b100462e58011066202cc7b281731dc100467e68eff030a02cc19885ca8017071c169400788ae029a002c00b1cb6001c0228d9700aa39a40188011002a00d46f980251cda00146a1828d00c6374a002c0551cd201146cb80251cda001c02f8031000a36dc06680390086014c2df85bd0b76061c0f282050f2201cc03a88091aea213c03080b8804b001c00880051b6e01146cb80cd0072002c72d83a10086014c69685bf0b7a0f9c227866b00ae0094010807306b21d7c326879101da3a64154825b05064e0202bc0070016396c1d0801107ce113c1fe805f00aa39a401880051b6e01146cb80cd0072010c2df85bd0b7654046a180571cbe0d9c405876100fe02dc6ba4057800e104402d8e72802301547348031000a36dc0228d97019a00e4003800b1cb6010c2df85bd002208ac3cf876100ae01cc02e40118ade017c02a8e690062001c0028db700a600d46f985a31ce606e40d78d751ba60044041884f1cbd015e02a80051b6e01146cb80070f26015a02fc0551cd200c40028db7008a365c0668039000e002c72d80430b7e16f40ca822b0f3e1e4c3b08073002a539c6a1805783ca0c9c73640158b7a16fc0028db7008a365c066803900860154734803104561e7c3b080730016396c00385bb00ae0ff400a8e5f082239cc02d805da9ce350a02bc0051b6e01146cb87930016396c00383a10f16350c0f28e6d07ce113a02ac067008a365c00380571be6017c02a8d43018a01ac02e8e5f000a36dc029856f0b3e07bc73987b509323ee2033c0451b2e001c02b8df300be019c0058e5b29b20f9c736858f0445015e03380571aea017472f80551a86002c72d8007000a36dc029957524d202f41f38dd3039639b40aa8e7280d7019c02b8d75032a02f2033c00700ae35d402e8e5f000a36dc0228d970b7a16ec1fe84151ce612641b388110f4e21e40dd8e5680af16f42df80051b6e01146cb80cd0072010c02a8d4300ea1d843cf948b000e00146db8039008a365c06680551a86017472f80571ce6167c0ca80350bf237ca02bc0bf080a015a02ec0551a8600146db80451b2e033401c80070016396c02185bf0b7a0ce4a6b8e7300b60de4245805d1aea01d40dc923a80bb019c0058e5b067201546a1800729ae39cc02d8379091611b473680051b6e4c7c1e1805d032a06bc9608dd280cf01546a180070016396c19c94d71ce6016c69680bf263e35d41ef949b044901760228d97030e00146db805310f237643cf893d1b3637cca8292691ba5015e021805680b700146db80451b2e033401c800700860ff42098d75017e015e03a81b901210156003800b1b3e396a022c00b1cb611d47348031000e002c72d80051b6e11ec73680451a8601546f980350b1203140c0824e80ab002c72d8007074204ec02640458016396c23d8e6d0062001c1d080051b6e0fa49ca8dd3008a37cc09d93828063122c01840458b120ca402d8db080230e2400880668063001c0058e5b000a00c46db4039800e002c72d802f1b3e350a018c491092639cc1458e5e800f002c72d80451cd200e401880068073398c01c8df3019200146db80571a8601740358e730b0201546cb80cd02f24742035c05d00ae350c038806b007237cc0228e6903a201dc2cc8e6d0302042203bc07100d6074402e80391be6398c2cb803a80bb00e402e8df280af00e46f980051b6e015c73180391be601ac0058e5b0ab639b42c680451cd211d46cb80051b6e0334064949880e301546cb807700e239b203bc0451cd2002c2368e5a80e300146db80cd007237cc6ba819f1cc603242c6949880ab0114734800b00a901ae01c8df31cc600146db8dd301a6065c0358d7500f201c2035c0391be600146db8dd3032e398c064800b1cb601ac03980771a8601ec03e84ff0b1a0ca424580931cbe525c73985b3065d024e73180391be6014c75987b5101216f42dd838706c20ff4a35407d8016024c72d407b8016026472d406b807237cc0028db7032e034c0058e5b0086014c2df85bd0ec21edc0358d4300f6) (q (ReplayFast.packedGroup 6 0xa8c099960900be173c02681ff04860e0c222839b008200ccb3e800d049a0064143867f085e003c27f854519be00bc015832305860b9c295910d007e4d1c64a4065801a0a1c00b83cd044900060ca806512f24b5c9588063001a093400c815f2af247ac91c851f0ca23b3c12f806702f60cb417a84fd01ba057403482a9000208949d8910d050e09aa033c6512af225e406b847b272601a411283f480cb00341268019033a018c0ca800d049a006405b80bd0046008404281f30a3e372c1364063801a03ea030c31902bd006600c83ec807f1eb43d587b1102a1f448cc8899007e0bb43448cdf215e345c649403f983230948c88b3c80672dd4133803f00661eac8cc82eb005d00ce62a818d03d2462c88190e70066442202fc2871f76089202ec317049a019400695fb01ba058a02dc06508ed015e81e802f0a8a0194190919701b1012e0eb82c7089a012a02ac05524ee2a7202ac821153e1d5c3aa82232d522a6a029c23f001a0b1a024c41f237e4ca2021c04314ae20840248a5880874aec02140498eaa09340a940438446208452c87570eb2010c52b40458eb24aec11140438cf2054a01fd1ed0a62442201cc303041d00d626b8096804b16941934017801a0cd2009c1d50efa0422008c65107e10036199800d004a1bbc0c4938a801b004c410800d002e00441988333006a448490b8279032a04d46bd92df057e0134b1f9602801b0cc4b278017002200e400688210a8900e6410803581b200dc018d03d044500ae19287590501003641083310022005c0ca8333001a041c66f802f064200c401585670df6363446280448063065429a852925ee1d6c684400d84d644dcb11832121fa1c043819119001a444a017c1e30eae0dda015c3210606445a00bc33300220cc499c88c504e6476c00b80430276013414c820d00721b64b3e802f0432337c28482e7124a0914018821d236e00ac011803f006a1d5c3ad8fc72d8a2ae469182590a22028201accdf048a01243ac8035156d01266958d252d8a34a435e86450bee49ec2e640358eb214b40d38c590646445a017c333005e04ec01a804c8087487c0e4809480730ccc01c813b01a100e636c833106664ff49758275054e082c10e40358326139c38a403184020d54b0440138da2004a017c33106663c8400690e8804f2b7c33c8ae0804b079c35086a9001a1c3a009c331243500460fd833300221a7c35686b50d4e115c16e82c08023086c270801300920cc4a5e802f00220ccc018802500322cd424082df06a235ec0134025843613840098049066252f401296a9005e00440fe81fb0666057c0ad833d0b5a145c051803502dd00c601c821b09c2004c02496a9005e07ec37d80430902006428b84b702be0dbc11a8023013e00c2021c6fb043613840098049066252f4017801103fa07ec7128351096e00640af8027867a028c01340398436138402481fd03f60ccc15e8039008638941a88053166a006402a86fb096d01560fd802f02be00640098049066252f401296a900220ccc9fb8021013e05bc19e803480a7115c0a74043890a217c0a7401380220ccc02180131b19010e012802f028a07ec08481f100920cc419980450085012600881fd0666516407c82df1c860af406d93d88087009419894bd2d520044021404584ba28aa012c1fd03f60ccc0124043aa9e054a012c6f5004900e634c80ae805f0cc4900862904f20be49fe81fd03f60ccc01e802f2c060afa018c331002207ec41080190b4e0ccc0b780350226486c350869f234a07f402687d301be0b6c08b82bf046a008c1048030806b039c79a82930e8e1c0c12a8b1e80630cc4199816f0022044c005872322fa0f040c58701098900be96f83c8804f0a5c059402590c6469c06f8e7a802700440fd83330df61be49a482bd004e4fda008c3330662004400986d903fa07ec14c825712fe4d2410184e10df206cc16995810d5a4b841b78019096d0056131806f029630ea009c6d9236a1ad43c085a70909004610d801106620d5414c81fb236e095a008c33106660a9413b83550435002e2f7815280132b8c58d8ac507ee2b5a001d3cb002600248288011000600dc1bd829f20ce04b41519059047a3bfc0628283032a0b2c3f187b903ea15bc005909103a64f4c032400b8ade41446f285210afa16040ec908b210e04cc19b82f08013000c01b80110276072c00990911bca002c01a901500121264248908313a2422a004d01502460b241418195020a0af4a9886f90f4a1f9c1659349047a4162001c0130022000c09d8de505a602dc0118021036603e2001c01300220dec004829f20ce0a8c82c82831dfe41446f282d3202a04840218003211602f400a9087082a104c8488f412106126408294a70f49005600a838d08ea420200ac23d018a00bca544003847a02f477f9051018a40540908043005e0ff400190830826107484390911e82005416640098022004c1bd80b700424b3c833800901f204fc8458eff20a203146f282d3202a00bc05e83fd004a000c84384132105002611c823d20be002482c40258242010c1c9859301621dd48418491083a424200ac3930f461e744ae831301923c5a009c0131e8a059c863817306624452009c01506f6004c196826880270054008801328b2014c069803700920dec164812301fe1e943f38031004a) (ReplayFast.packedGroup 6 0x2c559401d801629da00dc00b063d00660058aac802b2a2455a835d152900465428a890eaa000e0018a86800f001c55d400b8002000a004c52105f6485453d400380060114003d67d0002208400391eb000619e4368864f2576593c1118a67008628c41808a9f0d7e09bc12480090022002c02340118c96178c22188430b761f44040400b8cf2000c8f580071042000432792bb2cfa010c3688a31153e593c180822314ce09bc1d982492bfe13fc024810900120f0cb3881190ca61bec23682e326221574157400994ce09bc35f822307862abc2dc8443008e0fdc2fa966f06e9001e410800724ee322c95b800724ee322cb0d9277190a094c33c802d18f649dc129803715d600240a591eb0a52057c155907c8013001c8f58c51183a30fc36792c32c3647ac533803702be2b8c18a8679189200b428285290a3a4242003d1eb0cf2001c4108c1d001259f46248c3f14ce141418a8037005a1474571815f0a524242004c6570f65001e410927704a659f401b8aeb17b609bc182800316961914b088038800749dc8f586790006298c53a882115724aec1358a9b0766149cb27831d04a2294c1df87ef10c21dac00388a70bc62aac32a804715fa2ac2003d65b0289000e8f58679257609ac39480072cfa054c01b800b002a002459e8c3b0006009a004c67904de455c17687f10ed61ebc004915b02062c1a004c67916c6140404440078cf24aec1358c7718322d1c18482492cfa14140a88153006e09bc4438ae70fe20124294876b0c2a0ed400d84f718ca484c34691111929000e294830d269e4b9a000c24d001a001c017801d0002007c00492d7016e02f400180230042021452e81f30de1002600f921f003a0064008800700020034004813f13a206c4212825f1bb64c540b44009803e487c00e801900220cb4000824d001a125444e8271209a1d1c0de8b1f01b21c0436991ff25b2002200fc23f000d007600380372cfa00742b7810f03bd0076003800d049a0004008832d003200dc98d967d003a487c00f8033022a04e40268f0f1bfa07342128195007e1bc401482c5005500ce01b81eb01ae0bba00fc00d049a00dc008832d26360074b3e8019000e00042e5813f009a06c478781db0b661bc40014019849a003495893cb003200dc59d81db003b100c1f64019a5e2028c04e83bb0ca20074000800700324ac4126800d003e00be11f83ec803f089c653963b04bd0076392801e803304fc0d8961e8023001c000800d00b204fc02681b107460eac31380190022028a00cc007001a000402c813f036201341d583a313a24acc12683f309c200fc1f6921f05ee1bc4487912721c205fc7ab4007801a093400383ed000216dc0ad81990cfa112c0518677003a03dc00c401d801a01642e5832d12f2051c06e816104250066006824d000e0fb400085b7089a013c19a800d049a001c1f680010b6e4aec226804f28b2066418f827f09f9001e1268001001a16c484d826b243e006419680070db259f418b802f003a2b7405a401d8076057c00e8dcb05a500be82692ff03be3322003d09b0b6200dc01d801d28b24134664825f14ba001a00ec08f25ae029200cc24d000200342d8921f2136026c22b8059256609ac00b813d00321b640c892e1014612cc0558e930dfe58e42ee4019806e5164258808f007500060208033005e0074006824d0032487c00080350ade147c328805108da3fac01f890f02f6036401b95fb00ba045404583f480a300bc01a856f0a3e19440208033003a00341268019243e0a1c33b83e103fe1104afc8051121e05ec18780570451014600e802f006a15bc28f800d049a006414383e705fe11241f0804108ae217c25d869b0db201b40324035805e00740008063007600a428f803708ae00d401f86d903f20132020c00d01f6003412680190002487c00e802f006615dc020832d04d600a401f808c80833c042bb856f0afe036402d8e89022a076201fc4d709a60132019c03327964ac4006824d0032076a019c00d049a0064017921f000203ec06c402f801a093400c921f000259f401b964f063200cc01d802f270e4ac46c080150eb20432017c0332c9e0c64b3e80370e460074006824d0032487c017842102be097c780402f800259f401b964f06320074006824d0032487c0af802e8067593c18c967d006e0074006824d0032487c000851b00c2028c017c247007d0076017964f001a093400c8001003a00dc238800f007600bc394921f063249dc2f58032807f2c2c5718aeb04962b12019cae7004e0b3c583402f801a093400c921f0002007401b8471001e036200ec00d049a006490f80012cfa007403180d8803b00740068b3b005e15bc007810f016900beb3e802f003a0034126801900664e1c33e867703b60a240434033803a003412680190066076c23d851f0ca20d12019c00d01c500beb3e8001001a093400c86250c5a147c07b804d03fe014401485c90d01007600692b108e2003c00e872312f2147c01b847b01ee07fc6c5401d801a11c400792b1049a006400e971125ae57ec01b967d051100760068471001e000400e803b00522b7401b401d801a11c4007824d00320a1c00e84b1009e59f4224851e803b0034126801908e20a1c33e8677055219fc06b92b1029203a427f921f066a0c0423d801d006e077436c967d2636))) (q (ReplayFast.packedGroup 4 0x148454f926f14f208fc26f40119042042400881f1028900464108109000600845188027000e004408688728023122c1428a310492001c3f8876b153e305c0168a7902ae2a22001c82100060016111824d0051000e126802f0dca20840108003085e112c00886610a8600643aa81b5145a29d41858005114600ca002c3af004228b412487210fa240bcae285b9000a2ac4555801b0db245fa00cc5430cc21b9401087210046007412480330c960ebc451881f205e571420385b9003e0d6c00c86670df258ba001c821005e1b9401087210006004433085430062008c00e82490c960ebc01988a3205e57142dc801f0dd20062019c033004100c62a186610dca1c843aa81b5145a29d41248031114600ce42c814480630ebc81795c50b722ac43748aaa80071c840a293df0646198c0018755145a2a1418586492c8a227cafe83b51535000e0a283230dca008c00196451146228444f882d23ee1fac02a8721076a08cc6258109003207ec37482c7003e130c1ae82fc805f111c029402180421bbc0178223004200c4271804a80630084017881d0445008653180210eaa2084533402f8062298c0178d3d14cd00c63ad8020805f1d5c010402d88a256ba015c3ab0281002e00580308053002c81e402780165bc2011c00b145d00860058a64803f) (q (ReplayFast.packedGroup 3 0xe000800d000a002411f82c70cee056c01285b10cfe0cb40a384812766489c13085ed0016000ca0293e2801704440a34005801a002c01f800f000a1134163400f801a07dc19a400590e20012005c00d1042003c005809b058e005c22681f680172084000824d001a002a007c0010006003419a802b04220884900400b801e002a004c24d00022084005400580020012003c40f0676255a001c047104200144108003004e28c40108011003220b40fd80072d522ae435d848b031e03ec54f81fb000e122cb2b80091512423c53c865109be130c27282fd007a005200cc1fb000e5aa455c86bb1082224c08584ff0fea) (ReplayFast.packedGroup 2 0xd000a0cb4004823f058e19f433b815b00020b1c01285b10896000c0a3848102b203740e780070425000e16380250b62112c07b80d700360bcc187800702c20c6cb554001800a0024006823f058e056c22386770cfa000400180f70266006c39380870025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36132 : (runProg 6 (evenMask 217) (s36132,get4 s36132 0) p36132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h64 h78 h88 h91 h95 h96 h106 h109 h120
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u96 (R u88 Z1217 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1226 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36132 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7141 u95 95),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4726,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1984,Z5405,Z1984,Z1984⟩,⟨Z2694,Z6326,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z208 65),Z3840,Z7373,(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),(R Z4853 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2184 106),Z5690,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z6588 u95 95),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z515,(R Z4136 u86 86),Z7694,Z515⟩,⟨Z1500,Z5027,Z1500,Z1500⟩,⟨Z2350,(R Z5830 u109 109),Z2350,Z2350⟩,⟨(R u64 Z3070 64),Z6776,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z667,Z4416,Z667,Z667⟩,⟨Z1817,(R Z5192 u86 86),Z1817,Z1817⟩,⟨Z2463,Z6082,Z2463,Z2463⟩,⟨Z3376,Z6928,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7193 u95 95),(R u65 Z28 65)⟩,⟨(R Z915 u86 86),(R (R Z4756 u78 78) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2023,(R Z5534 u109 109),Z2023,Z2023⟩,⟨(R u117 Z2737 117),Z6374,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3883,(R Z7414 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨Z1328,(R Z4883 u78 78),Z1328,Z1328⟩,⟨Z2216,Z5722,Z2216,Z2216⟩,⟨(R u121 Z2934 121),Z6656,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4198 u87 87),Z7755,(R u4 Z551 4)⟩,⟨Z1567,Z5056,Z1567,Z1567⟩,⟨Z2401,Z5860,Z2401,Z2401⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6798,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z711,Z4546,Z711,Z711⟩,⟨(R u68 Z1857 68),(R Z5266 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2487,Z6146,Z2487,Z2487⟩,⟨Z3425,(R Z7005 u95 95),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3737,Z7284,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4778 u78 78) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u120 Z2059 120),Z5566,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2758 53),Z6494,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4016 u78 78),(R Z7454 u95 95),(R u4 Z339 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z4918 u86 86),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2241,Z5746,Z2241,Z2241⟩,⟨(R u57 Z2951 57),Z6713,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4248 u87 87),Z7803,(R u68 Z589 68)⟩,⟨Z1706,(R Z5114 u86 86),Z1706,Z1706⟩,⟨Z2417,Z5986,Z2417,Z2417⟩,⟨(R u64 Z3218 64),(R Z6850 u95 95),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z732,(R Z4628 u109 109),Z732,Z732⟩,⟨(R Z1919 u109 109),(R Z5301 u87 87),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6214,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3495,Z7055,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,Z7343,(R u4 Z157 4)⟩,⟨Z1140,(R Z4821 u78 78),Z1140,Z1140⟩,⟨(R u106 Z2163 106),(R Z5655 u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2820 53),Z6542,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4060,Z7483,(R u65 Z428 65)⟩,⟨(R u96 Z1439 96),Z4977,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u106 Z2279 106),Z5805,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3002 57),Z6744,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4308,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1788,(R (R Z5166 u86 86) u109 109),Z1788,Z1788⟩,⟨Z2447,Z6030,Z2447,Z2447⟩,⟨Z3319,Z6895,Z3319,Z3319⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨Z1952,Z5371,Z1952,Z1952⟩,⟨Z2634,Z6274,Z2634,Z2634⟩,⟨Z3582,Z7078,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,Z7167,(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R Z4734 u78 78) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2001,Z5410,Z2001,Z2001⟩,⟨(R u120 Z2704 120),Z6336,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3866,Z7385,(R u65 Z218 65)⟩,⟨Z1296,(R Z4858 u78 78),Z1296,Z1296⟩,⟨(R u106 Z2188 106),Z5696,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2918 57),Z6608,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4162 u86 86),(R Z7703 u95 95),(R u91 Z522 91)⟩,⟨Z1508,(R Z5034 u109 109),Z1508,Z1508⟩,⟨Z2357,(R Z5837 u109 109),Z2357,Z2357⟩,⟨Z3086,Z6782,Z3086,Z3086⟩⟩,⟨⟨Z671,Z4486,Z671,Z671⟩,⟨(R u4 Z1827 4),(R Z5206 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2467,Z6094,Z2467,Z2467⟩,⟨Z3385,Z6936,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,Z7199,(R u65 Z32 65)⟩,⟨(R Z938 u27 27),(R (R Z4762 u78 78) u86 86),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2027,Z5541,Z2027,Z2027⟩,⟨(R u117 Z2741 117),Z6386,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z296,Z3889,(R Z7435 u95 95),Z296⟩,⟨Z1337,(R Z4888 u78 78),Z1337,Z1337⟩,⟨Z2222,(R Z5726 u109 109),Z2222,Z2222⟩,⟨(R u121 Z2938 121),Z6666,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4218 u87 87),Z7764,(R u4 Z560 4)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5071 u86 86) u87 87),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2405,Z5868,Z2405,Z2405⟩,⟨Z3158,Z6807,Z3158,Z3158⟩⟩,⟨⟨Z715,Z4596,Z715,Z715⟩,⟨(R u68 Z1863 68),(R Z5282 u87 87),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2495,Z6162,Z2495,Z2495⟩,⟨Z3445,Z7018,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3743,Z7297,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4783 u78 78) u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u120 Z2068 120),Z5571,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u53 Z2762 53),Z6510,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4026 u78 78),(R Z7458 u95 95),(R u4 Z352 4)⟩,⟨Z1394,(R Z4934 u87 87),Z1394,Z1394⟩,⟨(R Z2264 u42 42),(R Z5789 u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2974 121),Z6721,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z599,Z4266,Z7827,Z599⟩,⟨(R Z1736 u42 42),(R Z5136 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2421,(R Z5994 u95 95),Z2421,Z2421⟩,⟨Z3237,Z6864,Z3237,Z3237⟩⟩,⟨⟨Z738,(R Z4642 u109 109),Z738,Z738⟩,⟨Z1931,(R Z5311 u87 87),Z1931,Z1931⟩,⟨Z2576,Z6234,Z2576,Z2576⟩,⟨Z3505,Z7062,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3800,Z7350,(R u68 Z163 68)⟩,⟨(R Z1151 u24 24),(R Z4838 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2169 106),Z5662,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6549,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z440,(R Z4092 u109 109),Z7518,Z440⟩,⟨Z1470,Z5000,Z1470,Z1470⟩,⟨(R u106 Z2284 106),Z5814,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3026 121),Z6759,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z655,Z4376,Z655,Z655⟩,⟨Z1793,(R Z5172 u86 86),Z1793,Z1793⟩,⟨(R Z2451 u109 109),Z6040,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3335,Z6902,Z3335,Z3335⟩⟩,⟨⟨Z771,Z4683,Z771,Z771⟩,⟨Z1963,Z5387,Z1963,Z1963⟩,⟨Z2649,Z6284,Z2649,Z2649⟩,⟨Z3589,(R Z7086 u95 95),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,Z7182,(R u1 Z16 1)⟩,⟨Z877,(R (R Z4743 u78 78) u109 109),Z877,Z877⟩,⟨Z2008,Z5417,Z2008,Z2008⟩,⟨(R u53 Z2724 53),Z6350,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z230,Z3875,Z7392,Z230⟩,⟨Z1305,(R Z4873 u78 78),Z1305,Z1305⟩,⟨Z2196,Z5701,Z2196,Z2196⟩,⟨(R u57 Z2926 57),Z6622,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4178 u86 86),Z7730,(R u91 Z529 91)⟩,⟨Z1518,Z5040,Z1518,Z1518⟩,⟨Z2364,Z5844,Z2364,Z2364⟩,⟨(R Z3101 u128 128),Z6786,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z677,Z4504,Z677,Z677⟩,⟨(R u4 Z1834 4),(R Z5232 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u64 Z2471 64),Z6114,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3412,Z6942,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3725,Z7253,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z943 u27 27),(R (R Z4767 u78 78) u86 86),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2031,Z5556,Z2031,Z2031⟩,⟨(R u117 Z2745 117),Z6409,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z304,(R (R Z3984 u78 78) u87 87),Z7442,Z304⟩,⟨(R u91 Z1370 91),(R Z4895 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2232,(R Z5731 u109 109),Z2232,Z2232⟩,⟨(R u121 Z2942 121),Z6678,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4230 u87 87),(R Z7783 u95 95),(R u4 Z566 4)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5086 u86 86),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨Z2409,Z5958,Z2409,Z2409⟩,⟨Z3183,Z6835,Z3183,Z3183⟩⟩,⟨⟨Z719,Z4610,Z719,Z719⟩,⟨(R u53 Z1877 53),(R (R Z5289 u87 87) u109 109),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2503 u128 128),Z6176,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3458,Z7028,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3763,Z7303,(R u4 Z144 4)⟩,⟨(R u117 Z1069 117),(R Z4793 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2095 57),Z5576,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6521,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4039 u78 78),Z7464,(R u1 Z395 1)⟩,⟨(R (R Z1419 u27 27) u32 32),Z4946,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2269 106),(R Z5794 u109 109),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6732,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z609,(R Z4284 u109 109),Z7837,Z609⟩,⟨(R u106 Z1749 106),(R Z5147 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2433,Z6009,Z2433,Z2433⟩,⟨(R (R Z3261 u95 95) u128 128),Z6874,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z746,Z4650,Z746,Z746⟩,⟨Z1939,Z5337,Z1939,Z1939⟩,⟨Z2601,Z6250,Z2601,Z2601⟩,⟨Z3531,Z7066,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),Z3806,Z7357,(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨(R u57 Z1245 57),(R Z4843 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2175 106),Z5678,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u117 Z2846 117),Z6556,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z466 u42 42),Z4116,Z7542,(R Z466 u42 42)⟩,⟨Z1478,Z5005,Z1478,Z1478⟩,⟨Z2299,(R Z5818 u109 109),Z2299,Z2299⟩,⟨(R u121 Z3036 121),Z6765,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z659,(R Z4392 u109 109),Z659,Z659⟩,⟨Z1802,(R Z5180 u86 86),Z1802,Z1802⟩,⟨Z2455,Z6050,Z2455,Z2455⟩,⟨Z3352,Z6910,Z3352,Z3352⟩⟩,⟨⟨(R Z781 u32 32),Z4692,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1971,(R Z5394 u109 109),Z1971,Z1971⟩,⟨Z2662,Z6306,Z2662,Z2662⟩,⟨Z3595,Z7123,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3679,Z7186,(R u65 Z22 65)⟩,⟨Z899,(R Z4750 u78 78),Z899,Z899⟩,⟨Z2016,Z5529,Z2016,Z2016⟩,⟨(R u53 Z2731 53),Z6364,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z249,Z3879,(R Z7402 u95 95),Z249⟩,⟨Z1314,(R (R Z4877 u78 78) u109 109),Z1314,Z1314⟩,⟨Z2207,(R Z5717 u109 109),Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z6642,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4186 u86 86),(R Z7739 u95 95),(R u91 Z538 91)⟩,⟨(R u96 Z1530 96),Z5045,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2386 106),Z5851,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3105,Z6790,Z3105,Z3105⟩⟩,⟨⟨Z707,Z4520,Z707,Z707⟩,⟨(R u68 Z1848 68),(R Z5255 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2481,Z6130,Z2481,Z2481⟩,⟨Z3418,Z6985,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3730,(R Z7261 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4773 u78 78) u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2055 u56 56),(R Z5561 u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2750 117),Z6430,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z329 u72 72),(R Z3994 u78 78),Z7449,(R Z329 u72 72)⟩,⟨(R u91 Z1381 91),(R Z4902 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2237,Z5737,Z2237,Z2237⟩,⟨Z2946,Z6690,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z581 68),(R Z4244 u87 87),(R Z7789 u95 95),(R u68 Z581 68)⟩,⟨(R u65 Z1689 65),(R Z5109 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2413,Z5970,Z2413,Z2413⟩,⟨(R Z3207 u128 128),Z6843,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z723,Z4616,Z723,Z723⟩,⟨(R u117 Z1903 117),(R Z5295 u87 87),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6202,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3471,Z7047,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3782,Z7316,(R u4 Z153 4)⟩,⟨(R Z1098 u24 24),(R Z4798 u78 78),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5584,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2806,(R Z6536 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z421 65),(R Z4046 u78 78),Z7477,(R u65 Z421 65)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z4968,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2273,Z5799,Z2273,Z2273⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6738,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z639,Z4292,Z639,Z639⟩,⟨Z1761,(R Z5162 u86 86),Z1761,Z1761⟩,⟨Z2437,Z6016,Z2437,Z2437⟩,⟨(R u64 Z3270 64),Z6879,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z754 u95 95),Z4664,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1948,Z5361,Z1948,Z1948⟩,⟨Z2610,(R Z6260 u95 95),Z2610,Z2610⟩,⟨Z3540,(R Z7073 u95 95),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3830,(R Z7365 u95 95),(R u1 Z186 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4848 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2179 106),(R Z5685 u109 109),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u120 Z2897 120),Z6562,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4124 u86 86) u87 87),(R Z7600 u95 95),(R Z487 u78 78)⟩,⟨(R Z1496 u95 95),(R Z5021 u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2319,(R Z5825 u109 109),Z2319,Z2319⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6770 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z663,Z4402,Z663,Z663⟩,⟨Z1813,(R Z5185 u86 86),Z1813,Z1813⟩,⟨Z2459,(R Z6066 u95 95),Z2459,Z2459⟩,⟨Z3359,Z6917,Z3359,Z3359⟩⟩,⟨⟨(R u96 Z790 96),Z4706,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1975,Z5398,Z1975,Z1975⟩,⟨Z2670,(R Z6314 u95 95),Z2670,Z2670⟩,⟨Z3613,Z7133,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R Z7142 u95 95),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4728,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1986,Z5406,Z1986,Z1986⟩,⟨(R u120 Z2697 120),Z6328,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u65 Z212 65),Z3854,Z7379,(R u65 Z212 65)⟩,⟨Z1288,(R Z4854 u78 78),Z1288,Z1288⟩,⟨(R u106 Z2185 106),Z5691,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2914 57),(R Z6592 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4156 u86 86),(R Z7697 u95 95),(R Z517 u27 27)⟩,⟨Z1505,Z5028,Z1505,Z1505⟩,⟨Z2351,(R Z5831 u109 109),Z2351,Z2351⟩,⟨(R u64 Z3071 64),Z6777,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z668,Z4418,Z668,Z668⟩,⟨Z1818,(R Z5201 u87 87),Z1818,Z1818⟩,⟨(R u64 Z2464 64),Z6086,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3380,Z6929,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7196,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u86 86),(R (R Z4757 u78 78) u86 86),(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨Z2024,Z5537,Z2024,Z2024⟩,⟨(R u117 Z2738 117),Z6378,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u86 86),Z3884,Z7418,(R (R (R Z280 u72 72) u78 78) u86 86)⟩,⟨Z1331,(R Z4884 u78 78),Z1331,Z1331⟩,⟨Z2219,Z5723,Z2219,Z2219⟩,⟨(R u121 Z2935 121),Z6658,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4200 u87 87),Z7759,(R u4 Z554 4)⟩,⟨Z1568,(R (R Z5066 u86 86) u87 87),Z1568,Z1568⟩,⟨Z2402,Z5861,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6801,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z712,Z4548,Z712,Z712⟩,⟨(R u68 Z1859 68),(R Z5267 u87 87),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2489,Z6150,Z2489,Z2489⟩,⟨Z3427,(R Z7006 u95 95),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3738,Z7287,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R Z4779 u78 78) u87 87),Z1023,Z1023⟩,⟨Z2061,Z5567,Z2061,Z2061⟩,⟨(R u53 Z2759 53),Z6496,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4018 u78 78) u109 109),(R Z7455 u95 95),(R u4 Z341 4)⟩,⟨(R u91 Z1391 91),(R Z4919 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,Z5750,Z2242,Z2242⟩,⟨(R u57 Z2953 57),Z6716,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4250 u87 87),Z7806,(R u68 Z590 68)⟩,⟨Z1712,(R Z5129 u86 86),Z1712,Z1712⟩,⟨Z2418,Z5989,Z2418,Z2418⟩,⟨(R u64 Z3219 64),(R Z6851 u95 95),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z733,(R Z4632 u109 109),Z733,Z733⟩,⟨Z1924,(R Z5304 u87 87),Z1924,Z1924⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6218,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3498,Z7057,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3791,(R Z7344 u95 95),(R u4 Z158 4)⟩,⟨Z1143,(R Z4823 u78 78),Z1143,Z1143⟩,⟨(R u106 Z2164 106),Z5656,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2821 53),Z6545,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4068,Z7484,(R u65 Z430 65)⟩,⟨Z1447,Z4978,Z1447,Z1447⟩,⟨(R u106 Z2280 106),Z5806,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3010 57),Z6745,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4310,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1789,(R (R Z5169 u86 86) u109 109),Z1789,Z1789⟩,⟨(R Z2448 u109 109),Z6034,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3323,Z6897,Z3323,Z3323⟩⟩,⟨⟨Z759,Z4674,Z759,Z759⟩,⟨Z1955,Z5372,Z1955,Z1955⟩,⟨Z2635,Z6278,Z2635,Z2635⟩,⟨Z3583,Z7079,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,Z7173,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4737 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2003,Z5411,Z2003,Z2003⟩,⟨Z2706,Z6338,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z219 65),Z3868,Z7388,(R u65 Z219 65)⟩,⟨Z1299,(R (R Z4868 u78 78) u109 109),Z1299,Z1299⟩,⟨Z2189,Z5697,Z2189,Z2189⟩,⟨(R u57 Z2920 57),Z6610,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z523,(R Z4164 u86 86),Z7719,Z523⟩,⟨Z1509,(R Z5035 u109 109),Z1509,Z1509⟩,⟨Z2358,Z5840,Z2358,Z2358⟩,⟨Z3098,Z6783,Z3098,Z3098⟩⟩,⟨⟨Z672,Z4492,Z672,Z672⟩,⟨(R u4 Z1828 4),(R Z5207 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 Z2468 64),Z6102,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3386,(R Z6937 u95 95),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z7200,(R u65 Z33 65)⟩,⟨Z940,(R (R Z4763 u78 78) u86 86),Z940,Z940⟩,⟨Z2028,(R Z5551 u109 109),Z2028,Z2028⟩,⟨(R u117 Z2742 117),Z6390,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z301,(R Z3976 u78 78),Z7439,Z301⟩,⟨Z1338,(R Z4891 u78 78),Z1338,Z1338⟩,⟨Z2224,(R Z5727 u109 109),Z2224,Z2224⟩,⟨(R u121 Z2939 121),Z6668,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4222 u87 87) u109 109),Z7766,(R u4 Z561 4)⟩,⟨(R (R Z1576 u27 27) u32 32),(R Z5074 u86 86),(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2406,Z5872,Z2406,Z2406⟩,⟨(R u64 Z3170 64),Z6814,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z716,Z4598,Z716,Z716⟩,⟨(R u68 Z1864 68),(R Z5283 u87 87),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2498,Z6170,Z2498,Z2498⟩,⟨Z3451,Z7019,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3754,(R Z7298 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4785 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u120 Z2070 120),Z5572,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u53 Z2763 53),Z6514,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,(R Z4028 u78 78),(R Z7459 u95 95),Z387⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4935 u87 87),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2265 u42 42),(R Z5790 u109 109),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6725,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z602,Z4278,Z7833,Z602⟩,⟨(R u106 Z1740 106),(R Z5137 u86 86),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2423,Z5998,Z2423,Z2423⟩,⟨(R Z3258 u128 128),Z6869,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z740,(R Z4644 u109 109),Z740,Z740⟩,⟨Z1933,(R Z5312 u87 87),Z1933,Z1933⟩,⟨Z2581,Z6236,Z2581,Z2581⟩,⟨Z3506,Z7063,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R Z7353 u95 95),(R u68 Z165 68)⟩,⟨(R Z1153 u24 24),(R Z4840 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2171 106),(R Z5672 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6550,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z461,Z4096,(R Z7522 u95 95),Z461⟩,⟨Z1471,Z5001,Z1471,Z1471⟩,⟨Z2285,Z5815,Z2285,Z2285⟩,⟨(R u121 Z3027 121),Z6760,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z656,Z4380,Z656,Z656⟩,⟨Z1796,(R Z5175 u86 86),Z1796,Z1796⟩,⟨Z2452,Z6042,Z2452,Z2452⟩,⟨Z3337,Z6906,Z3337,Z3337⟩⟩,⟨⟨Z773,Z4686,Z773,Z773⟩,⟨Z1965,Z5388,Z1965,Z1965⟩,⟨Z2658,Z6286,Z2658,Z2658⟩,⟨Z3591,Z7103,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,Z7183,(R u1 Z18 1)⟩,⟨Z882,(R Z4744 u78 78),Z882,Z882⟩,⟨Z2010,Z5521,Z2010,Z2010⟩,⟨(R u53 Z2725 53),Z6358,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z237,Z3876,Z7393,Z237⟩,⟨Z1308,(R Z4874 u78 78),Z1308,Z1308⟩,⟨Z2198,Z5705,Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z6630,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4180 u86 86),(R Z7736 u95 95),(R u91 Z531 91)⟩,⟨Z1519,Z5041,Z1519,Z1519⟩,⟨Z2368,Z5845,Z2368,Z2368⟩,⟨Z3102,Z6787,Z3102,Z3102⟩⟩,⟨⟨Z678,Z4506,Z678,Z678⟩,⟨(R u4 Z1836 4),(R Z5233 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2472,Z6118,Z2472,Z2472⟩,⟨Z3413,Z6943,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3726,Z7254,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z958 91),(R (R Z4768 u78 78) u87 87),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2032,Z5557,Z2032,Z2032⟩,⟨(R u117 Z2747 117),Z6410,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z307,(R Z3986 u78 78),(R Z7444 u95 95),Z307⟩,⟨(R u91 Z1375 91),(R Z4896 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2233,Z5732,Z2233,Z2233⟩,⟨(R u121 Z2943 121),Z6680,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4232 u87 87),(R Z7784 u95 95),(R u68 Z574 68)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5087 u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2410,Z5962,Z2410,Z2410⟩,⟨Z3203,Z6836,Z3203,Z3203⟩⟩,⟨⟨Z720,Z4612,Z720,Z720⟩,⟨(R u53 Z1879 53),(R (R Z5290 u87 87) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2504 u128 128),Z6178,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3462,Z7031,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3775,Z7304,(R u4 Z145 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4794 u78 78),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u57 Z2100 57),Z5578,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2784 117),Z6522,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4040 u78 78),Z7474,(R u1 Z398 1)⟩,⟨(R Z1420 u32 32),Z4949,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2270 106),(R Z5795 u109 109),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2979 121),Z6733,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z615,Z4286,Z7843,Z615⟩,⟨Z1750,(R (R Z5157 u86 86) u109 109),Z1750,Z1750⟩,⟨Z2434,Z6010,Z2434,Z2434⟩,⟨(R Z3263 u95 95),Z6875,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z749,Z4652,Z749,Z749⟩,⟨Z1942,Z5338,Z1942,Z1942⟩,⟨Z2602,Z6253,Z2602,Z2602⟩,⟨Z3533,Z7069,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z175,Z3808,Z7358,Z175⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4844 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2176 106),Z5679,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u120 Z2891 120),Z6557,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u106 Z470 106),Z4118,Z7558,(R u106 Z470 106)⟩,⟨Z1479,Z5009,Z1479,Z1479⟩,⟨Z2300,(R Z5820 u109 109),Z2300,Z2300⟩,⟨(R u121 Z3037 121),Z6766,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z660,Z4396,Z660,Z660⟩,⟨Z1803,(R Z5181 u86 86),Z1803,Z1803⟩,⟨Z2456,Z6058,Z2456,Z2456⟩,⟨Z3353,Z6912,Z3353,Z3353⟩⟩,⟨⟨(R Z782 u32 32),Z4700,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1972,(R Z5395 u109 109),Z1972,Z1972⟩,⟨Z2665,Z6309,Z2665,Z2665⟩,⟨Z3596,Z7124,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7188,(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R (R Z4751 u78 78) u86 86) u87 87),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2018,Z5530,Z2018,Z2018⟩,⟨(R u53 Z2732 53),(R Z6366 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z250,Z3880,Z7405,Z250⟩,⟨Z1320,(R (R Z4880 u78 78) u109 109),Z1320,Z1320⟩,⟨Z2210,Z5718,Z2210,Z2210⟩,⟨(R u121 Z2931 121),Z6644,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z541,(R Z4188 u86 86),Z7743,Z541⟩,⟨Z1533,Z5046,Z1533,Z1533⟩,⟨Z2388,Z5852,Z2388,Z2388⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6791,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z708,(R Z4524 u109 109),Z708,Z708⟩,⟨(R u68 Z1851 68),(R Z5256 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2482,Z6132,Z2482,Z2482⟩,⟨Z3420,Z6989,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3732,(R Z7262 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4775 u78 78) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2056 u56 56),(R Z5563 u109 109),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2751 117),Z6434,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z330 u72 72) u87 87),(R Z4002 u78 78),Z7450,(R (R Z330 u72 72) u87 87)⟩,⟨(R u91 Z1387 91),(R Z4903 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2238,Z5740,Z2238,Z2238⟩,⟨(R u57 Z2947 57),Z6692,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4245 u87 87),(R Z7791 u95 95),(R u68 Z583 68)⟩,⟨(R u65 Z1692 65),(R Z5110 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2414,Z5974,Z2414,Z2414⟩,⟨(R Z3208 u128 128),Z6844,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z724,Z4620,Z724,Z724⟩,⟨(R u117 Z1907 117),(R Z5296 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6206,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3472,Z7048,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3783,Z7317,(R u4 Z154 4)⟩,⟨(R Z1100 u24 24),(R Z4815 u78 78),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5585,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2817 53),Z6537,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4048 u78 78),Z7479,(R u65 Z422 65)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z4972,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2274,Z5800,Z2274,Z2274⟩,⟨Z2999,(R Z6739 u95 95),Z2999,Z2999⟩⟩,⟨⟨(R Z646 u78 78),Z4302,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1765,(R Z5163 u86 86),Z1765,Z1765⟩,⟨Z2444,Z6017,Z2444,Z2444⟩,⟨(R u64 Z3276 64),Z6884,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z755 u95 95),Z4666,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1949,Z5362,Z1949,Z1949⟩,⟨Z2611,Z6262,Z2611,Z2611⟩,⟨Z3566,Z7075,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3835,(R Z7366 u95 95),(R u65 Z202 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4850 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2180 106),(R Z5686 u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u120 (R u88 Z2898 88) 120),(R Z6570 u95 95),(R u120 (R u88 Z2898 88) 120),(R u120 (R u88 Z2898 88) 120)⟩⟩,⟨⟨Z493,(R Z4126 u86 86),Z7627,Z493⟩,⟨(R Z1497 u95 95),Z5022,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2320,(R Z5826 u109 109),Z2320,Z2320⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6773,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z664,Z4404,Z664,Z664⟩,⟨Z1814,(R Z5186 u86 86),Z1814,Z1814⟩,⟨(R u64 Z2460 64),Z6070,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩,⟨⟨(R u96 Z794 96),Z4708,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1976,Z5400,Z1976,Z1976⟩,⟨Z2690,(R Z6316 u95 95),Z2690,Z2690⟩,⟨Z3620,Z7134,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,Z7159,(R u1 Z8 1)⟩,⟨(R u65 Z843 65),Z4730,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1995,Z5407,Z1995,Z1995⟩,⟨(R u120 Z2698 120),Z6330,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z213 65),Z3860,Z7383,(R u65 Z213 65)⟩,⟨Z1291,(R Z4856 u78 78),Z1291,Z1291⟩,⟨(R u106 Z2186 106),Z5692,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2916 57),Z6602,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4158 u86 86) u109 109),(R Z7700 u95 95),(R Z518 u27 27)⟩,⟨Z1506,(R Z5029 u109 109),Z1506,Z1506⟩,⟨Z2352,(R Z5835 u109 109),Z2352,Z2352⟩,⟨Z3072,Z6779,Z3072,Z3072⟩⟩,⟨⟨Z669,Z4420,Z669,Z669⟩,⟨(R u4 Z1822 4),(R Z5202 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2465,Z6090,Z2465,Z2465⟩,⟨Z3382,Z6933,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7197,(R u65 Z30 65)⟩,⟨Z917,(R (R (R Z4760 u78 78) u86 86) u109 109),Z917,Z917⟩,⟨Z2025,Z5539,Z2025,Z2025⟩,⟨(R u117 Z2739 117),Z6380,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z281,Z3885,Z7419,Z281⟩,⟨Z1335,(R Z4886 u78 78),Z1335,Z1335⟩,⟨Z2220,Z5724,Z2220,Z2220⟩,⟨(R u121 Z2936 121),Z6662,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4206 u87 87),Z7760,(R u4 Z555 4)⟩,⟨Z1569,(R (R Z5067 u86 86) u87 87),Z1569,Z1569⟩,⟨Z2403,Z5862,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6802,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z713,Z4552,Z713,Z713⟩,⟨(R u68 Z1860 68),(R (R Z5277 u87 87) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2491,Z6154,Z2491,Z2491⟩,⟨Z3428,Z7009,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3739,Z7294,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z4781 u78 78) u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u120 Z2062 120),Z5569,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2760 53),Z6502,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4020 u78 78) u109 109),(R Z7456 u95 95),(R u4 Z345 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4920 u86 86),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2248,Z5751,Z2248,Z2248⟩,⟨(R u57 Z2955 57),Z6717,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4252 u87 87),Z7810,(R u68 Z592 68)⟩,⟨Z1718,(R Z5132 u86 86),Z1718,Z1718⟩,⟨Z2419,Z5990,Z2419,Z2419⟩,⟨(R u64 Z3220 64),(R Z6852 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z735,(R Z4638 u109 109),Z735,Z735⟩,⟨Z1926,(R Z5305 u87 87),Z1926,Z1926⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6222,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3500,Z7058,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3794,Z7348,(R u68 Z159 68)⟩,⟨Z1146,(R Z4824 u78 78),Z1146,Z1146⟩,⟨(R u106 Z2166 106),Z5660,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u53 Z2822 53),Z6546,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4080,Z7499,(R u65 Z431 65)⟩,⟨Z1450,Z4995,Z1450,Z1450⟩,⟨(R u106 Z2281 106),Z5809,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3011 57),Z6746,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z653,Z4312,Z653,Z653⟩,⟨Z1790,(R (R Z5170 u86 86) u109 109),Z1790,Z1790⟩,⟨(R Z2449 u109 109),Z6036,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3327,Z6898,Z3327,Z3327⟩⟩,⟨⟨Z760,Z4676,Z760,Z760⟩,⟨Z1959,(R Z5382 u109 109),Z1959,Z1959⟩,⟨Z2639,Z6280,Z2639,Z2639⟩,⟨Z3585,Z7080,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,Z7178,(R u1 Z14 1)⟩,⟨Z864,(R Z4740 u78 78),Z864,Z864⟩,⟨Z2004,Z5415,Z2004,Z2004⟩,⟨(R u120 Z2709 120),Z6340,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z225,Z3873,Z7389,Z225⟩,⟨Z1300,(R Z4869 u78 78),Z1300,Z1300⟩,⟨Z2194,Z5699,Z2194,Z2194⟩,⟨(R u57 Z2921 57),Z6614,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4166 u86 86),Z7724,(R u91 Z525 91)⟩,⟨Z1510,Z5036,Z1510,Z1510⟩,⟨Z2362,Z5841,Z2362,Z2362⟩,⟨(R Z3099 u128 128),(R Z6784 u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z675,Z4496,Z675,Z675⟩,⟨(R u4 Z1831 4),(R Z5228 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2469,Z6106,Z2469,Z2469⟩,⟨Z3388,Z6940,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7244,(R u65 Z34 65)⟩,⟨(R Z941 u27 27),(R (R Z4765 u78 78) u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2029,Z5552,Z2029,Z2029⟩,⟨(R u117 Z2743 117),Z6394,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z302,(R (R Z3978 u78 78) u86 86),Z7440,Z302⟩,⟨Z1339,(R Z4892 u78 78),Z1339,Z1339⟩,⟨Z2225,(R Z5729 u109 109),Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z6674,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4226 u87 87),(R Z7778 u95 95),(R u4 Z563 4)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5081 u86 86),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2407,Z5914,Z2407,Z2407⟩,⟨(R u64 Z3172 64),Z6829,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z717,Z4600,Z717,Z717⟩,⟨Z1871,(R Z5284 u87 87),Z1871,Z1871⟩,⟨(R Z2501 u128 128),Z6172,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3455,Z7020,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,Z7301,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4791 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u120 Z2073 120),Z5574,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6518,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4032 u78 78),Z7462,(R u1 Z389 1)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z4936 u87 87),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2266 u42 42),(R Z5791 u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2976 121),Z6727,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z603,Z4280,Z7834,Z603⟩,⟨(R u106 Z1743 106),(R Z5145 u86 86),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2425,Z6002,Z2425,Z2425⟩,⟨(R (R Z3259 u95 95) u128 128),Z6870,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z742,(R Z4646 u109 109),Z742,Z742⟩,⟨Z1935,Z5333,Z1935,Z1935⟩,⟨Z2582,Z6238,Z2582,Z2582⟩,⟨Z3527,Z7064,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,Z7354,(R u68 Z167 68)⟩,⟨Z1235,(R (R Z4841 u78 78) u109 109),Z1235,Z1235⟩,⟨(R u106 Z2173 106),Z5673,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2843 117),Z6553,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z462 u42 42),Z4104,Z7528,(R Z462 u42 42)⟩,⟨Z1472,Z5003,Z1472,Z1472⟩,⟨Z2287,Z5816,Z2287,Z2287⟩,⟨(R u121 Z3028 121),Z6762,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z657,Z4388,Z657,Z657⟩,⟨Z1797,(R Z5176 u86 86),Z1797,Z1797⟩,⟨(R Z2453 u109 109),Z6044,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3341,Z6907,Z3341,Z3341⟩⟩,⟨⟨(R Z779 u32 32),Z4688,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1968,Z5389,Z1968,Z1968⟩,⟨Z2660,Z6294,Z2660,Z2660⟩,⟨Z3593,Z7118,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,Z7184,(R u65 Z20 65)⟩,⟨Z885,(R Z4748 u78 78),Z885,Z885⟩,⟨Z2012,Z5525,Z2012,Z2012⟩,⟨(R u53 Z2728 53),Z6361,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z242,Z3877,Z7395,Z242⟩,⟨Z1310,(R Z4875 u78 78),Z1310,Z1310⟩,⟨Z2202,Z5706,Z2202,Z2202⟩,⟨(R u57 Z2928 57),Z6634,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z532,(R Z4182 u86 86),(R Z7737 u95 95),Z532⟩,⟨Z1520,Z5042,Z1520,Z1520⟩,⟨(R Z2370 u42 42),Z5846,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3103 u128 128),Z6788,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z705,Z4508,Z705,Z705⟩,⟨(R u4 Z1837 4),(R Z5249 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u64 Z2473 64),Z6126,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3415,Z6952,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3727,(R Z7259 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4770 u78 78) u87 87),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2052,Z5558,Z2052,Z2052⟩,⟨(R u117 Z2748 117),Z6418,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z322,(R Z3987 u78 78),Z7447,Z322⟩,⟨(R u91 Z1376 91),(R Z4897 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2234,Z5735,Z2234,Z2234⟩,⟨(R u121 Z2944 121),Z6682,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4236 u87 87),(R Z7787 u95 95),(R u68 Z577 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5104 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2411,Z5966,Z2411,Z2411⟩,⟨(R Z3205 u128 128),(R Z6839 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z721,Z4613,Z721,Z721⟩,⟨(R u53 Z1885 53),(R (R Z5291 u87 87) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2505 u128 128),Z6190,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3469,Z7038,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3778,Z7305,(R u4 Z149 4)⟩,⟨Z1093,(R Z4796 u78 78),Z1093,Z1093⟩,⟨(R u57 Z2102 57),Z5579,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2785 117),Z6526,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4042 u78 78),Z7475,(R u65 Z415 65)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z4950,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u106 Z2271 106),Z5796,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6735,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z621,Z4288,Z7846,Z621⟩,⟨(R u106 Z1752 106),(R Z5158 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2435,Z6013,Z2435,Z2435⟩,⟨(R u64 Z3265 64),Z6876,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z752 u95 95),Z4656,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1945,Z5339,Z1945,Z1945⟩,⟨Z2607,Z6254,Z2607,Z2607⟩,⟨Z3534,Z7071,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3809,Z7359,(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),(R Z4846 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2177 106),(R Z5680 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u120 (R u88 Z2892 88) 120),Z6558,(R u120 (R u88 Z2892 88) 120),(R u120 (R u88 Z2892 88) 120)⟩⟩,⟨⟨(R u106 Z476 106),Z4120,Z7562,(R u106 Z476 106)⟩,⟨Z1481,Z5010,Z1481,Z1481⟩,⟨Z2316,(R Z5821 u109 109),Z2316,Z2316⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6768,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z661,Z4398,Z661,Z661⟩,⟨Z1805,(R Z5182 u86 86),Z1805,Z1805⟩,⟨(R u64 Z2457 64),Z6061,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3355,Z6913,Z3355,Z3355⟩⟩,⟨⟨(R Z783 u32 32),Z4702,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1973,(R Z5396 u109 109),Z1973,Z1973⟩,⟨Z2666,Z6310,Z2666,Z2666⟩,⟨Z3608,(R Z7128 u95 95),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7191,(R u65 Z25 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4752 u78 78) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2021,Z5531,Z2021,Z2021⟩,⟨(R u53 Z2735 53),Z6370,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R (R Z275 u72 72) u78 78) u86 86),Z3881,Z7407,(R (R (R Z275 u72 72) u78 78) u86 86)⟩,⟨Z1322,(R (R Z4881 u78 78) u109 109),Z1322,Z1322⟩,⟨Z2212,Z5719,Z2212,Z2212⟩,⟨(R u121 Z2932 121),Z6646,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z546,(R Z4190 u87 87),Z7750,Z546⟩,⟨(R u96 Z1539 96),Z5054,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2391 106),Z5854,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6796,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z709,Z4528,Z709,Z709⟩,⟨(R u68 Z1853 68),(R Z5257 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2484,Z6138,Z2484,Z2484⟩,⟨Z3422,Z6997,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3733,(R Z7263 u95 95),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2057,(R Z5564 u109 109),Z2057,Z2057⟩,⟨(R u117 Z2752 117),Z6442,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z332 u72 72) u87 87),(R Z4004 u78 78),Z7451,(R (R Z332 u72 72) u87 87)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z4914 u86 86),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2239,Z5741,Z2239,Z2239⟩,⟨(R u57 Z2948 57),Z6694,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4246 u87 87),(R Z7792 u95 95),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),(R Z5112 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2415,Z5976,Z2415,Z2415⟩,⟨Z3209,Z6845,Z3209,Z3209⟩⟩,⟨⟨Z725,(R Z4624 u109 109),Z725,Z725⟩,⟨(R u117 Z1909 117),(R Z5297 u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6210,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3475,Z7051,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,Z7321,(R u4 Z155 4)⟩,⟨Z1101,(R (R Z4818 u78 78) u109 109),Z1101,Z1101⟩,⟨(R u121 Z2123 121),Z5586,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2818 53),Z6538,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4052 u86 86),Z7480,(R u65 Z424 65)⟩,⟨(R u96 Z1432 96),Z4974,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2275,Z5801,Z2275,Z2275⟩,⟨(R u57 Z3000 57),Z6742,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4304,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1782,(R Z5164 u86 86),Z1782,Z1782⟩,⟨Z2445,Z6018,Z2445,Z2445⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6886,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R Z756 u95 95),Z4668,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1950,Z5366,Z1950,Z1950⟩,⟨Z2613,Z6266,Z2613,Z2613⟩,⟨Z3568,Z7076,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3837,(R Z7367 u95 95),(R u65 Z206 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4851 u78 78) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2182 106),Z5687,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u120 (R u88 Z2901 88) 120),(R Z6580 u95 95),(R u120 (R u88 Z2901 88) 120),(R u120 (R u88 Z2901 88) 120)⟩⟩,⟨⟨Z506,(R Z4128 u86 86),(R Z7688 u95 95),Z506⟩,⟨Z1498,Z5023,Z1498,Z1498⟩,⟨Z2321,(R Z5827 u109 109),Z2321,Z2321⟩,⟨Z3052,Z6774,Z3052,Z3052⟩⟩,⟨⟨Z665,Z4412,Z665,Z665⟩,⟨Z1815,(R Z5190 u86 86),Z1815,Z1815⟩,⟨Z2461,Z6074,Z2461,Z2461⟩,⟨Z3373,Z6922,Z3373,Z3373⟩⟩,⟨⟨(R u96 Z803 96),Z4722,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1977,Z5401,Z1977,Z1977⟩,⟨(R Z2692 u56 56),Z6318,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3632,(R Z7139 u95 95),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z7163,(R u1 Z9 1)⟩,⟨(R u65 Z845 65),Z4732,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1998,Z5409,Z1998,Z1998⟩,⟨(R u120 Z2703 120),Z6334,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z214 65),Z3861,Z7384,(R u65 Z214 65)⟩,⟨Z1293,(R Z4857 u78 78),Z1293,Z1293⟩,⟨(R u106 Z2187 106),Z5695,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2917 57),Z6606,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z520,(R (R Z4160 u86 86) u109 109),(R Z7702 u95 95),Z520⟩,⟨Z1507,(R Z5033 u109 109),Z1507,Z1507⟩,⟨Z2356,(R Z5836 u109 109),Z2356,Z2356⟩,⟨Z3076,Z6780,Z3076,Z3076⟩⟩,⟨⟨Z670,(R Z4482 u109 109),Z670,Z670⟩,⟨(R u4 Z1825 4),(R Z5205 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2466 64),Z6092,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3384,Z6935,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7198,(R u65 Z31 65)⟩,⟨Z924,(R (R Z4761 u78 78) u86 86),Z924,Z924⟩,⟨Z2026,Z5540,Z2026,Z2026⟩,⟨(R u117 Z2740 117),Z6382,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z291,Z3886,Z7434,Z291⟩,⟨Z1336,(R Z4887 u78 78),Z1336,Z1336⟩,⟨Z2221,(R Z5725 u109 109),Z2221,Z2221⟩,⟨(R u121 Z2937 121),Z6664,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4212 u87 87),Z7763,(R u4 Z557 4)⟩,⟨Z1573,(R (R Z5070 u86 86) u87 87),Z1573,Z1573⟩,⟨Z2404,Z5866,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6803,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z714,(R Z4592 u109 109),Z714,Z714⟩,⟨(R u68 Z1862 68),(R Z5278 u87 87),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2493,Z6158,Z2493,Z2493⟩,⟨Z3430,Z7017,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3741,Z7296,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),(R (R Z4782 u78 78) u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u120 Z2064 120),Z5570,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u53 Z2761 53),Z6506,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4024 u78 78),(R Z7457 u95 95),(R u4 Z347 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z4930 u87 87),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2263 u42 42),Z5752,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2973 121),Z6720,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z595,Z4258,Z7819,Z595⟩,⟨(R Z1734 u42 42),(R Z5135 u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2420,(R Z5993 u95 95),Z2420,Z2420⟩,⟨(R u64 Z3221 64),(R Z6853 u95 95),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z736,(R Z4640 u109 109),Z736,Z736⟩,⟨Z1929,(R Z5310 u87 87),Z1929,Z1929⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6226,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3501,(R Z7059 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,Z7349,(R u68 Z161 68)⟩,⟨Z1149,(R Z4825 u78 78),Z1149,Z1149⟩,⟨(R u106 Z2167 106),Z5661,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6548,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z436,Z4088,(R Z7513 u95 95),Z436⟩,⟨Z1469,Z4999,Z1469,Z1469⟩,⟨(R u106 Z2282 106),Z5810,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3013 57),Z6749,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z654,Z4374,Z654,Z654⟩,⟨Z1791,(R (R Z5171 u86 86) u109 109),Z1791,Z1791⟩,⟨(R Z2450 u109 109),Z6038,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3331,Z6901,Z3331,Z3331⟩⟩,⟨⟨Z762,Z4682,Z762,Z762⟩,⟨Z1961,Z5383,Z1961,Z1961⟩,⟨Z2644,Z6282,Z2644,Z2644⟩,⟨Z3586,Z7085,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7179 u95 95),(R u1 Z15 1)⟩,⟨Z869,(R Z4742 u78 78),Z869,Z869⟩,⟨Z2005,Z5416,Z2005,Z2005⟩,⟨(R Z2716 u84 84),Z6342,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z228,Z3874,Z7390,Z228⟩,⟨Z1302,(R Z4870 u78 78),Z1302,Z1302⟩,⟨Z2195,Z5700,Z2195,Z2195⟩,⟨(R u57 Z2922 57),Z6618,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z526,(R Z4168 u86 86),Z7728,Z526⟩,⟨Z1517,Z5039,Z1517,Z1517⟩,⟨Z2363,Z5842,Z2363,Z2363⟩,⟨(R Z3100 u128 128),Z6785,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z676,Z4502,Z676,Z676⟩,⟨(R u4 Z1833 4),(R Z5230 u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2470 64),Z6110,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3390,Z6941,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3722,Z7245,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z942 u27 27),(R (R Z4766 u78 78) u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2030,Z5554,Z2030,Z2030⟩,⟨(R u117 Z2744 117),Z6406,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z303,(R (R Z3982 u78 78) u87 87),Z7441,Z303⟩,⟨Z1340,(R Z4893 u78 78),Z1340,Z1340⟩,⟨Z2226,(R Z5730 u109 109),Z2226,Z2226⟩,⟨(R u121 Z2941 121),Z6676,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4228 u87 87),(R Z7779 u95 95),(R u4 Z564 4)⟩,⟨(R u96 Z1644 96),(R Z5085 u86 86),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2408,Z5954,Z2408,Z2408⟩,⟨(R u64 Z3174 64),(R Z6830 u95 95),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z718,Z4604,Z718,Z718⟩,⟨(R u53 Z1874 53),(R (R Z5285 u87 87) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2502,Z6174,Z2502,Z2502⟩,⟨Z3456,Z7023,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3757,Z7302,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4792 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2078 u72 72),Z5575,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6520,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4038 u78 78),Z7463,(R u1 Z392 1)⟩,⟨(R Z1418 u27 27),Z4945,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2268 u42 42),(R Z5793 u109 109),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2977 121),Z6728,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z608,(R Z4282 u109 109),Z7835,Z608⟩,⟨(R u106 Z1746 106),(R Z5146 u86 86),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2432,Z6006,Z2432,Z2432⟩,⟨(R (R Z3260 u95 95) u128 128),Z6871,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z744,(R Z4648 u109 109),Z744,Z744⟩,⟨Z1937,Z5335,Z1937,Z1937⟩,⟨Z2585,Z6242,Z2585,Z2585⟩,⟨Z3530,Z7065,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3805,Z7356,(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),(R Z4842 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2174 106),Z5677,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2844 117),Z6554,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4112,(R Z7536 u95 95),(R Z464 u42 42)⟩,⟨Z1473,(R Z5004 u109 109),Z1473,Z1473⟩,⟨Z2293,(R Z5817 u109 109),Z2293,Z2293⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6764,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z658,(R Z4390 u109 109),Z658,Z658⟩,⟨Z1799,(R Z5177 u86 86),Z1799,Z1799⟩,⟨Z2454,Z6046,Z2454,Z2454⟩,⟨Z3351,(R Z6908 u95 95),Z3351,Z3351⟩⟩,⟨⟨Z780,Z4690,Z780,Z780⟩,⟨Z1970,(R Z5390 u109 109),Z1970,Z1970⟩,⟨Z2661,Z6298,Z2661,Z2661⟩,⟨Z3594,(R Z7119 u95 95),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,Z7185,(R u65 Z21 65)⟩,⟨Z888,(R Z4749 u78 78),Z888,Z888⟩,⟨Z2014,Z5527,Z2014,Z2014⟩,⟨(R u53 Z2729 53),Z6362,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z248,Z3878,Z7398,Z248⟩,⟨Z1313,(R (R Z4876 u78 78) u109 109),Z1313,Z1313⟩,⟨Z2204,Z5707,Z2204,Z2204⟩,⟨(R u57 Z2929 57),Z6638,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4184 u86 86),(R Z7738 u95 95),(R u91 Z535 91)⟩,⟨(R u96 Z1527 96),Z5044,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u106 Z2385 106),Z5850,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3104 u128 128),Z6789,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z706,Z4510,Z706,Z706⟩,⟨(R u4 Z1838 4),(R Z5251 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 Z2474 64),Z6129,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3417,Z6964,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3729,(R Z7260 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4772 u78 78) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2053 u56 56),(R Z5559 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2749 117),Z6422,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z328 u72 72) u87 87),(R Z3988 u78 78),Z7448,(R (R Z328 u72 72) u87 87)⟩,⟨(R u91 Z1377 91),(R Z4901 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2236,Z5736,Z2236,Z2236⟩,⟨(R u121 Z2945 121),Z6689,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4242 u87 87),(R Z7788 u95 95),(R u68 Z580 68)⟩,⟨(R u1 Z1663 1),(R Z5108 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2412,Z5969,Z2412,Z2412⟩,⟨(R Z3206 u128 128),Z6842,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z722,Z4615,Z722,Z722⟩,⟨(R u117 Z1900 117),(R Z5293 u87 87),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2506 u128 128),Z6193,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3470,(R Z7044 u95 95),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,Z7310,(R u4 Z152 4)⟩,⟨(R Z1097 u24 24),(R Z4797 u78 78),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5580,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2787 117),(R Z6533 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4044 u78 78),Z7476,(R u65 Z418 65)⟩,⟨(R u91 Z1424 91),Z4951,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u106 Z2272 106),Z5797,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2981 121),Z6737,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z637,Z4290,Z637,Z637⟩,⟨(R u106 Z1755 106),(R Z5159 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2436,Z6014,Z2436,Z2436⟩,⟨(R u64 Z3267 64),Z6878,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z753,Z4662,Z753,Z753⟩,⟨Z1946,Z5360,Z1946,Z1946⟩,⟨Z2608,(R Z6258 u95 95),Z2608,Z2608⟩,⟨Z3538,Z7072,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3823,(R Z7364 u95 95),(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),(R Z4847 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2178 106),(R Z5684 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u120 (R u88 Z2895 88) 120),Z6561,(R u120 (R u88 Z2895 88) 120),(R u120 (R u88 Z2895 88) 120)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4122 u86 86) u87 87),Z7593,(R u106 Z482 106)⟩,⟨(R Z1495 u95 95),Z5011,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2318,(R Z5822 u109 109),Z2318,Z2318⟩,⟨(R u121 Z3039 121),Z6769,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z662,Z4400,Z662,Z662⟩,⟨Z1808,(R Z5184 u86 86),Z1808,Z1808⟩,⟨Z2458,Z6062,Z2458,Z2458⟩,⟨Z3357,Z6914,Z3357,Z3357⟩⟩,⟨⟨(R Z784 u32 32),Z4704,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1974,Z5397,Z1974,Z1974⟩,⟨Z2668,Z6312,Z2668,Z2668⟩,⟨Z3611,Z7132,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,Z7192,(R u65 Z26 65)⟩,⟨(R Z914 u84 84),(R (R Z4754 u78 78) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2022,Z5533,Z2022,Z2022⟩,⟨(R u53 Z2736 53),Z6372,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z277 u72 72) u86 86),Z3882,Z7412,(R (R Z277 u72 72) u86 86)⟩,⟨Z1326,(R (R Z4882 u78 78) u109 109),Z1326,Z1326⟩,⟨Z2215,Z5720,Z2215,Z2215⟩,⟨(R u121 Z2933 121),Z6654,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4192 u87 87),Z7754,(R u4 Z548 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z5055,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5856,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6797 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z710,Z4544,Z710,Z710⟩,⟨(R u68 Z1854 68),(R Z5265 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2485,Z6142,Z2485,Z2485⟩,⟨Z3424,Z6998,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z7283,Z88⟩,⟨(R u4 Z986 4),(R (R Z4777 u78 78) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2058,(R Z5565 u109 109),Z2058,Z2058⟩,⟨Z2753,Z6493,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),(R Z4008 u78 78),(R Z7453 u95 95),(R u4 Z335 4)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4915 u86 86),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2240,Z5742,Z2240,Z2240⟩,⟨(R u57 Z2950 57),Z6702,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4247 u87 87),Z7799,(R u68 Z587 68)⟩,⟨(R u65 Z1700 65),(R Z5113 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2416,Z5978,Z2416,Z2416⟩,⟨Z3211,Z6846,Z3211,Z3211⟩⟩,⟨⟨Z731,(R Z4626 u109 109),Z731,Z731⟩,⟨(R u117 Z1913 117),(R Z5298 u87 87),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6212,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3489,Z7053,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,Z7328,(R u4 Z156 4)⟩,⟨(R Z1102 u24 24),(R Z4819 u78 78),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u121 Z2125 121),Z5654,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2819 53),Z6541,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4056 u87 87),Z7481,(R u65 Z427 65)⟩,⟨(R u96 Z1433 96),Z4976,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2278,Z5804,Z2278,Z2278⟩,⟨(R u57 Z3001 57),Z6743,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4306,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1787,(R (R Z5165 u86 86) u109 109),Z1787,Z1787⟩,⟨Z2446,Z6022,Z2446,Z2446⟩,⟨Z3317,(R Z6892 u95 95),Z3317,Z3317⟩⟩,⟨⟨(R Z757 u95 95),Z4670,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1951,Z5370,Z1951,Z1951⟩,⟨Z2623,Z6270,Z2623,Z2623⟩,⟨Z3581,Z7077,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3839,(R Z7368 u95 95),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),(R Z4852 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2183 106),Z5688,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u120 (R u88 Z2904 88) 120),(R Z6584 u95 95),(R u120 (R u88 Z2904 88) 120),(R u120 (R u88 Z2904 88) 120)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4134 u86 86),Z7693,(R Z514 u27 27)⟩,⟨(R Z1499 u95 95),Z5026,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2348,(R Z5829 u109 109),Z2348,Z2348⟩,⟨(R u64 Z3069 64),Z6775,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z666,Z4414,Z666,Z666⟩,⟨Z1816,(R Z5191 u86 86),Z1816,Z1816⟩,⟨(R u64 Z2462 64),Z6078,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3375,(R Z6923 u95 95),Z3375,Z3375⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),Z4724,(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1982,Z5402,Z1982,Z1982⟩,⟨(R u120 Z2693 120),Z6322,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3633,(R Z7140 u95 95),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36132 ok36132)
