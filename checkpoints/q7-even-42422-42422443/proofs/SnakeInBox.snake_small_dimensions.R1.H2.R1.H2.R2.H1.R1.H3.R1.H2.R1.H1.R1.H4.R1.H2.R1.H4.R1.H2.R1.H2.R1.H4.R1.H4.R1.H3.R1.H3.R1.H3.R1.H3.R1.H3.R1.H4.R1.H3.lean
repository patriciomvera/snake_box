import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s39752 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3383707) (lf 8191075021639542636556) (lf 90119)) (node (lf 125906229469349) (lf 9060728890) (lf 7674692312553558081592) (lf 125906229469349)) (node (lf 6107537483) (lf 112155823800366) (lf 6107537483) (lf 6107537483)) (node (lf 123709622460577) (lf 119855223881812) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 9597722763) (lf 3522869) (lf 8560081961807954444302) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 1116987273641295900) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781587041621250719886) (lf 8412634130898297126964) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 128108608659657) (lf 124807724097604) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013723795) (lf 3342687) (lf 7674674281662374150170) (lf 12013723795)) (node (lf 1098981675520925860) (lf 1026933971449659420) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076770979996205891734) (lf 1135030259721961526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16040902862) (lf 1130500274231050272) (lf 16040902862) (lf 16040902862))) (node (node (lf 51131384602653) (lf 112159246352412) (lf 8117504229121800667168) (lf 51131384602653)) (node (lf 14161600707) (lf 1026915279751790636) (lf 14161600707) (lf 14161600707)) (node (lf 68725718491165) (lf 927853681880711244) (lf 68725718491165) (lf 68725718491165)) (node (lf 7986798679) (lf 1044959920737026108) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597575) (lf 3293455) (lf 8560081960708442816524) (lf 1597575)) (node (lf 92370185240710) (lf 136348368306260) (lf 8560280145480326545468) (lf 92370185240710)) (node (lf 44535388872717) (lf 125351037141038) (lf 44535388872717) (lf 44535388872717)) (node (lf 1876069) (lf 8412697199984778100822) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270329483274) (lf 3350935) (lf 6125039690877872898070) (lf 9887797121270329483274)) (node (lf 8707709976289488486564) (lf 8456093724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 8043744285419708792884) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 909355) (lf 999876089734742028) (lf 909355) (lf 909355))) (node (node (lf 84023517546404981246148614) (lf 3309929) (lf 8560226083593100328986) (lf 84023517546404981246148614)) (node (lf 11511308765289616048152) (lf 1035945568885194780) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 1135019264605519930) (lf 136903762043081) (lf 136903762043081)) (node (lf 958563) (lf 1022424878559035428) (lf 958563) (lf 958563))) (node (node (lf 1269911) (lf 94566925844524) (lf 8560118002699601379364) (lf 1269911)) (node (lf 1026932878448541828) (lf 9150503889449974857772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69825498701903) (lf 9150593979034708475980) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905775456441) (lf 1022439175163199568) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1237127) (lf 3277083) (lf 8560226075896518934540) (lf 1237127)) (node (lf 11342766245) (lf 123154363039840) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 125352782102574) (lf 121510062301325) (lf 121510062301325)) (node (lf 8707908163813707907236) (lf 9150593986731289870426) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 13892722831) (lf 3375433) (lf 7674638250666331865110) (lf 13892722831)) (node (lf 11215841098488869093392) (lf 117653515976732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 9150611980239078457396) (lf 14698569875) (lf 14698569875)) (node (lf 2056395) (lf 1022439170734014478) (lf 2056395) (lf 2056395))) (node (node (lf 5972959257) (lf 3539315) (lf 8117315077937450762272) (lf 5972959257)) (node (lf 33539064504349) (lf 1117018059967332380) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608357357895706) (lf 8456405050) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056419) (lf 1022439172344627238) (lf 2056419) (lf 2056419))) (node (node (lf 1297089471455625232) (lf 8926167086) (lf 8117414160427787976742) (lf 1297089471455625232)) (node (lf 127008023109831) (lf 9150566939844758159404) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967038159) (lf 8265105228598277226574) (lf 14967038159) (lf 14967038159)) (node (lf 2072827) (lf 7969633027961332547596) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1253509) (lf 3309863) (lf 6789122473134578204686) (lf 1253509)) (node (lf 11611234467) (lf 136348502573176) (lf 11611234467) (lf 11611234467)) (node (lf 52232104534031) (lf 918833285130829876) (lf 52232104534031) (lf 52232104534031)) (node (lf 9076870068535266394278) (lf 9298194964217533874272) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456911) (lf 3424599) (lf 7305631313796454940698) (lf 11879456911)) (node (lf 4094074931) (lf 138546787074076) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215151174) (lf 1135019264605519926) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15906676909) (lf 1022405086678351898) (lf 15906676909) (lf 15906676909))) (node (node (lf 14698111115) (lf 3441023) (lf 8560118000500578123808) (lf 14698111115)) (node (lf 1548449) (lf 810742494550982700) (lf 1548449) (lf 1548449)) (node (lf 53332555816989) (lf 1035953265466703930) (lf 53332555816989) (lf 53332555816989)) (node (lf 7852564533) (lf 1022431476971077688) (lf 7852564533) (lf 7852564533))) (node (node (lf 8338730055520019054755) (lf 1135006071204577332) (lf 8191201142220318539824) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 981883680853491758) (lf 7047159881) (lf 7047159881)) (node (lf 6510321745) (lf 9150621001731984375886) (lf 6510321745) (lf 6510321745)) (node (lf 8523849825) (lf 6789095450437302304780) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 286731) (lf 3260681) (lf 8191093036038052151308) (lf 286731)) (node (lf 8412526037914533249156) (lf 1135019265209892940) (lf 8191345261806441168952) (lf 8412526037914533249156)) (node (lf 6107521035) (lf 1135019264605519918) (lf 6107521035) (lf 6107521035)) (node (lf 1013431976714698912) (lf 1135030259721961556) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10403045515) (lf 3522871) (lf 7305793436785970806798) (lf 10403045515)) (node (lf 95119232770189) (lf 3624255516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 8043708256622689763380) (lf 1712209) (lf 1712209)) (node (lf 136904835899561) (lf 1022401787203895308) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 945853788618670227) (lf 3424613) (lf 7674692296060883664922) (lf 945853788618670227)) (node (lf 65424767508503) (lf 113258154016796) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 125352782102582) (lf 53332287348821) (lf 53332287348821)) (node (lf 909393) (lf 1022425977802244128) (lf 909393) (lf 909393))) (node (node (lf 85837127663781805736280076) (lf 123154228576284) (lf 8191327234213792120864) (lf 85837127663781805736280076)) (node (lf 55530505183301) (lf 94563637608492) (lf 55530505183301) (lf 55530505183301)) (node (lf 139103322218701) (lf 1026932871938080844) (lf 139103322218701) (lf 139103322218701)) (node (lf 16712130775) (lf 1022435875822960708) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1335443) (lf 3227925) (lf 7231970430594467725324) (lf 1335443)) (node (lf 126455045701766) (lf 8456404999) (lf 8560226106682844512324) (lf 126455045701766)) (node (lf 100344237589254090412032012) (lf 1117010363385823278) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 107598678076773038304280644) (lf 8412724221582542372950) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112711552868493) (lf 3178821) (lf 7674566193072293806102) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 927840484519739420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 9298122882434240004148) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 109412288176133264657432618) (lf 1022407284896333838) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14429659287) (lf 3441003) (lf 6493992592248802672672) (lf 14429659287)) (node (lf 136901614280873) (lf 1008926169741606940) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117015867454570696) (lf 1026933971449659450) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 811091) (lf 1022438072698765348) (lf 811091) (lf 811091))) (node (node (lf 1826971) (lf 94566925942828) (lf 8560136017098110894116) (lf 1826971)) (node (lf 47834058006599) (lf 9150512896649229615148) (lf 47834058006599) (lf 47834058006599)) (node (lf 69825364418639) (lf 1026932873683042380) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905641107641) (lf 1022439175700070488) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 204817) (lf 3211553) (lf 8560289126291302236172) (lf 204817)) (node (lf 11879653541) (lf 1135032459349426276) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629901) (lf 136347898544174) (lf 130306960629901) (lf 130306960629901)) (node (lf 65428391796839) (lf 9150612001129799385178) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1140973581) (lf 3490125) (lf 7674674279463350894614) (lf 1140973581)) (node (lf 1466419) (lf 136347495350300) (lf 1466419) (lf 1466419)) (node (lf 5973385285) (lf 1035926878798266420) (lf 5973385285) (lf 5973385285)) (node (lf 893029) (lf 1022408384944848918) (lf 893029) (lf 893029))) (node (node (lf 14563877015) (lf 3187075) (lf 7231916398394055458848) (lf 14563877015)) (node (lf 68723570860061) (lf 1135033558256893980) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610379350171) (lf 1117010363385823290) (lf 122610379350171) (lf 122610379350171)) (node (lf 1859763) (lf 1022420481317765168) (lf 1859763) (lf 1859763))) (node (node (lf 1319057) (lf 138547391594542) (lf 8191345251910836518950) (lf 1319057)) (node (lf 8486466157489772093574) (lf 9298167914032467279916) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 53332690051153) (lf 9298122896727891165262) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852565098911132447113276) (lf 5682272791614206427148) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384593) (lf 3506477) (lf 8191075022739054264334) (lf 1384593)) (node (lf 33538124898341) (lf 94561087356956) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912858300559) (lf 981883680853540916) (lf 114912858300559) (lf 114912858300559)) (node (lf 7047274597) (lf 1135030259856408672) (lf 7047274597) (lf 7047274597))) (node (node (lf 14026940557) (lf 3227993) (lf 8191075029336124031002) (lf 14026940557)) (node (lf 4094074917) (lf 963882476215304220) (lf 4094074917) (lf 4094074917)) (node (lf 119311441748119) (lf 113258154016822) (lf 119311441748119) (lf 119311441748119)) (node (lf 1957999) (lf 1022420479841370138) (lf 1957999) (lf 1957999))) (node (node (lf 51129505521691) (lf 3211649) (lf 8117414157129253093408) (lf 51129505521691)) (node (lf 12685090993) (lf 810742496564248620) (lf 12685090993) (lf 12685090993)) (node (lf 68725718605901) (lf 1117019159478976570) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712114357) (lf 1044959920468590648) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528894341157) (lf 138547391594550) (lf 7969876242132420296752) (lf 55528894341157)) (node (lf 14564270279) (lf 1135006070465789998) (lf 14564270279) (lf 14564270279)) (node (lf 53332287299617) (lf 1117005965742243918) (lf 53332287299617) (lf 53332287299617)) (node (lf 1024121) (lf 7969687071156861091852) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 548899) (lf 3195149) (lf 8191102043237306908684) (lf 548899)) (node (lf 30239724216359) (lf 1008919575289135182) (lf 8191246184813662093372) (lf 30239724216359)) (node (lf 13758980235) (lf 1008919572671741998) (lf 13758980235) (lf 13758980235)) (node (lf 827491) (lf 1135032458745249876) (lf 827491) (lf 827491))) (node (node (lf 13624369291) (lf 3309881) (lf 8117459183229922230286) (lf 13624369291)) (node (lf 130304007577765) (lf 5637521436) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223437) (lf 927840487741177908) (lf 6510223437) (lf 6510223437)) (node (lf 9150634525732254580904) (lf 1022413881831981068) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5704687645) (lf 3359079) (lf 8117450182627737239578) (lf 5704687645)) (node (lf 11437512780695877238806) (lf 125351037141020) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103971162662587912732344344) (lf 136347898544182) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 893009) (lf 1130524463487221792) (lf 893009) (lf 893009))) (node (node (lf 14966595739) (lf 126452897726492) (lf 6789194542823244169252) (lf 14966595739)) (node (lf 11953940561512800755778) (lf 1026915279751823404) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 138553297944780) (lf 112158642438220) (lf 138553297944780) (lf 138553297944780)) (node (lf 66528440295481) (lf 1022431477910601798) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1155205) (lf 3162391) (lf 8191201122429109239820) (lf 1155205)) (node (lf 3825541159) (lf 1008926172358901850) (lf 8560289158177139441734) (lf 3825541159)) (node (lf 121510062301387) (lf 1026940568519524398) (lf 121510062301387) (lf 121510062301387)) (node (lf 130307766132933) (lf 9298185951520720978006) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 918828891447050372) (lf 3293509) (lf 8560009908611962896406) (lf 918828891447050372)) (node (lf 11142328842871013457958) (lf 1008905279020367900) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6107603027) (lf 9150566944242804670516) (lf 6107603027) (lf 6107603027)) (node (lf 1941707) (lf 846754801915494414) (lf 1941707) (lf 1941707))) (node (node (lf 204823) (lf 3285391) (lf 7674584212968361459744) (lf 204823)) (node (lf 1116994424494424216) (lf 1135026961187029020) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9150593986187843141784) (lf 113258154016826) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023669) (lf 846767996055027750) (lf 2023669) (lf 2023669))) (node (node (lf 1826959) (lf 1035922481221517356) (lf 8191291207615796346916) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 981879282807242796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195727) (lf 1135019264740130892) (lf 123710025195727) (lf 123710025195727)) (node (lf 1121531563521802424) (lf 1130525567025397852) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 598041) (lf 3178789) (lf 6936651389728249266190) (lf 598041)) (node (lf 15637815465) (lf 126452763705446) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132620) (lf 927840484519755828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108203214782563297027211302) (lf 1035947769519194202) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731789) (lf 3178833) (lf 8117414151631694954518) (lf 2214731789)) (node (lf 3959873587) (lf 113254932627484) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 119852807700534) (lf 1761367) (lf 1761367)) (node (lf 8389501029) (lf 1022424877619511318) (lf 8389501029) (lf 8389501029))) (node (node (lf 972878685320454294) (lf 3416479) (lf 8117360113933724549152) (lf 972878685320454294)) (node (lf 68723570745373) (lf 138546921832476) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956933029675162) (lf 1117012562409111610) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389599349) (lf 1022431476434206768) (lf 8389599349) (lf 8389599349))) (node (node (lf 1335331) (lf 9060728878) (lf 7674674293757002055728) (lf 1335331)) (node (lf 5436416071) (lf 1026915281496997932) (lf 5436416071) (lf 5436416071)) (node (lf 6510338137) (lf 9150566958536455831630) (lf 6510338137) (lf 6510338137)) (node (lf 1139548161054703804) (lf 6936651388628737638412) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1646761) (lf 3457327) (lf 7674593210272011567118) (lf 1646761)) (node (lf 26941055082509) (lf 918828887084204060) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 1116991671687921716) (lf 122609573945487) (lf 122609573945487)) (node (lf 7047274569) (lf 9298276031209849946212) (lf 7047274569) (lf 7047274569))) (node (node (lf 7674638256168252850316) (lf 3359067) (lf 7674593216869081333786) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 1035940071326973980) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 8456405046) (lf 135804250415303) (lf 135804250415303)) (node (lf 909359) (lf 1022435873004388378) (lf 909359) (lf 909359))) (node (node (lf 33537051025421) (lf 9060073500) (lf 7674728328156437577760) (lf 33537051025421)) (node (lf 103366442483872) (lf 8412526040109193527340) (lf 103366442483872) (lf 103366442483872)) (node (lf 68725987057749) (lf 136347898544186) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023543) (lf 936852083230507068) (lf 2023543) (lf 2023543))) (node (node (lf 10773348927599370633253) (lf 123154362794042) (lf 8191246178216592326704) (lf 10773348927599370633253)) (node (lf 15638012101) (lf 113254932627502) (lf 15638012101) (lf 15638012101)) (node (lf 123710025212113) (lf 1035945568885194836) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162371) (lf 6125039685380314759180) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 7305703363693911605260) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 119855827861588) (lf 8560226102284798001212) (lf 88858040197222780681601030)) (node (lf 14698504387) (lf 113258154016814) (lf 14698504387) (lf 14698504387)) (node (lf 1876195) (lf 126452293746772) (lf 1876195) (lf 1876195))) (node (node (lf 42334217707533) (lf 3440955) (lf 8191345238716696985614) (lf 42334217707533)) (node (lf 130304812884133) (lf 125351036829724) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085573321) (lf 1026919677798547508) (lf 123709085573321) (lf 123709085573321)) (node (lf 893003) (lf 1022424876948422668) (lf 893003) (lf 893003))) (node (node (lf 1243039680132513816) (lf 3539303) (lf 8560181047596826542106) (lf 1243039680132513816)) (node (lf 66524279136309) (lf 8456405020) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297449857048) (lf 981896874993221690) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7047094321) (lf 1022413883442593828) (lf 7047094321) (lf 7047094321))) (node (node (lf 1319055) (lf 138547525812252) (lf 8191147092427720228900) (lf 1319055)) (node (lf 125907840311491) (lf 94566456180780) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690034767) (lf 8412697194487219961932) (lf 53332690034767) (lf 53332690034767)) (node (lf 8120901689) (lf 1044959921408114758) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 188423) (lf 3293463) (lf 8560172032700990390284) (lf 188423)) (node (lf 7046766629) (lf 119855828156506) (lf 8560280156475442823248) (lf 7046766629)) (node (lf 121510062301381) (lf 1117015860944044078) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108474179749) (lf 1035945570495938646) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9961593089371192508422) (lf 3227975) (lf 7674593214670058078230) (lf 9961593089371192508422)) (node (lf 3288719405) (lf 1135006070465789980) (lf 3288719405) (lf 3288719405)) (node (lf 14698602707) (lf 8486511179185817124916) (lf 14698602707) (lf 14698602707)) (node (lf 1958091) (lf 1022431474152505358) (lf 1958091) (lf 1958091))) (node (node (lf 270361) (lf 3391859) (lf 6789149504627947126816) (lf 270361)) (node (lf 94905178115550791936065562) (lf 1117015860944044060) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 51133398278171) (lf 125351037141050) (lf 51133398278171) (lf 51133398278171)) (node (lf 2007219) (lf 1022431475763118118) (lf 2007219) (lf 2007219))) (node (node (lf 1297054836503805968) (lf 94566456066055) (lf 8191147093527231856678) (lf 1297054836503805968)) (node (lf 127007486189767) (lf 94566456393772) (lf 127007486189767) (lf 127007486189767)) (node (lf 15101321423) (lf 1117005965339295822) (lf 15101321423) (lf 15101321423)) (node (lf 1024123) (lf 5903597691702104670220) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253511) (lf 3162407) (lf 5903651735997144842254) (lf 1253511)) (node (lf 3154485291) (lf 1135043453861691399) (lf 3154485291) (lf 3154485291)) (node (lf 52232238784583) (lf 1026919677798301748) (lf 52232238784583) (lf 52232238784583)) (node (lf 135805324288167) (lf 8486529217773582450784) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436088337) (lf 3375445) (lf 6125039693076896153626) (lf 5436088337)) (node (lf 12148170899) (lf 123151745237020) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 8456192054) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389500973) (lf 1022438071759241238) (lf 8389500973) (lf 8389500973))) (node (node (lf 50031738707979) (lf 3539325) (lf 7674674284960909033504) (lf 50031738707979)) (node (lf 139100905971885) (lf 1026915279751725100) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810525) (lf 1035951066443415610) (lf 1810525) (lf 1810525)) (node (lf 8389566565) (lf 1044959919931719728) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013838499) (lf 1008905281503756340) (lf 7305757426680649449520) (lf 12013838499)) (node (lf 5973286981) (lf 1116987274044571692) (lf 5973286981) (lf 5973286981)) (node (lf 6510338081) (lf 9298167932724164952142) (lf 6510338081) (lf 6510338081)) (node (lf 8523800671) (lf 8559964867118130970636) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1812045835) (lf 3309873) (lf 7305703364793423233038) (lf 1812045835)) (node (lf 90671650296583557193433100) (lf 981879282806915100) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 122609439662223) (lf 918833285667848244) (lf 122609439662223) (lf 122609439662223)) (node (lf 66527500738633) (lf 1117019159881777254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 417811) (lf 3490139) (lf 7305703371390492999706) (lf 417811)) (node (lf 9002857885867424759972) (lf 113255335444508) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1135026961187029046) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523735119) (lf 1044959918455324698) (lf 8523735119) (lf 8523735119))) (node (node (lf 4093911069) (lf 9060139036) (lf 8117459193125526880288) (lf 4093911069)) (node (lf 13356277955) (lf 94561892745260) (lf 13356277955) (lf 13356277955)) (node (lf 68725987057693) (lf 8043708269816829296716) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121147447) (lf 990895278759051324) (lf 8121147447) (lf 8121147447))) (node (node (lf 125905692565667) (lf 138547391594554) (lf 8560226095687728234544) (lf 125905692565667)) (node (lf 8560262142083443769540) (lf 136347495383086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123710025113761) (lf 1008926169741606996) (lf 123710025113761) (lf 123710025113761)) (node (lf 3416479) (lf 7231844329804901122060) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 8560009903114404757516) (lf 155655)) (node (lf 125906229502117) (lf 112159112200268) (lf 7969930289725995352120) (lf 125906229502117)) (node (lf 5167996939) (lf 981896874993221678) (lf 5167996939) (lf 5167996939)) (node (lf 1013431976714764496) (lf 1026943867054456916) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10403029131) (lf 3408183) (lf 7674674275065304383502) (lf 10403029131)) (node (lf 97318390292645) (lf 1135001672419213340) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297806) (lf 9150503893848021368884) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136904835915977) (lf 1022395190134030348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161207443) (lf 3514795) (lf 8117396139432208695322) (lf 14161207443)) (node (lf 31339772796967) (lf 1035941170838618140) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 123153758814262) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 909417) (lf 846764697520144416) (lf 909417) (lf 909417))) (node (node (lf 4093878285) (lf 113258757996572) (lf 8191291205416773091360) (lf 4093878285)) (node (lf 8338874188302428700867) (lf 1135001672419295276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890977997) (lf 963882476215369804) (lf 123709890977997) (lf 123709890977997)) (node (lf 7986798647) (lf 1022425980218163268) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204363) (lf 3326223) (lf 6936804511016068513804) (lf 1204363)) (node (lf 1035920284480454790) (lf 138547391594580) (lf 7674737355146901635140) (lf 1035920284480454790)) (node (lf 51132727140365) (lf 136347495596078) (lf 51132727140365) (lf 51132727140365)) (node (lf 59930430971941) (lf 9150566962934502342742) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9887797121271134814221) (lf 3547567) (lf 6493974572352735019030) (lf 9887797121271134814221)) (node (lf 8707655931444491223180) (lf 98959670804508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 8265105214304626065460) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811083) (lf 1022439170599796748) (lf 811083) (lf 811083))) (node (node (lf 10256777044238889312262) (lf 3342697) (lf 8191345245313766752282) (lf 10256777044238889312262)) (node (lf 12416622761) (lf 1117010363385823260) (lf 12416622761) (lf 12416622761)) (node (lf 136903762043033) (lf 112158642372666) (lf 136903762043033) (lf 136903762043033)) (node (lf 958515) (lf 1022425978070679588) (lf 958515) (lf 958515))) (node (node (lf 14966546583) (lf 810742499852582956) (lf 7231970443788607258660) (lf 14966546583)) (node (lf 1026932878649892996) (lf 918828890439909420) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 52232909938767) (lf 9298167931624653324364) (lf 52232909938767) (lf 52232909938767)) (node (lf 136905775325369) (lf 1044959922079203408) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1368199) (lf 3375389) (lf 8191327223218675843084) (lf 1368199)) (node (lf 11879653543) (lf 1035953267547095140) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 1135033558256893998) (lf 130306155323533) (lf 130306155323533)) (node (lf 9003056068993060733092) (lf 9298167939321234718810) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13892706443) (lf 3375437) (lf 8117360108436166410262) (lf 13892706443)) (node (lf 11879686313) (lf 119852807667740) (lf 11879686313) (lf 11879686313)) (node (lf 5973385299) (lf 9298185932829023305780) (lf 5973385299) (lf 5973385299)) (node (lf 1663147) (lf 1044959917650018318) (lf 1663147) (lf 1663147))) (node (node (lf 5973155865) (lf 3252619) (lf 8191102054232423186464) (lf 5973155865)) (node (lf 68723570860085) (lf 1135032458745249820) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584816600607743361050) (lf 1008923970718318650) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056403) (lf 1044959919260631078) (lf 2056403) (lf 2056403))) (node (node (lf 10625756950164750401552) (lf 123154228576302) (lf 8117504232420335550502) (lf 10625756950164750401552)) (node (lf 7896134315035445444742) (lf 981879285223211052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1008928926708973774) (lf 8412679181188222074958) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 2056411) (lf 8117206980551277395980) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384581) (lf 3375405) (lf 7674566188674247294990) (lf 1384581)) (node (lf 11611234443) (lf 138547391611004) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 927840484519788596) (lf 52232104501263) (lf 52232104501263)) (node (lf 9076843046387410583718) (lf 1035951068054077536) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940559) (lf 3490135) (lf 7674566195271317061658) (lf 14026940559)) (node (lf 3557187621) (lf 8456192028) (lf 3557187621) (lf 3557187621)) (node (lf 103367511405016791359471638) (lf 112158642372662) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980484301) (lf 1022407285701640218) (lf 16980484301) (lf 16980484301))) (node (node (lf 119857170497674) (lf 3473791) (lf 7231970441589584003104) (lf 119857170497674)) (node (lf 1515697) (lf 810742494819418156) (lf 1515697) (lf 1515697)) (node (lf 51133398294605) (lf 1117018059967332410) (lf 51133398294605) (lf 51133398294605)) (node (lf 7852433461) (lf 1022435875017654328) (lf 7852433461) (lf 7852433461))) (node (node (lf 1351717) (lf 98964973010996) (lf 8560136023695180660784) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 1008905279020367918) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 53332555735073) (lf 9298194954321929224270) (lf 53332555735073) (lf 53332555735073)) (node (lf 1040505) (lf 6936669403027247153164) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 6494001588452941152268) (lf 548875)) (node (lf 8412526040113556504708) (lf 1135019265344110668) (lf 7674728343549600366652) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 112158642372654) (lf 13893214411) (lf 13893214411)) (node (lf 1013431976446263456) (lf 123153758814292) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11476787339) (lf 3178809) (lf 7674728318260832927758) (lf 11476787339)) (node (lf 103915460059277) (lf 3892690972) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 8265069185507607035956) (lf 53331750412365) (lf 53331750412365)) (node (lf 1117020816129425608) (lf 1022405085738827788) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5704687635) (lf 3457381) (lf 8117414153830718210074) (lf 5704687635)) (node (lf 30239992635415) (lf 117653516222492) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 1135033558256894006) (lf 66526426882133) (lf 66526426882133)) (node (lf 909361) (lf 1022431475360464928) (lf 909361) (lf 909361))) (node (node (lf 10805797015) (lf 123154362794012) (lf 8191345248612301635616) (lf 10805797015)) (node (lf 55531042054213) (lf 963864884029112364) (lf 55531042054213) (lf 55531042054213)) (node (lf 1135030266232520908) (lf 1035940071327039564) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16577781975) (lf 1022438074846249028) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 3277077) (lf 7674692288364302270476) (lf 1597587)) (node (lf 1384489) (lf 9060728916) (lf 8191345268403510935620) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 1135024762163740718) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 107598678076773038304280612) (lf 9298167937122211463254) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 774698310208405636) (lf 3195205) (lf 7969714098252183502870) (lf 774698310208405636)) (node (lf 26941189316623) (lf 98961684070428) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229187940496) (lf 963869284760207412) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1958125) (lf 1022408384407977998) (lf 1958125) (lf 1958125))) (node (node (lf 14429642899) (lf 3457387) (lf 6789140497428692369440) (lf 14429642899)) (node (lf 136901614280857) (lf 1026940568519524380) (lf 136901614280857) (lf 136901614280857)) (node (lf 1008925627905540248) (lf 1035941170838618170) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 811059) (lf 1044959919126413348) (lf 811059) (lf 811059))) (node (node (lf 1237135) (lf 94567060160556) (lf 7674728330355460833316) (lf 1237135)) (node (lf 56630687899719) (lf 9298086849239174463532) (lf 56630687899719) (lf 56630687899719)) (node (lf 12913153249393756520526) (lf 9298194953222417596492) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 136904835801273) (lf 1044959922616074328) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335889) (lf 3244321) (lf 5903633721598635327502) (lf 335889)) (node (lf 12416524453) (lf 125353252077668) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898132676) (lf 138546921832494) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 57731273252903) (lf 9298185953719744233562) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731791) (lf 3539277) (lf 8117396137233185439766) (lf 2214731791)) (node (lf 3691421747) (lf 138546787041308) (lf 3691421747) (lf 3691421747)) (node (lf 7852466261) (lf 9298276004821570879540) (lf 7852466261) (lf 7852466261)) (node (lf 1024109) (lf 792716006044074006) (lf 1024109) (lf 1024109))) (node (node (lf 12416458905) (lf 3219847) (lf 7305703374689027883040) (lf 12416458905)) (node (lf 33538661785629) (lf 126452293746716) (lf 33538661785629) (lf 33538661785629)) (node (lf 121510733439131) (lf 1135024762163740730) (lf 121510733439131) (lf 121510733439131)) (node (lf 1728691) (lf 846773495223779376) (lf 1728691) (lf 1728691))) (node (node (lf 15100813457) (lf 138546786975751) (lf 6936804530807277813808) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 1008900882987483180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510338141) (lf 963883578411368526) (lf 6510338141) (lf 6510338141)) (node (lf 139104664395965) (lf 5903633720499123699724) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1646737) (lf 3522861) (lf 8560009904213916385294) (lf 1646737)) (node (lf 24741897609229) (lf 810742494416699420) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609573945543) (lf 1008905279020417076) (lf 122609573945543) (lf 122609573945543)) (node (lf 66527500755045) (lf 9150621013826612281444) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3277145) (lf 8560009910810986151962) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 981896874993221660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881991) (lf 119852807913526) (lf 122610110881991) (lf 122610110881991)) (node (lf 909415) (lf 1022424877887946778) (lf 909415) (lf 909415))) (node (node (lf 1946378253) (lf 3309953) (lf 8191201133424225517600) (lf 1946378253)) (node (lf 12685090977) (lf 7896017206044386557996) (lf 12685090977) (lf 12685090977)) (node (lf 51133398229021) (lf 1135033558256894010) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980549861) (lf 882808887701962812) (lf 16980549861) (lf 16980549861))) (node (node (lf 10773132750418941878306) (lf 138547525812278) (lf 8117450194722365145136) (lf 10773132750418941878306)) (node (lf 15638012103) (lf 98964502642734) (lf 15638012103) (lf 15638012103)) (node (lf 6510288929) (lf 1135020364251758670) (lf 6510288929) (lf 6510288929)) (node (lf 1024097) (lf 8117261023746805940236) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 9518817198302440800262) (lf 3244301) (lf 6789194529629104635916) (lf 9518817198302440800262)) (node (lf 56628540153895) (lf 1135020364721520718) (lf 7969930291925018607676) (lf 56628540153895)) (node (lf 13893198019) (lf 1026933971449659438) (lf 13893198019) (lf 13893198019)) (node (lf 843875) (lf 125352782102612) (lf 843875) (lf 843875))) (node (node (lf 7453250302387237781643) (lf 3326265) (lf 8560181040999756775438) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 117653515911196) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 963869282075836468) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1117020816129196200) (lf 1022418279878557708) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1243022086335823890) (lf 3408231) (lf 8560172040397571784730) (lf 1243022086335823890)) (node (lf 1515577) (lf 126450682986524) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584173080) (lf 138546921832502) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 892977) (lf 1022439171941974048) (lf 892977) (lf 892977))) (node (node (lf 10805764239) (lf 136348368306204) (lf 6936768495413189017636) (lf 10805764239)) (node (lf 11953940565910847266882) (lf 1035922479140782124) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 138553499295948) (lf 9150548943038434689100) (lf 138553499295948) (lf 138553499295948)) (node (lf 66528440164409) (lf 1022435875957178438) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1351813) (lf 3211543) (lf 8560136003903971360780) (lf 1351813)) (node (lf 7046766631) (lf 1117012563281772634) (lf 8117540284307098763344) (lf 7046766631)) (node (lf 114912724082829) (lf 1117012562409111598) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307766132901) (lf 1026938371241181270) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 918828891648401540) (lf 3342661) (lf 8560027923010472411158) (lf 918828891648401540)) (node (lf 11142328842871013457934) (lf 1026919677798285340) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 5704933443) (lf 9298140896832749518900) (lf 5704933443) (lf 5704933443)) (node (lf 1941675) (lf 1022420479036063758) (lf 1941675) (lf 1941675))) (node (node (lf 2214797335) (lf 3457393) (lf 8117306070738196004896) (lf 2214797335)) (node (lf 11585104750433446281258) (lf 119855223881756) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1117015867454455960) (lf 117653516222522) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2056437) (lf 1022420480646676518) (lf 2056437) (lf 2056437))) (node (node (lf 999887088542466190) (lf 1116987274514333740) (lf 6789194543922755797030) (lf 999887088542466190)) (node (lf 98531217821732469624815622) (lf 1008900880974118956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321435) (lf 963883575726997582) (lf 15101321435) (lf 15101321435)) (node (lf 9187586568371679461560) (lf 1044959922884509788) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598057) (lf 3195173) (lf 7305586271203111387150) (lf 598057)) (node (lf 15637881001) (lf 126452293746695) (lf 15637881001) (lf 15637881001)) (node (lf 8707854107422429315212) (lf 963869282075590708) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407277777095) (lf 9298276025712291807322) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473613) (lf 3244369) (lf 8117504223624242528278) (lf 3288473613)) (node (lf 3959840803) (lf 5637619740) (lf 3959840803) (lf 3959840803)) (node (lf 52232775721043) (lf 125351036928054) (lf 52232775721043) (lf 52232775721043)) (node (lf 7315693645) (lf 1022425977131155478) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269787) (lf 3441021) (lf 8191147090228696973344) (lf 1269787)) (node (lf 12685058221) (lf 810742494416715820) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029609626) (lf 1135026961187029050) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121131109) (lf 1022435874480783408) (lf 8121131109) (lf 8121131109))) (node (node (lf 2617548835) (lf 918833288956182580) (lf 8191183127821809025072) (lf 2617548835)) (node (lf 5973286983) (lf 9298194935630231552044) (lf 5973286983) (lf 5973286983)) (node (lf 53332690018337) (lf 9298140911126400680014) (lf 53332690018337) (lf 53332690018337)) (node (lf 1139548161054572732) (lf 7674521151578461880332) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 7379454317793767374980) (lf 3522863) (lf 6789194530728616263694) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 927836086473162780) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 1135006070465839156) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121032805) (lf 1117018060370149476) (lf 8121032805) (lf 8121032805))) (node (node (lf 1204243) (lf 3391835) (lf 8117315074638915878938) (lf 1204243)) (node (lf 103916265447589) (lf 1117004865827602460) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 1135024762163740726) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523735143) (lf 1022438072027676698) (lf 8523735143) (lf 8523735143))) (node (node (lf 51129237069837) (lf 98964972404764) (lf 8117450185926272122912) (lf 51129237069837)) (node (lf 4765294659) (lf 9150395803058917769260) (lf 4765294659) (lf 4765294659)) (node (lf 53332555767837) (lf 138546921832506) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523817079) (lf 1022431477239513148) (lf 8523817079) (lf 8523817079))) (node (node (lf 95119098552483) (lf 125353251864634) (lf 8560181059691454447664) (lf 95119098552483)) (node (lf 14564335817) (lf 5637619758) (lf 14564335817) (lf 14564335817)) (node (lf 123710025212065) (lf 1117010363385823316) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195139) (lf 6493974566855176880140) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 7674638245168773726220) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 123154228576340) (lf 8117540273311982485564) (lf 88859811084653856798556166)) (node (lf 14698504331) (lf 117653516222510) (lf 14698504331) (lf 14698504331)) (node (lf 1892579) (lf 1135043453861691476) (lf 1892579) (lf 1892579))) (node (node (lf 42334217805837) (lf 3473723) (lf 5903651740395191353366) (lf 42334217805837)) (node (lf 130303739076749) (lf 126450682675228) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573265) (lf 1116991671688134708) (lf 123709085573265) (lf 123709085573265)) (node (lf 892971) (lf 1022425976460066828) (lf 892971) (lf 892971))) (node (node (lf 1237015) (lf 3211625) (lf 7969930273233320935450) (lf 1237015)) (node (lf 11511025036863824265240) (lf 981902372551442460) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509769) (lf 1008918473160097850) (lf 123709622509769) (lf 123709622509769)) (node (lf 663601) (lf 1022418281489170468) (lf 663601) (lf 663601))) (node (node (lf 14966595727) (lf 8926511132) (lf 8560081973902582349860) (lf 14966595727)) (node (lf 918844288368394372) (lf 918828887621337132) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 69825498701915) (lf 9150566957436944203852) (lf 69825498701915) (lf 69825498701915)) (node (lf 66527500640313) (lf 1022435876628267088) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 319495) (lf 3326231) (lf 8560181039900245147660) (lf 319495)) (node (lf 3825606697) (lf 1135030260326170720) (lf 8560289163674697580624) (lf 3825606697)) (node (lf 130306155323589) (lf 1135030259721961518) (lf 130306155323589) (lf 130306155323589)) (node (lf 134705543946405) (lf 9298276023513268551766) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 81605370723237347941498886) (lf 3260743) (lf 6789194535126662774806) (lf 81605370723237347941498886)) (node (lf 3288719377) (lf 98964502642716) (lf 3288719377) (lf 3288719377)) (node (lf 14430134467) (lf 9150593965840568942644) (lf 14430134467) (lf 14430134467)) (node (lf 1958059) (lf 1022435872199081998) (lf 1958059) (lf 1958059))) (node (node (lf 466969) (lf 3424627) (lf 6936723457217891975200) (lf 466969)) (node (lf 11585104749883086422042) (lf 1135030259721961500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909840411) (lf 126450682986554) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023651) (lf 1022435873809694758) (lf 2023651) (lf 2023651))) (node (node (lf 10625756950164750401552) (lf 98964972404782) (lf 8560081975002093977638) (lf 10625756950164750401552)) (node (lf 118211393151171) (lf 9150548925446248644652) (lf 118211393151171) (lf 118211393151171)) (node (lf 122610245099727) (lf 1135020364117213262) (lf 122610245099727) (lf 122610245099727)) (node (lf 1040507) (lf 6493893502061884063756) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384583) (lf 3211559) (lf 7231817309306648477710) (lf 1384583)) (node (lf 3959791659) (lf 1135043454599921784) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 1035926877187260468) (lf 44535523106831) (lf 44535523106831)) (node (lf 128108608413863) (lf 9150612004428334268512) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3424597) (lf 6493974574551758274586) (lf 5436219409)) (node (lf 98968060313746) (lf 125351036928028) (lf 98968060313746) (lf 98968060313746)) (node (lf 48934106488855) (lf 112155823800374) (lf 48934106488855) (lf 48934106488855)) (node (lf 7315497005) (lf 1022439171270885398) (lf 7315497005) (lf 7315497005))) (node (node (lf 10404224881745549475850) (lf 3359103) (lf 7969822190140798730272) (lf 10404224881745549475850)) (node (lf 138551150149804) (lf 1116987273641312300) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332555817045) (lf 1117015860944044090) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389566549) (lf 846777891659677752) (lf 8389566549) (lf 8389566549))) (node (node (lf 11476983971) (lf 1026919680013271092) (lf 7674692308155511570480) (lf 11476983971)) (node (lf 7047028805) (lf 1135001672554086444) (lf 7047028805) (lf 7047028805)) (node (lf 53332555800657) (lf 1008919574685155406) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544902529118) (lf 5903651734897633214476) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2885787659) (lf 3375413) (lf 7674638246268285353998) (lf 2885787659)) (node (lf 90673421238059478307651620) (lf 1008900880973791260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405532684431) (lf 7896125296833490157620) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121032777) (lf 1135033558391292006) (lf 8121032777) (lf 8121032777))) (node (node (lf 679955) (lf 3539291) (lf 7674638252865355120666) (lf 679955)) (node (lf 1098981675520925874) (lf 963883575726948380) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798002144061571270) (lf 119855223881782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523735087) (lf 1022407286104293408) (lf 8523735087) (lf 8523735087))) (node (node (lf 6241394717) (lf 8925954076) (lf 8191246169420499304480) (lf 6241394717)) (node (lf 13624713411) (lf 94563637575724) (lf 13624713411) (lf 13624713411)) (node (lf 68725718556749) (lf 8265069198701746569292) (lf 68725718556749) (lf 68725718556749)) (node (lf 8523800679) (lf 1022438074309378108) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229436579) (lf 138547525812282) (lf 8191345257408394657840) (lf 125906229436579)) (node (lf 1663051) (lf 138546787074094) (lf 1663051) (lf 1663051)) (node (lf 123709890961617) (lf 1026940568519524436) (lf 123709890961617) (lf 123709890961617)) (node (lf 3449251) (lf 7674566187574735667212) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548871) (lf 3211529) (lf 6493992581253686394892) (lf 548871)) (node (lf 6641602578041397330052) (lf 112159246417996) (lf 8117504242315940200504) (lf 6641602578041397330052)) (node (lf 6107553867) (lf 1008918473160097838) (lf 6107553867) (lf 6107553867)) (node (lf 8302034753247350751392) (lf 1035951066443415636) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476770955) (lf 3424567) (lf 8117396132835138928654) (lf 11476770955)) (node (lf 97318390292621) (lf 94566456066076) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125265038) (lf 918833288486420532) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136904835915945) (lf 675616916563476492) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013756563) (lf 3375461) (lf 8191183115727181119514) (lf 12013756563)) (node (lf 31339772796951) (lf 1117005965339246620) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 1035953265466703926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7449944145) (lf 1022420480244023328) (lf 7449944145) (lf 7449944145))) (node (node (lf 6241361933) (lf 8926167068) (lf 8560226086891635212320) (lf 6241361933)) (node (lf 1613893) (lf 94566456148012) (lf 1613893) (lf 1613893)) (node (lf 139103322218715) (lf 981896874993287244) (lf 139103322218715) (lf 139103322218715)) (node (lf 7986667575) (lf 1022431477776384068) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 3178773) (lf 7674674273965792755724) (lf 1335435)) (node (lf 1035920284480454790) (lf 138547525812308) (lf 8191246189211708604484) (lf 1035920284480454790)) (node (lf 51132458639373) (lf 138546787287086) (lf 51132458639373) (lf 51132458639373)) (node (lf 57731139018789) (lf 9298140915524447191126) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112709673787531) (lf 3359043) (lf 6789122477532624715798) (lf 112709673787531)) (node (lf 8707709976289488486540) (lf 98959939239964) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 8412679166894570913844) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811051) (lf 1044959917515800588) (lf 811051) (lf 811051))) (node (node (lf 10268893331) (lf 3359083) (lf 8560280126788628873242) (lf 10268893331)) (node (lf 12416622745) (lf 1135024762163740700) (lf 12416622745) (lf 12416622745)) (node (lf 136904298930377) (lf 963883575726948410) (lf 136904298930377) (lf 136904298930377)) (node (lf 974947) (lf 1022431475628900388) (lf 974947) (lf 974947))) (node (node (lf 1269903) (lf 810742499986800684) (lf 7674692301558441803812) (lf 1269903)) (node (lf 1630279) (lf 927836086876094508) (lf 1630279) (lf 1630279)) (node (lf 69825364451415) (lf 1008918475173527628) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238745) (lf 1130531063778312272) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1630343) (lf 3490077) (lf 8191345237617185357836) (lf 1630343)) (node (lf 12416524455) (lf 1035953267681312868) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 126452293746734) (lf 121509793800333) (lf 121509793800333)) (node (lf 9003074083391570215076) (lf 1008926171754922074) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927820697673220230) (lf 3440973) (lf 8191147084731138834454) (lf 927820697673220230)) (node (lf 11879686289) (lf 123151745204252) (lf 11879686289) (lf 11879686289)) (node (lf 6241820755) (lf 1026919679543509044) (lf 6241820755) (lf 6241820755)) (node (lf 9224444023323630321834) (lf 1022401787874983958) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10805780631) (lf 3408249) (lf 6789194540624220913696) (lf 10805780631)) (node (lf 33539064438813) (lf 125352782102556) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825607806998102042) (lf 1026938369496236090) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056371) (lf 1022418282294476848) (lf 2056371) (lf 2056371))) (node (node (lf 1319065) (lf 125353251864622) (lf 8191291208715307974694) (lf 1319065)) (node (lf 8486430125394151096454) (lf 8412724198492798189612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1843297) (lf 8486466157483194499150) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 8190993956846249820172) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646725) (lf 3440941) (lf 7969714093854136991758) (lf 1646725)) (node (lf 94569476931722) (lf 138546921832455) (lf 94569476931722) (lf 94569476931722)) (node (lf 100949364644900102929465414) (lf 98961684119604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9076870067985174806694) (lf 9298276029010826690656) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 3178841) (lf 7969714100451206758426) (lf 10805715085)) (node (lf 4094107701) (lf 927853678659469340) (lf 4094107701) (lf 4094107701)) (node (lf 122610110882003) (lf 1026933971449659446) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980484269) (lf 1022413882771505178) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214830107) (lf 3506559) (lf 7674692299359418548256) (lf 2214830107)) (node (lf 1515681) (lf 7527082324569524437036) (lf 1515681) (lf 1515681)) (node (lf 68725718605909) (lf 1135032458745249850) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980582645) (lf 1022438074040942648) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528357404707) (lf 8925954102) (lf 7305793455477668479024) (lf 55528357404707)) (node (lf 13490512069) (lf 1026919677798285358) (lf 13490512069) (lf 13490512069)) (node (lf 6510321697) (lf 1035941172449427534) (lf 6510321697) (lf 6510321697)) (node (lf 8523817057) (lf 7305604284502109274124) (lf 8523817057) (lf 8523817057))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 6936723446222775697420) (lf 286739)) (node (lf 8412526040113757855876) (lf 112159112544332) (lf 8191237177614407335996) (lf 8412526040113757855876)) (node (lf 13758980291) (lf 113255335444526) (lf 13758980291) (lf 13758980291)) (node (lf 1013430876934635680) (lf 1035953265466703956) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 13624270987) (lf 3227961) (lf 8191237152325639897102) (lf 13624270987)) (node (lf 103915728511141) (lf 112155286683676) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465229) (lf 9150512901047276126260) (lf 5436465229) (lf 5436465229)) (node (lf 1117020816129425576) (lf 1022407284762116108) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5704491033) (lf 3506533) (lf 8191201130125690634266) (lf 5704491033)) (node (lf 11437512781245968695334) (lf 119852807913500) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 66526963769429) (lf 126452293746742) (lf 66526963769429) (lf 66526963769429)) (node (lf 7449747505) (lf 1022435873407041568) (lf 7449747505) (lf 7449747505))) (node (node (lf 10805797007) (lf 125353251864604) (lf 8560280130087163756576) (lf 10805797007)) (node (lf 55531042086981) (lf 981879282807029804) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160135155916) (lf 1117004865827668044) (lf 123160135155916) (lf 123160135155916)) (node (lf 2039929) (lf 1022439174357893188) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 3293461) (lf 7969840193544191967244) (lf 1597603)) (node (lf 2751782949) (lf 1135024762768031830) (lf 8560289157077627813956) (lf 2751782949)) (node (lf 100344827939107644646129676) (lf 117656200593454) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 107598678058756990325784612) (lf 1008923972731666518) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 918813498284261508) (lf 3227973) (lf 8117288050842128351254) (lf 918813498284261508)) (node (lf 25841409253391) (lf 963869282075574300) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 8265123228703135580212) (lf 1728595) (lf 1728595)) (node (lf 1941731) (lf 1022413881966198798) (lf 1941731) (lf 1941731))) (node (node (lf 963853893275631750) (lf 3506539) (lf 6936714450018637217824) (lf 963853893275631750)) (node (lf 16711622825) (lf 1035947767908483100) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454570648) (lf 1117005965339246650) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 679987) (lf 1022413883576811558) (lf 679987) (lf 679987))) (node (node (lf 14966513807) (lf 94566926155820) (lf 7969876235535350530084) (lf 14966513807)) (node (lf 56630687948871) (lf 927836089694666796) (lf 56630687948871) (lf 56630687948871)) (node (lf 12913288357932668993614) (lf 9298276018015710412876) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1121531563521933528) (lf 999920070199853148) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 598033) (lf 3277089) (lf 6124994650483552600078) (lf 598033)) (node (lf 15637749925) (lf 125353386295396) (lf 15637749925) (lf 15637749925)) (node (lf 8117504253868195217548) (lf 98959939256372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108203214782563847118798918) (lf 1026940570264436826) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473615) (lf 3408207) (lf 8560117995003019984918) (lf 3288473615)) (node (lf 3959857203) (lf 8456159260) (lf 3959857203) (lf 3959857203)) (node (lf 6241820741) (lf 1116991672091082804) (lf 6241820741) (lf 6241820741)) (node (lf 893005) (lf 846759199962005526) (lf 893005) (lf 893005))) (node (node (lf 14563942553) (lf 3375485) (lf 7674638256163890004000) (lf 14563942553)) (node (lf 68723570810925) (lf 1135043453861691420) (lf 68723570810925) (lf 68723570810925)) (node (lf 121510733373595) (lf 117656200593466) (lf 121510733373595) (lf 121510733373595)) (node (lf 9224480056518695862450) (lf 1130506872374657072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1843361) (lf 138547525812270) (lf 7231952435987167510576) (lf 1843361)) (node (lf 1646665) (lf 9150611975841031946284) (lf 1646665) (lf 1646665)) (node (lf 53332690051105) (lf 8265123242996786741326) (lf 53332690051105) (lf 53332690051105)) (node (lf 139104127525053) (lf 6124994649384040972300) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1384601) (lf 3408175) (lf 7231862345302922264590) (lf 1384601)) (node (lf 33538124898317) (lf 94561624227868) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 1026919677798334516) (lf 131405666967751) (lf 131405666967751)) (node (lf 57731273498665) (lf 9298194966416557129828) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027071633) (lf 3293529) (lf 6493992588950267789338) (lf 14027071633)) (node (lf 103916265447603) (lf 1008918473160097820) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653084887) (lf 123151745450038) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040495) (lf 1022425977399590938) (lf 1040495) (lf 1040495))) (node (node (lf 4093878299) (lf 94566925828124) (lf 8560136014899087638560) (lf 4093878299)) (node (lf 12685025441) (lf 8043591158634331406380) (lf 12685025441) (lf 12685025441)) (node (lf 68725718605853) (lf 126452293746746) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549813) (lf 1022424880169648188) (lf 16980549813) (lf 16980549813))) (node (node (lf 10773348923201055662114) (lf 9060728886) (lf 8560172052492199690288) (lf 10773348923201055662114)) (node (lf 14027399365) (lf 138546787041326) (lf 14027399365) (lf 14027399365)) (node (lf 6510223393) (lf 1008923970718318676) (lf 6510223393) (lf 6510223393)) (node (lf 991329) (lf 8191048000041778364428) (lf 991329) (lf 991329))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 6936768482219049484300) (lf 1138821)) (node (lf 56628540137507) (lf 1135020364855738446) (lf 8117504244514963456060) (lf 56628540137507)) (node (lf 14698537163) (lf 1117005965339246638) (lf 14698537163) (lf 14698537163)) (node (lf 811075) (lf 1117019159478976596) (lf 811075) (lf 811075))) (node (node (lf 1155085) (lf 3359035) (lf 8117504219226196017166) (lf 1155085)) (node (lf 130304007577741) (lf 119852807602204) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 981883680853753908) (lf 123709085573325) (lf 123709085573325)) (node (lf 1117020815994978472) (lf 846753702403866636) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1243039678521868306) (lf 3424615) (lf 7674737332057157451802) (lf 1243039678521868306)) (node (lf 31339772813353) (lf 136347495596060) (lf 31339772813353) (lf 31339772813353)) (node (lf 103972048106303450790821912) (lf 927853678659469370) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 860241) (lf 1044959918857977888) (lf 860241) (lf 860241))) (node (node (lf 1319063) (lf 136348502523932) (lf 7231916400593078714404) (lf 1319063)) (node (lf 11953940565911115702338) (lf 1116987273641410604) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1826911) (lf 9298122895628379537484) (lf 1826911) (lf 1826911)) (node (lf 8121032793) (lf 1022438074980466758) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1613957) (lf 3227927) (lf 7674728317161321299980) (lf 1613957)) (node (lf 3288670245) (lf 1135026961791287386) (lf 8191327260602071187536) (lf 3288670245)) (node (lf 112713566560397) (lf 1135026961187029038) (lf 112713566560397) (lf 112713566560397)) (node (lf 134705812644037) (lf 9150621006130030886998) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1171471) (lf 3162439) (lf 6789149499130388987926) (lf 1171471)) (node (lf 11142328842320922066958) (lf 1035926877187244060) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5704933395) (lf 981883683269722164) (lf 5704933395) (lf 5704933395)) (node (lf 1958115) (lf 1022424877082640398) (lf 1958115) (lf 1958115))) (node (node (lf 3825410071) (lf 3482023) (lf 8560027928508030550048) (lf 3825410071)) (node (lf 11585104750433446281242) (lf 1026943867054456860) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1794139) (lf 119852807913530) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 1022424878693253158) (lf 2007267) (lf 2007267))) (node (node (lf 1318945) (lf 1135001673023848492) (lf 6936768496512700645414) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 1026915279752036396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025162959) (lf 981897974504915022) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531562716496056) (lf 1044959923018727518) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 9740205152083657228294) (lf 3260709) (lf 7674521152677973508110) (lf 9740205152083657228294)) (node (lf 8560118009301034123428) (lf 126452897923174) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898083468) (lf 981883680853508148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407277777063) (lf 1117012562812010586) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 3260753) (lf 8560226081394077073430) (lf 5435957261)) (node (lf 3959840787) (lf 117653516009500) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 136347495383094) (lf 52232775721031) (lf 52232775721031)) (node (lf 7315693613) (lf 1022431474689376278) (lf 7315693613) (lf 7315693613))) (node (node (lf 50031738724379) (lf 3473789) (lf 8560081971703559094304) (lf 50031738724379)) (node (lf 16980091061) (lf 94563637510188) (lf 16980091061) (lf 16980091061)) (node (lf 9224362949183415074970) (lf 119855223881786) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8121131093) (lf 1022438073504071728) (lf 8121131093) (lf 8121131093))) (node (node (lf 11208532131) (lf 98964972666932) (lf 8560118009296671146032) (lf 11208532131)) (node (lf 7047028807) (lf 1035922480751755308) (lf 7047028807) (lf 7047028807)) (node (lf 6510338129) (lf 981897976920883278) (lf 6510338129) (lf 6510338129)) (node (lf 1139548160517701820) (lf 8117243009348296425484) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1138699) (lf 3244337) (lf 6936768483318561112078) (lf 1138699)) (node (lf 33538124849165) (lf 94563637493788) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 98964502691892) (lf 113813078204559) (lf 113813078204559)) (node (lf 7047258185) (lf 1135032458879664228) (lf 7047258185) (lf 7047258185))) (node (node (lf 188435) (lf 3440987) (lf 6789194537325686030362) (lf 188435)) (node (lf 134702591025317) (lf 1135019264605519900) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 117656200593462) (lf 135804250415255) (lf 135804250415255)) (node (lf 7449927759) (lf 1130524463084568602) (lf 7449927759) (lf 7449927759))) (node (node (lf 51131384569883) (lf 98959536390151) (lf 8560172043696106668064) (lf 51131384569883)) (node (lf 5033730115) (lf 9297969755648862617644) (lf 5033730115) (lf 5033730115)) (node (lf 68725987057741) (lf 927853679062138956) (lf 68725987057741) (lf 68725987057741)) (node (lf 8121147495) (lf 972880880249536572) (lf 8121147495) (lf 8121147495))) (node (node (lf 99517145063587) (lf 125353386082362) (lf 8117504237917893689392) (lf 99517145063587)) (node (lf 15638077641) (lf 123151745237038) (lf 15638077641) (lf 15638077641)) (node (lf 123710025179345) (lf 1135024762163740756) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260675) (lf 6789122472035066576908) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 8117360102938608271372) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 123154362794068) (lf 8191327249606954909756) (lf 88859811120682653817520134)) (node (lf 1679437) (lf 119852807913518) (lf 1679437) (lf 1679437)) (node (lf 1859779) (lf 136347898544212) (lf 1859779) (lf 1859779))) (node (node (lf 9887652997286160605194) (lf 3506491) (lf 6493947550754970746902) (lf 9887652997286160605194)) (node (lf 130304812884109) (lf 136347495284764) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085556937) (lf 1135006070466052148) (lf 123709085556937) (lf 123709085556937)) (node (lf 909411) (lf 1022431474018287628) (lf 909411) (lf 909411))) (node (node (lf 10256632912558071889926) (lf 3228009) (lf 8117504225823265783834) (lf 10256632912558071889926)) (node (lf 94300641405253634983526424) (lf 1008923970718318620) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136904298930391) (lf 1035940071326974010) (lf 136904298930391) (lf 136904298930391)) (node (lf 13577299093589848621104) (lf 846766896543399972) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1826977) (lf 8455946247) (lf 7231952429390097743908) (lf 1826977)) (node (lf 8412634141899923931268) (lf 8043699245025388494892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690001999) (lf 9298140910026889052236) (lf 53332690001999) (lf 53332690001999)) (node (lf 113643491687329514818043960) (lf 1022438075651555408) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 581639) (lf 3162395) (lf 8117504218126684389388) (lf 581639)) (node (lf 7046832169) (lf 1135030260460388448) (lf 8191345279398627213400) (lf 7046832169)) (node (lf 114912724033677) (lf 123153758814254) (lf 114912724033677) (lf 114912724033677)) (node (lf 9003074085041039229124) (lf 1117010363788755030) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 9961593105863934074886) (lf 3293511) (lf 6936768487716607623190) (lf 9961593105863934074886)) (node (lf 3288703017) (lf 3892756508) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 9298167918430513791028) (lf 14430134419) (lf 14430134419)) (node (lf 1859787) (lf 1022438071222370318) (lf 1859787) (lf 1859787))) (node (node (lf 729113) (lf 3473779) (lf 7674593220167616217120) (lf 729113)) (node (lf 1548349) (lf 123153758814236) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 136347495596090) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023635) (lf 1022438072832983078) (lf 2023635) (lf 2023635))) (node (node (lf 1297089471455658008) (lf 8925954094) (lf 7674674288259443916838) (lf 1297089471455658008)) (node (lf 127007486173379) (lf 9298122878036193493036) (lf 127007486173379) (lf 127007486173379)) (node (lf 14967070935) (lf 113258154065998) (lf 14967070935) (lf 14967070935)) (node (lf 1007707) (lf 6936615359831718608908) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646727) (lf 3227943) (lf 6125039686479826386958) (lf 1646727)) (node (lf 3959808043) (lf 136348368355448) (lf 3959808043) (lf 3959808043)) (node (lf 61029271347279) (lf 1135006070465806388) (lf 61029271347279) (lf 61029271347279)) (node (lf 131407143297191) (lf 9298185957018279116896) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956877) (lf 3473749) (lf 6789122479731647971354) (lf 9731956877)) (node (lf 1482805) (lf 126450682773532) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 963882476215304246) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980484325) (lf 1044959918186889238) (lf 16980484325) (lf 16980484325))) (node (node (lf 10404368996933625331722) (lf 3383707) (lf 8117396142730743578656) (lf 10404368996933625331722)) (node (lf 1548473) (lf 1135001672419229740) (lf 1548473) (lf 1548473)) (node (lf 53332555817037) (lf 1135030259721961530) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389566517) (lf 1022420481854636088) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013854883) (lf 1116991672560844852) (lf 7969840213335401267248) (lf 12013854883)) (node (lf 5973352521) (lf 927840484519739438) (lf 5973352521) (lf 5973352521)) (node (lf 6510321753) (lf 9298185947122674466894) (lf 6510321753) (lf 6510321753)) (node (lf 8523849849) (lf 6125012663782550487052) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 5033271307) (lf 3424565) (lf 7969786151448175050766) (lf 5033271307)) (node (lf 90673421238059478307651596) (lf 1026915279751708700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125297862) (lf 8043699249423435006004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 108807751456828358694338600) (lf 1135043453995942008) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812127763) (lf 3162463) (lf 8117360110635189665818) (lf 1812127763)) (node (lf 1098979476296319140) (lf 981897974504865820) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8191327264458147414166) (lf 1026943867054456886) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7449731119) (lf 1022408385615937568) (lf 7449731119) (lf 7449731119))) (node (node (lf 33537319477261) (lf 112159112134684) (lf 8560181050895361425440) (lf 33537319477261)) (node (lf 14161584323) (lf 963864884029079596) (lf 14161584323) (lf 14161584323)) (node (lf 51132995575837) (lf 8412643151291691417676) (lf 51132995575837) (lf 51132995575837)) (node (lf 8523800663) (lf 999902478013808700) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413531813) (lf 8926511162) (lf 8560280138883256778800) (lf 99517413531813)) (node (lf 5302231115) (lf 8456192046) (lf 5302231115) (lf 5302231115)) (node (lf 123709890961569) (lf 1117012562409111636) (lf 123709890961569) (lf 123709890961569)) (node (lf 3514795) (lf 7969714092754625363980) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3227913) (lf 6936714439023520940044) (lf 155659)) (node (lf 8412490009117514285188) (lf 1117004866700378188) (lf 8117540271112959230008) (lf 8412490009117514285188)) (node (lf 6107521091) (lf 1117004865827602478) (lf 6107521091) (lf 6107521091)) (node (lf 1013431976714764448) (lf 1117015860944044116) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13624254603) (lf 3473719) (lf 8117414147233648443406) (lf 13624254603)) (node (lf 103915460059301) (lf 98959536537628) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 927840484922605620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136904835899593) (lf 1022399588180606988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161240211) (lf 3391845) (lf 7231970438291049119770) (lf 14161240211)) (node (lf 31339772698647) (lf 1135020364117164060) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1135032458745249846) (lf 1777753) (lf 1777753)) (node (lf 7449944113) (lf 1022424878290599968) (lf 7449944113) (lf 7449944113))) (node (node (lf 6241624093) (lf 5637373959) (lf 8117540257918819696672) (lf 6241624093)) (node (lf 46734412161093) (lf 927836086473277484) (lf 46734412161093) (lf 46734412161093)) (node (lf 139103053766861) (lf 1008918473160163404) (lf 139103053766861) (lf 139103053766861)) (node (lf 16712130791) (lf 936856482887630916) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597579) (lf 3195157) (lf 8117396131735627300876) (lf 1597579)) (node (lf 126455112851590) (lf 8926511188) (lf 8191291225207982391364) (lf 126455112851590)) (node (lf 100344827939109294114947140) (lf 8456405038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930162274341) (lf 981902374967394390) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 112711552835723) (lf 3490115) (lf 6936696430122569564182) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 918833285130780700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 9150548929844295155764) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 614443) (lf 1022399588314824718) (lf 614443) (lf 614443))) (node (node (lf 118207768879251) (lf 3391851) (lf 6125057710773940551712) (lf 118207768879251)) (node (lf 16711622837) (lf 117656200593436) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930329) (lf 1008919572671742010) (lf 136904298930329) (lf 136904298930329)) (node (lf 974899) (lf 1022435873675477028) (lf 974899) (lf 974899))) (node (node (lf 14966546575) (lf 94566925910060) (lf 8191201135623248773156) (lf 14966546575)) (node (lf 56629748359235) (lf 8043708252224643252268) (lf 56629748359235) (lf 56629748359235)) (node (lf 69825364451407) (lf 9150611993433217990732) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905641238713) (lf 1022438076188426328) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 139271) (lf 3178785) (lf 8560280119092047478796) (lf 139271)) (node (lf 15637749927) (lf 1117018060839911524) (lf 15637749927) (lf 15637749927)) (node (lf 130305886822541) (lf 1135043453861691438) (lf 130305886822541) (lf 130305886822541)) (node (lf 1892455) (lf 8486529214475047567450) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3457357) (lf 8560081966206000955414) (lf 1187857)) (node (lf 97318323159184) (lf 125351036895260) (lf 97318323159184) (lf 97318323159184)) (node (lf 6241853525) (lf 9298194940028278063156) (lf 6241853525) (lf 6241853525)) (node (lf 1941613) (lf 1022407285433204758) (lf 1941613) (lf 1941613))) (node (node (lf 12416393367) (lf 3449251) (lf 6936768493214165762080) (lf 12416393367)) (node (lf 68723570860077) (lf 1117019159478976540) (lf 68723570860077) (lf 68723570860077)) (node (lf 122610379350227) (lf 1035945568885194810) (lf 122610379350227) (lf 122610379350227)) (node (lf 1859795) (lf 846773493613166640) (lf 1859795) (lf 1859795))) (node (node (lf 15100813465) (lf 136348368306222) (lf 8560226090190170095654) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 9150593961442522431532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690051161) (lf 9150548944137946316878) (lf 53332690051161) (lf 53332690051161)) (node (lf 8389369917) (lf 8559928838321111941132) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1253521) (lf 3457325) (lf 8117288046444081840142) (lf 1253521)) (node (lf 1417261) (lf 138547525828732) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 963869282075623476) (lf 114912858300615) (lf 114912858300615)) (node (lf 1908841) (lf 1117015861346893920) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3211609) (lf 8117288053041151606810) (lf 11879456909)) (node (lf 3825639461) (lf 112155823800348) (lf 3825639461) (lf 3825639461)) (node (lf 119311441748167) (lf 1135020364117164086) (lf 119311441748167) (lf 119311441748167)) (node (lf 15906480301) (lf 846761398985261082) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888236557) (lf 3539327) (lf 7969840204539308245024) (lf 18143888236557)) (node (lf 1450145) (lf 7600869300864496861228) (lf 1450145) (lf 1450145)) (node (lf 51133398294557) (lf 125352782102586) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712114405) (lf 1022439173552586808) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894308389) (lf 123154362794038) (lf 7674728336952530599984) (lf 55528894308389)) (node (lf 14027399367) (lf 1116991671687872558) (lf 14027399367) (lf 14027399367)) (node (lf 6510288977) (lf 9298276019115222040654) (lf 6510288977) (lf 6510288977)) (node (lf 1040481) (lf 7674539165976971395084) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 8117315066942334484492) (lf 548883)) (node (lf 1368103) (lf 112158642372615) (lf 8560172059089269456956) (lf 1368103)) (node (lf 14698520779) (lf 981897974504865838) (lf 14698520779) (lf 14698520779)) (node (lf 1859683) (lf 1117018059967332436) (lf 1859683) (lf 1859683))) (node (node (lf 11476885643) (lf 3277113) (lf 8560172033800502018062) (lf 11476885643)) (node (lf 97318390243469) (lf 113254932529180) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223439) (lf 9298086853637220974644) (lf 6510223439) (lf 6510223439)) (node (lf 1049465172316979368) (lf 1022408384273760268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5704687641) (lf 3539301) (lf 8560136011600552755226) (lf 5704687641)) (node (lf 11437512781245968695318) (lf 123151745450012) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 66526426865689) (lf 1135043453861691446) (lf 66526426865689) (lf 66526426865689)) (node (lf 893033) (lf 1022438072430329888) (lf 893033) (lf 893033))) (node (node (lf 1319067) (lf 125353386082332) (lf 8560289137286418513952) (lf 1319067)) (node (lf 11953868503918762827842) (lf 1008900880973905964) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 138553499295962) (lf 1135019264605585484) (lf 138553499295962) (lf 138553499295962)) (node (lf 66528440295513) (lf 1044959921273897028) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 7158066364012550996100) (lf 3326229) (lf 8117414146134136815628) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 1135024762902249558) (lf 8560226107782356140102) (lf 3288670247)) (node (lf 100344827939109294114897932) (lf 1008926169741606958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 107598678076771388835266596) (lf 8486529212276024311894) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7527046280383705464964) (lf 3260741) (lf 8191075027137100775446) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 981883680853491740) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 8412697181293080428596) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 1022418280012775438) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 3539307) (lf 7231862355198526914592) (lf 1253401)) (node (lf 16711622809) (lf 1117012562409111580) (lf 16711622809) (lf 16711622809)) (node (lf 1117012018962432152) (lf 1135020364117164090) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 111830139851395718072385586) (lf 1022418281623388198) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1826967) (lf 1026915281966759980) (lf 8117450188125295378468) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 963864884029325356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025195735) (lf 1117004866230616140) (lf 123710025195735) (lf 123710025195735)) (node (lf 1121531563521933496) (lf 1022439175968505948) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 335897) (lf 3326241) (lf 6493929531958414721038) (lf 335897)) (node (lf 12416589993) (lf 1135033558995271782) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 918833285130797108) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108203214782563847118798886) (lf 9298194960918998990938) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957263) (lf 3457359) (lf 7674692293861860409366) (lf 5435957263)) (node (lf 3557187619) (lf 112155286781980) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400632900) (lf 1135006070600597556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 892973) (lf 1022420479572934678) (lf 892973) (lf 892973))) (node (node (lf 14564139161) (lf 3391869) (lf 7969786161343779700768) (lf 14564139161)) (node (lf 68723570810909) (lf 136347898544156) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956933029675210) (lf 1035947767908483130) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2007157) (lf 1022424879364341808) (lf 2007157) (lf 2007157))) (node (node (lf 15100813457) (lf 8926511150) (lf 7305739412282139934768) (lf 15100813457)) (node (lf 4899528773) (lf 9298185928430976794668) (lf 4899528773) (lf 4899528773)) (node (lf 53332690018385) (lf 8412697195586731589710) (lf 53332690018385) (lf 53332690018385)) (node (lf 1139548161054703836) (lf 6493929530858903093260) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1646745) (lf 3440943) (lf 7305658328797149446158) (lf 1646745)) (node (lf 33538393350181) (lf 94561892663324) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858267791) (lf 1035926877187293236) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121032807) (lf 1035953267077333092) (lf 8121032807) (lf 8121032807))) (node (node (lf 14027202705) (lf 3342681) (lf 6936714446720102334490) (lf 14027202705)) (node (lf 101716973740197) (lf 1026932871938015260) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881943) (lf 138546787287094) (lf 122610110881943) (lf 122610110881943)) (node (lf 909391) (lf 1022431474957811738) (lf 909391) (lf 909391))) (node (node (lf 6241361947) (lf 8925855772) (lf 7305793446681575456800) (lf 6241361947)) (node (lf 12416589985) (lf 8264952087519248678956) (lf 12416589985) (lf 12416589985)) (node (lf 53332555767885) (lf 1135043453861691450) (lf 53332555767885) (lf 53332555767885)) (node (lf 16443547829) (lf 891816086956720188) (lf 16443547829) (lf 16443547829))) (node (node (lf 10773348927599102173218) (lf 112159112134714) (lf 7674737344151785357360) (lf 10773348927599102173218)) (node (lf 14564270277) (lf 8456159278) (lf 14564270277) (lf 14564270277)) (node (lf 123710025212121) (lf 1026938369496236116) (lf 123710025212121) (lf 123710025212121)) (node (lf 1729451534465302624) (lf 8559982881516640485388) (lf 1729451534465302624) (lf 1729451534465302624))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 7231916387398939181068) (lf 1204357)) (node (lf 56628540203047) (lf 113258758389838) (lf 8191291220809935880252) (lf 56628540203047)) (node (lf 13893197963) (lf 1135020364117164078) (lf 13893197963) (lf 13893197963)) (node (lf 811043) (lf 1135033558256894036) (lf 811043) (lf 811043))) (node (node (lf 24740957921293) (lf 3391803) (lf 8560226076996030562318) (lf 24740957921293)) (node (lf 103915460010125) (lf 123151745138716) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858316945) (lf 1008905279020630068) (lf 114912858316945) (lf 114912858316945)) (node (lf 893027) (lf 1022420478901846028) (lf 893027) (lf 893027))) (node (node (lf 1243039680132481042) (lf 3457383) (lf 8117459189826991996954) (lf 1243039680132481042)) (node (lf 31339772813337) (lf 138546787287068) (lf 31339772813337) (lf 31339772813337)) (node (lf 103972048137830297584074776) (lf 112155823800378) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 860209) (lf 1022408385884373028) (lf 860209) (lf 860209))) (node (node (lf 14966595735) (lf 138547391594524) (lf 7674638258362913259556) (lf 14966595735)) (node (lf 11953940565911115726917) (lf 1135001672419328044) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 53332690034775) (lf 8265123241897275113548) (lf 53332690034775) (lf 53332690034775)) (node (lf 8121032761) (lf 1022439174492110918) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 122887) (lf 3277079) (lf 8117450174931155845132) (lf 122887)) (node (lf 3825541157) (lf 1135026961925505114) (lf 8191345275000580702288) (lf 3825541157)) (node (lf 121509793849485) (lf 119855223881774) (lf 121509793849485) (lf 121509793849485)) (node (lf 134705812644005) (lf 9298194958719975735382) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 9961448974183116652550) (lf 3211591) (lf 6936723451720333836310) (lf 9961448974183116652550)) (node (lf 1450033) (lf 1116991671687872540) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8412724202890844700724) (lf 6107619411) (lf 6107619411)) (node (lf 2056431) (lf 1022425976594284558) (lf 2056431) (lf 2056431))) (node (node (lf 5972893719) (lf 3359091) (lf 6494001599448057430048) (lf 5972893719)) (node (lf 11585104750433446215706) (lf 1035951066443415580) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 52233044189211) (lf 123151745450042) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007251) (lf 1022425978204897318) (lf 2007251) (lf 2007251))) (node (node (lf 53328528777233) (lf 94566926499884) (lf 7674638259462424887334) (lf 53328528777233)) (node (lf 98531217821735768159698950) (lf 1116987273641623596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15101321431) (lf 1008919572671791182) (lf 15101321431) (lf 15101321431)) (node (lf 1121530463204868280) (lf 5534662810227242549260) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1187975) (lf 3309861) (lf 8559964868217642598414) (lf 1187975)) (node (lf 1400875) (lf 1135043454465704056) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1008905279020384308) (lf 1695823) (lf 1695823)) (node (lf 135805324288199) (lf 1135026961321525338) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288604689) (lf 3342673) (lf 8191345243114743496726) (lf 3288604689)) (node (lf 12148170915) (lf 119852807700508) (lf 12148170915) (lf 12148170915)) (node (lf 65427317923927) (lf 138546787074102) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389501005) (lf 1022435872735952918) (lf 8389501005) (lf 8389501005))) (node (node (lf 50031738707987) (lf 3506557) (lf 6936804522011184791584) (lf 50031738707987)) (node (lf 16980091053) (lf 981879282806931500) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956382669815962) (lf 1026943867054456890) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8121131061) (lf 1130524464560963632) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476967587) (lf 98965106884660) (lf 7231970450385677025328) (lf 11476967587)) (node (lf 5436416069) (lf 9298276000423524368428) (lf 5436416069) (lf 5436416069)) (node (lf 53332689952801) (lf 8412724217184495861838) (lf 53332689952801) (lf 53332689952801)) (node (lf 9335178535360133824700) (lf 8191029985643268849676) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1006739467) (lf 3260721) (lf 7231916388498450808846) (lf 1006739467)) (node (lf 59926403915789) (lf 963864884028997660) (lf 59926403915789) (lf 59926403915789)) (node (lf 131406606491847) (lf 7600977391653600460852) (lf 131406606491847) (lf 131406606491847)) (node (lf 7047258153) (lf 9298276032309361573990) (lf 7047258153) (lf 7047258153))) (node (node (lf 221203) (lf 3473755) (lf 6936768489915630878746) (lf 221203)) (node (lf 846777897163571364) (lf 112158642372636) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122609976533143) (lf 1117012562409111606) (lf 122609976533143) (lf 122609976533143)) (node (lf 7449927727) (lf 1022439171539320858) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214830093) (lf 98965106622492) (lf 7674737335355692335136) (lf 2214830093)) (node (lf 97322144410151951708749891) (lf 810742499382820908) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 53332555702301) (lf 7896134317226884448332) (lf 53332555702301) (lf 53332555702301)) (node (lf 8121147479) (lf 1022435875286089788) (lf 8121147479) (lf 8121147479))) (node (node (lf 99517413499043) (lf 136348368306234) (lf 8191291214212866113584) (lf 99517413499043)) (node (lf 15638143177) (lf 126450682773550) (lf 15638143177) (lf 15638143177)) (node (lf 123710025179297) (lf 117656200593492) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326211) (lf 6936696424625011425292) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 8191147079233580695564) (lf 1335431)) (node (lf 127004935774371) (lf 125353251864660) (lf 8191345264005464424508) (lf 127004935774371)) (node (lf 51132727140421) (lf 123151745450030) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859747) (lf 138546921832532) (lf 1859747) (lf 1859747))) (node (node (lf 9887797112474236461066) (lf 3522875) (lf 8559982887014198624278) (lf 9887797112474236461066)) (node (lf 6936768500368374268044) (lf 138546786975772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085556881) (lf 98964502904884) (lf 123709085556881) (lf 123709085556881)) (node (lf 909387) (lf 1022435872064864268) (lf 909387) (lf 909387))) (node (node (lf 10256777027746147745798) (lf 3260777) (lf 8191291202118238208026) (lf 10256777027746147745798)) (node (lf 11511308765289750265880) (lf 1026938369496236060) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509721) (lf 1117004865827602490) (lf 123709622509721) (lf 123709622509721)) (node (lf 974965) (lf 1022420480512458788) (lf 974965) (lf 974965))) (node (node (lf 10403111055) (lf 9060728860) (lf 7674674287159932289060) (lf 10403111055)) (node (lf 1026930679425286276) (lf 8412634126500250615852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69825498701911) (lf 981896877409255500) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775456473) (lf 999913473130086480) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1171591) (lf 3244315) (lf 8191291194421656813580) (lf 1171591)) (node (lf 7046897705) (lf 123154228822112) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 1117018059967332398) (lf 130306960662733) (lf 130306960662733)) (node (lf 9003074085041039229092) (lf 1135024762298269782) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9961593105863866925062) (lf 3342663) (lf 7231916392896497319958) (lf 9961593105863866925062)) (node (lf 3288702993) (lf 112155286749212) (lf 3288702993) (lf 3288702993)) (node (lf 14698569923) (lf 1008905281033994292) (lf 14698569923) (lf 14698569923)) (node (lf 1859755) (lf 1130524462279262222) (lf 1859755) (lf 1859755))) (node (node (lf 3825475609) (lf 3506547) (lf 7969741125347505913888) (lf 3825475609)) (node (lf 33539064504365) (lf 1035953265466703900) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961242) (lf 138546787287098) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023603) (lf 1130524463889874982) (lf 2023603) (lf 2023603))) (node (node (lf 1297089471455658000) (lf 112159112134702) (lf 8560118003799113007142) (lf 1297089471455658000)) (node (lf 127008023044291) (lf 8412697176895033917484) (lf 127008023044291) (lf 127008023044291)) (node (lf 14967070927) (lf 8043744299713359953998) (lf 14967070927) (lf 14967070927)) (node (lf 1007675) (lf 7231763265011608305676) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1187973) (lf 3260711) (lf 6493974567954688507918) (lf 1187973)) (node (lf 3959775243) (lf 136347898544135) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784527) (lf 98964502659124) (lf 52232238784527) (lf 52232238784527)) (node (lf 9076870068535266394310) (lf 1026943868799320160) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715087) (lf 3490133) (lf 6936696432321592819738) (lf 10805715087)) (node (lf 3825639475) (lf 136347495383068) (lf 3825639475) (lf 3825639475)) (node (lf 52232641372183) (lf 1117004865827602486) (lf 52232641372183) (lf 52232641372183)) (node (lf 15906676941) (lf 1130531059885998102) (lf 15906676941) (lf 15906676941))) (node (node (lf 14698111123) (lf 3408255) (lf 8191183119025716002848) (lf 14698111123)) (node (lf 1548465) (lf 94566456082476) (lf 1548465) (lf 1548465)) (node (lf 68725987057755) (lf 123153758814266) (lf 68725987057755) (lf 68725987057755)) (node (lf 7852564565) (lf 1022424879901212728) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013887651) (lf 1135006071070359604) (lf 8117414165925346115632) (lf 12013887651)) (node (lf 7047094345) (lf 98961684070446) (lf 7047094345) (lf 7047094345)) (node (lf 53332555800609) (lf 1026933973194670158) (lf 53332555800609) (lf 53332555800609)) (node (lf 1040509) (lf 6493947545257412608012) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1812062219) (lf 3473717) (lf 8117360104038119899150) (lf 1812062219)) (node (lf 90673421238057828838834188) (lf 1035922479140667420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8191291231262545068174) (lf 8265060178308352278580) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136904835916005) (lf 138001326563388) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 3318163) (lf 8560081968405024210970) (lf 10403111059)) (node (lf 1098981675319574692) (lf 1008919572671741980) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571222) (lf 1117015860944044086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16040911055) (lf 1022413883174158368) (lf 16040911055) (lf 16040911055))) (node (node (lf 51129505521677) (lf 112155286536199) (lf 7969930276531855818784) (lf 51129505521677)) (node (lf 13624729795) (lf 981879282806997036) (lf 13624729795) (lf 13624729795)) (node (lf 68725718556701) (lf 9150512914241415659596) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523800631) (lf 1044938474623098940) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692598437) (lf 8456192007) (lf 8560289146082511536176) (lf 125905692598437)) (node (lf 5167996995) (lf 927853678659469358) (lf 5167996995) (lf 5167996995)) (node (lf 123709890896033) (lf 1135026961187029076) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 8117288045344570212364) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p39752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24e4397535783764cc69988834a6ab4d2c08a935391ce209e4a58826a6a3212c0e0534f86862e3a9a6cb7706862e629a5c3d90a314d2602a809d268f4cb440253459096070a79fc55f2689208643c88ff10413afe7ab8ebf05563cfa6cbcdf90af6365a9a2c5690aca361a9a1c0f5023d4d069a093431b46158c70453438ab615746c753419c8636742b78dfea57706e4408d2bb10214cfe3bd87831a254cf616682d118b94cee4a38884a6731d8449dc94712761cba474c94311d14cde42388199292206299ac1bb266723a4998c943109524ae998892b1c494cc62d285a91ba54cbe48b889aa65b252c40840eb829a03ac039532b868e0d0c4d1532987e61eb2993c0ed00e54c960a68370a64720444a58832a64300e4419811e9c43166c710531f90a6201298dc89711054c1617983009013015440488ea949b292c5268072a5a3038c0394b73829e01ca47cc77d0b4a12dc29f88f9120622744b283370d421f6a495c5a71b91227e44f88a311f524964928c7091c3251c4704925999a4b4498d8ccb0dca2dcc12d86e319061efc35886af0fce32ec4928401196223c42c29305067a154c4ae8153112a0cda492d31b19961bb43728b7304b61b7466086110dc6320c3df86c70d522494495895d126a226c47b930519624c7c1a28ab6a63f49c455b530781de01ca938c7bf02aa15ac938530590c6241498d8ccb0fce32ec96886e516e6096c36e8cc10c221b8c64186c70d621abc478833d156e026c64d827d0ebe0e3438b8628a5a34c149688cb0a60b4c6c66586e319064c1c982531d9146227a982d31b19961b8c64184010b2a1b945b9825b0dba330430887bf0d8e333437687e70d5232ec495893511ee14f425b9304922f24d448b531b8fbe333296bc7bf25ad4c663088905118618bc13a842ea62f49dc4a652db8c264b6a98ac6bd0e8e1552989c3ad0c994c4604d838d08594c3e205844aa61b0fc4039483d929220f2985c84d2613202402a488d92862232983c56b156d4c162db8ca6a6070934349489191fe2242980c65b0d2120064008862929f24ac35448f18b0a1f4c39b854e8ff31fe44a7452da6022382294c95d11e1140e294806f0a5913f6281873d09f94c064a38960a5ff105c209802e8ca3184c32852fd8c361bfc1e0878b0cc94bee12382410c7d088e30d861f04454be640089250d514bde2db860aa5eb1f24354894d12ba2492434c8c9120621a23fec7fd11f123ce4a888f2a5e7106c20c802ea5e31044206802ea5df123421544a7894e23ca976c6690c9d4bae48a8960a5d3187430f802ea5cf12e42de8556918f24d446352658b124992972c6cf091a0ff404d842a924f12c42b1853c90e718643b586dd0c7d0ad630986a9124e1fe4436891312be0ad432884630fb51ffe3ff8872a5c721bc48ac94712294b8612e82b0a5bf096415c82b0a49b493435452dd86ae4a1296dc3ad0ca14b6635488f7126a24aa939d2730fb54b462d992d119994b5e1688332a5ab0974168833aa5a712bc27052d18fce32ea967c53d08564b36478895d11854b2e38d871523fd4b26478895d129921c649a8870a58f21c449a89628443010c11052c5863e0154447880992622022961c37907894b06021865504450c06019824103aa082217bc2f70e720c0295fc04304860882055c031052602aa95ec8272577252c42452b98972154295bc0d103714ad61f3846d0949139627284ed0e994ace9599145047e4552959c23b047a458294ec65b07d64a72958c76f05f54abe0ea8206a55b0bec17b87690ede4aae1268690a55301141bf840b07854a9e30c861d073945de1218241054145be8b783d1079e45c28b7d17707ae45ba952d2a522fa0f3c8ba52a587aa0f6c8b7426583b60992951c6ff2543102c3625127845e08d4893429b80620a6c22180aea53b010c94e529f80860914039529d844a00b41e3529b87ce11ac2545299808a0fac0395297866219fc10451858e2e1c6c8c25295852e4a42949d291015a1b9c1505291806202aa429c94b10a54a3e120804303aa0892946c0430486089a945c00b000201541d78803116b252445a5289893a01ca421c7bf080205544218801112a23c4938c3390e5a150a421c843118649c40c4528783d20d2c3fd52858f821b743b587d0a5070cb41978072a5030fd403946978d2e1f244a68801112a24dc19986a50e5d1a5e34b869b0e5e0ccc93fc93b128e226292ec7c30b6249723fdc57d071a1d7c04d86110c5e24243fd8865118a495c353842ca4fb019c295527b91921aa43fe892ca4f3057c0b0802ea49f12e43e1924f0aae10641e2527792ba225293ac1c901e1129e3fc895e8943128403584a6a487490c2ab52578db6495a939d259066d494e30887610daa494a938c5ed085549be371858ca4db23c4258838d10022364267526b8c3218f2934c83512862072933c7c3081e1552932c6e30fa9498e19382faa4c30fbc3d6525f8f8612e42dd925d882a153a92dc7c3097216ec20a8556a4b3257c44bc951112d495e04d827ea4ab0b34199525383d218ba928c3f10d25234640c894911a1493e20a84b90aad49364a88926a4970b4419c52498f7a12c42b2853ca48f0de41f28767073d256e4ae895aa48b15bc2675243897e1304017524186fe0f2a91fc3ad08c91a3612e825b16b51a2e34580710d19) (ReplayFast.packedGroup 6 0x4c5c19b53978dc61f429c4c6e30fa94db62c1854ea5eb1ee412e834925e94d0e124820ca6331d943d7531384a21a3a96fc4b1259f101429e5297858a0b0c0395293899e236c47a52718b5e495625c854ea49f0e34314524b8da21f22921c25d06753fae128869288ff1ae423f4fe386f20f1a48fc401123d21ee3b0887a856b1bf415a48438ad6210a4b5c6d5263125763de92ce92a3092c94b46978f721a5a4a7c40124e123e63df88f892971f0c921494980624a4a31ec6190c79251e3c0931291e31f0c4784943808a493a3fdc6db0ff5250630993ba927f1cf49cb493d82f63faa49bc1791fc524d63df9254926700e49a149318c264db2497c7bb2711249e37892de923f1ef449343378f7e0cda314c6110c511936309864c824300e4090411f8072047a091c0390245047601c811c816f00dc05b40bb806e02ea05cc037017102fe01b80be817b00dc05e421b8076086a10ec03b0439086601d8218923b1efc92543b1807a0ec21d9c03d07650ebe01e83ae876f00f41db43b5807a0ed2327c6130c9d241e4a88906914f2574453480b92ba202a488c95d12211fd649887f4915f24c4457485f9262217a42ac93110a920564988814920724c448f4877926221da40fc931103d235649888d4917724c445d48b992862472456c943115921764a1885c906b250c41a4829928620a2451c9431171222645188889103228c440486b914621aa1bbc90306ed238e48188e291bf240c46f48c992062322422c9031089248e49a894e921324d4499487d928e21f246dc94711b524064a389089143228448048b3914222ca490c8a1124523be45088ee91af228446b48bf914222fa47fc8ff124121e647f887890c323fc430485791fe215a496c8ff12d51fce4a587f29157252c45547f192921fc247ec94911f921664a488588e5f25043974929927e1cba460c93d0e5d229e49b872e8d5324bc35448a5925a1aa2406c9290d510f8e46083e286ef229c1bb480b914a0dda02ac80d00a9201640580549007201402a47f790060152009c7f700251fd63fa80128fe71fcc00953c7871a1b4c3af842d012a0a9c0f1862ea4e71bec3dd815504ba49ca976c6eb0c264bb2199c7bf06650cee3df833a866b1efc19a43398f7e0ce23e4c7b90f911f6e3dd87da8a831ef42a045458f7a151229ec7bd0a7914fe3de853e8a871ef42a1462b8c2218aa316c6110c5918be308862ea50f1b6c94353b7808a4eda9dcc04527714dc63b49370a583090c96053c584820882055c0e701554bee30c92faa587011496152658f824992973c7c325cd4ae63e192b8a55f09049574265811e099294ec24725390a6e074829aa787020c94a422580860892114c04304510f1e02283c6879701141e543c5808a0f121e1c04507850f2602283c8a483011492042278086089a103c033040d154e3e185528aa31f0c2a845578f86155a2a7c7c30a9d15563e185548fa71f043e940b1806202c2056c0310159078630f81e0870718741c140c5807e0312332c61b0cc904b6020812c815f00c405740b3806202ca31fc6190c7d190e30c86428cc7186c33146618c36198232fc61b0cbd08160198204841b00cc106420980660822105c03304150e7601a839c873700d41cd43a1806a0e821cfc035073d0e8e01a83a28c83186432046458c3219123ebc7c10fad1f563e087d48fa31f043e847cf8f821f3a00fc033003d4c563e193148447010c11152a7806a4a9a923c035248d1fc63f88012811b023436251c78e2e1c6c8e34381878e18741c0874ca1373f2c0b5909aa77f1d3408493bea78312ec25e802ea427484c8b285e722cd484e2f685eb24254efe35f93bea6ab04f49aa53bf8d7a024c97453bda36a472c18390bca7771bcc32753b988ce4ede1bf83c4a76b1cd439d87aca7671b540f4827aa763011427e53af8c22184c73653ad8ef61df471b53a7a74e16842cf8dc8a74f37642d48e2a8c7b1d9c930863c8f6f4e9c3db53ab8f1213fc39b87b0a7531bec3798c42a74f16842cd8dd28f6f37642d38e428f6b1ed439887b6a73b1e9c3d28150a6b714949ad4d9da73a2bd46c785671b393fae0b281771fd54e96293860aa747148c27e53a182f605dc822401f80b6007c104539fa0b205ac7dc539da73a15f42b58dfea73b2c5c2b18b30a7370c9c17b53998afe289a9bdc6130dee1e0c9cc49b19362269c4d089a90c261bdc3c1821704ba4dea9ccc2170c9d225609d92c49003200444a53978e6e13a43d85395a5c60ac243dc611120a21ec31582eb0cce0c4c3d748859132251c442830ea72721fc433c93510cd4e462029248a71f05ac770538d875a3e5a9c5d0db02d63fca92ac25d24a9436686c816b1fe14e2625b85a50a7d233e49a88cea70f3f8c7fb816b21bd3f8e0b281771fc54d562649354a70b139c3a6537180664dc29c1c2db0e994e063df825d06654dfe175890b921624d443f537d9212251c432537b8c9e4cbc199537990e2226a93fd27f0e5d4dde0f48f1ea6eb08b47a1534780aa4d1c05153738f1214743d65371864e0bf29b7c93512154db6379864c900f250c4038054a6d7235c0dd88a1109d4da642681c0a63f015498f81eaa6cf24244a38952a6cb051c0395363828217ac1ec936183824d7e9998516a6bb2394418c94910614d6e2938072a6b3245c47b493992a2)) (q (ReplayFast.packedGroup 6 0x2a641c6861114d255e454381e90c5e24149b79581235a147454984af15421df43dd88c115130b2c54442df85be229aac3c24d041946b63d691ad2b0b0fc41d15581aaf21dc43c48aa115262a243dd84af0596229a8d6c7ad0f62094c10691af098e46b2abcd5792b01560e1aa87d2aaf3560c54f86dd2af1560e3ad8a90ab032a643af8a90aaf355e4a3c8a86aaff078c322557d84b60ccaabdc6e328f155e63b18a90aaef0754110530f892a4c3aabac38508a555ce39f82f8aae319cc314556f8cd218a2a2ac6e128a922269bd821712322224188556d894212ac0718486aad704040819568aa17542c1cd55698f4a1e7c3a655678052008c09394b2a9470f1c1e192a9294555960969563820604043a65561875e557e45f8822aabb033c04f88131146116c1d7555b8992556607a8116aaaf1aac35c844e88ab1154358844caaab112421b86c4a6d703649b58492aaa70f3c1b981152a4e0e3a950c39f07361b7c950555190620472318c0d50fed10ee318843b0739553e329847b0789553632b84f1078d552e068803901ea200c413953eaa931acc3618450aa8f00a401281630b0e0d6aaa2c14b01be4c32aa1c177014555061fa84aaaa7f05dc08a553d81ee059408a5335a66a1442a9dc1e7072554e63b78644aa6f22fc41d553589920dcc1c7448585ce132417e8c9888ff11fc2425533871e22cc40b553181de12aaa97c441095554b607484a8aa5704740068218aa531aac35c8450aa4f22cc417552580e201a425455238cd20e42a90c3d5100d547e35886c30541547621984430d89546e12983f70f561a52a8cc13d01ea136c090551788de0312a8ac3a3073614ac29780210d124d6aa89c1052a23020c0b1550f922e2302a86c2d90661542e295849507855426082874caa0f03d408a55058bf614aaa81c637041154060898007013953fe32d868ea9fb134429554fb8c720e7aa7cc439073553de07b816b022953d623584f7078553ce04180aca9e314dc41f54ef822a2094a76c831126553ae42b882ca9d337cc3f18df6a9cf1f9c70154e5860e074c10e54e386f23f8c33f839ea9c301dc05c809f265a206aa4bd497013d537e08994a5023d537617381131056205442a809f001207baa6dc379073502ee03b80ba907f03f40ae811f106a20faa6cc635073d535e04294d581d202b2a69c4150b7e155aa68c2490411533e97f94a2a99b092c10354cb826652ec07e881d106a047aa64c1d303de087431086470d214c3601a930ca98f4c2402a8837117e048400783aea98b12e427f54c38ebe1d843a98c9aa98312dc2578dfea97f49fc49a54bd819a032c8a654bb80fe02e2a5cc0d9019e417a8f4c3dd07ae47a2a5bc3dd1f4552d625b84af1c0152ce9e084fea96309741594fe387ca3f8aa57c2610d8952b60e981eaa9570a3c1034e3385d23caa710ce331c4238a2a54c6670f694ffe30893fea94f039405954a5904e20caa51c6ff0d89528606e80b2a93f1bec3ed549d84724c22a2dc75b28b5526e1a893e38eb64f8aa4cc6d328dd525e40a882aa92b18443af893aa927100421654918eca1eb2a47c6e50fa152362f38426a84b141ca12548b83c60e1432254898dca521e1ab87d0a90b1bfc3c583c10cbd520e1fb8694a90307a43b0862aa8ff1a9c19d547d8e4e1f6aa3dc343126951e63b683550fa151de34d87c8a8eb1dbc3a6547383d20baaa38c4b10a7d51be1c6862ea8db21d44468320a8d71474a2e54698f161d32a33c49528cb102ca17c6ff285d518e3b39418a8a31d7436c9450a8371d9ca0d546182aa23e2a2fc78728ad51763c49456a80f1d74a03545b8dae1f22a2cc50b099d515e3b483270f615156101863ea8a71e2c3305451869a1f22a27c6130f0624eaa26c8a712994c2e98581b8a897201c40e544980e201b429954478d4a4ff2931c76924c55116168833491030bac440872ea8870914113544180ce12aa14cc2990d89500e2579402a87f080ca1ec6e10c8950ee1668338a873096c19b5437810a4a429b6c40f26d950d624a94338b061822a0cc787283150c64228188a85f0f0423e542d86fa0e6aa15c8a311a550a647b9427a6de18a2a12c6670f59508e01282daa83319fca0c54218ffa14faa0cc65f0cc61aac97d9418a83f0764102541d8f92237c4ab541b8f0e19fc3d687af0a0e0cb427083a50cbe198c35594198442075431f541786f20f0aa0ac38d099e109c46ec8c711b9504e3ac86d111ee1ff49b789570c561f240f1833d05ed238e4718928a8231d4c25b850b27f5503e2c493daa81b0fdc32f540b8a4a1a0c3d65409848e0882a03c34f0f9150161c788b300a9500e28584e0a8031b743b587ce8c7b1a1c31e53ff9272257a9fec7fd12514f7636e93dca7f70e3494953f98eca4c649fbc3f70f614bd61fe92f4a7eb126c30553f3839e4a0a9f8c2530d1d4fbe129869290f321e440253ed83d221ea9f5c66b249f1b4c92752938ac64a4c48f53e9892a4f9e2c48608a7cb257c479891ea5934b243e453e38db21f22922c38d0a1212bc3af9244a7c31fcc40d53df824220c43fb53dd8ed649aa9edc6e30f9d4f6635887cea7af1254205847ca7ab1e044b18961122e238449884e10cce4f4e28387b4a7a318a49e7c4cf279b237c48653cb8dc6161c3e753bb84ba4eea9e4c4150b0a153a9ddc3490f92) (q (ReplayFast.packedGroup 6 0x1b12b38c0f702de1334aa9566f879a01ac4549535083a02b2b36c4db023d59ae0748433010e02bab34c0f705ce044ab33c27101410a06036806f0cb61a4a13cc2790d360a02b32c5df02f64cd62639334a6674ccc28856638c6e0c02b30c13301fa4d5c08e565f81ee05bc09e84c72cbb04549a98510acb711e41e1527d80d649f2b2cc22d03a607bab2bc253049618fab2ad4a50229570606b95c0aca7022c062565182f6593e0dd92bd022959361f28479282d4a060779280ac970f64984564987da53e2b23c07f016d521e3728735290d591615082a701ce02b2b21c4db1db95906315963f920e244a8bbd1770449550e068954281130224974563d9de217a47774f1f9e3e3c6c1748f5cac77032c75c563989925722b1bc13d1e1958d645a83b09c1b19bc70656338262589607a811cac47588c7c783d71f454dd6b1293751e5558c617494acac5f4c244158114ac5b0344b15c0790139534630c861f29a158a61f7839e9e3f0b941738f1eac4f11040565625847208cc78b562387be0f6c7c2531f83a64c7ab10c17902ca3ba2b0fc0d101b23a72a80c8272a01587622283a0ac37006c02b80acac333e8c2f48faaac2f02040625615ac2a3d641178f42ac2b08f41198f2cabaf0fa4aeb5613ac223c3478985cf1e155846b088f9b0ba63e82b08c5e90bae3ea2b07c14f2c1b0fa4299560b906e047ab04cf0702ca3baab03c16501ee4d52b02c92311360ce2ae6c6190c365732b01c5ff0f9d580629b8ed89c2b383c3348e14ab9b5734affc66f0ce62cfaafec0c92611204640881baab73186430f95b8abf7008c05655f988de0f12afbc6251e0d57d6099811eabe722bc41b55f1807a00e476955ef8bd63c52af6c6190c3637c43358deeabd71cec3a3861b0c3a140427f846b078957a6af487950f2e3d8aaf4cf690f323eaaaf3c0c10905573eaed8f0f2b9e3c32aedd5db0bd2178c7d355db9f3a177c7cd55d5abaa576aaf2c6a70a85578e30c861f049a08229e8c6d3071a4f42aefd5df1e0d57862648f0cabbf17b47c255dd8c3218741cf55db9e16179c78655d991fe2012aebc61b0c3a13ac1e355d58bd617b47cd55d3a65a0272ae8c43907da0e72ae7c5db1e15573630c861b2b972d043348b46ab93186430d8b130cd22c42ae3c3ed01d210f425555c58c32186c02e805b0d1d570e3348b36aa5f03a4a9755c1900e4d42adfcfa30e363d62adec0e909454ca639d873507ea4ca2addc16102be4ba2adcc24b041156de3b0862505d556d67cb8fa909b63b6aad9c17b1f6556c630c861b2b5f01bc036868eab5b1cd43e755ab91f64c7419a55a9880a1502ad3c3f52b4b03bc25455a38ed61f5aa2ac76f28a94c061f593009013202428855a183ba0b6aacfc6e124d556760a484f30259566e0a484f32b330fa42975301848e4c02acbc379073d565620a8482ab2721244138112ab230914112558f83aa0812ac4c0e72521502633294090cbd5606322824d24d52ffe248848f17fd55e6877816b200d0e6636f83990c8955c63a99570a34f40c48d3827123c150a607380ef089d4d1620785830aa54a8e1c6958ca35b103c2a74a998a0a052429949478c26251a54ac71508c92a4e13487df153d2a4625c84fa951f0f043c584fa951b201c9a24a8b8c364a8a534c40f25cd25be2d792b88c5b16bc9b64269951625bc134876d150e2a343ea862d0dca0cfc5344a8d84d21db454382cd0f7e1dac54c8a9112de4994546838d0da61d9454e8a8f0c2255e42c28a950962229c48295708c5b09a43b68a87059a1dac54c8a9112de4994546838d0eca2a7454786110e6e55e43ea86e514d2096c0f4867315262414316496f84d21dac54c86110eca2a743b68a8715221cdcabc833d0f962a3c1ab896f14d22a2c36a825b03d22a4c48286730c552a4e3df957924ee229c19c84b1095e054c54a8a930b5e154254dc1e911824dbc3154a8f8ee62a82544c923118125be1aa8a89150d09a61348a9d0fc62a82134d579281e2a3454891ad0ab2161454a87bd0962100413487d1067a2a3c1c2838d153225bc93586450a7a19fc0f188f711ea1ff43668a9b10fa259430986eb124650a4545825b14d20d6454382cd12520bac3c08313152614743d854298ee21f6c5504a8fa81e2a34366940f151a46b42c28a9508022a4425885592af250a4ac48a9912de14f494988f70a0e231c2138489091a2a3c2dc896a92df25bc4b885952b022a4c3c4851d0f621eb43438aa10b4e2a3c94193f583964fd2ac4c4b12af218a4333866915361e1c3d685070a3a4a4cac08a92a85310042589579120a243429488c911be14f421384cf0b2a1224283896b839a182a134d40f151a46b42c28a9508022a4425885592af21b1c36e8a99071a09a43c4878715422a4c54d85a50cd250a429e4709a6de23da134ca91281e2a3436e8a99071a1b9453491ad0f9a1b1c2c28a95080212c43de85592af249841349589150e07a43178905121a14a446488df0a7a109c26785950912141c305836f0f6109a6308958f0e1218bc31482690e061c5497c896a8e13243448088c9084e10b4384826d1019563e8eb87170e36563631484272b17232448655898dba2a641c68585152a12c4abc946b28ae2a4c28392932b031694550526187460fc493051ada81e1f3c3e986c70dca1b741aa8a91151a) (ReplayFast.packedGroup 6 0x1324412882b105e22d445788ef0a2214543c696fcac1f07348a35341834e41d2999c17712a3070ca8088488d0300a4b074213845600a44a8933308f247640ae90bd00a608ac014802b2a76477426d93410c421a0411291b5045a464ca7d91d706e613241c988a9116a20c41d982132a3150663d083308d03057485e91d9045654ec8ee84db00a6013c02580f30c8e5064340833100ce052c8a396d9076a115cb7b81c1108e5c0e418966cadef17142f484a923b55b6645a9702a683057485e822b005200ac1049193045a46d4112864726825bdaa9dc14f0f560cc29a0c37300a6136c1d988b7104e22aca9d533388f247640ae90bd00a6013c025822b005200acb0787a7066201bc0a7814b23ba451c26d9503232608b48da82250c8e4d041cf9332a683188431a91d706e613241d993410725583e115895088f308ac014847912a35b648f14479ae1a583c3c6815d217a014c027822b002e00a401587a107d61e9c3d5970f23ba46d4116919329f6475c26484790cfe2544b4782dd2ab62094417881911de5c2c28a4479a3ba0574029804f0096008c00e8017005200ac7a48f4d078a0f1c22b84d1278213fc28a874d08f22394082907510325c22b87c65b04495c36197960eab27564c0dd570b82ba42f4025802b1e923d3426884d92de20f0c8f0865708ae596c3a69075020e5c26a5d90f6ac1f583cb82c365228d583e11580292dae583c8ee970509a2014c027804b005608cc11691e3232653ec999d1d7099217ac99981c0ae0b057485e804f009608ac01597070382211c4248831104e5c1403783e50662475c16e955aae0f17a42e991db23c20f9c23583c2ae0b057485e80f32e0a478426c95f4ae0b00ac1e1845702ba42f4027804b045603cc014965b08d641d48ed85e9023a07044238819017a0844b6b5703908e17ac0e0560f82ba42f4027804b045603cc00e8017029e0fa4b0780730a5e17140e784d12e03451cafa96ffa6620702b7ec05304560dcc1d783b3071e191c245869107ea476aa9dc053009e556c264953aadf7111480a96f982d65b0ab7bd1d72deb0fc41cf56f3a9f6475ab78c3eb078d5bbe2e281cf0382451ab75c7950a295b8e102959f04115b560b5901529ef03949afc445015918ee0a787ab07ee14ba0aec0ff21ee08ac7a48f4d2dc2472c0a396d506625b748ee94f723ae05749af81c90456007401496a7261a0f948f182390466464c8da8209044a18eca0c5663803a005c1f69326a6bf1e34029804f0096451c0b285eb26be070a0aed4f723ae3d347a4822b2dc2472c0a396d52dba477407f90f7009e012c0799663228e05940d581af037241d48f0884700fe206441e80b90b460572b31d6e5039247641f296a6a9ef3d347a4822b2dc2472c0a396d52dba4774198878d00a6013cb3184c9228e53dc28c85d12dc553deb7591d92dc2472cb6a81470456598c8a38f4d1e925b748ee84c901fe43dc027801d002e239c41394f7202a0394b3a929907ce478cb76c71523b55baeb7091cb028e5b541159663228e3d347a496dd23ba1324198878d01fe43dc029804f00460dccb72851511ce209c45594f72dd30e3c80a841d2dcf039405656e589aa5b8e0cb91e0adc308ac01482312dad5b7e0b29146acc703fc87b8165009e012c11580f300523d247a681b91092209c089953d05ba13248ee96dd239608c411b823f236a464c8f182250cb2598cab156dd86621e8cb6dc7a92ac55b560a396db23c60b7407f90f7045603cc00e80172da95b6e11580292db308ccb6bc22123695b56b6a80732dae07248a356d7809e012c0b28113104e21240dc56d580a6013c079802300d60fac1fa83f707e247648ed91dd23ae132408b882b115e54d4b69c41d08425b460569014ad9f040c014956305de540ab66c4c92d970e6c8eb56c986f20f941cd56c7887a128ab62c0d50842027ab61c079013d5b061e883aea6af04cc9ab811ead7f094c0395655912220e2b12c1312caa5892b5ed1db08de41d2b5dc6b1090d5ae603b80c901715ade2f681baad6b0fa41e156b381ea00e48a380692d66045c16e81c1108e212c41888072c4a0c5419891caad67209c42481c0ad63020406e80acad5f10f405656ad88ae11bc8ec83732d57137c1d756a9849a4a62a90c03d2a415a9e00b801d00e55a960ec82da802b005400d807285df0bd4177874cad470f4422c8492aa034cb4a8056a1801e001c2129533013d5a7e033806b0a655a761f980ed09455a6e1bd839cad3324e44898650ad2f0fcc23584eb07855a56003809ead2711141cd56918f121e1c1e35405807a0dcca02568f85de0822b46c2530d215a2e24d935aad131bfc330553d827254f2042c085010e1b12b43c3f3029213bc29556858c720e72b41c45f017153ee1f894faab1f0904ac7568188b602e2b3fc06900e202bc013839aacfb04f41ee962eacf70dcc32583b0acf301dc21080a0acef03749484531829a03b42548531078214aa298c6ff2cee521432f87870a6159de37f84ab0816121c01f8073048e1a14332878b0a6159d601880e500e511a623484730d8959ce1e78373075e0e3c9a0c8ab116d3cfe1be83a09b2f3cfc9a08d970ae215d46c24f3f9e7e4d026cecd9d2ce659d42bf857b15d559d6b398b0d0b023612b39c56d0aca15a4573447b8b7e153a23ac47508f6)))) (q (q (ReplayFast.packedGroup 6 0x4f41f591d9079a03ccb8196d88c67057401180ff21ee05ac80a8193015a41d420e96e085eb0574011801d05ea42f407f90f70c6618dc8a381452ce25b3caa9816b02de40548ef967501ca064c05684412daa0fac83a841d23b6475c8ec96e1819e5012b67c14500563d247a694fb23ae132426691dd23be55ac1fb96798bfa14caaa9c2f5217a59c49568637228e0514319815d01e6008c00e80172dc258bc8eb80c700e64a641fa91d923b6554c06a841d2da159c67a48f4d027a04ec8ee91cb2d9e51d627a863aa55b00a4a3a463780565bcc17a90bd003a005c31b92ad23b60fd4092c12500e551d601e803b23b25c3c8da52ad85ea42f407f90f701b24c948ee814907ee4ab2992c0d902ca04e407993248c6f0bd485e80ff21ee059409c863301e601ac03380c70c6e476c95691dd264b13242f4964ea55b04e417a90bd1e923d34ab5863302020574014959b0a5e476426884f509de00f4ab196cf23c21fdca8192ad08b222d432383b48c6f031c033806b01fe43dc0b2813902ba03cc7a48f4d01c641d401b962f099213348ee91df2ad617ec299463385ea42f401583cd264a4764b7091d707b20f5c8ee91db029213ccb53859d8786126c29542f581e6008c01582f523b20facb7091d70c660f641eb91dd23b65a5c8f092b1228e1674b84813107b2477400b80f300560f5c8ed969723c20fac95891470b3a4a64aa78837103e20ccaa6804d004600a47a48f4d2832405414d863708ae119c23694bb0d8a43dc1448107020a0814a3a82068c6f005c94c83eb005618daa0cc077283116761eb91db009a04c407180e920ea40540bb80772832212440d8833037602e42ce95f4a83305dc026932d104e027c1c3953ea563053407696a68c670bd48ec96e123ae0fac098803902ba0074014802b0c665534a0c8067018e1fdc4038831102659c4a5191472cea03b406f901523b641d4b3c8267040a081c16c92b0ace3008c00e801700523d247a687ab0c764f041778330a83304c401c815d002e00ac94c954f106e5064984554f829a451c0a794a381e6046cafa811d09a24a749de5419829a451c1f580d90196476c83a846f0c6f0f0c28f84a88c670bd48ec96e123ae0fac01491dd099259c431096ef040a18dc8e594190c66188426483eb026200e40ae80f3004600ac7a48f4d2a9e0e5c45488ab116620c44738803105e556cb868289015a528c268812106321452b86d01501aa03248ed9709aa2e41d2aa7c3eb00720574011841d015a405421091db094a11ac23791e120ea174426c80c910115066264813100720574079801d018e1fdc02a93092c5e20c447788b310560e5caad970b228e05dc80a80e923b604742f483190a3118de01482050c6e18841f5813100720574079801d2a9e0154b1788b3072e1074b8480672e16451c0b29419020a43dab85c0672cea03b480a842123b550667a48f4d02ca43dc08394190e995c26098815d0046005c94c80ad02964054aa59146aa9f0fac00b802b1e923d3406392990296451c06880d9019640548ed9075051211bcaa7951d09495bbeb3886370c420bd48ec96e123ae1324098803902ba008c00b82dd05b2080caad82fb105622bc9848397018e107494c80af029640540689146ace30bd48ec96e123ae0fac098803902360574079802904120b7416c955b104a20ac41893092ce24ab432d93bd023959c600b80c7253200a410483eb00563d247a6814b0656451c34880d90196195c8ed907505de11bc25e83c285eb00ac99282f523ba56f4b7955f381aa476aadec13101e600a41b984c9258a556c16e82090c420e4cb8188a8a58b03ccb81882485eb4c9496280291e923d341fb96e123ae4f7cade820905b20bd29efc11b003a005c01480c727be01caadec37307ee04c401c811b02ba00a43fb8807116a212cade96a72be608949de87ab2dde14caaf9c3f70c8e19fc1d984d10a5d56f608d93df829e08849de5325879e5b848eb52c5826200e40ae95f323ba0fdcb7091d706e64f7c8e59709264a137c8f095bd00aa22ccb388621072613348ef85ef0a061e34962567180525c2c10455bd803a005c0638073029a451c06880d9019640548ed90750bea11c4ade81a7083a110487b967123bd4c969ef83f700720574079801d002e048441b9309018e4c94039570986e60fdc01c815d01e6007400b84d102425c2441988370c8e22ac45d9309075e031c22b8073029a147c29191470d22034406c8621202a476c1c8841d2b794f7e1fb803902ba03cc0a796a70c76031c26893deae170b64af991dd07ee3d247a682f585ea0bec3b48694ae130484b80d53707650bd616c83f70046007400b80290f5618ec17a8691278251a2b70c02b29f557ce014802b2de654644198827026257ccaad862105ba0822b6cc1310072057401183f507e2476c8eb86312cde40520aec15d2dc2472aaf9c4c906e65464af983928d030534b3a44798a92163a109c2892aaa02b20e7c7870f5905760ae90bd009e012c11580f3005611e48ec821305ba0b64340970905fe53ec8eb96d923ba053c3d5863b07ee134429996a70b8a073cb8056d986e6014c02796d92ab61324310882b115e0e4ab84c68104260b7423c91d902ba42f4015876f2dea475cb6c951b23b95bf642381c0adef46d432c8224adb3136c029804f2ab6) (q (ReplayFast.packedGroup 6 0xbd48c9815d01e60454416889105c647743d592c485c7025c0798115105e23bc3c6827700560b8c8eb83f109da146428983d307ba13448ec91db2de210f433f839c89db0b8c8eb8277255a025c0ae80f30b8a13b4b3e95c723b513b617191d705ea025c00e80c7261a13b40a585eb228d0b8e17a9193012e03cc08a882d112220bc47782e30f1a09dc00e8f491e9a4d2c27687a12ac642f42f58637228e052cb3a44eda326472c17b82e715550b8e3c6815d0f4d09de04b82f523260574079901504ee0b8c27691dd027a045441688910c6a1e343d3c7a7258b472c8f4c2e7064118d604b92ad202a09dc17184ed23ba04f4a4b80f3022a20ac398815d28ea18d4b5391dd027a034406a80c9228e476c83a814523d24b148ec549782ba03cc1e683f52be658baa3ac0f3027a045441592ad02ba031c31ad64b23ae18d434a44eda55a0574079801d002e00ac1fb87a529b2475c27690bd02620454412883128ea01cc29780c709a258bc1eb91db256257d48a35475826205740a6954f228e47641e7954a89db0fdc956815d01e6007400b814900e6031c276962f079e566c8ec44ed81fe43dc03c801707ee00740a4807300a204e409d914723964ac4b8580df0c76476c83a84d109e647641b9955c85c73d247a682e3026204f409d90bd23ba472ca3a956285c7405413b809701e6007400b802b022a13b406380d101aa03248a391db20ea0fd4958807323ba051496291d908de0b8c8f452c5a58a42f28f4c01d002e00ac23783c30336559a276d01504ee025c07992ad02ba00acb1783cd09da10748f483d92d9547a604b901504ee13b420e92ad01e60574b1783cd022a2094418802b23ba5b2c1e680f300563d247a683cf07ae47648ed954d2562558c8a390bd294657d4268863a871310741e6862107120e748eb44ed81e604544158815013e01e403b90f7034a41d2171c657078909de956809705ea464c0ae80f3003a00ac7a58f471e923d3427691dd027a132426584c70986475c8ef83f1073e0e6c31a841d0872476c06a83dd2612200c403934710564cb4469827704d6044c04f82e705c601e403b807d239643dc83a8107020a55143a691470ee217a454486ef092513b604b82f523260574079802b1e923d341fb91e923be13348eb94d9073e0e6c310841d09da1e34ab587ab217a472c09882e7022620ac416881510aa22440f7831d00124f7c04f44ed883a0fdc04b82f5232605740798f491e9a5b7c85e813109da05340a7914723960344a6e44ed9e9a3d241fb96df217a04c420e809705ea464c011801d002e00a4b53852f0a66031c9e0849f23b613b43a681052a1a43dc8e58079292e59a2276c4d1217a04c401c82f502ba00a439f84f10f1613b417f91d9044a4784a9d83d1277a1164a6356df82925b66ab1967189ea14ba8f4c3f700563d247a69671217a0524ab5852f0a6647a4acd84f509de17142fd914723b2558c8f091db0272536422c83d123ae10849b5567182ba03cc09896710f1a5b3e3d591cb05ce044cb59c82d11220c82b38c13107ee03cc8f4914701a25acc08982e72396053c29996710b8a5bfab59c03907ee0574079802b104a20ac41893092ce2553c8ec83cf07a2475ca7c91daace347a48a3852f09a257d28f4c5fd029a14ca04bc2f523263d247a68097021a04448f49671202a05ac0c290f723be03fc0838105217a18dcb5991dd0bfa0534ab48532ad6718dc01c815d005200ac7a48f4d09925b348eb8439073e476c310863501aa0f743a6880310a65964b7b56718046007407280ad29aa477426484c723ae11148ef54d587ee1a028f4c10d02ba03cc011802b1e923d348a3816502ee05ec87b901523be03fc08381052cf242f401c86370c664774ab4969323ae47a48ed83d72612213441b95f509a2140c2e281c0a3d303a422094d7129118ce26496cd088a475a04bc2f52326057407980230c66554c85e8131012e451c0b2817702f643dc80a91df020e04148f491dd2ce24764b3c96b307ba0f648ed91d708725352b59c13100720574079802b2612213441b95f509a25c1c0e05679818e0364a79844123b559c601c83d309b659b441b883b261223bc0db8510a3d3451c098815d004600ac7a48f4d2ad25a4c8eb967123b259e4056806723d159e61e7841d0882501406c91daace33d247a69569026203cc8f4954f029e20cc8e5882705ce045a8f4c02b2d26475c09896a70a66031c07485c523b60f5cb5940978c66554c85e82f523263d247a691e921ee041c0829671202a06148ef80972d4e5b3c8ee95692cf15b3e07691db018e04c401c815d07ba179c40484d90322478204bc2f50c66554c85e9671202a06148ef81310072464c0ae80f30052019c0a6814b23ba472c17381171056215404b94ad236a4b14b8791d8812f057404b93092c960f748eb91db055310e42ff84aa853f0a7c35982a8ace304c48c9815d01e6008c00e80292cea0394948814b04ce472c173811710562154a5696d6a3d3554c85e813102ba008c00e816b02de40548ef967501ca4a4405684412daa05340a58267083a476c8eb91dd239647a4173955b1056215445781eb00220e3aaa9c01d01fe43dc0b2816b228e40540a296748c6701ac1e683eb07ea0fdc1f891d923b647748eb813d0c6e42f407f86332dbe43da31bc3f723ba) (ReplayFast.packedGroup 6 0x37ca90962f202a41d44098809ad9a01dc171c41d013d0aa685e8039012e478c09791dd07c201440ae802905c6476426d9301228e20248eb82a9018e037c07687f720ea476c45a845b076a51d632596d6901304bc8ee84db012e478c1f0805109920dccade91930c4a0e4c45588e72dd50aa6011880923b60fb4b579015030a0aa48ef4809812e478c09791dd00a200e41f0815d0046202426391df26be4054a768630a603478c8ee83e1004605dc0bd92b1260240548ef83f900d64d7a171d0bd012e478c09791dd07c201440ae802305c601ac1f383e523b6475c26496d3101213648f0947509c303642709146a8eb04bc8ee84c90072025c8f183e100a205740149309100620ac455955b28970e5c16e86210c4a08248c94809807220248a3944b23c2173c28894ed11c9202606c8808a89700e427093dfa9da1fda270c0cf033641d2171d0bd0072025c8f1812f23ba0f8402882e309a24c042709146a6030574011802b02ca05dc0bd92b121ee40548ef91db2cf218cc404c5e91011138617184d1217a00e404b91e3025e47741f0805102ba03cc00e8017023e20e441b883b11224c2447780c700e6052c8e5879b0a2a044419042e3a17a0b8c01583c30072025c8f1812f23ba0f84028815d0046007400b883710764c2447780c700e60bd48f084d909c2476c958846f228e41d40a580c9239640543cd80ad0a2a110426391de89c30f8406c85cf228e145c0a5879b23950bd61e1846b2cb6476c067907485c700ac1e18457217a00e404b91e3025e47741f0805102ba03cc08f84d923c211acb2d91db20ea033c3fb8819297613b2097c051012e478c0ae80f3005200ac097914705c647641f482f523b603641ef84e12aa642f401c87f71062047c08e84d107860f1c37f8221277a19840a787a30a5d138604b91e305ea476c1ef812f228e036417191d907d2141c028815d00564c041e1845709c242f407f814921ee5a9c06092c5a0ea00dc471d44b2975138606c815d01e63d2c7a380390fee4c24b1788311056044c3b192c5023e0474257878509c20b2c47152c581b24b12980c0d909e613ac85e91e1258b175c01c8a8c85eb0b8c8ec802305ea1e9e071951685eb04bc8a382e323b20fa4028801d002e41d417a8073029e0dc22cec39b083a10f4a70901485eb032c01192b107d203cc01582f50b8a17ec24f964f23be0e6c26691d685eb0bd485e80e9202a01dc065802b00464ac41f480f30b3a115c1e184d12bea20cc996809f083a12822cec0b9103a20d493e84d112650bd603383e9005613cc2ce42e380a2025c8f1815d0f4e476c1f982f5217a03fc0a490f72d4e031c071952120ea212c40e94bb05c6118cb4391e085eb008c09791470f4e476c95883f300a203cc00e801700523d247a682f5018e03449ef80cb00e6405408e9075029e20cc8e5882702260b7417391930536081414484692c2d0bd609791470f4e476c01182f5256305dc0bd901523be4a2e07496268f4f057404b91e300a204bc8a380d92a42212c3d390bd01fe43dc0b296b68f4f00f404b91e307aa01440ae812f228e03643fb88311266137c8f082f502ca13b60d490f685eb00f40ae809723c60f54028812f2616451a171c5c5025e451c0289553038504be028809723c6057495891db05c6476409791e10322066c87b9075019e01fc22d9521103a02e2097c2e323b204bc85e809723c64ac48ed83df029a014426f845905ea0fbc8eb8373075e22fc41d893285eb116426f803902ba007400b967500e6405406380df0c624a2c83a88192d010b8e09790bd0072025c8f192b123b60f7c0a6805102ba007400b83e92cea01cc80a80c701be18c483a881900ee0b8cb4191e085c70fa40a684eb0bee14aa097c14d003a005c09791d907d213cc03981cb0a5504be04b91e32562476c02880ff21ee0574171819320ea033ca90881d2975014604b91e3005204bc0288139026204f409d9147217a47748e580ff020643dc17a901502d601e43d391d7255a47641b984ed23b64ac61f992b0a55b3d247a683e909e618dcb6d852e8f4f00ac7a48f4d07de18dcab1839f0ede5b7231bc7a32ce113b67a48f4d08425b1440988ad07220e3c3108625099a464c8ef82090bfa0bbc3d184f50a050bd609e91dd0272451c097809723c60074b3a83f32dd90b8e22c845b23c209de0d69074812f007413b8097027204f48a394d523b9025e13b92ad012e0bd48c9815d003a005c17184ed23ba0fdca6a91470c6e01cc29780c701ba03a4268907523b61e8449990bd01fe13cc87b91d900fe0f44a2596808f4320c442381bb0b8a14ca31bc3f702ba03cc0148149029e472c1738113104a20ac42c8855044246d49de94c889db0b8c13b92ad012e05740798017005618d408a88251056216445786370f42107427691d707b2592ca9a8397071e4764310801107d64a649808691236a191c10e87a7228e032c06c907523b611bcb0b47a7828a052c9de47a1812e4ab413b802b0c6a57ec31bc15d01e6031c074967d23b513b6079802b0c6a045441788ef255a057400e8445087a477c8ed967d07ba033c2ed80c701b241d4288930d228e13440a290bd09b2136c8f0964d23b10b8e13b809705ea464c01582e309da477431ac4c9098e475c8ef83f12d2513b63c6815d01e65b3a171c78d012e))) (q (ReplayFast.packedGroup 6 0x57d44198831265a209c4238115099613ac8eb839b0986107421e91e1202a034404f8077268113ae00284c9099a47748ef85fb2a4913861ed9308899704cc01192b11062211c41b88bb00720014036807102ba00ac7a48f4d08ae132c83a80cb0b3a4c248eb83d907b647748f195690f41132e099847108de47848ec84c323ae0f3c2ef44c3800a01c4015839b087a10e480a91df01a217340dd42a9826603ccafa8837106222ec42382a920ea059426191db09c20134275845708e211bc2ef91e123b2475c1d784cb001653c48ef44eb81a2405409984eb0379177e23896ad23c113ae2e2800500d201c425184410bca477a270c4c323b600e409980f32bea20dc0b282a920ea20cc996800502ba4d5c2e284e123ae4c241e791d908de5492270c5c5000a01a403884cb23be17348f084710946107421e96c32029132e0028071005653e2261c039026603ccafa883702ca20cc996800500e2057401580d926ae178c8ef838f23ae5a4c80a84e107350e3e1eb93088553059406594cb08ae01fc07995f5106e207c41988ab265a04cc01c800500d201c40ae802b107e4d5c15485c523c20e3c8ec83c309d647742f4964b0bbe476c8eb91df0872128a1c7c5c500fe01a4038809723b6128c20e809f202a10f422091d723be0dcc1e7855b071d0aa603f80cb0266532c41f859926ad04be22b83c2824b0fa4039409780fe5a02028c3cd07be0f448f191d91e923d341eb83dd23ae4774a6c954d0e9900160ae80f30046007400b809723c6014409791dd07c20aa407f90f7099604940a2800523b603b4b31807323ae0f9c26491d9007a5014b17841d02d65b42002c2a9024a051409791dd000a13248eb84c3007a00dc8ec907507ca037cb5344c380460aa407f90f7024a04bc8ee80050992475c26391df2daa132c04b91e307c201440ae802b10064cb4261806b01ca5b3480a84e1883a5b0a261c023055203fc87b8125025e477400284c923ae131c8ef8051012e478c1f0815d09961fdc40c8145003a005c039935f07ca40548ec80792d02130a002c12509960aa407f90f7012e478c09791dd07c201440ae80f3004600a4002955302d605bc035901523be5b9c0c9935f083a41d48eb80372612200c41588ab2896045a002c2a9024a0514265809723c604bc8ee83e100a205740798023003a005cb178115007a00dc00080051056476483a8815115e037c03983e523ae5b14b744125812e478c09296ec85c7204404f4127909206ea092c2a901fe43dc8a381650996025c8f1812f23ba0f84028815d01e600ac092901500f213841f68127100658bc99682e32d99049e00e8017005600f401b91d920ea11bc07183c3024e01ca270c4cb012e478c09791dd07c201440ae80f323ae13244c3962e824b0aa407f90f7228e0594265809723c604bc8ee83e100a20574079801d002e03a427091d7099258bc01e91d907ce0492270c0e92945132e154812f23ba00ac26584c9098e475c8ef84e1228e036406891db202a0fb431944e1818e008c0a2966326be138213bc0cb04ed132e26591d9018e0aa404b91e3025e47741f0805101e6007400b932500e6554c0a381452396451c3cd80cb26a641d426a81ad23c14c9615493252603476c06c80cf26014c9626591d90552025c8f1812f23ba0f84011802907da475c1b99325202a59bc45a94c928ea0ecaa64c12f23ba0aa426591d909aa47840d690750196525e0cb9146a64b034406493018986451a265c2a9025e477401588090256132a404c4c9098e475c8ef83e52d9218cc21c84e1abe64052265c2a901fe43dc02880f309c20454a9e95530996451a270c0c70552025c8f1812f23ba0f84028801d002e00ac41788ef09c2475c1f28073028e05148e591470f365c1c28c44e1855203fc87b812f23ba00ac2709147264a032c8ed907509ef0f9c23783c289c30aa406381452d4e132e1f391db019e130e0c99074860b13dc17a42a9812e478c09791dd07c201440ae80f3005642f401c82a9060a475c264962f0986134426c84db23c2476417ac2f507ce13848ed44c387c21e549a94305855242f404b91e3025e47741f0805101e6130c182914729de0f8426584c300724c0440444cb807205741f691db01b2132a980c4c723be0f840ae802b2d9a18cc20e8439202a476c06885e90c62548498488b5102623ac04f8517001619bc1d94809898e477c1f0803902ba00ac8ec83e52d9218cc21c901523b60344265c5e91519130e01c815d01e600ac26884d909b647848ec83e507860bd422b846b100e58bc8ed88d30a125b3420e8492860b0aa404b91e3025e47741f0805101e6008c00e930123b20f94182901501ca4d7cb3a91df0296131c8e5879b26a50c1698091d907ca0aa485e8039012e478c09791dd07c201440ae80f300560c148e5814b2d4e031c06f88032c5e41d49968808860b47641f283e102ba03cc0158f4b1e8e1e6c9a984cb09865b341cf8621060a131c8ed83098872477a182c03901aa18c4402883111fe048433e8305060e0c243759698a6a704549a98514a6030aa485e8039012e478c09791dd07c201440ae80f3004600ac98094972a3220cc4188827022a131c8ef935f202a18c48ed83ed08725b32a63c8bf00a9528e01196aea92f00a4110836527794c061f0815d01e600ac03580c701ca) (q (ReplayFast.packedGroup 6 0x596c8ed91e10b9e02fc08a962f105e00ec47791b50a32091412391cb0f36478a05fc017217a03fc87b81650326451a023c017217a4c04015800500e2040c26883c30712405400b90bd060a478426984d7078e191c37f82a902020574079802300523d247a6846708de41d402391e3017e092c12082130536472c28981150d8a1e6c398882b05120bec481820b0c4219f205fc1030056005c85e830523c2135c269804723c6032c8a38005055205740799193017e09148e5879b05ce5acc08b40bf800a0d9412a40478056005c85e80ff21ee01fc023800500e2040c26883c70c8e0f0c22b82a902ba03cc7a58f471e923d34123824d04a6195c8da91932396558c0e982e70e9e045c17a88251056475c40c88590fe2215405f821d06ea596415782ad0606189c544438981aa0324b5e410385520014079853123b2014408191e3049a094c4499193239647741738389022e20bc47787990a290e26002810323c6091c8da803b0a62476444991dd00a20aa400b90bd01fe43dc038815d0056202431a96cd1006405420e932d2df1040e29891d900a20aa400b90bd01fe43dc002807102ba03cc015810323ba0e248eb88e30b8e092c12091cb236a1e6c01d935310125b342638803083a477c99696fa8b8f0e248eb88e30206477429891d900a20aa400b90bd01fe43dc002807102ba00ac8c985c710125b34263841d23be111480a96f9102620a440396690076472c12291b48b8f0e248eb88e30206477429891d900a20aa400b90bd000a01c40ae80f3005604549a9882b105e1e6c47791cb0a2209148da803b26120c148f085cf0b8e476ca7c91de91c7005c85e80ff21ee0014034802302de05ac8ef935f20290e2600b90bd0256040c8ee84c9070a199c29891d9000a01c4015838911c6144c3988df30f36472c12591930c8618946f748e38206477400282450482472c8c982f70f360b9c653438980560014038853123b20f0c1e386ff0206477433380510552005c85e80f31e923d343c6969126a6558c33082130ed209148c98c9305ce472a081c6670a62476400b90bd000a01b4038802b1e923d3495684f3239614bc1e183c72d221bfcab18661248e1d9c3b4824123ae464c31282e71949014600b90bd0202040c002806d00e200ac02891db0712478c1f083db23ba475c279950a871300ac00b90bd0206040402891db009a0aa407f90f7000a01a40ae80f30046091c1268253236a464c8e582e71126477418481171056205442a94ad2cb2099c1c496f907b240548eb843d015d224e00b90bd0202040c7a48f4d2ad2566a298c017217a0404081800500da01c40158f491e9a14c41e983cf07aa47748eb91e32ad25364b6c48058cd60c82298c03d0a62201483a4213802e42f407f90f702d6084c80a48058552005c85e80ff21ee0014036807102ba06b4095819323c2451c0b2880511264c2442681bb0b8a174c29591dc9127451c00280690046036406892b123b5201600b90bd01fe43dc8a3816523c2040c8ef85510a6e2c6a298c017217a14c40658195228d14c600b90bd01fe43dc01e82a902ba201c40e94bb08c606bc8f042f5800a01a401180cf0192476cb5790148553005c85e800500da01c47a48f4d027a04ec8ee91cb0c6e558c3d4812b0a5d005e09882a909a20014036807100560bd48ee852f002e14c4b4891d909be47840ce83708a63005c8e582a909a20014038806d05ea4774297878d023605740798531048e09349de919305ce1e8618e9551111514c615484d1000a01c401591e30a62144c12091930f420aa426882f523ba005c8f18531000a00ac038851304822014026889321ee464c1e38647239601b4297878d00d20574011867d1236209c42982e72cd207c40b5826725224052449d193000a01c401583c70c8e472c036852f0f1a05747a48f4d09da491c17391d70c4a19f4490889306412046aec867c900b00ac00280710552134429891e305ea4774036880507be0f6c8ed950b23ad2016002802b00e20aa426885310a2609048c983c70c8e478c03682f523ba14bc3c6803902ba201447f867d0f431884312839f23ad14c600b82a909a20bd48ee91d909be4784002807100da14ac2fb8370802f0aa4268800500e201b417a91dd0a5e01a400e80172505144e1e19689078d13b60839508899701dc4c342f5855213648f084ed055213648f084db23b200ac002807109a20f0c23591db07ba596c83a845705ea00e40ae88e285530aa48a387a10a62477409b80f3023e204441d88ef0a62477409b84cb23c21e642e883090a252046154819d228d0c2600280710056132426396cd0612475a298c2a9228e067408d82a9228e132c40891cb026a03cc002860100da047c41c889100e2057400b80290a6614c4114878d277a0c7a958d6272029261e064809e90230aa4b8244cb8552451c8ed84cb026a1e861b291ca8bbf1b7c31f4011802207b22cec3732d8113ae22c96c0899700e4002815d0056132c42a84eb071e4c248eb83df23c6091c1268253236a464c8e581d305ce07bc31096f489d7033c83a82a90332451a261c5c90a6e16aa109c00500d2008c7a48f4d02de4a4410991de855300e40ae802b02660aa487b8107020a130c8ed80d900a24f7a265c8371265130e15490f7020a041c099800500e203cc011802b2562) (ReplayFast.packedGroup 6 0x10042a156cb810a02b2b49c5632d255b064538904ad7b1c2431756b781ce02cab59c6ab0d72112a1bdc37b07415a4e3af86c90ce612c41c684010c521c242a1568fad1e05ecb4956af8f0e1982b3ac1fb005d59b6b36967507355ab602a88d709255a763b3867f28c65a6631f864307ca0de436f839aad2705bc86d568fa2a2059487e481187be2042accc045077e00baa06c52f2b325032b43c0e905355a163348e7aad07420423191f2ad0319bc737567d8afa159c6cf567b8962150ab3cd6c924d60facac056779caa37a42d18e3c9c73394471c85a31bc95606ac0869324d559d6b36807107e2081431f56718d9e09f2b37c7bd096224e2b36c6452b020812b34c7730efa37cab33ce952cba3b9a354c4010d52248c98e88f7129d599643389230e1609f2b31c7fd0a81597604180b0910f0c341588871110d55ce3989572acb7030423f5653962a363404d8bb6aca31b443ac862aa5e71d2c16c92f30aad593e08d81b2898315442a984c12c97106c0175649897e10642a741f783ee0782944c49f251157ee3a987591c354e5610b93952bf558163df9604ac831b4c30881e904b20d2c97c886324ad58c6335937a8c5b12e431648f18faa1ac4478562d8f761bec12e8923113623dc19d872d0a85589e01282612c89401e04d834b200d589664a840118f1585e36486692c8257ee334937aaafb0b3419f957cabe71d8444d889926de21f4315879705d538363398e0c856b1eec15a55d98c265a62a8ac3ef2a29533e30d94cea56304e4958541982725062adec1412cc91e8609a87a0ab4704e4b28550b87ce542a1c0c04507012576200895ca6370f7498d414387c2050a9abc0fd26ad22263c18888a9b70fb4a6d529389624a4a9fdc75f27f5565e168957ca77b0f4c9de411982760462481c041120555c609d96688aeb11042ba4097819e025aab3c0d32ccd55760679682aab70f6cb3d5553826e59b2aa7c22d2c6154fe09c953ea9c30324a70554584a655129fac5b927e9538e1f894e2a8171e1ca0554358b6250d2405c61510150dde30a837689eb052427a534187d64d0221dc3f508753d361f58f4caa070934a8140938822024aaa6c24b2d1d552e2fa9686aa77094ca9d553587e25a12a8cc2472e1d545e300969c88f7105423d54ad845a52b2a86c6c92ae154260b3962c928f1bd44a354f587ce53d205dc0c90175526e2bf949aa9570924a5554bd819e52f2a5cc0db29714f262d893c892831dec4a04933826224ca498c77b1261541e1218224a5ab1efc96a54f9810259daa78c3e52b2d53be06e9616a9db0fbcaee543f8ede50faa0bc3e5282d4ee61f393b8a78b07549e252c387ca4b0a957c033255d329e16c8ca6a9bb04f4b2e54d9896e37b2a6ac5a70a81532e44f8338a993129c3ed54a387ee14ca5b9c24f16e5525e1248204a8eb0fd4a25c2510d2913d627a812c8bbf0e6c2ef839ea80b03a405953df87e614ba9dec4d508b20eba9d3c78b0cc54d4e0e981eca6a31d9c31f408d81c20314b29808ca683196c1e253278d62120a992c51d09f94c6e2e7845f0925050e11f8143100d4c06073829aa58b2344249411985ce0462958c4cd2ca14ab6074844129e54aa63d58370804300841cd52818d561aec150525586f60e6a8f0c877109947760978b29161a15c459851d98f1214128e5c43d2d9146d61289280811f024404786c4a3271074b6450bd81de0944163507581da12aa7a6c65308da0f127a5c0e92d5d329e16b802e930f194c362493f86f25922251c0e30945248636b84010ad2109a481c145264d238e168831126360cca449c6a70d42233c48b84650e2a193240bc3fd084d20263b2940e8caf501c165944c8c6f1cdc39e87b08c6b13f43c4893f09f518ce1f383c48c4f032c9a842b38de20aca2e3c7d30faa1d943b689248aef1b74ad145758f86110c041931501090abe157844a8a6307e40f0444d889a114436f95968a2b1b24ab7438986820cd21bac0e50537020c9484277839a09dc097c12f0ab615842af8b1684ef073414d8277060b2ca46fc857f1c8509de0e68559060a09dc1844093814e098c049430986122c3c2bd8aec861316042bf8d86860b07342ac8b3b1c1215f413b8da286074e9c734429b8ab20a6c2bb85790ae637fc13b8d8e855f1b9c948845485370a6c2b882af16610bd62aa81910a9d0abe2b885590ade09dc57a42ad8fce2d42154c5bd24a90a6e2ac8b0d162e15d45738277881e0572109c0f52c4905760c7819d0aa504be0978b3b0aca2c3a097c56d0ace3822081c3d706e61164b5541018262541a05fd30911d6145a028c47f1fc65b2495486ff0905011e1cd96c906f611f200bc07100da14aa002c00500da040c2688071008e47742958f4d1e92005c85e852f2ad6478c02886012dd901461b8810309a20014038806d008e47742978017217a3d247a686372db5011e08184d10552005c85e80ff21ee0014038815d0056014402383092d9a131c28491db083a477c319901501aa5be44098817100e235c01e8493025e4762028c3d300a24762023c1030552005c85e815d01e6011c8ec803d09aa478405f962f04ee5b948a340bf802e42f407f90f702ca525a023c10309a20aa400b90bd01fe43dc002807102ba00ac1e18457008e4b14023802b000a01c408184d107860aa40ae80f308de))))) (q (q (q (ReplayFast.packedGroup 6 0x4f7c39b874b2ff94f7e30393df0c11603614182910d89602e37c8c16b01307341b85807a57e0dc2a87c6132a1e4deac02c91726f5600e15b8370925318441c68928b00353bc0d954678b6a519abffc73726d95f9e25c87c30f165f2cbf384faaffb0c9417d57fbac621f8c68157f986965fde12c82b92dbd5fa63aa86112fd159d63b79674afeb09741a2809b05720ccc4009670afb3026c8145631ac621f8c3bc87552fb149be1aa876d28f249bc3e957d99abe2cf472287bf05a212c40aa970f8ace5bdcb8795e4ac631f8c59e96312f7a1b74a3c8111197d5cce12e9316ac635fd43f197f71abe30f472f87bf0c2258c471697d91b4a1b4cb99890521ed5fde3f18b3cafeb1d543f18d5f167a30f472f8e6905a20d2412e86d10afe4c5abe5c61b28d15ee656c97cb1aad58febdc87ceac63097416887790eaa12bc49d889925aa05b419953ebac6258fc9f5531786664c5c3e457f3ab321992bf8c067058d5fbe0888cbcafdb0eec1c157eb8f165022beec0350062114ab99d277187a5f74b9992d4afd35b0487b57e785ae4bcc1df9278a8d312e4a3457b98e6e153a928d43f2dd651541019251004e01a412897b8a6770d14acb4a9b8daa2a6a186c21711324cec18641bf92c21f6a0dec1bd009206faa98c3f52a615f8e25c85572fc64ae2bdec7e92f7951de44b87f928ee0ccabf2d2d5265e4deabf1c40f0b255f862bf83492ea55f7e0a3812cafbb1efc6ed8c3d04ba1bf2af2c1552bca0ceabedc57d01365b7c0c480d7021a0702b6dc7bf04b65b6abecc40f0b0e0aa2b6dc3fd2db55f5e30896c1249d4fae3aa93eaafab091c1135749842e5d22be9c93b0ffa1a8c2a156e1868a096c36796e0afa31b2415c948126fa4ecabe7c0832dcd5f361aa9284af972e3c9438d1aaf931b943ea55f38daa0b3419f957d03d257cabe3c7bb0c261bcc54457c58eda1f4abe1c3392f8349dc48257bf913251fabdec7e31cd11bf637e83fd25f15d562029754ac975924b25854eae4f184cb9346518de61942bddc6c912455ed6bda8c7eaf7302b414f57b786f63cfc2ab43598eda1b941ac87d0af6b123464557b38afa368abd8c38d206d5eb620a97acaf5f2bb41c68b34af5b16fc2a957ab8b7a4ae2b3ad6e92ce95ea6178874caf4f0fb423e57a58afa2ceabd1c03305fd5cce0a9925aadf70f043c586ff28114f1e463936f0c221b4cb7d93c685ab185430b973285a70b5416987f110a207aaa37c6d32d8251babd0c61124fd4e262c39388a5bf169c96f57998f7e225cbcc48f982aa159c47c44a7894e4b3a050c07701920282bcfc7370a095e763b693caaf3724d461d5799aede24e2b8ec08f2e395e5e0c18fdaaf2b0e14a1f5793ab325022abac0952ae95e46a5183f72e315e1e2ad9786af1f0fbc1d1527ba4f6205ab99d733023d4c863f9813126415e3636e8644add300d40198644aceb59d4b74578b82921412bc4c755071a4f3c87b57878b324b7a9fdc4b127f5564e0b29592af0b236c26757838af615fc57b57819142004abbfc28f05ed5df635e874caea70b443ad9752aef7054c9a256e1adc20ce2bbcc5832e294bce16b92f2a5db1e04976577782aa150abbacca70e995dce3ad87b92ee312bcb82576f8d4a1cac199576d882a154aba9c4af2ea5531628e878929895dae26b893aaed3168c9c857678c4a0e42b3dc5652cf55d962b2857f16655d8e0b58ffeaec30e3440b575f8222278abaec3df09255d6e5e8866917a9197e3c3865eaeb31ce439f87b2aeaf0ff449152f58dae1bf497a57558dfa248aba9c7850d2d217e42f884caea30554b775511a4ee14a425881552a215d3e02180450cc95d3636182a2ae97086442f8836addf12c4b774927842e249aba4c6eb0cde1dd432746418dc21902ba3c0b92e8b4cdc0dd42e380f203440b382e2ae871b7c935559381ee04e4ac9484f9142213ab82c6132e095d063c08a88a70700ac0169382ae7f123440b53cda79a18bab9ec38d0ebe184420085630d9a4dbc4638923249e5cee3828426ae7316cc2a95737922e251ab9ac6d50c515cce3fa8836ab17562cb924929899e237c49457318c261bd4491572f82aa5c7cb96c89f066d5cae25c874cae5316bc54857278dea4be2b92c56329255c8e47988972a23150c3538336a8b312bca2c550d8d4e0ce287bc38d2a190016002816502ee43dca889014ae4349dc46c571f82aa5b428b1c17722c55c762768162ae3701bcb8cc06d0d295c5e2d99648ae2b16cc9a2964924f15c4ea6596d0ae2314a42a1510382ca440ab87c8992e1b150cb85c6a312755c2610196eb004e5912b83c4b102aa5bdcb6857058f0224ea971c2b125c6193ab81c901101907de16b81f6adff12c4378825d0f7e1b34b6896dd0e4a1cacb7b56fb84ae248ab7bc7bf11ea23ec49d931d0d4a0ceab79c3ef07355b462b196d0addf10142a156dd8ac61004b6e41f784c207da153c6b10d860a9ab6ac40b2da95bb60198031053d5ba6a9c96e90c7d5baea1f94552dd30fc41cd56e588161142b70c72b12455af62b196bcadbf026c36d827c815f039c05756dda5b25b42817d02f02ee45a2b6dc6db12455b660c1818522d146e618391b8adaf10142a256d5892a120ab69c6731ced43f687e816b203910d621a84470d895af63af838d2d7a5b4625896ccad9f4dbc46393c6ad9b) (ReplayFast.packedGroup 6 0x51ac56e8d3b022231bab90c3f527e135ae6b687df1ad55c3e012802902c559e61e09678aa5712e49e4531f845a4c7a41ac83510ba54aab84c077016d5b663a684ed0a96058ab3ec7650f9d58c61499300abf713c423f55a9830a3fd2aa6d24f071a562a420c34b070d1fd63fa884102b5551625b85a3259d53160aa85610b3256a2a49c56b292552662008922a90321ccac78660a8ff0f6cbb3546982ee5b6298dc0cf2635511e3be9812a84f1f0cbe553eb8ebe5262328c77b0ca14e862d794c4a49f1d7c927537f8ebe57ea928c6d5290143de01f954494cb0764aa6479da53201cc01f847e890b0c4c24246578eba195a37ec32330a113160348694870f1b54a4081e926fd0b563f4815782ae58c20fdc341068a2dda0abc4c50fc62d440fd8db10afa055c71f8111199e1efc1688779095e5fa473a850b21ee1d541c382d517b50e1e26287e302ae38fc25790f716a207ec6d8857d0eaa1de416887bf04b60ccc04d86cd11362264463886712765b7c351871b08550b56a1f83851896133cb90983a82af13143f18b5102ae615a15fd83b1895055e0ab85af21ee1f8c0fd84c51b621b345a8857d14ca171416887bf0dfa2f6c12d809b05aa39d430c876f0f3a054c19c889b113a231c433884524ae5b7cbed8235057e1c6c425810d100e0e1c217479d89721b345338a630f86534c97392f31bd60feca3492e50f3a39ea37ec4c502ae07ec3f187bf1896097437e50f7898a1f8c5a8834517b60d04667833d03f636c42be8a6714c6055c3aa877905a21efc2d98c4b04ba1bf471f84af0a165fa473a943f28fe0e140a984cf2e424b5237ecdb10f1a1bf473a86e124a11bf6366861121ee4fac4828e7b0dfa2a3c6f54945a742462c0c29000898b055c2d985850aa2054cac18945098a07ec3f182d1066a226c9b78111190a43dcb8444c582ae1614a0081fb0fc61de416887bf15ee2d14c1a86cd071a43dc256890d2792232458484c52e7d25160ab833d303d2206c1d932f2e910c36168830d30751e76b9388c282af1fa40ab450f973a0d6463e4157ae1e25140fd87e302ae367c5e18b331cae096c16a8e4d250a0d54187c11119690b562be809b0d9a0e3487b890d121e2324435842f02b31c6cb6f4157ae1e25140fd87550fc61de416887bf096259f42b18881288e26745a88b45284e2a141aa825b30865c4c0ac81570632096c3aa877905a21efcbcc879d0666220c287850b11320c3c16a893aa88f12c43df81552e3e511cb89567d896207ec3aa87e30ef20b443df8ba315ee096cb3e81552f415c3e3f182672e1e2ccc72b8111306d5c3e0fd87e330725c3c1a9835716a2615e0888cceb07336c457b8359022232124a2c1fb0fc61de4168894530722f0c1a28b32b073615c19e87bf0962158c4409427068a2f6c9429838b0af2e8c1a28af6928b0cf40fd87e304ce2514b878b331cae0d04c1b570f8fc61de416887bf0962158c440970f284f2d449428b44928b36c457b835906823212440c75511011e763aa97992afa251444c879d11b6199c267838527b922063088929071a1b4ca1341fb8fd258c444081fb0fc6615c0888b50b0af07ec3f1985502222ccac2ac5b32ff92206b1887bf03f61de408884b106321d543f182d116a249942c49401067a0d5c5a28a850c2222020fdc7e903f55ff620786e30b0e58fa0fdd7fd03f61f8c6678cb50b0e1b8c207963f0b6658c2c29c25b16ed5ff60fd87e30ef20b44b878abaafa7096c54441fb8fd207ea352c8f511f624ec98e86a5067107ee0fd96318fda58c2bd0c91d11325f4c44e41fbafd61d543f187790f1a0b443df8b5114c6299c0e698531cae18b42d99779268a4db42c197fd30220b5c0a98737095a0cf41a982fd17b607ec12d8e752f422472c29c77905a25c3ac28c24d05ed613e55d857d19096136c26857f0af62ba2c26cb250afa3652c25c33f17b5612671285671649611e5a885671cad5fae3b6940eae73165c0aa9470ae13500466295838eda560ab75c1532e715ba625884af1c4d49461a99250ac4f1b74b74542f9002495a547c5af0972105492f8a8f0bf650ba928d7092dd6080c92896270d760efcbf55845acba02c420d92e6a4f70ff493d583f8c221b4c49d88c5307d610e55d8c8516ee055412d9712b08301fc41f583f92520e342838427307b1224305583b85a24e02c1ccbd12fd22e8a440c1e91101537e07a94deb06f2f0c1ac8cb4b06b2d14bf48af6afff1e2cbff583386f20e722a2c89711e61512c18c0c101e15f9e2de97e6871305541c4547f84061b849a297092c4e1b0c131894a8a8b51fc2a257578dae5d5ac17c6110da660a2c16d4d31bb160ae20a85b10aad60a63df86fb04ba248aa45d48b24ad609e3df825b0d9e248ab87c1552e1d609644b933ab047124463b5821868a2acab87c7bf0eaa12c4b8753e5a7ca1f6a253d3d90b4e129ac0fc5b311e31614478581da63a259c44e87fd096e16943ed869f0a89606e2c28c96adef5bdc2a1581982aa5b362b596cca84f23043ca9426b02f5e644af570d82aa5c32c0ac25d2e255ffe1e08504aea3159cba853d98df2169c3ed4553839a18222a8c5510aa61cdc9ec53df8c0e18249ef83f300ce1294bff93cab0271be42d487dab0171becc055811a7be053c3035431a8622272c07c06900ce0cc2bfec58326da)) (q (ReplayFast.packedGroup 6 0xb341c44da1868a50e244ac95f112e258443e896310ce4dbc36a825b059a0cfc3b081e924a24b5c13d82eb291a18bc1ed823d1129356e37b983499ff1df4c0e4cbb86ae499261cc6d906a21f222a2c5a5096e60742a2833b12be1a8635087da978f12dcb6b4b39af92399467f8e41178e4f2c59c821530ad2f1e6d097c91cca2ce461c88c91ab661645e3825b068a026cc2d8cbb06aa560c94285591cb6381c1c684290e361c54b6f937d249d616e59c809b1ab60d1412d97c91cca30e4464957d1136219cb3892570e36078c0f48e5b0ed61b743229401070a15642145859af92399459c835930af32ec0888e06b0ab0f9c1e3585184ba226c4388917307d610e166875d262d1bd63c086f4af7749dcc1d5775842a1f0c35e841b2ee95df63e1977d0aad579619e833f0b8d56863bd87da861b1e0c1865563aafa399e92c944699ff33fc733877f1ab60b4470384b12f92399429a87bf18721ff459c926f02aa159caf28cbb0a8622643b1970aa877186c3c583c10dfe5ffc3a686652ac6568234cc34102aa50ea34bc6112f7510be39487210e4a1cac34b4429885e1a6421446918c361864348583f8de24dec10b8717056130e661c97c91cc930e659c889d1ab630e41ac8bc7267633fa61ccb39307e22746ad8cbb06824e0461c583f9ab60b4467f5839868e1b6412d889d12ae15b40aa87c90e460ce2452c6110da60ff44525835b076085c9bc82b0b027093410352db91ee14f237ac6f525b5535620294d4af931f7c733572b810600ba48ac7c32e5523361ab97c8901b1bd41d68613101a493448a88cd152b2a544a35727842a00cc17e55e7892e579a201c565080512ce30884b2a63f00ec98f4679871619e431453c7869215e498b476d8af2477210ad3c70eda0854b938e1eafd30d1c54257d985aa0d1c5c257bf87d60f12bd0c6f70c995e06355847caeab103c2c1844a842b4f1c10a876d02ae5c9e3f48214ae3321c497056bf84420c8cc0354038eee500a0abcd7302ae344a7fcc1791ff1562e37f83c12ffe067c2435163a2c640a2a64c6d301365532a46c27f01a609eaa06c68b07ee1bfcb8c940ca8fb15bc2b98af48a1b1434bfd53c78fc608525f8c6f90df62fc28e0c3fd305d34ee8ef908705564702547c4010df24b7c9e388f694b31a9c69d495b81ce53ca488c38d24f51dbe12e97548ed34e442b292c889670e34369856f0965193e1c697d88a5b16e423f44b58f761be41fe89231136258ca3e83328967122c93d42d38a5a1f6a12fc38d2b164faa10ac76929921db416987e71cca1bb43b786c9291a394cb5f87bb0c221d3c68797bf1c7618b46d6838d169a15f410a848d2f4249ea10ace651ca638ec3168dad071a1dfc37686c914b21eec3088de72e4e2a3c92d86291cee054c6b7890526de0b444ad891124ee23043ed864f067612cc25a85ab042a097cbc057bf85a653243b4876d0fce3994a468e530b661da4a64876d2f7e379c16996bf095e343c3f38e65291a394c39b936d1b5a0ff4a6487690eda523472982d30fce399439b936d1b5a1dfcb5f87bb0ede1d3c0e68b4d0afa60fc1688d6eaf7f1db43b482d32d7e12bca648d0f0efe1f9c732948d1ca61eec3b786110e9e1cdc20a85b124ba155c9b6855902a636b40e68d6f05a224ecbdf983ea8571eec168927f25ad16762ce942b2d455e866b7825d188d523616987df291a0b4c3b4876d0fce3992b93c6670cd2521473b548d85a61f7c3a7876d0ed21dbc169948d1ade1eec30897270fbe386c68784b10dda1dfc168893b114e258448287db0b4a38eca3394852e9236b2b93c7df0f76386c6878e7709621dfc16886692a1e311aa46c2d30ed21db4a4696bf8fbe386aa46d48d29931f7c169548d85a61da43b68de71ade1db43b4876f0c221b24202948d11ee60a4623548d8ed21db4ba88b4ca5eb0ae4159522b8cd2251a6b6c58125e935ae07784a494bf19a492743ff8af6493c9b387c885a71da43b68e7d0ed235c43b482d31caa0ffc4a68e1d0aca2d3c201c3492a210ffe3b48e1d0aca1dbc368874f0f9235c41a48b4e85a71dbc368876905ba1d3c39b8e1d0fd6399c2d9936d169e5e0c6d782d30f920d246b842d3871a297c3688955129a4dbc463927727d6493cb9f86770e2a37a4213842f29a61a9c20183ff0136054c6b8834905a60ce23b7c76f1ada1da46b587df1ce5385620a85569c1b103c2ab4d6d8fd235ae3b6876f0ed239c43f18e749ad31694a64892e9ab31bbc3788c189a9f383470a466f8cde19a47384d479202493a69dc26b085934ae48f88f7118e10041c686d3291a4fea68ec91f0e124faa637c47d17ef0fa41e34b9387ea5afa56ec56b2fd10576bd08d591ad634ac69d97271a8e05746a78d6d0b4a1f8c6b48765101251e4a448d1d15ba31bc5c9891f11ee219cbfc8bf69a5734ac69d4d61839a181a695cd2b15b9237646e84ce9a5735ac36e8d610dc634740ae8d4f0ac61b945c986c72e4e351c25b809b2a9a1c54bf485a51ad90576bd08d591ad65c9c6a398550b66161468e96492802154456e8d6d1ac234ec1d0857d071a48ac2d48d2b082a05740d2963f0c12181c35583f3078e121abf4c6db01362572bedc56d2a895f2e2d9936cae4f5e84b938d58af431f9c6b6579985961d8c49c576787e611faba4c667249d5c9e6b687e31ad2) (q (ReplayFast.packedGroup 6 0x5fa439a86ad0fa22d42314d48718962ff41a48aa08717294430d861f045207f439d87351e923cbc1c5835f06ce18a46b898750f5d18a63c687970f323d0cc548f3a8717186c30f822903fa3d2479786191e5a294c19e83611dfa0e2c6b887972eb50e2e30d861f045207f47a48f2f027e08ec0ae86191ace1cec35687350f5e199c9bd8913120e1fe41c58d73290e51e45cc925118e90e2e4ff87590da218a43e485e52b820e2c6a04a5383fa1ab439a87d1301235cc3f58d5e94a33d6412e82d10c36187c11481fd0c323d0419e938111364dbc48b937b14a639bc52a8e7b0eb21b4498b965114a218a479783611dfa04fc2f28e19046e0d7c1c595c11e592956356948728f22f52528c61b14a218647378a5504ba0b4430f861d0eb21b4498b8559278e49e498a53c78c3639442b298b29e831cec39a81fd30221ebc3d883f704ba0b4430d861f0452186435687d1312260241b8814d033207240ce8f41042e39bc73d8e6316961d649e34f418d6a1af4af78eab1e8200ccb54824d1e6e121c0398463142d624639a873b03fa60443d787b107ee61fe30d861926252f5630c861b1cde2f54c558cc8b023186cc0898c105aa62cac08cf590c36187c11486192eb71a2c7a153c78da24f1aaf7cf1703fa1afc3a486190d5a1cd479982a105f2626a7acc1fd0e761cd433387af30fd3d260ae821717f907f61b181fc9e3362b4542415782ae387a0fec35d1e323d247c087350d5a1f44af78f592eb60c9c19197bd31221ab435f82a1064e053c39d87472b7e624c1f985fb0bea07f4ba39810b123186430f82071e5609bcc48575b9e323d241ae8f810e6a1ab43e886bf0c3256e479582a131353d26c61987f064e625430f8619065a082439a86ad06ba1f44c5a83630d7e1ab4150975b318a0d347a458c585725d6ac61c6190c3631143348c40b18339e46888217189162465ec87e917b557be78c87350e761eb4c3f8fab2b223d0c35695ef1f1e57740378071079a0fb41988fa305ba51e4c488f2b31823e04adf836f1e2a050406c98ad263d630678c87350e761eb4c3f83692b7d6246c3f8f1905e63e04c2f989102f2060c0c38ef91e2a3a947d9808329ed57be78c87350e761eb4c3f8fab0d5a57bcadc947909925f66c468e1eabdf3c64ac886bf0d5a4dd4af797d906c60a82beccf192b224dd4bec95ef9e321cd439d87ad30fe3eac1ec95911e8600ec1b4836b1eb23c54af781412b815f6639a873b1e321eb4c3f86ad0fa23e04c5697d917b557beaf78faab17f186430e8735281e0e82c5ed8bd1f2162eec5d8f08a96f52dc1f083df1f3552dea5b8faaaba3186430e95d0b17b3e8c3258f38b1773bf43258f14b1730f6c1f08f88ab23186c30f9590b16f62dc58c8b510ae22cf2c5bd8b71c1615fc73458b78af215cc70f4f239f06189479158b58c32186cb424efb9df63c52c53c75f314d6226c448f529e330d7478c4ee5ac0e3b9278cc36331620c9caf186190c364fc41fa86bf0d5a1cd43e882a11e323d2438d8f729e331864c4d8f250e363c62c59ce19042e33c2b90c6190c365c82beccbd917325f645dc58b18c36186434558af99c636446d782d51a4562b6c568d7306a22b8ac56c347068a2d42c55d2512f835f04abe58a987ee1a429c7c177271d1a461288690b0fb186430f987caa874cb4aa1589ba69a626c667534da69a0d341a38c74b14f1b441ff58a5848e0892c51c23704763c62152c73b0e6a1ec20fec0330d7e1ab415281fd01d201cac50c43d0739627e30d861d09e60f1aafbcf170c4a3cd29bbc34d26ed3beeafb8efaad0b5a1473a589d80725702c4dce7503d22f6ac4cc7e91ae1625630c861b3129625e1738f26b12b33143348cc8b1270dbc30095beb12305b40b28f8106d63c52c47c6eb0dde3792c46c7e91c39622e166834305d562262648f4eb10f1cec3a387490e821cd40ca818f277d621630c861b310701ac034868eaf7f186c30e97beb0ff186cc3f575b8c32186cbad587fb0fe19ccc40c6691cf161fe30c861b2d0239ca146c6190c3e0a34c3ec249040d4e4e166876104b607a49d9939305d561ee79486251f1561e635e86190d5a18741f6987788a20e82a9fc0072a7d61d630d86190d161cec39a837130e71ec41fb9312811303fc04453f78e76186430d87350d16091c9fb587187ee1a3a9fbd3f70d1d61beb4f986d87e612a2c35d2d116715d7ebaf899aafa30964be8586987ea1a42c33cb4f199a044470e5233b0ce17b42f59232b0cf461c2f39180a9231474a485865999e2d44c31c1111c3d618670e86731c25617e5a787e916a1617666787e91999616e38b90a2b0b3034409c97fb82ee06e270dc7e31c351f963f297bdb0b25fec59c47e58fca1f9c59c47e58fca5ef2c2cc7ed25a15fee3f58e7ca5a35fec70551dd87e64b423b6c76d025e47742b98dfeb0af5fec59c53278d564c9a023c3f1008d5aee3b2847f0bf61f3c35596bab06b125423f51ad897246b2c0ec05d00b214aa9edc76527b51306b24927909815f760a7852aad5300ccb5443c387d25674279802b07855f261228220ae8f01040228504a7c34f8405c56d78dce4c3aac5c17700ee5d1aa1cc4232863117ca70446787ce4ad425284670d89049602281249ccb1b0c35997dc9cb70d1404d94311b41390625c84152b15165e2cb853e9c0f) (ReplayFast.packedGroup 6 0x3ab67568f491207240c0be817702f63a649568f8a9d5b240c7a088270c32187c7568e990062020ca5596311e423db4174836f1e0e04e408980f301ea4ba40208ed09d5b3d0499693771d5a3ad403b809d04ce61f49fb8f209d5b4ddc7568f4128ee3c841b78f07027254049fbc27529a14dde0688f489d5b0b74adc8f2105d25342481cead1e0e3d049968eeb12063a640b5937706de3d3a9bbc0d3278e58aa756ceeb12063a647a0932d02725424a8393c7299a3db2481ceeb01ee4fdc0be8f41104e240c78396090272044c16e95b91e423ab49bb82392e423e3a756c17d0c3618741e6804d1d5a501c7c78f2d07aa50a47c18837078a207c22b846f29763ad2756c0e900623e24c5c8ead07a63e3c0a38f8304a64a629fbc03b2b223cd2481c36f1e9e240c9fb950781ee3d04413816d02260b7417495b91e41240e0a5817d01d200c47a08853027a04c47c48ed107e64a7c4818f3504963c841b58f6d04de553a9bbceeb01ee3d044138f072c1204e408982dd2b723c841748f6d26ee53361b48f4ea6ef3c1c09c80d72c124c2a0bec17d26ee3d3a9fbc36b1ed94f1e30c861f04ce09c4a668f2082fb3d249fb8eb52a0e3a6403b8f4110a6564479a8ee900764f1c7c2932d027205f40bb8f21099608b4403884b103a577e05c848b0375541e1b4861f0c3252ac79095911e6a3d0442988271eda0ba4aa782672b12020c77580f702da044c09c8f48a7ef3d0442995911e6a3ba4413803f28ee3c841b78f0702724fdc018808125d203cc7598f6d05d205e408953f7ab223cd47a088531dd251dc7908e9927ee53461b48f6ca8ef00fc1278f41265a186430f80332b72081ca5582f305ba099c74c8f6d03065404b1581311dd6022476853f784ea553a774cf850c32187c06d80cf01aa3d3c75a8e991d6652ac7748f6d1e42099caa753c7879a4f1a987c71b1e9d3d06ac88f35261e3b440988f41007620cca14880306c64fdc7a754299da2186c30e83cd278e3ab4a038f8f07aa3e0c1e384d11265501e12987ab30d13ab61e6873b0e921d0430d87351f120f4caf58eaca78f186430d93c71f094c3e98783631e9d4c3e98793f781ae4fda987cf35045e00ec987940710054c3e30c861b079a3cb4987540782724fde1b28f06a78f0f74b118f890f565a329bbc71b1f094d3606c81ba9e83186430f804b045a08bc1198f211e9e3e3c14694ab2e423d0474c530fa7e23e3a7aec4d10c36187426c84df1f122fdc7c14f59807608cc4014f419eda060c4248f411e930dbc7834f41836a577c0e142198af23cd43a4861b0e6a0c4c10c888b042e3c8417e82e71569086618986190c36222c10c83071da23d041e68f2d26263e3a7a0c313111608641838ed106ce3c1c7a08f2105ce04ec118803b2612223c767cecf06413d0606581ab1d693cce3358f8e9e5b0f34c5c83d51dfb627c7c1488b8e921cd414682fb29a1086609d82311e42074c173821910b2222c18d436d86da3db2767cecf0d231e3434883f70f323e22774c0812b113b3e3cb8f8e9d670204055417d851a61f47b6826702fa0272756c3811f0539be06580d71d59278e3ef87e31ce1274639d873527ee1eba1c4c06507110ffe2bf8cf0862f113c2c941fd8c320c5c68481fd0e761cd473789d10f5e199c4f183ff290e0d545c28c5f315633621ffc3171a26186418b8d090eb21b4473789d113c60cf439d873503fa1ebc3d886670c36343435a86bd0d5a187475987eb1a06147467896f519ea5bc41ff8ce308965d54bb285ef0f9211f44aa973719d13ace7598ec98fd6340a759c6191a121d6436886670c36343435e87470d5a187428e85f50bf633c4b7a8cf52de2153c1ff8cfb19c615949878f95075a33a24f1c73b0e6a07f43d787b107ee186468486bf0e921ab430d87d11a263acc34749d1862e1ab439a89d113c53ace12682a105f22e149bb8c5e93a30c5c68889d11a26186418b8d09290e0d545c28c5f2be63362737c31706be07f431487350d5a278e3e88d1313a31fa468849598d7a1ab4a14844f002a02aa314c73b0c32186c39a98730f5d15e630d861f2a0d0e2eb9389e28713186430d80630d1d0c5e3148317071618646208c4b0da227441a98beb17fa2a842bc8c3d07124c744ac94070afe309a1c4c2cb062e0cf41c5873b0e8e1d2439a8389066a30dc0a985b32ef915e61c5831713a20d4c5f582cb15422ff43148c4b0c32310436887590c36311419e86bd0e8e15e43e49477129a244c93b8389066a30dc0a994d325ce30649158c2c93a30e2c3148c4b0c3231043688759062e0cf45af89d1187a2a842bc8bfd05a22f5612d931694ab49dc43d49d187162a841c58b5f0c52312c30c8c410da21d644e789d1062e0cf430f8bfd05a2096c98b85590ada160461b9715181518a618b8355290e0e2c0fe86190c3e082c52a8f1b0c5231040f48b5e94ab0e2c3148319290e07f439d861918822ff45af8c4914a762ac333931894a3186c30f98a48c530e2c5f54317871618a40fe87490e6a0bec5f5861b0c3e0c5c1148f32862f07f47ae8317060e3b3c0d0819503563ba47828eb30196591c40c88472c4206e24ffc9ff069e0d046b949ff96a20d0c57147f9a69a35ccc258cce8c530e2c39a86ad0c521fe45fe8349068a1f445ed47f98ff22b8a483cec91dba192c76947f98c52)))) (q (q (ReplayFast.packedGroup 6 0x65c77b417f816a000c35a86bd0c3614340bf92c31fc61704241417f83d606740bf4575a97649a4499417f800614342ba86190c3a05fca76961d0d22172420e8539000517263a3873b09f61d2439a977d0d7a1ad405a84810b923e447c985cd11a24c6a2e4c5c91f363e7426a85371b7d172606780971046235c98d96a30b923e9a348c7470e7613ec35e86b5016a12047788eed1dde3bcc26a85c90c06370233cd2c5012d183e30c861d2c3905fe77b8f970a1a3e841e880cf0e921cd439d87472efa1af435a80b5090215d430c861d29da58747d48faf0bb6173441188d7092610740bf45cd819e52ea0bfcfaf1f423ea42ed860302fd15d630c861d0aea0e842868eef088a05bc7ce45758c36115c961845b1dda14e4222816f1f2914e630c861d0741143630c861d07da62820f5c18f03d5101e7d78f9509be3b621f1d8792bb90c6e00185591b8262fc18d43a7874e56d218dcdc906360d2469243a7874e135426c8ed2874f3e4c26f8ed68637186430d8dc31b8a372436887590f9225549b7956e83d707ac05a80030e761ad435e87470c363c4c18d84831e164b0c22f8f0929da3c34b0984fb09aa182c6e0436d808203fc1c4431b8c3218741f695d1073a3c3c21e831a83d7000c0f5831d87da577218dc1851d1507ae0c881ea8433186430e85f32bba5bd402e9879071203fc76e87151da907c630c861d2de907ae00181e5abba0fc478a87151e1505fe6bd856b1b9905f61f9852a82431104a0241198d5a56b207dc5cd02fe04cc0dd40f98c361874c2a401fa65a58aa006c5110a1a145a001c00d000603e4b0480fb1d323c1c0bd8f8b255a3e1400f930e81f30034001818f1dd605b407c40fb801a000c0bb81831e0e03e61b08f6c803f0034001801f1d3205dc0c1836d1e0d007e1b3800d00063c1cb0481792c623db2006c17d1ebe08ec11b8f4f11163c82001c01f1f0a05f47af813b00063b4407a80f91d3203ec089882b001a21540f240fb82fa3d7c30c861f05ba0b9c1728f211eda0a5c10540f980063b4407a801f1f0a05f47af813b01aa003408982dd05ce0c6c790400d81ea00e47c2817d1ebe04ec30d861d104a20ac4189309079a588c1e88f83078e1344090830714a23cd2001c01f1f0a05f47af813b0e92186c39a804101f203ec447882b03e2000c75a80371006214c08c8f2105fa0b9cab881131dd603cc00681eb03de0e2474c82711e9e2ad410c831d0d223cca1c4c61f0c3a00c4b954119803e3e140f880f902fa3d7c09d80031d6a00dc401932d01f620ac02086190c3e1874019888b1e9e0e2416e811301e6001c07b802f1dd6020c74c809d04ce604c08c438982fa0c6e4458f4f2bc6046638c8f8e8007007c7c281f101f620ac07c804102fa3d7c09d86190c3e0c6c7a780031e4200cc0448eeb01ee044c16e82e50602578c1058f6d1e6a3e3c13382971eb23a649968118800703ec415831b1e9e007c7c281f101f201040be8f5f02760b9cab881131dd6000c0068089100600c44298e9904e207aa18dc17d1ebe222c7909571033e3baa0f8c0cf01b23ad40c98f0681f7007c7c2885501f6079606d8ee903e23d3a07dc01f1f0a03e40be8f5f02764c2401d8f3502fa3d7c30c80fb06023c84173897481f71d2430d8735251e0bf207cc3cd07ba0f4477e8f88803f05f400f87490e6a0bec07c83611e0d03e607c8eeb01ee05f47af801f05ba1d2439a82fd0276044c413884911160c6a00fc0f91dd603dc0be8f5f0276007c08988271092079478380fb06373d3c06b81b881f705f407c8eeb01ee3d7c09d801f022620b444880fb1d9d07961b381e483e315e479a41e586363c8407c8eeb01ee05f47af813b003e044c41588151e9e079474c8271023107967a7831b1e4203b407c8eeb01ee05f47af813b003e044c41688911056209407d84890d6a186430d81f114d625d455a8ab3280a53e4948838903ca110475a80750aea1fc47c580cd155e101c55593090a72131c1d3880b07c507c618d8f2101f23bac07b817d1ebe04ec00f8113105a2244415885501f6186c13381f1295a3cd455a838914a23e3a1c4c17d1ebe04ec402431b81f23bac07b817d1ebe04ec00f8113105a224407d95e31f1e1e5c190411980f2034c04e401f81f23bac0be8f5f01f604ec39d87470e921d0430c861b0c3e187439a82e705ca3c847b6803311160824af1801f04160c0414b8f4f00e23e3c1338f351d32034c01d962b1026201ca908f2d1f0657e49df40f981f2063c78340f982fa3d7c09d80f901ae03440658f4f1d323ad444580312c6200fc0d380891e3e3e347688f5d29bd03e60be8f5f027603e40dc40fb8c32186c115823f1f1e0fd434740f982fa3d7c09d8e810c1e186430d884910962134413888d10ee03e4790888b1e9e08ec07d82dd02260c84001878d0f2e201c7c783cd255503ee0be8f5f11163d3c11d813b0c32186c30f861d2bc6082c18082091f1e099c79a80712a420b047c182ab078a11bc75a40f9909622344248853104e04ec11b82e70232044c190831b0006003407d80f90ef21d5440381eb03de229c36a89050cf105f67a0932d02fa3ab47a783651e0e240c06b8f4907123ab47c787171e9d0e2630d825330d20fd41c492832b2226444bc8f35042e25c29bbc6d32b193d2607480e31d323ad49e380770139) (q (ReplayFast.packedGroup 6 0x53b400186190c3a5bd40448141009e3eac11995911e75013e00180ab0c321874b0e8141030208cc0448003015657440bf81eb1e7217a402741eb828208ac111404f809e012c11586190c3e3a3c9ba95b9040e0b74133933283030504027804b0456022400180ab2ba205fc30c861f2c321a44adc820705ba0bcc1338f8102f206044a88ea4832f059c9ab4141800602acae881411f361c547d54141800602acae8817f036a575400180ab2ba205fc18d80ab00065744a5b808903e2065c1b5817f0282186430e88071096124cb0e80032ba207aa249c17f02ee070a1f1c1672d850daeac888048637031c1d3961f01024d7a0f8c0030c3253c40bf8003015657447d180d92c320504a5b8f99007a060475281f115190606001860f0155022600180ab0c3218740c0808906365874752431d81ee58ba18dc0030156060404495d10c3218741d0844503d71c5474e41818d7e1864356861b0c3e08ac0c0823d047e08e41198f451e363cbc103828d22ed0606115861b0c3e3da411882251e850226044817f0e82000c05595d1296e06040f8817f01a2000c30c94f103d63e620f8c17702fd07ae01e8a8c830305fc39d87350f6605dcae6408982fe1d0400180ab2ba252dc30c961901123d8c0c094f11f25060611f817f02ee0344001803d2a42204c40188270c32187c30e95dd074201c420e809f268e001c1338113040e625a044c17f000602acae8961902ee5844068873b0e6a1ecc3a094b7006a1d1c30d85e91ec21e6c11f8181032e3e4401e95211006204c41381eb0a120dacaee8eb900ba01c404482230a0262f471a41eb8202068c76a41978b9a000a0c0c17f02ee000c05595d101a258f40c085cd1f21060603c86190c3a54844098197013d02ae001831d0006186430e86ad01561af4c3b40ab82fe000c3a486190c3e1cd428681eb01b2035c1d38f9d1f363d4404094ab01563c947b9818105fe131c1748aaa83d705fc001850d2bb6186430d81f1296e14e420e95dd29e2017418d83e31f563ecc7d18f99098e2c4c33681eb075a0db42498ef911a620a4a9e466d898e5374b2f80f307123be2335cb491626159459643e383e20f8c18dc0032bba01ac30c94f103e214340bf95b3063605ec2e4c1651de50c6e41f81390e8e52dcaed873b0c32186c1b6829b0a0257c4a43831b105a17242bf8e311c6e19b433580be863705ec18d483f82f63e9a416c73b0e6a57b43d68df2904700dc54641f183e2000a40ad1e10581202e06b80d11d21201601e803b1e6d0c6e18d8f948ef3108c2654741828204fc7b146918456088c9ba43a781b258ea0f5cfab2c863e620f2d8490afe159458d4197883a0e820bfc17f0006065c18e81e4832f000c39d86190c361cd4a7683a7032e0fc40f598b0832f06640cb46798e2a56fa2e4cf9d0e2a3eca2e1c7df1a010e9e18e8002832f3b0c38a8eb882ff05fc0cb80032bba0fb430d84572586187430c96f5074e53b41f1c73b0e6a1eb4ae643a79f46116c7cc439d8fc626520cbc17f032e000c18e80030c321874b7a80b50d6a1af42e684811f32186430d839c832f05fc05a80030d6a1af430c861b074a065c0f8831d09023e8c1cecb030cd22c021b5c6190c3a131c1d08f9d083a11142658e9c85eb14dc26f883e83d74fc43d8419782fe122435e83a50d6a02d424081970006186430e96f50c362c0c30c8b010cd23c520cbc1eb0d7a0e9435a80b5091212040bf800306d60e741d383e315f60e9c35e874705ea065c2e185f706350f8e39d8747032e53b428043a7a9da3ebc1d2873b0e8e3e9c27d84d515f50e7607294ed088a07c40599487160e4ed40fe87dd16090dae001817f0d7a0e9435a80b5091212041b594ed03221cec3a384fb03160e9c57d436b80060e9435e86b5016a1224240873b016a1d1c39a89830e9200d43a093bf0c3218741d096f529da2be420e819709f62bec1b5850b0f5a2c121b5d4e11d3d0c6e7d384db1db108661a387c883d70e940bf800306360dac2ac86bd074a1ad405a84890902000c30c86ad0c3618745808b0303d611441ce8ae507e2108c3348ea483d7000c2ac86bd074a1ad405a848909021d1c10c855515fa07ac1f18afe83d715642af81ea87c715643a386bd0aaa2bf430d8b030c322c0430e83a12dea2be477c85650cd62c1c4048b0484331af41d286b5016a1204001873b0e8e0dd41b69487160e0f8c0f8850115f22bec2b883a715fe086426d93b52b9a3eaa1f1d4ed00050dae35e86b5016a122424094ed1e1a131c57c431b8bc21af41d286b5016a1224240831b0ab21d1c35e81530aaa0dac58398bf15fd0dae2b48afc86370f44067867883d71ab439a87cf160d05fe00181eb02fe0c6c28681e486374e3c745417f83d605fc00180b507c617342e488050d7a574435a8481006a1cec3a387490e821cd4348831b0be60dac9df805d2bb90c6e00195d129da05ac74f8e9d1d46116c18d436b87c65744a7681970ef21cec30c861b0e6a0dac3d8868b2bd205ac59c8e9f1d3a173c75148058b9a53b439d874709f6065c280477982da05ac74b469182d63a6a2e6c61929e1172600183e32ba23bbc05a8eed08b61724aee431b89aa173c18d45c99dda1af400195d10d6a120477794ed1de200d439d87470e921d0439a805d277e17240cb84fb1dee135418d45c98b9e) (ReplayFast.packedGroup 6 0x160c4918495146a101450949858fbe234c3f18a5712e628244c48267130926260188033053e26d415c8997006227e41a2901502ee583a4c2c7df136a096419e898513be0854a35895113d227e45168a490efe1844511875f095e50aa4c2c2dd06b525ce3ef896d92da277c4cb8111144525b63ef87e314ae00cc9b8832713f20b244cb82f706a65fd44da48af92da25cc457497d85a25fd24b9c359042a1f8c42a83552af626ccbd189f7140e0b24bfa899292db17343f387e300be018c1638a45119a291c59c85590b12161430886c9140e264c51989f708020554b1648af8fce1f8c4578bd5134626b4088896c915f0ae445789d91312286a457c97313ba22bc51049738b9a00c401a880912fa26140f489d512e61ecc4e9498593b626340888a1e92fb00c40198035200a46544be809b130a26324bec97d140526161c6809b13092f561ab96ec96071b9c22744238846479a55ac7650fa129462a68162948b1d94a444a4380660cf49cd932a931304444c4497d92fa04444e94907871a15ec4834a3b8ece2542481c77f1205265610a8991864e1eba4bcc4b1094d25d6c5587171136219c9d949718e2e5b7a4a8c033006a1b7c32247dd806600d43ee4907a8a24d9c929490384b650aa46bc6db2621234e3ef87e714752156019885491a31dfca1548af8222264a448c38d03d246ba447c5b30a9d222eadb92528edb1db4229485586aa4e6a428c611267120fe0f4900684e709cc8cc482d9ffa05ac8724829a2560ba48ab453fab5614fa412d76321cd20562bf975290175d7c51347dd8ece50f23d9c38d0136405a3b6c40b09510e2e164838a8e831b645ea46918a3a181a336c61125f2218c9d9464b8ebe4f42319c38d24a5183e3f48a5c8b9b1dacb13438b859a0e2a112d3410cb600b4112457986e6015445f94fd075d0046312801128fd14e612383eb29fd143640a81c087cb0f94c194509806e57f2242c2ab05810e9e99881b886db615c587431b8f06543a18ccae306322b7c3b287df15c10c6618c87dd15c10c663b28adf060b1f8c57142238da64a8a0f5c5931c1a163a0dbc1b7244e116c91241b788c6117c911412f8eda04bc182417f8e761d1c28083e72bd505060a6817c8093012406881411d0e0134b0f80cb1d0605fc2bc8e8f06363a940f58e9b0c9606dc0018373007e031c3a4861b0e6a087426d8e9f07e62dcc4458e9305fa3a34173830718b50876b808932836f000c30c861b0066290c3128e8c8283034402480cb03563a0a024c17f01b205041d38eb30af23dcc79c8049043a06ac0db421d8c3e1864a558f252a9e099c98041b782820e9c01f803101024ba43a387490211012606c81410c3e05fc30c94ab1e4a0e9c2bc8f39007e00c404092e901e63acc024885110aa20ac0db8ed52aa20c1c1b18f60836f3dcc1b6962105d2044a0a0c17f0af2032c0a081b71d76088c75b800302fe0c6c761861f0c3252ac75486250e76186c39a8eab0c9608743d68e6a843b0c6c3ca8ec2836f032c0a082231d6e000c0bf831b1d86187c30c94ab1d52189401880c70c360fcc0db8ea70af23aac3258a4516e63abc1838d04836f0fcc0db8003019605041118eb706e605fc18d8ec30c3e1864a558ea90c4a00c4063804102922dcc0398eaf04863aac32581d3116251fc20e84a483a7074c026804b10c2215c47f821d2cb20c6433e41b781960504111817f0c3e1864a558ea900621ad435e8487036e552c0a0861f02fe1864a5580cb1d52088c22b8eb700060c6c7618625009a1d2439a8ebb0a123aacac884851d5d142600183730c4a556c45b88ab072f13241c941b788ae032c75b800302fe0c6c76186250e761d1c30c8ea7072e0fcc24c8ebb0a02136c71481b7163d0e5e0658ea7000605fc18d8ec30c4a186430d83971d7657ac26d8e2f0c9615e4755439781963a9c001862502fe012c06386190c3615e4755955b0c9622f4522886116e653947574181809201340c04223800605fc18d80cb02823b0c30f861929563aa431280c7008a03e41f3840708d63b041cb85d904450e5e065817f02820c6c1f3989f1d763b0c00184c90c32186c9da8d4e844700c40da873b0d6a1d1c30c8ea709fe2dcc75785791d560c1c67e81b32daa53ca0a0c14103d711bc20341418d5a05fc11196310e6a4ab43eb803f0e8e1af40d3854f06da054c018808125d203cc2bc831b0c3e1864a5580cb0092142422b8141072e07ac76c4397809201340018619099a05ec08a8825105622d4457850d1bf638442b483968a1b000c1c28f232ab657da0a0cedd1e5605047c095b31f32137c17494de8a13020406380c489271dfc16885448447020406382230189101e30d861d0c65088e111817f0636101c0d58edc880f088c20381ab1d89101e30f817f0c3252ac18d8081044611c423784070e921cd439d87472efa15e40d580030c32186c763890725161894b008e46880f06ac76d431b87ea61fa111c081007e00c411192e88303060408f42238e8e1d2408d810883e30dcc1d7411dae9604720f5c11b00920134001845708e211bc2038f95023e0dcc0c0c83711760eba0bfc0d701b239bc4058f51010205fc9458f5482ff000c266880b1cde05eca7c9487162e1f7c0fe41419df23b0c0d38fb481574cb4413953f013d02261e89308809f0f5498440038006))) (q (ReplayFast.packedGroup 6 0x5fca6e6c0192fcd371600c92789b870064b254dc180325de26dfc0192b3135ee00c97149ad300649444d5980324bca653c019194d2dce00c8b729a570064b454d25803246d2682c0192b7533f600c951498b70064a674bd5803252ca5c9c01927812c0e00c93f29513006494b4a6380324d6a52ec01925fd296600c92f094af0064974494b8032252a52ac019253d293600c9298805f00640174073803201ca525c6fb143d108e525842323ea10848f54423884a108a525d01d2036107c80b4a498e7e1ec251fc217147d15e61e78578948f2e1c5d5834914e5290e3ac924a947f1bd49759446947718443b082cb127128de0e393a4946b12fc25c83ca946700641f99306800b05e40024089807a0222397c2350e5d12160668484815703440554011847200423eec25b0fb9264e166899281f7034407d4a2d8fbe386a514c343308515163be8544944f1b4cbb04a23827e070a510c69b14b1287e3be8d688edf1ef43b748418ec2210250dc55b1a551da63ad876894335d94c234a13ac72000a506c33f272528263ae988a8cf3122433c42198db208622ddc5bb1c81281e3aa94589407102caf345718ae251f24fec6d32a99097e369825e93f31b4cb5e49bf826226fa0f8c3cf03e100d61f48034897712ecbf649f78dda35624f9c0c92e110be610a82f885ff085417f42fb842a0bea4f7c2152a0527a6367966492531d7c49449e58f7e5b8232bc7b90cad0ad63bd82b493bf1decbe349dd8f7a5b724edc6eb27292766aee92a093ab159cb9c49d38f725d5a1c3c761070d273e2b3951093931ef4b9e49c786f2542a4e2c6cd2e7d03ae00c83f704a203aa4e1d55d0bae5d124e0c23b2b8126fe07a81128113036404449bd826203d426f89ad2c1526ee3ef8a3c8faf1d943eb455f9376157c2ad8a24937728642b88a36936f1fac5334879845e21e424249b5808a010425c91d88e13247c384924e85fb085417e49b382ca55c24d8c019250526be00c8b928e5f09c4ab3800903d914ee258877f0dda59bc3978a8912be4c743ed853b067515a61f7959b29e25b241bc969109e6491c34486df25f6144a019c033169a394c2b58dac806700cc2c08569165d26b640f88bb0172002c1d749a98c4a132464c49a78d921b2c68349a386e60f3c1c949a181921fda4cdd405015a0a54042496d80d601a43494951827e17640e0487fa68a5ac21f1c0d107c5048e1188307063e5954091482b8d9e096415c827a863b384c0f486d5059a096c19f831d24a22414487927710d60ce413f816b163113868d19587241d0c764a8833f04b60b3470981e90ec21b545148e1f063a5144415988b09c208fc09d833911364dbc4339253291a09fc1ed818512d920ae36a833f04b607a443f88670e2e09ea270c6d51c3e28a418e9451067e096c0f48761311608fc09d80f702de0454415957d11364dbc4339253291a138218ec33f04b60b340f487610daa25544a9894d26de219c43e927724a609eca46827f31160ce41ed823b02d604ec18e4951b0c20cfc70981e90daa1d9467889510f0e19a470c4951859a25424bdd83b184d254643d97bb184d202e013802b02c5098e09b8135240d029e3738263014e0a8a3d9c0190e7e1d2cba397ed005d183e09b811e8b9b12442468d26871740d4b5b91e6854f1d9433386690f5a01963c3815c80c7418489c82ab2289018600c80ef236a2dcc3d7405f803201049b2403589e6567401583c680672bcc2b68d9a80631d6c2b292c92cf5006630780310f66173400c87590da20a9c019832726e20bdc164833d06a6202c4cd9399262d00c615389fc80331ecc10a805f00620064019803500c601844de89f312a2190ca1f822113ca27bc4d482c7057201944fb867f12f6057404d8217201501963f485cc80c31ecc153806100be00d40318065071650fc526438b8b9a0e2c4d789a10fd226ca4d0c7b3134e0b440198035042a190c33385cd0f72290c33f89b087170e2c307c5cd054e183a1c5c9a10f66085415383270716266c52589512fea28324d0c2a7139d200612c83452dbe2004c1d45cd8b9a0a9c53149938eba264a4cbc34328f6234c44d87173009264e1a19732931b102c581498985ce44a24c2c4b70a8525ceabe81e914a925b6b50962e924705dc0b28fde91a709746ad48af8ec251ca42ac6732fa1202e12e825b13411736153880b14ba17343f68a3e901721543d9c2a7101506de0db908b211a116484445cd854e289c2e688af10120a9c02f8063139e28344cd88d3136e0b1c15c87b291a7291445745cd8b9a234a457c5cd115e234e153806300c2017c0328a4c915f22bc1538a5c8f6700c401a87b2915f0a9c51382a713361734018803500c6019434a867311a622bc81c975f03060d5490748d3854e55ecbaf46a98f7a1aa2457c2a7141a0e34513466d8daa19b23eec34503d250bcabe42a78fbe1f8c3f382a71392271c4e185cd148a21544048269138a26844dd89c1250e26fa153c8af0fbe1f8c52b805f00c6248c16387dd1492184436482a712da2822153c05f00c60b1c46987df006200cc01a86e713f20d7c1538453089e15642c18495132e28d45098155080a58b2491c7df0fc6295c46986ed0f7600c4019803512e6282451d8a490c221b244c4833d130a26d41a986e713be27e4151893504ba1b0c732889b089e) (q (ReplayFast.packedGroup 6 0x16547a485a70b4a318c6d94ca196a61d8cb6884b111ea236c267838d168a169458f4b5396321694585483f907e2c3458d8b2b14f21d8c25781e91dd120fe5a98111107d31de3b287d10d5615043e98273148a4e5c35892851e6617ec28e8c77191336140888aea98ef054c63b8d911b523b6c5d14c778b2a169c2d28d7718c706942414b5798c62bda2a0c7650fa609cc2838a45272e59740a987d10d621aac2ac928518263d642fe85fb0a3a17bc77c8b570a822bdc5758c6398a22ba22a0c54114fa29e49fd8a748a83054c0d284830a82123457e45418802150447b936f18c61c549284c6396222d1458f86ed0efa4f92628c6ed143d304e7b99285148a5c3c1054bf1859a25ce19f897297bb1d949cb85c51e692e9e276874d2846058a5c6c6ed0fb509ce0d48272907f32545868dfb107e36125a9cb5316d92dfe25b84b1175d2d5e7b1818305d24022139c7650fa209cc5398f8d0fa64e5c740858c95a3126c24c807294e71ac4355803f008a121a2cfca730b36167c6504a73995a169465148418ebe1d8c66242738eca4a147b98a451f1a0cb410693972cba29cc420836304ea09cc8d3427594e22a1453a8a7914da1bb43bf93e484e709cc1378275203d09ce1399008908321045398765272e29149428f731f1a0cb410687d30ab20d945684b5382222ec2568d65d1ec6054c5688bf116a61dfc3ed896312be231c4798f8b1ed22e34a6a8ba696a731347b48b7895a30d041a28f5f17c22d945b48b530ebe5bfa420ca730eca3dcc7c68313250a4e5c5228f49108207ec40583a11ec129ce3b29397148a59743e892851ee63e34196820d0626054c363836314e62b447a4884102222fac6428b7712fa317a568cbdd15a21be45f08c1314fa2e745c68b7f16ae18441fe82d106820974b024c1398263664618c88b1a31304e1a59007013607a480a82b918612f866348b6d18fa31544be8be097bb169c5d38bdd18ee2d9c628897d18c52e9e5d3811117492e9e5d38c131a5235f44be8ce4974f07a444590071a292b466bc8dcf191220fc5d34a739ee64a143b29397148a29cc5688aaf14f22cac4458ad695a3169c7d04a7396022aa4539888b15a13e867a48abb150a3b6c5a24f978b4a169c57d488b867e222a7c9c5ed0bd648d27c7c48d18213e360d487650fa61ed47c683f5272e25ac2c64f8da50a1ed43b287b10f0e4c4c0c783709f173e2ca388b6d155e31f49728c889f1758942a08c949f132bb42468afe9f0b359c2538d289f071d7c3154f73864e4a14522939b05f61cfc16b981326313db6bdc8d369ed30d2c7b1d03102ee45aa7b0d20d09924872485c38d11ee231c0c19724915f22bc48592529ebf29f419f98209a3701ac03882c6908331d46b38b9916b22b8c15388408b9b173468d848f1a293d767ae871b0e2e44827aed0fb0e2a43fa7acc765272e3cd27a7c71723ed2e461a28b909e93327c5dc831d1a813d0e3f38d3690f721ec90b85d922c921ee2ea85ed22d5019636781e910f63c1c0324f418cd262aa79fc58d280107660ec86449e6f1b549f64bcf8f0e2f3a79ac58d0fa53cce6688aed0222361a797c15529a933463f38bd195ee04446c84bcf8cfe5202445c2cd315655f4333889b11321ed49b7887d0626222a5e6c0f52be92f16015802d05b5005600a96a702c52efe53d8bb58fce2a125cfc0c503652e4612d86db0d512e06a07858518c253246344b7198d20b2c6684b5999b20b2c63a4a7d97222e045e88a7d0fce2f1253ecbb5179e2f443f18bcd0eca503c5cf8b5904ba29f47968bbf0b0a560c0888b709e5b5c7c44f833a979f2f443ef8bce840f0b5c1034f2b8b6e181a792c7891e47147474087b083bf077c3624f2184762a3278ac25d066d3c2620c8e289e0f19a49284efd85722f6277cd21705d246c277bc2e502f24562779c1831fe93bc61108245048e1eba776c7ed1a053bae2588401071a4fac68e8ee9121a173c46484269dd30e349e793ea9dbb19cc9284edb83d227e476bc11115ed3b563f68bd89da71614ac14ed18d521cacb894ecf80de5102763c24d04a60bf2762c1e305f9383e16688509983530c66087631c1d3b0e0aa8eb28a6309842984ec187e20df41cf429f849e092c14f4ebb85f20b5c1104eb9887a0e6a09bc1370a2e4d7430745bb8b76496a75bcadb068e2d0a75ad6c5084254ca759c25b304e226c19b4eaf8c321d9c3a64ead8e1250949fd483591ee23ec98e89e4823b1b849a84009845e20d440e80b7000e002408e453d880215ac29e4eab8f0e19fc3b387ae9b430f9c23784a286770b440aa833a8d430554350472d82aa3682350c965113a0cd439686a09d532a0455b957d15bd3a9e3bf8d0a8e4f1bccad046a18a7e0cdc39386a085c3184417482e12d8218ba751c3e51e7e5e3c27d4e9fae5a5bba74dc565080a00c4b77869b29953a6693496b89d2f11f41fa956c8cb319649474e938136231c433948b08513a463de94989d1b10341c14e8781d21292741c9530f91072e3af8514838f071c0e580729d0307342dc93f50c1612644d84e6f8f7212c49fe93909ccb1e24b944e478ebe585a720c5af0c0d35ee37387c3081e160ca578d7a9c6b089c1148071005a0f1200cc01923b938be00c98869c530064bba412580320492260c01909811e7600c879c9c230064bc94e0d8032) (ReplayFast.packedGroup 6 0x29ec0888bb284e71d943e9826d0b0a1f443639285272e2914139827d1e660c747b687dd31562fc43c395c2863b09cc13e81e90eca1f4c1368585272e3ccc94287e709c255f444d936f27d60c72270c26d04e609f43b287d30b0a4e5c79987e709c21f9c6a0427d84da1d943e985851ee64e5c41f87650fa609b42c28f7304fa1c8e55883e58fce2aea13ec2730eca1f4c13685851ee61f449cb8a4507ca32fc3b28a45272e3dcc13687d304e6026c3e883e518ea0d143638559092209f41c68c9e84fb096c21488c51186232c480927710d60ccc13e87230e2e5cd21f2c58507ca19a63f38c6a87cb026c30885850d621aac94283450cd20f941c686a18fce606a334c34504b61b1c2ca84b50b7e1f9c64543e587ca1284334902b0fce5ed2334d65d2d6e5edc8eb871b24150f961f2902929425014aca43e587ca5e9c1d14661895e234213ac787263109ce3b287d304da16147b9928504e609d43f38e0302222cd22a0c13f138109d63f38cb684e73dcc9428cc5250a31049428d670eca1f4c1368585272e3ccc94282cd2fea2d12136c26d11164a141398b2b022237ea139c27304da222c2a081e904ea2c349f5890524ee55f456b42758fba4a1c69a427384da29144458bb1022229e2136d28504da19846b3866104da09d42a08401111609cc3b287d10d8e1f4c2ac9285059a0cfc12d957d1136231c4338b4501360554b6f842b1dce1c34b02466184da09d43de888b0a821d943e886c70cc20b34abe87dd12e622643b8878910a212dc59346618a82100413a8669111615041398a450cc22b4a334c275111609b42a084e1a50e2b8a136c2750a8210043de888b04e63dcc3b287d10d8e1f4c2ac9285272e291435086690c221d840f486610dda2b4c258838d27d63ba412f89050a0e4be444a82a704da46a4ac284e08cd309d435085410eca1f4c2ac928513ea34e437684b10fce355c669877f27ca3e142d28f251a89198604d834b03d21d943e886c70fa615643309251121a243c464886b08561c6c13c46618eca1f443559285272e199c334815d12fe1e1c95786608e0f1f9c59a46a1911655f444e87fd1136096c19f82cd0a821d943e886c70d621aac3e98559250a4e5c52287e70d421c1c4d2971f123e26ae4c785a70b4a2c047928b1e934b1004588809b02aa1bb4b338ec28e0f55f444d886704b60cfc30898ab27661c1c74846a1a6de10043de86a10ec612c448f92df13be169431985951c42375c72c948507823a5a350ce030dda1a5a13ac7650fa615644458541080226944d58a6d0d42291413a4b798fce29ea13ac765272e09d25b3c7e717651a860aa83412cc61a82536c88b0a8209cc9428765272e29142ca85a516ce29f45bd8b7d14da0e343c48ea302aa0d048834b678b4a169c2ca8765272e1f4c3bf858d11160b34522928514fa1d842a087650fa21b1c35587d30ab22de43c48b6696f32ebcb838a7696cf29f43b0840116ce14745d7811114ed2d9e0e68a7d0f621eb4305832d0cce0fd4244868f2b1a5d3c1c68e81174926ae4d28541148a1d944d58b790efe2d9c2cd85a70b4a2e3c5c38f2517152d9e52286ed27ca2e224d2ca45173215045228bb9170a2d7c12e8f2d1509222e2a08f73148a222c5b68b771ee6291437689a516d21dc43c493e50b4a2daa4d2cf73148a26949428a7d0eca2da475687e70b4e16945b78b671e462daa445cf7311161d949cb8a4517c22aba445c5411ee64a145228bdd1116096c5c08c9915663d7cb974b819ee64a14522861117022aac5c886ed1e912e06308825b1ee61d943e886c70ebe272444d872d16af1ef45518abb154f0b4429d488b88023dcc3b287d30ab24a146358c6d18ca12c43af838d154a2e0446b82a7118a141cbc2483f98fe1f9c64245418a823dcc3b29285272e291441f8aa714e22bbc4458ace907f20fc7b987650fa21b1c9429397148a2d5c6408b6518f2313c308875f18c21ef412d82d10a7632125abc765250a3dcc2a08a45112a09cc9cb8b5702222e6a5abc97f022236224bfc34b03d243bcabc8165294e44b244ac20d2b0e0cb43da483f8a823dcc3b29285272e291463e8d9918622e722a0c2731ee61d949cb8541191231f22a0cf73250a1d949cb8a450f1a15045ab883f0a3a31445538ae9159e29c44bf8aef0b4a1df444a8b8c98a3055463081111a2d20fe7b98765272e20fa5abc765272e348c0aa8af68a833dcc3b29285272e29142a08c851dae3d222a0cf730eca4e5c2a0883f9e66193e3f38c7e8a833dcc3b287d30ab24e5c2fe851d0bde2d5c62885410b4a43a40bc910c8a8304446c142739ee61d943e886c70fa615649429397148a054cb2e82730a0e5e3c2a0883f0bfa14743278c7718fa31466288c7a98ef31dc5b68caf192a2abc1c6809b1ff240a263bcc77182631446524c7798a2324a609c75f24da5b42327ccb51e922ddc6628c8515765b44485864e907f15040a98f730eca1f4436387d30ab24a149cb8a45107e304c5b78c7f196e32fc30886ed192e5b441c689f913ba23dc4638a2098271f9c2a08f730eca4e5c642883f0a823dcc9428a4502a633147a48c752da223dcc2989c8907f15047b98cad0fce32d22a0c7650fa64e5c2c68c7718261d943e886ab0a821f4c1399285272e141c522965d02a63dcc35885590bf6147441f8ca10222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27064e08c68940b169448f49f58fce2b62153c55901364a1c3fd8c75189a319c3dd877f095e0a9c4b985290fce31ac2c28b711383169429e4973871a241443188c3249e10a451087192ce10a9e3af86111252229c2838905054e493a47dd405206d198645393ec878f2b6c5598763078d0b6e01282da878f29f45a28ac7167e2c7c12d86130cc10e061c08bc5078d22be87485ed223d22562ea85d921c52246831913d05564532442cc0b17463214be88da890e70b341688c5e907f01c4255463d860e1e822b7cc4f05a2318229dc2b911a512ceb2d879c87cb07140a840e181c201ca1c5c38b22b6179c8ac438b8bda17ac901431d85a21dfc3ed895f112e4cec19a815516d9072e3c4826d0eca0c740e541d985a21dfc4429444839709b41ae81d9083a072c3c4826d06aa29143b293f9071607f47a486dd107e3cfa1c5c38b03b2072c1368355148a1f9c5878bb3192e307c16697f48717072c1c589731e850e2e0e58d4085671c6c74942738fce325a0ecc1cb03b209cc4048b0f0fce2c62139c1d903962b9a0ecc1cb03b209cc1598d870fce3642159c1d904e6072c3c48a450eca14740e685b70f621cb43038d851a2e2e6c5028cdb1b221564740933b1aea22743fe8f2e84e70e2c13986e32cfa15643b293cb1012072c15983e51c0e22743fe8f2f0fce36da16dc02305b50ace1c581cb04e61b8cb3e8765279620243c4826d067a29142e083e502aa0acc5b382cd04b60ce493b8f3729cd0f963f38df88567055440482b30fce307a159c80904ba3c5444d886710e2245c5b386e310121d9415c882b0566078c05a88730c8a5a74333843908fe1f9c1d289311c090e2e13982cd0eca4f2c0e5826d06aa0cf45228f491772380412d81550672226c4338cf1184e0ae44158d5b03c65a7470c4273839635040e5826b90123d0a0ecc1d9039609b41aa87e7193d07660e5826d06aa07644048c9683b3072c136835518f1072e13683550a7622440e588af1909072e522826d06aa09cc29d81d911221e243b2863d24c225fc44a826b071a1d7c2b784910716026c21488c512025cd40e58667290a1f9c664438b83b209b41aa889107c909ae1c6856f0b8a12842488f8723560e2c04d826b15521bbc259438b871a10a41c588c50e2e351a44ac1d9112209b41aa87e7198922460ec85c50a7609cc3c4826d067a1d9444a863d24c225fc08888fb0922224425089c103d20e348d549c183b218f408889c091231e2493082cd04b6224492d8153067249dc79b89c0912315bc2e2858d112227024f2ce9111ed27063f38b44934b49dcabe497f84da0d54522820d2b0e0cb498c48fb8a7633440ec48af8fce076244ac1d912fe076429d82730c7a1f9c6b392871a4518f60ec85c50a761e241368355148a1d9431e41d98a761e241368355148a1d940ec897318d65ee431ec6190dba500431e883f0b1907663c4826d0eca0c740ec472d8b0a390228ac25b0a2a1a7c62a8caf26761b7444d886702b30564749469f81361b3c12d84012e3e055447b88fb118e219c98e842b2dbe1c344f245158d9e096c308875f071a493c486890f119221ac28a8b57155d145612d809b2dbe1c6c21441d984e6096c29d826d06aa1a7c63f8ab103b2163465694012e3e32dc4e488f683b309b41aa869f156214ec63f857d04e61b3c12d87bf0f120cf43b281d9196e18443af838d00062454164872d0b76496c65c81532f861452396cc7f19165ed4377927a83b312e413683550a761e2452287650f82076234fc2730a761e241368355067a29143b287c102221a7c25c872d03b31b7431e81d91d5d1cb657682cd04b61e243b28b3524c207a479b838d24ee22bc19c831302a64c6492d958709423e248d5469f84da2bb43b18355148a1d942c68b29280212c42b18b3524c207a41c68ee9235e141c44a453b90121a7c396853b04da0d540888c6a8a771cb434f87652796202413683550a760444656453b90121a7c1368355067a1cb4371967d0ab20444258815504e632fc12d87bf0d9e273c19b972310c6227443687fd0a86315c35182d10a761d7c65b8be318ae20ac49381e32d3a32e2396c69f10122cf4139869f101209b456c876527962ca41aa86e32cfa156419e8a45158a096c55882cd09621ef436787632b2e1dfc29d889910a2129c3098b3515fe2cdc37f8bce8d3f1a7c396897f8fce2b8a396c69f0eca4f2c39687e716651cb6258872d0ec61a7c139897f04b61efc36787e716121bbc24785992f0e101447b86972e62233c5a28b4b08ca0e94a31497f859a1b8c3c4826d067a1f043f38acd134a4bf44bf8b4a934b2b344bf8b4b0dfe2a2c1e081db281125fe3df944f113260ec55048cb8086091c039472d8d3e09b41aa83e48d3f09b41ae81110eca09b41aa87890dc659f42ac93cb04e64c643f38cb50fce31d425887e70d9e199c0aa872d1136227448487fd28e2150c2ea869f0e3a0ae45f5427384e6044446549738f1209b43b2831c91971e241368765063a29145df488b85960c6a41fc91503b32f14b36839b03b113861ae826c84e71e241368355148a1d941398b6f063b147413ec35d0f6109ce1368355148a0c72136c7650fa609b42c28273148a3dcc13e8b6f063b1f9c5bb427d948a09cc13e8bb5022209f41398a450fce2ee213eca4504e61d943e9826d0b0a) (ReplayFast.packedGroup 6 0x2b5c5768ada84eb09cc57181cb15aa1df40ac84af0f761d94a078acf148a29bc135876309c21e1c75587b112fe2b6cbc7861103d209d41c6919d05be2412139c765281e0564135876309c2072c52287bf059a09cc5428a7714e212bc3be82b314fe1e1c755931914fa199cbeb42b38efa12bc3099705114e23d44828a0514f21614a008a5f14f909ce13582cd0f7e1d94a0781590ec613840e5826d067a1b3c12d82730ab21614159831d15d22bac257877d0b4a0f1c578970512c2527c13443c78f0e3aac13c8aee863b072c270815904d61d8c3b2940f0f7e0b34367825b04e615642c282b3078e2c6c258840113be2c843c38eab0f624c6418e8b1e878f09b40e584e102b209ac3b18765281e1efc16686cf04b609cc2ac858505660cf425783c70aa22cb430988d1158515460e584e102b209ac3b18765281e1efc16686cf04b609cc2ac8585056614f63be86ed0a2b16949f243c784da072c270815904d61d8c3b2940f0f7e0b34367825b04e615642c282b30efa12bc376833d0f0e3aac13c8b2b13564f92159c76515ee2c9cb748b3308020acc5a587871d561ec498c8b45063b141c333864a8567184c3759740854f07a49d9937d27d509ce1358765281e0564a00827315ee2d141c697c124a509cea00825b0d9e09ac16687bf0eca503c0ac81cb04da0cf43768273163e2ba430881e927d6241493b92f906720ff4200815315f65eb458d4279859a1efc33042738efa0564257940104d60b343df8765281e1d8c1398ac7157e18440f4946e84e71df40ac84af0dda500412d826b0ec613840e5826d06aa0cf452287652b2e234498e95630c22259c58083c7131e1f6c3c385950f624c640e686090d0a34aa135c15909c2072c1368355067a29143b282730dda0acc1358aa514d62ab44bb8aa30efa565c98e89670fb6511c2ca85a51552073455793c90b0a13043a5873d0c6e1f3ca008609263225fc69586b3048e0782135c7650566503c2e28a4504da0cf41aa81cb02b209cc3dd827904d6313c6308b650ade12bc3be9597113622644338515280252546404279948a09b41aa81cb04f2314c5b5831d18cd09e60ac857d05662914136833d06aa072c13987650a7a2d8c15386dd280209e42c28c68854f09b41aa8a450a7a2d8c04d8159095e15f43b282b3281e0cf40e5827318da0e343fd82a712e614a40e689c12e2e16cc1d088fb0c1114f6522826d067a0d540e584e102b209cc3be84af0afa0acc3dd853d16c20b4447c8b6d0b0a500453e86110ebe24a4460850726de5d243da453d82b215f43b282b3281e2914136833d06aa026c34f831d18aa1614b8b81cd0b6650041d0860918b25014bd8431d8136096c0ac857d05662914136833d06aa072c139876505a2565cbfa889b24ee219c28a9257280225cc5f242b3948a09b419e8355039605641398723056619a43f38c5716de0b44bfa8be2856719a43b282b32796193a159c6ed0b3e0c745b08c5718aa15cc4b842738eca2ddc63a8c5f157632ac12d88730f0a12bc1398cbf056632149e58cb502aa532c4ea42b395762ddcbfa8bea84e71efc55d940f309e321404d869f196a1614a008cc5108218443fd88a712e509ae651940f18f50566136835502b2327c13683551556072c6498c65067a09ac2ac94610d423252135c26d06aa1bb4139826d06aa2aac5228b6918ca500464c86110eca1f3c3718c791722325435986b113ae13840e5833d039a16cc2a884c10a9e181c0a9874b0e7a3acc98c897f07fa06940f08c87253a5aea0acc1cb04da0d5419e8a450eca056430886210ec23d241358b8914ea2ebc5bd87e717660acc3e786b10a7a234412e8b548a7b12b45bf888f17610ace2ac85850a7909ae522826d06aa05643108f4904d6138413a890f10d62b4c3b287e71a6e503c68b97f917e509d69288f070cce09d40ae426b948a09b41aa81590c423d243b0861103960cf43b2825b04d620249e587e719da37e4a6c88d084d713840ac8a530f0e3d0458987dd1b15056627081cb148a1d940ac8ad314ea2c2c5888b190d9e096ca008eab0dda156458986130fce2c3ca07858515ce2c345a984b71d22100496d4159839609b419e8a450eca05646998b891a8234e436e94010ab20acc1358d3485672574a00415989c2072c1368355067a29143b282cd144205647a48df728023aac2ac8e190c261bac15993cb1b225fd461342b384b6165a0acca4504da0cf40e584e114420b343b282b3167e5004755855914da1f9c0ac4a6d84b60b345368df10c262cd20acd4010ab21b7412d8ceb1bf2565ca07815911352cfe0e58def1bf615160aa854485670b34136833d0eca4f2c3f382b30b0a50046c497f518410ace6c38e030dba50042ac82b2944329f45d78bb92802156451045979c0252d40aa8b910b2d2cd63768b911b0620243f38dec95db1614a004ab38afa192a545c61111a125c634f8c4f0fce202462b45158ab2503c2c2851518f6518463e451584b625c428a46618c2219822cbc3391b22227440487fd0b2e382a536c1550672227c497415990ce05646c242b384b655f43ee889b10ce5b7c3f382b31c052886a308bb10b0a2d9a29ed461176109ae13c826b1a2d09e625b85a50a7a23dc463886704f12036449880c92bb16147a1427981361b3c2d2895d29261c6c1c2957f04f1)) (q (ReplayFast.packedGroup 6 0x2ed66278bb498af0a4cb5b4c218e36308262ac3f30955314e30d861930e219e2628c0650b25313e0bd8bfe989b46047fd859f22e130c683d8717212d308638a91fc983f47d438b9238980b1fac54f4825927a20925ffd11d02ca46025f9cf5d02ca29125f8c68500e519e6adf86790e2e3d425b4cb690e2e5a3a5f2d03d02d64472522d18514890bc6178941e97c746e48e9427b84b609ea5e7c6110cad27665e7914703063fca21ac4552a92102c1f789d906f211f2102c6df0c7e5d0c102843497c3434c90291c3212a04d609a8008979f05dc0bc9014971305ec0bb9046852b0a540bd8bce96db2e245b6412782ca05dc7f740ab8156049a5eec16502ee3f9a5e7c17720392f1635686bd0895114e35686bd08a5081e17d820705ed2b9e3a4874715cd2efe0b690e6976b05bc8714bb3aa3e120a004c307001125c601c8970974b0fbc92a407180e22e925d7c06b00ce14ba349c3f70d262e96036852e8a97152c2c74b9d82ee40925c7c17720352e360a4890e926f24dc9c3816d2f2d2e2e0bb8fe0971305e40bb9032970f4e3c745817702ca3a225c0c6e12b012dfe12880e095b305dc7ea4ab195622cec1a18ad896f72d3456f8343156d2d4e7fd818523010cceaeb8332852b2d4c8a84285850a0a5436242af855e02b25bcc16522112dde5bb817902f648825bbd16d030e46325b8cb7916ee2dc25bcc17902f640ba5bbc18728d23ffa5b8d4691fed2db68b6818320052da65b4817b16d705948924b69a1d605bc8c64ae59f1212442478ae496cf400c0b590ea96cb57fcae5429987d20f22143c28705312d860b58ffa96af05dc0bd8fc296ab4214ac5902696a706147f94b3f830a400a59bc25b2c092cd60eb820a965b1bb4c474b2b8d625d32590c13926152c7eb4191fe962700dc83c4afb92ee4af4a9e42e585ca2bec17391a4931326248a242e585ca2bea588d1d105ce465a337c66f2da639b2586d15905ce44c2580c15d1a964bb46b24afba33e0ba49004af1807a00ec01b906e95d70fdc9814a5b94b62baa4b8c03d12e12bbebda848f30452bb6115822710d52ba65748133027e42ec38c90cc94b7035c52d4aeb94b6036c0698ffa8cf745347f991532862417a338c6750cf619c47354ae9826604fc8644ae78212295a56bc61d27052aa606c803902662aa2121c03904852b4e349868b049a5e32563c0d915512b1606b80d923f1294e06b8a52935726ac5294ac3846a08ec89549ab81b626aa556d6e3005a075428940b780ee4adc05b88490572574a538caad14e12af655e91ed079e47ca55ec3db07aa4792557c0c70956296a556c3d707be47b2555c237047e466a554c3d7151909be1378a7c848700ec01b904c8087010c1218072905320a417282e7225929fe9e28a7f2d7d2a8e2ec8f9293771f9c4dd4a7f85ae0bfa53dc0772ab929e609d81390262429253bc3d70725038601f80e094eb010c0394a71a3f20f6c8f34a6d8e2a431a532d07b0e2a420252fd0210e2a406a52dca5b01a2036480d4a5b9fe603548a649f593ea417c0648ff283eb07d417e404fa3f2013c8f74a59807e03740394a53a97a52e483d4a45a29a1c548aa4a218492093c17e49f581a2032c7dd49d793ae296c3f18a6693af1f7c3f48a6093ab30ec15c8bc885b30b5c16c8ca71b7e0e0a3b6c76d09552706a3682c0937b2ffc7c78c0493570334831498f887a54d24bfc0f100e525de09c81b884e309c40514971806e414a4aec0cd01a63ee2027c03d009d243e07f812c91f703a425548f98e36410247ac6e1115f1d9c93548ad9266529408047e18fc637423dbc7e10f6d225635686bd089d223e22d80972abe07c2057c28f015d21ae435888f047a08bc8df488f90d646cc11991d490d708c411f823b237521060ea92be816f06e499b80b68e47549c4d147078b8a1f9cbde46b3846e47a21dac4db2aa654dc1da418186e60602350c717213d002615580088cd3118c4de4661912a22ba327c1350245003e9aa84c9000e003c75a4639845e08ec85a459f899a10940c28ae68b2f4f14b44457382520f922b7c73f0e721ebc343868900e5154628e92f689c3052c07689ae8903019459c43f1842a5ea200cc03f00310f1e1b988a3115a548c1d8428987a25aaa102c28903ae0812199c6bd0d6a120218ec44529e50b7e07483ed2d8d0ace31c8a651d821d3213cc0e3007e053c4d7427581de0fd4252427383aa4b0402183f10c724abcc068a592d3509b60a6852a84d701b4bf841598ec6222a032c15904d6044403241cb891a2b72032c1cb00ca0c7416f831d04d62914136815900ca09cc1668763067a12bc5bc82790f0e09d213cc31d0efa056425782b304da09ac03282730ec60cf43b286cf04f21c1a18ec2b3148a072c0ac826b00ca09cc3b18765150a2c9c5a286cf095e0c745a5878717e10c7630882cd0f7e1e04b608f06856709ac522826d039613840ac806504e60b343df8763067a3aac1598a85164e2d2c12d84af2e0a226419942b38396019415982df8fce2c72159c4e11d5609ac522826d02b2019413982cd0ec60cf425782758f7e09d4b8287e7166d09d644c87e7158a565c53d427393ea2b8a032c26b02b2072c136833d148a09cc5718a6f15aa09d40ae861300ca0b2c55e40658efa12bc3dd8765281e2b3c3b1893b114e23d44828a0500ca) (q (ReplayFast.packedGroup 6 0x4f6c6bc455f8abe287451e856514611736a1696c90a090aa61f9811d81da12a2010d3dd0042047205bc1a5016d07ce21a86e308de1f3c091c7312f3d02de19e80b70b7a12e492f82a9235a592435884a1024653ccbe7961b00d65a7c3c4967d1c52068428289f7078a3aac0f98c1f18b214e45f08d751af217b457785cd08be04446db41f3b16e35e43ef87e72f663822091c0b724be16f48d684a105521ac425c815f02461f943e788210e62062c0a6960d0a09048e15486c30d6216f4b2484b90a42148c4da87892cfa370c714835b054607cc93a8072816f02dcb4f8123053623343f24123816e048ca0097912d3e2c3460f876d101658a2626c5c1025213ccbb38532961b2c342e080b702465004bc894852d3e202cb14876d086a35dc607c59f16ca32ba3b6c3f309561b8c3b64b55a9e21412586c0b702465004bc8986f081a115460f8d77104206442cf86af15ca489a410d86f28025e4460f986f081a11545868c4d0bca108e59c87e330d5048e3f280b7831e02da05ec0cd017a208416041078fd6312a05bc0b70b822754091812f0106544c2e087890a46148426881a102c629e401481072df608a45aa8d99183e2f84211956896ab041c079801d010603a4b43929500e6099c12a822b0f4a2d546078c7d1e1e3c442764c7d9ad617640e0850d108e3afc4189569023e3b62607cfaf1f6213b25aacf551eae13b24eac78926325004b3e93db0d561ac424184872a820f04c414123816e170422b85230a42134403281a113aa048c21a49d594f225746cb89d51af2251456c8b570bb207044238819106202e4003811e93ab419c8568fff1d3224ca091c06514f2257422b878d09a2107424b8779128a0a540978717181e2cfc56c8b570bb2232c0e08b55108e048c40c96b9201d1de60328d788b3726ec3ef89d483ff1e2439b92470a0902de0d0818f00ca02dc3c485230a4213440d481ff010631f409781630f4a00a40838ef10a0a2f84bdf84ed08471c6c7ab41ff80ca03c44db807303fe10742c58d970f4a232c3448be124c2108a0ffca790b361c6c0ff8d788b3726ac14a859b1ab606e4423884910624cb449990c11f9e1de482740b789424f6c20e986d01da031c290952d09a206a40d08a79025e02dc4a28295181e2b642ec81c1179b211c4188bcc816f1abc05b4db58cb638d26d9c0e330d936a623f93851b331af435a84829b17170423f4c0f9ffe419c6c490ac8b374074861907f09964c8c49945998b3216842cd8c0e8b3330dc2cc8c189b1324cc57ec833106e4cb440f80a1057227ca357c6af1b122c242cd8afc9b1316642d08b328d5f2cf457f85a7165110d6b7295290d5e10d26c3c0cd20cd36162f1934c97cb2f9438d90fc9b0732049484d479a8e2cacbc049bb97960ae461e49b7937626dc5204d7da5963d3c91d4d7999a60ab63f582ac99a72cf43ef8b3a881b50041f7840d2f1d167e2cf88f895f32be4669857f0ada36d26bbc18511f135d68fd871b246d35ae06580d720fd356e6ad915295872b0c89482372289356e8a68ff322a250e482f439d873a267a58dcd5b1f2e2bf42d48b1a9ab72c9c59985a31611355eb3b8d570b4e16946e34d579ba216a47114d4796560a8c35d847c98df187430d86bd0d6a31ba6a2d6b12dae53e269cc139022934de0bd81651de92efe59787e31665061e69b818702f22efa69bc18722d205948854d35827e04cc8654d339a6605ec0b790e89a67448c0b2918a816f257484c91fb208a48248c5813f016d2d4e06580d11f7925fe9e2822905ae0be249ed30116e12096412893d02de06147ed41ff96a605dc0bd903c823b04740ff829712fd34a636486cf14f90836103820c9a330fdc68bd5810d15345660f88f902e63d72676c32706e133ae076860130d9029605280a9194e0d6a5eecbdd23152dae5b5918c99cb3204a7c41f983f2191266dcd5d068232f2669caf91b76159c6e94af995f22c1c2b28afc8c7b03d431e4cd1852a2e2638b8b3f97122cfc8c64cc9a31e41ac231917c99730fcc6b546a18d42427265bccaf0e2e479a657d1ed0e3648a2656c18500113296265904e8a7f12c429f46698e36452c1e8866893eb1b2c3668af485131164144495d92ba27d2651d27d30d93286200803098630aac6184c978bf612825eed17908c6419a004cff51f723f2c0048ff08cd3454c8a5905f0cd2428a5c5c16517152d864de871b124526f64de8bdd21c526f65ee8b608b9b173457789bd0e3624d49bc94b0971f2e3c8a6445188a230c2649cc93148931de63b90c0992705dc47c4c8b8e2a1c6c8f14ac780062a3456383cf1f213226a798297287a620a586cae50e360a52532c9890e362c320c3c18702f605bc86f44518e362992206c4550dc65004228840d073d07960f28b0a990f076c1104c818dce0a2c3624c7fa3361c548cb492392464e2a63ec58f18f90f8e95d83e298fb04bc60f495d81ae2572529c6e704c20a8a4d5ca5313552f868fa8be1019a4252610d05521060c1c838458b8b16308263dd61b15125ada5ffd68f176b1c6c5da8bfe97c32f848fa4a6d8e3629b252fc24b283d23e652f871711f131de38b90d498b331648c04c6d815a0a740424c6986d218a2633cf5518cb1c5c7d94c6184764c2a211c71b084530866cb8c1f9842307a62cc71b22a1313e7aa871b1f39) (ReplayFast.packedGroup 6 0xeca010c0b70f12001c2778d7d09e613a4291852109a2028c0108c511afa176420e8445030247e456291f3009e32ba0c0c41d1afa176438a91ef23ce00f41b98181035626aa0c0c1390227044c0e040218bb204e406b87170e3607047d2922f108e212c45a8181195e1114bc796b10b261d9c75793190f9a0bb40104181807a07c41e78463100e425c1158a58814735f42ec813911f2296c64981b910924cb4051841d18a1028e17184cb1eba067c228407d810e4b9a027c4590b39001e05b852109a2001c52286a12a5e314420e843f087222bc01c8a45009e4554098914912660f6c41b88bb00fa031c4ae986d08ae11bc62c407da2aa52749849129256608cc1798301226d013e609871722ea24cc41b8afd117641ac6d9845708de07c48be4007809e02dc1f18c51087e10e445785212a5e1344003807d0146031c068895d30da405c22b846f01ea060480c40a3874e028c0bb902082270f6c424884b1156201c33b8390814704cc01c893302ee20dc80b83db293a4c248028233047e402c982901280fb1484a9784d101ae1c5c1d3813309a224cc0bb8831108e07042ec904900ca11e2005c59f108d001e19e813917ca03440eb90c702ee1c0c0dc88471092206499688271156001c62a84a101c6115cb5c904e800f3b2c20e8439013e028c85f8007001601ec03e83db022619b41c841d781a21c5c0bb9859108e212440c932d104e075c62a84a101c6115cb5c905683af3b7c20e843f0872027c05184cb04e222bc003826720ae42cc0898db308d2075c16e820a809f02dc536813300720f8c2688933107220cc41b883110ae22ac5df881f0106013c06380d9158a0a6ca7993c326be303a008c01123cd013e423804f23f217b40e0404f8e2a2ffc0298a71155e013a5ffc7150fee5274119823f18fe46dc8e882f3052e563a40fca6d09a224cc4188847103d2efe53684d1016e24cc418884702660f8c06b881f0e361c5c0e08fa50bb235f42a484792a261d942724aaf888a5b2240fc13311f2324c95b43e3816e148426883e30d422914a978bbf1fe6436c4998833106e4cb440f88bb17fe031c4ae8aaf30da10e422b846f229231660f8914a97ff5be420e8c550942038c22b94bb20bd2efe5df871721d52efe60980d317fe2efa609c71720052ffe38b816b20052efe38b9003126620cc41b932d103e5be4b15841d057231544f980e320d51a86c2d90b087c7148405b8bff2a5e13441f180c701a2035c4ae986d09562f947ef845708de10e407e90190302405a1f1c0b70a422ffca9786a109a20f8c20e8c1287c72efc1f1813303723136423884910624cb4b4a811e9827315425080e30b8206ca5ffc0b709a229b45f98933107220cc42b88ab17fe031c06b80d9158a296c4d596b129f202049af9295181f107413391e7002231fa5ffca6d09a20e9a5f0c13303711a86491817702ca2ffa1f1c6a102720f8a5dfcbe502662f845df8fde97c32f845ffc7171fdd2f967e787171fb129b65368c76874f03d409c83a697c304cc5dfc0fd074f0e9c08f4b6985722e625acc71705292d5636f96e4961b12e49334afb819606ea4e1c0d913852bbe0cc8e2e904304e441048d78afa235a4bfd44312fd09c606982708d6704ec3594a518ac6304a439c87316b1065e06881968123024452849a1806e2682112c25104491216117848495cf08b4a724ae582625562199c3331b312aae11d8aaa95330fb475c4a8f845a4d4a51ec51d1cc912ee3c494908827104c25d4a1d8196577a4eac7bb151d21e601d887880c30fcc03048fb8b8250ea410c0d12b151f3e3c58e108d871e2c7064661842a373231fc7e70fbe38222e1cd371e21167e4188932886710cc3f385c288673b24689441180e6329c76343a3810a360a05bc35d016e0e8c3f240b786c202da0f9c10718761f7c61e40b7816e07cc5ff83a31af107ce05b87890a4207cc47d84332a5a1704208803f010211cc23781ab0a0a2b9c3a18ce4882314840f9952d0b82115cae380e90a460e8c05b97ab03660104279841100e5112e09d9144882308ac097844b0b1610448c6871722a1162e01e80372121112e11588cb15e210448ae906722a245cc8bc813b019a15e2208cd792d1e34cc2ec81650272444488b83cf2b810e8e08c87c103e60194b4f83a3029a14cc1ab83f307de50dc94894a72d66104437186c487470194a0081f307465ac437187cf0e621cdc2c594ef0b82102c22583ef29e22a622c5c3f32a5a11bc29985c12f150e8ea0080652f2202dcbd583a330de307c7ae8a4513562da45df8afb0ab60db21d1c5c1189a06ca010c7c1254e0e8c3a6863f004259fca0f44358d6e1b04243440d8fc62a020f9c0b72f5607cc20685c1086a167c330814d0a66528c1f78d15183e52142c59401181d19864128a5b06da1984361812f28025e445df8a450ab62bea2cfc40d03e6170421a80b72f5601942cf476d8962192a361cc590bb235d22cfcd970d85103620680b70b3e09dc0f980b70d872f946bc46898ece1a243d7459f904a35e2206c1f3016e5004206845500ca5e4468a8c1f0b3e2b9465b4565849a0782083c7e7020d07ce05b85650b821b0c0cc80c10356209462a81f31af11b0e05b856506c21b0a0ffc78903fe1ebc3448ec116a91b0e2e08825036631344ea8d788acb0aa4c3784a1104a)))) (q (q (ReplayFast.packedGroup 6 0x18e656c90ac8b3b2d5c83345798fc62cba2b7d00f02ee4502239c473200205ac87444cb82ee05947e4864f1fb911ce0bb81651fd911a6afd8da8884b2c6457182d51599107e0018425083e3a72230d79b19791146729843f8fc6395a21bc00307b60f3c7cc4431807e011423f440794861b443b7895486530ca403943f18cfe23d21f1d259293d0f1e99e9381263a259c3938ea7293d0efeb2b86888777264c55043a783fa0bb63f3842284e30eec01741dd83ba1fac3f38dea83bb376c3ef8dd883031d94299400786be001a05bc0650a65001e00380650301001e05b800705da19e40ee83a70fca0fcc39d87470e6a148c3d7859308f20cb42828271080d0e9e30f861d00820e9a176c0b7000e53b439a86ad0c363464ae2861f0c3a019417683a79b8a163a176c0b7000e53b439a86ad0c360af468c42e38b32304216cceed1a21001e1b08006857b019401041ff87a208720eec0b7004300842c940c585b2509a003c0070301029658487e316090286973925b08360312031c4230fda1f9c77e8c48801701fc4e14007800e0684171400986e60f3c1d94007800e1e943c483f7016e0b8c0048063001616342c9965d0b9a1f0c25c854d0f9a0a2c64489870a09018e2de80a08017002405b8449088a0b8c95680070f561e943c4878d09a2002c05084b9122a14141768ac30c8a14e415e8a652146451431e9136801702dc00480070f4a148c1fb800b00c50286041858f2a261f04b6c4063886e1124222878900ca163c05087c3122a26d4176864500c601cc34783bf0149018e03486850e020e8a005c2e3078e02dc00492ad135610dc2248445083a020c00387ab14f21e943c483f709a2115ca328d8b0906139c35b874d09da544c17687b300ca14d432281dd0d1e090c115843303e6002c0318be30bb2070442785aa80c7430486290bf0baa0f5cb56400b8e36308415590b9237a47145e68950801302dc17180070f4a1e241fb800b001216342c984a10f8612e42de815f02c2153448a87cd0a0a17340ff400985c606a405b800705c6002c0d28439086210fc20e87a50f560e9c3c4878d09a201942c780a10f86057c0b0891503fe36d40f980630012428c32791368013018c1f180090c9e41721f1d04b055642821d3c2e3016e001c00581a5087210c421f87ab0f4a0cf44ae8a7902a61e243c684d100ca163c0508d790f86057c0b08915059207fc6da83a707c605dc809864f20150f8e0bb8fce874f27dc38983a702ee24cc4188847038217640838fc5055640421d3c63902ee3f5c7e68e851f6e17641558c110a1a2fd42308b3683ff11b40ef87b2801702dc62880b705c6001c3d287ab0a461e2400585bd08f2069c40587c10f9a03c427684e52e3a058caab801b0ade5bd2005c00b14b6001c3d585230f1a0fdc26881ff078e03c446582bd226e2e3c8519145046219a418380f52d5229943d041ff816e001c1fb85230f560b8c1d3800b0f4a0f1c07888cb0486296c53c87890f1a01942c780a10f8612e4526822b0d0a07fc1e28ad705ba0f8c38d85ed0382212c426888d071e0c848e643e3973a0c84446884b12a205dc81f43c7834a0b8a005c0b705c6001c62881a9083a296c3d58a790a460fdc26881a501e2232c00582bd0cf5002e0dc8849265a002c1e3871b194a3f3a1e3cfd3099641521d7c5d703750e9e20598310f3a07fcaab8c628603059487842f38e3626f2171c0b718a202dc53482e285db093414b82f085c701942c742bd8f1a1c6c8549159050f193c89e400994f225746c4800884e3125c4db8072800f001c0c0c1810fc907c61b681d78fda06f63f38b4e83030d54089c42301a71fb43f39866817705ac7ae40a18a0a12e42c7400786c2001a010ca690b1d001e29187890a4202dc268800709d213bc279802118a22914a97841d087e10c421c88af254a034c4ae80a11fe645548a9914b2292417c1b98463075e59cc1e388b7102622ac2658391021a19dc17940a198261c5c8be917520d633240f888b711464cb440e80a1057202ea069ca451b660064239845701a63c048aa914b229211a41b981f1116e22aca3f912907e20a1c59a40d38456304c069871722fa45d40f8967305e622dc09d810d265a4584138824b2269008605b802118a1013e11c823f10d60c048c84021883a148405b80212a5e001c27984ef0302075c027902101a205dc1768b1f29c24202027c0b7000e13bc2798521004254bc20e818103ae10e455e84d1037a257409c803d009e405c80f83730bb2044a027c1770372211c42488b5265a22ac265804f20ed06f62798abd09de148c6d9801908ae08ac0de8139057906f680b901f078e176442581bd034a248a15ec03d01a24c2442697fa83af40648f880d1027205dc2ec81bb05c6212487c932d0996067c83c418188721074290952f09e613bc29184d101ae1c5c0eb82ed02721c5c06b8181209240e47e385d9079e118c4d69368830300f438b83a707c60f3c0bb985903020af442443e3a45a118c84743a78e2e035c1d381f105e622dc15ec2bd2a850e9e916908f0bb22082176c439083a1484a9784ef0a4636cc00c8457045604e417982ed20710bce01e857885db48b42ec82e3033e444a0ebd03b246204e40bb98590bb22124171932d2232132c0cf90928303035c98540a390926162027c3732a46) (q (ReplayFast.packedGroup 6 0x1b6620292d92a890ad610b82b48d4b033c96294ba802f296c00b4677896e16fc4974663859a1d5c2dfc7bf0d49124e0aa8bc6852312dcc0c4017802e357c73483490b7d005e14887e5002e1f7c7158d01092630ec33b866325aa266c0a9945f28ae398439e8a3f305919de12e8d010fca226c4388917307e3984a2f8cbd02223822331cc3b307634022dfc6631a05151ea0b88f48a77371470a4017802e140a082cb8b020910be2178d6c88c30b24762430382da05e48754141a21e05948b6401780ca334c032853b1c5a118400b85950282141c734927d1c1662dc181854717960d449f1895510ce04444128cbf012a4a440438e6917961b641a88d5f0cee096c2aa832704fe1d2c76245478a0e0c0c7058111030e0d4c65f43039c1639a43ad98b70f7216542c787c30b7e151c6ed874518720c0c5e54745895e07f44a9894d11c2044465f82151a061e1496983a5075a398c3c394630e9a397c1648611114d0c0e70584af316e39a46af8303070a12bc3ad87b9090e254c0888cbf287e397c68186110d831e14168893a8cef39a47228677096e39146af8b35284260e235ac7fd12ae290a2e4c5c91e1d166eb108f048a77005c2ca853b00ca1f7c6ae80650fbe38ac3be8bc903e6527c4af9825086514ee0328461028214ec19383530506207a29dc065002e16544cd80650fbe38ac6ae8cbd0efa07cc1f1c3e31269121e1a486cb0eb61f22230c1a9002d0c0e7058e69316e1b2c1a4875b283a133a17bc2170add0a463ef8d5c83d7527c92c9242820b3fd40b590dc809f121c7b1401780ca0504027836306be49f400b82c7020a07ac6698283aefe24da0f5c99b08c1041693e8017058e60741af836300ca054c66981eb16de498c17b83f70e8a041416b828f05220a0c101931318b60c0c5528487830605e4800430388660bdc147820316e214ec2ac86b483d7266c18140678fbe07aa027c0650282013c1fb87ab06e20cf4295814900ce06cc230835319a653e42cd892288c310cc3318e2b1cd23824257846080cf0cf4032815306060d4c03343038606121c09740678866019c755853b0cc71f7cc5b86b48a7738ac7348d5d1c1239743c287bb288a0b4425786110ebe49fa243c3030ab20c24c5b840f0a9e12b4230c7bb0c7e10cc3ef877f1aba118465e933d11321d8ca2785dd1cc23aac72e41eb9abe264c65f404f8282013c24380650a76498c3a581ea8a77266c66981870ab20c0a027c1a5009e05042438371029e0cb493e852b024a5d9a243c065009e0cf41ae8aab090e0c0c10a83530f5e1e1c03344878ab211ec0974303963a334a033c1f30866019c6ae8e610a762f22033c1f308661f7c6af8e631376234a027c0650282328c0278149029e019cc00848680cf328c027814f00ce01940a08371067a0c0c1a98cd30536324a181c30319a5013e0278065064e266c6698141060729140bd8b1c809f01940a08b55009e60046698f5d148a059c47c404f96aa01943c68141034a26ac1b8833d009e0d6c16e82150f5e1e1c5768d7d148a0c0c57f8ae90382212c446832103e610cc3ef830d1cc5013e1b889ab00ca0d4c53c86c11d561e1c93e80170a5604941e689710cc64f1402788071096070452246c18d8235f2552caa506060d2457f4b5580ca05040d08bf319a52bfe6a18b631abd26b6308875f12051ad63ef8e2d15fe382a243caab090d07ae0f589ac890f334c0f5882482830d941b38503028201940c7819d04da0fdc5aa4135819a04d207cc6b501f2121a360cb5706051ade35b86c109052dbe10a82fb0e7e1eba5b1c5a91a4d2d5e0f987df0866357c7318997197d2d5613b8aab03d6307a555c7370e7a1eba027caab009e468411a91d4966b39140aa8d5e963b10cc58f8b1d1c592c7e31f87df2fdd11262248c6d0165112622483a2817702ec47c4b1d9c1639a457fd7531abd2bf63e186b10d72103cb654ad9af92601a140c3eb0502232a027c23d009d2256001838511292af68ae82e722652a8e56c8aa315792b6655191890baa45fa561c39f16aa50b255ec5e70ba2460a558c5e7215102be057828f004a525a557c61f0c3a371498a4aa5967a2c742d48afe94b7019421149c3a66e52ea4d6c18719a5266e5588cdb15620d241a78c6a8927390c7158d5d1a02055424946778cee39a20fcc6e103f10c261848da32f4a38224c3ccbd0fbe32fa1a6c99b130e0d349a7499b997a31ac1a38b6e930f2f2419f8d5c850b03bc14249459c0222ee3f18dfc907f20fc8a7906522b642ac09a913e850b266c14294372a3922de5708ab9067e2a0a367c6cb0d9e2a0a435c9ff18ea0d24667484f81d253ca262c06b098920fe41f80d7019641f241fd14f019a4192410c2b9184d207e67687e48f671d6c3ac875d19311e86767980f107e0cc23ced4570e7e498a3b2c9ff15751c0e1f683e707051b4670b8dab27d639b20abc1571cf91a861a88b628d130d1c1a68aa48bcb1f8c6d645e18c221efc16696c124a517763df8e0e8b971774919432b8b961782131cd3504c642b2194c32b0651178635085d10bb2461a2eec5e10bca17748bf45cb8b961a22350d23d0bd6462a344c5dd0bca462233dca7d1c1e2dd233bce450ada2cf2191c32303e910962128b4e818b085425c80c48cd353e40589405010e120a31ec945053634ca0fac2d703e9) (ReplayFast.packedGroup 6 0x596413d8bda83d7005c018817503d662640f5815d0f02184c69886cb1a821d6c2bf84af19b2195c63a832703ee526c3e48b99067a0fc49cd8d6717fa078cb0b41f7895e0eb43c0895512a6245c4709773128e1bd4185866727a6138a0f5c1eb03ee184c3c087e91c3a12bc1e582d11a2107de3f48e7883d707ac0fb82990f02184c1a486cb296a0f1c16883cb1c020f249ac97da87971ee43ad857f289a121a1e3ccfb12ae33c214cc3490d9638e472887691c3107de6ea856d1b7a121c201894c83d707ac0fb8613165a0a642bf848712aa254c48b97732456251c16888731a12199c19383f115562e14be596db19c50a6630985b306921b2c3dc8cf105a20a641e38e1307e22ee412d83c91226225c926833902a64d141fe8d9087931bd410b8c26878f0d249158913112e25ea14ccc9f132e309a0fbcd0d2fc238620f5c3490d9637946748dbd05a21d6c2bf97731d0505d63ef8031002e07ac552801700621f7c0f58b2d02ea24ac57481f7075a1f8c1e58e5282eb005c01887df03d62ba40fb83ad0b5207343f181750792343a0fbc7e31ced07ae0f58d2f02ba335c51f8bfa83d72cb43be81f712560a641a081eb078e0eb43688327288e4f5425b8cf9147e30d2368ccb3267a15121e3ce4f080e1ff44b2944683d7374c0aa8c1719ce0b440f5429992560a641e383ad079233e41e5c405080e23dc467891715290f1e3be8e4f24e6310a14cc77d1ba649cc60b41f7853216a40fb83ad078e07340bac5b302ea05e48bd43c783ee0f241d685a90b6607340ba921119de12bc1e3835b064e4f5439343c7a4220d4c1e38bec87930eb42d4877d288e258c4af8893112e4b5a0fbca4f1a16511c4b1895f26de225c99d8bd307920cf41a08cc712fe07dc6e083f12736078c36843c9912e60ec62142999bc607346738299067a0d041a28a47191e33b460b82b704ba0fc44ed8ddc853336ec25782990792323c1e58ddd07e22eacacb889b10e2249c60b43f186a6080c9cd43cb8c422a2a1e4c7bb0ec6222c60b42998e2e234c60b417585320f2c92083c9146a1c0c3054031802e05d41f8881f1a9a389c0aa8dcb080a38fc1a486cb006237da40fc7df1c4a24ac6e486f91a9633cc3bf87db0f67257c47997511be9151e33f854728c50fc61f8876f9c7e35341a486b59bee15fc243894d24ee33d4c1d8c2c87e31f7c6a58cf30fc638ec6fa8a2f1b9216cc0e68c2b07e25f2c2c184610c0e127424f8a63136218ae3428aaa87e33654c2687e31c760b4451797f5177a0fc444d983b067a0d045ab8ca887e30ff4463982f138a38c41c283f089271f8c71d428f8fc6364a0bac01702ea0a3c6898deb1ae6312c3c282d10926055c10a87bf14ce07343c3832728be1ebc75585070a4e387c33386851cea12bc30886c90ebe2304559876f1b62395c6b48460892705d41478d7318961efc68982d1199e27fc49a889902ae333c68987851c3e207c25788511ce9101e2d18492851f05d40e6828f1a62280420382150fd235c43c3832728be1ebc75585070a4e350433386851ace15fc257864b1a4635a42308d5528265da2230c5b32865101e3658cd90f0a31d43f48d711a82207c2bf84af179e359a147c175051e5f84315988d05a21e141a487b9064e3aac6138dbd080e384c4fb825d307618443ac889b1132274c49d84611b2118ae0ba828f2fc26234bf087850692207c61386cb080e1ecc16883490f720974c1d9317113215fc2c08c9f1c2636444288461895a5f2a1ffc2d10f0a0d244a68b5524ee60ec61b428f86922fbc365820718be08543f48d110f0e0c9c75587af19e21ad468486670eb615fcc5385b327765dec67142078d9609741ff8a2882eb1eec3be862b0fbe05d4697944712c625849b78207042a1f8c6b78787064e3aac3d78d3f1aca199c25786110d921182103cd2f288e257c3be87bb18e61f8c6b78d3f103e12bc51d8d6482eb1df43f182d10a8a24bc1038de7188e394c2d494470b6607ac4b1895f02a6231c44b9345307636b40ba817107fa1b349774207842a1eec0e68787064e3aac3d789710d0a16cc4d3833d19da4e6c103828f16ae013c2d48a14934f2a2ca23895f112e4cecc1d89a6951736ec60b8ddd095e0974308875f11a1269e5ae89cd06a62d5a497c2d10fc61df43dd8aff103e269c1a08c9d191e330c257892f288d269e3be87bb1516511c4af889730765dbc4d34a8b991e36ec60b8ddd095e1d8c12e8a8a95ff1df458e85a91bcd269e5f48c25095e5e62315c77d0f762bfc10a87df19ce511c4b1896126de1f8c6878787064e3aac3d78cef1a0e269c33384af0c2211863af862b08c224ea5abc21528be502c676852715112bfe3be87df19ae339c5f68c5d0b522bfa5aac94d0a52254c3dc84b70ada5c32331c4b702aa168c33184928eaf1e1425b856d02aa1d5a58ec7e31996311c57fc34107c52ba63f18de6954b1f8c6b74a438fd237a24b8d4c10f0a602c49589711a5e34fc6a98567094d25c6a60878505a215143ed8dff125e392a4abc5a30ed1101e40a856d2ea636f47098c270c22101a40ac8151c011ad667d8ce91a1215b435a97da925f1d7c9ff481f8f0e1d9ca31867f2d3a3aaca05941704962ab200bc81f002e0db6032836c91eb1bfcb57481f802e334a3abc75d069e1f2432b894d0d465c423a2c58d0fa9))) (q (ReplayFast.packedGroup 6 0x126c2938499119617ec23d874b0b7213042b28d2a812b005c018816b012a073415885b90c12156410180c30795062671b8e7b0a8a393a061c5b90c12164430585250ab228dc2188189044e26c453180350186090c128866706e20cf4c1d889b122e4dec71b8e7b28c2393a121cbf306be2a24ac48936806b00d423f42278182596c01ac035036506262dc860b10162fdc0d29834812b005c0e68094818f3c5415f4095806210543e180170b7210c40b582b1146e50d43058525012a01a419680c70cce1e7c3d28cfd04a209341b8833d03120a0c1918ec705921d2c6ac853b02a606941c19595074a1ba4113933f275a39ea0c4c5b907020d6c29696b11a8d031e034832d0b72182c2929435146e0ac4555982b29e6031c10a87af0e7e288464940c7921e054c0d295950d564cf421887bf08fe01445fb88af005a4ebc114818906e2013c15b8a890b2e0cd444d889910ce21c448b85ab09ba090c38f80c684875c14160893a83130d7c6494095802e00c42dc860b0a4a31bca1a8a370f8614d4218816b0562298c060965b2b2a4c9c02883a517ee00d435d86e9004e12fc0d9815303120254333879f0f4a1a3cab483812a720b2414182f10162013c121933f05831f6473d4243844e0d145c18b5d17a64b5499797a0844f0cd444d8867122e193462182099b565fdc5e94189864e1e8c3d48380812b005c018816b0b72182c292843114c603040289327115e0ac4b2d80350366054c3048bf7044e090c0138a370ab21efc53c82090f5e1cfc3b8809524c60dc499e82b7058a31ec2cb804f066a226c44c886710e2245c2d584dd018f19ec12d96df181233844698daa812b0304063833d06be2bb4c1880950162099c141933d066a227442281890382212c426880710ee29c438d82c11862471a104c017006205ac15885b90c1614942188a630182014499388af275e596c01a81b302a62fdc113802d004e28dc3df874f042a4cf4104858106e2591463d804f0b2e0cd444d889910e2245c2d584dd2e0a24ec7538e7a8b5730ac6798e3704ba60fa26ec4dd095e42dc6128cef042e385a2cbc341068a2dd22c0c017006216e40b58215267a1d3c304860b0562596c01a8a790a4a03040289327115e4ebc0d98153018e15643df8457067a0d7c19a98311132227498e8095108a259c0c481c130ca211c9d687db11fa24ec2d584dd14d907de10a81f68adb37144a542b18dfe1e1cba785b9039a10fc1cf849b092a12644d88d9d0b22080c30383cb1a561a14b44865f0f5e083c10f846f042a601c19e98653076226c438825d0b221bec3bf82b111c6046c0d994f317110e7e2dc81cd0dfe1e1cba7861b0c12182c2c885250816280c9eb89b114c60ef47558685073e5a243d7821f0e660854c03835b1902263221fc6ff0f0e5d3c21f849b093226c42b687b50c6e1a14c15807303420f922b6c6ff0f0e5d3c2fd8d2b0c5611ea21fc415039a1bfc3c3974f0b72120c305847d0182298c29283bd13621a145559689043e14ea1ffc7e31ca50ca6194833b8616312a194c32904ba10fc3f18e3f1a260cec44e87fd02aa33fc1488db087970b446258c2b0a8a30d2101ccf31a262fb41018cf8865338ec73e8c470066394c101c155149507de19487b082d71f7c00b80310b7207340fb8d4d14023504101849517fa05ac1a8834f173231d43f4860b1ae2149c292828282d71254257857f0eb633643c28a010d961ee43e4895512a6253443385290fd250d43058d711aaa149c2928207064e0a0c5cc8259057220acb3881e302d60bf44c282c92e150a0e1a98a8919d9080e50081cd0b720a0c19e8351069e2e6463a82150fd235c46768b57064e0b0c1628a630f6a1ec430583f52626080cab942839a821d6c365857f0f92255448b88671a46280466c81cd17fa5fdc5cc87e91ae2081c1a9832719da2d5c16182c502ba298ca54937a840f044463a41f786921ad41a4820703ee52d440a856d0506309c3ad83ff090d0a0e365875702aa15b4168834904ba4c5cba997230eb21d4464f886d1226384c70e8327307e3aac70c41f7839a0a0ca1a81f685071e1416887e90506309c62484af079618443098c41188a5a7433f87870b2d0a0e2c082d106921b2c12e97f513264c5cba98bb9193e1d6470e83f11c25051e0a39564840f0d245f78cf10afe121c4a68207139e33ea103c1cd040e50d4671420799e215fc243894d24ee2554433825d06920734bfb8b850fd23444103833718be054c1a98327050633b232bc4af078d16fe474851689c71f8c72444618c221b62217c7290e4a1cac2df854288071f8c66543c9871a229446f8a06878f1efc1668763297d0c2e3f18c46857f51145f642b585460d6a14ccdaf1b220b54671427b9bd236f416a8ce883ef3644bf08ce283d730640bac7e3182905661a48581085d00c60ba876f02ea00c400b87df1b924eb40ac8e251a964f643d98e2482b3124c2d98e371a9628bc6e487bb1bea073467981eb2f96160c6e08461095a181c24f83f314c626c41918aab1952199c0ac8c2a83d736543668d9507fa30ac12e82b482eb05d40f5815702ea07ac018878d1ae639ec3f78d1312d2214c0fb8e1f067a0d041a28ccf17b64e6c1f881e31cea391c62541f79ae637ac0fb889b057d07de43389172456251c37a87170e1e619473a82dd07e2) (q (ReplayFast.packedGroup 6 0x233430394010e7a5974061417182e2389a0e5c065128a16e42c2841524ba5ff4c0f94012c7e1cf435586e50cd2073430380c3a81a2cfc1af8b5880e301c40188017039634c46a68d41095e030c6aa85a30ace4b3c08888f718ea231cbf583591a4607ec5cc41cb802e00c403880650412072c3f197eb1a7a044463841cb8396089e3f18d48839716943f18d2d1a7a347c0e585670dca52241ab89d50ed6358a104c071002e00c403287e3018635420e5cd491a3e072c5ca42038fc63542038c03100e2005a0e5c4b7039508063f18ba883f715f497241d98afa0764b6f4175880a20d20b8c7e31c4505ae1a2869e82a337446dc972f1afd01c64fb80c300e205440b58c2702225fac5f5416b9012080c0aa88090dc651e4a0792650e9e0cf40b585670fc630a45f3877d059a19da0b5cc0d184659a460d866317bd05460a8858902d61b8c0b8856704ba1efc4669479280234a40888cc519561184648417184ba1efc6de8df7080a101c47b86972802384a0b5c8090b121b8c72a88cd28f207ec466947928022f0c65a88551c990546404815102e205542b3816b040105c640485890dc62334a3c87e31c4637445e09563196105464049669117605440b5c33d24c905463f18d5724e501c6061806500e2054460c8c2d1816312461b8c27091a52d42d187550a162b74088941125262d7c5f59795188105460a8816b02e2080cb8f88f7118e05d42468a270fc630fc3b5820925ca2d6c19e948e8413080cb8f81750fc623dc463848d144e30fc3b5869f29122d6a101c7e3186505c63f18c2282d71f8c603407193ee09740b8807105321b341a28341067a1efc94298370ad605acb8f890b14fa0d64662416b9b7a37dc2308e1280e309743df82990d9a01c40b5857d1baa389c72a83c91c9a1dacbe69489196a2f0cbfc81d990d24b92038cdbd1c020ff40aa807082e327dc0ec8341068a080c366834506820cf412e9285041205c40aa96ff0e4227720b8c57d0d9a1f841fe848d02e21f8ca238e2282e3258c4af88c73052225c215872b02e2490a104c20902aa10042b5962d149618446f74209992a0d645d842038406143c0aa856714960a3a101cc7906b22e6a100c7e30401076612e81d90d9a080c45d87e10fc6355c71184b50efa511c25787210e56605a101c155080215ac01a962c83b306240ec81550fc6159c100c25d14963a7c6e341d98fc6366a0c4c7e31b19025670080951c2505ae0aa8ed082a305442b5857d1839054660185671801031e3088910818716cc2c281cd00ca4f7a04ac6110d5101c62b586a9006b1c84217403182d601c400b80311ae62fec01a8d4b012a34fc552815d0c2612540e68d4b095e1bec3be87bb13f616e451b8cd7286a182430582171aa6156429285a5149606243ed815326f62c044af82270cce1b7cbcc8a6326a208046394095892a102c69f86fb0efa27ec2dc861b0dfe280c9eb83a50772031c6a9839f0b4a35bc1699402806b35cc5528d4b1ae62fec69f815102ba348430981cd095e1bec3be87bb13f6335c10b80951aa600d424d8499018626c43da86671282244c48c81892f321ffcad78c73124e0fc45cb40359a961bec69f8d210b72335c04a8d53082a05440ae8217039a12bc3be87bb13f6182c51b8525031219449bd8b01074a199cb2d803514c65e049a882491925062630989fb12262464bcc87ff18e6249c1418b9682a334fc6908d4b0df602546a9843f154902563be851480e3005c018816b012a01c424a8329092a055c2f28e1b061607340a897ad109e1f8c68782d116e25fd40ec8bd682a307340ab830b04ba12542f28e1b093216e44eb87e31a1e0b44bfa8bd703b206240a88e770412080c1b882b71fd6276ca2a8e7084130734427928b2d62356401181b32fbe0bea0a8c1cd082a1f0c70d8495093616e430d86ff02a2080c1b882c3301a55cc17c8ebb0cca356416b83bd02c215b2101c29f15a20c940c441d986a606220a8c1cd0f86213c94596b108920a1401181b32fbe0dc2038c09502d601c4228815702aa0c2c70d86fb0ace287c2494071812a005c018816b039a055c0a88e1b0b7250d43058baf00e21a4c01a8c93058e0d7c5b6866f28aa06260888402806b5ac4a79803482a316e437f95950862105430d847d01820ee406396b1034a24dc4de871b06be248a063c583268a35ec14d844c812b005c018816b0b720ac404a8495018e36742c8820305a20f2c0c4825d267e085c6b0860102a2061c412833d2d62593c4714151ae1e213c114856e818f005c0e6816b002e00c404a8499092a122415885b90186181c2ac82430f6a18dc333982b018e0dc40d090bd26260fc40a88d25139a27841a08260818f054c3df833d0412312c61589cb181230945f68c4327524eb406384af0d9a0b4444d8899263a513c48b890912ce1d8c498871d0fb62fa41d584df06a607645ae85411cb5082619e815304ba0cdc44d8867122e09841a982bf26f6082215fcce12fee2e0a130c15304ba0cdc44d891704c24dec70b8111198d09866858cef19e63174309933f0cad090e1898e81064e27344f58a4f13c20d0418640c3892a17ecbd6847b109e2dc4061835d1555030e2fd97ad0a4e12544278b7102c216e4b2484990936232c12184c10822030c130835a848727344f58a25149e282c2be82f68187) (ReplayFast.packedGroup 6 0x294c151842f0d7602f43e781c10a1a042434588490556188442983b9151e4d8c836407d88824a2c03e8590817b08ec9cf85650556115c05e4127824e2d9a084c7e90fc60cec6b98d13110239ea053d14f0f324512050c1e107d6034c0d980a710fe02840718b60814f034c1f581e106e20d6c113851b021217ec2c880a717e662c45b086e703660a2cc008445078211d434587331701029e08480a7036504260d988250c12600424a96b0814f048c28d803f0bf616445f980a70a0a0424a3394ef16c104263458aeb1702111416440a78e7e1cf43c581090d162bacbea83990a62029c017422781a60fac0f081b306e20d6c26884fd0c0e182c2c8849f08821e9c05393c507ca041421796a9099620b484d87990c9d07861f5837101a607840d082270fc907861f5837106b6034c3f28789000e0af411386370f621d9cba386350f6a5f8c097968f104a170c2e4812b0e7214e4145829703c20dfc187846d17690dfe14e8085078a0dfc01743eb86e20d6c06985bd0b6e17040d781a90b561e2400382bd0c6e1ec43b3859d0f6a04bc41285c30b921ce4187853907d60a2c14b829d021202141e281e10d864eda2d5c0d30b6e1f922cec7890c6e1402224c4490bb217ac0bb9042889320fc2e884488adf14749d54227800e4eaa09ac59d0c72089c2b781350529168e01081868b33366c7248d5117821f7465842e38a6613f2148c361032a06640ce81cd04ee0b8c148899b0f6e21aa171d21f1a760b8a2cbd1d1239e43d4839888f23991606303832b084515b65ee82c08897118ca5d4411889610422b2c82d273e1e641558c3303d6169c624454b8bb2174441644cb899605940bb87971fdd1516143838b8bda17ac0b2911a850f0e2c41f85e70f320a1c558453b8a9613fa287c79b16710b8e1718599185e169c61e4209827204ec8ae4179841205e42874515897213f427f878b1285143e77991568a1729a4c2244eda01a05dc89d44e3a24e44dc116912889bb1e242de97ab0972068427f44d38792034c26882b126860e7c8b183e109a62d4c2e9936089a720a44d4912c88634b9c35e8afc885f10bc86c43c585160a743624271886209c423f42299016139c11483c4896f13f40228bd4896b11b43624291a132435c8e491fb026a0a42254c7310e6e13ea22ac4552d663514b6a44938e621cdc27f42c1a0ce0b048a0447b88f635ac6c3447b8a1a2af44e0446182f6059488b445182de4382226d18d19922be2178c0e305e11126857915322be450c09a906885030a0432d896c887f05dc0b28fe8885f05dc0b28fdc86530c0c1944411a26e44a44c4931e880f059488a43f1a20205948ac43c9827204f41e442c98b22029c5298b92857f4a045d942b1857e0ac416443238646429a1e5c48f04f709ec69842298c362e9a047c2290f16197404742f188de0bc21e4c13b22b50ee67e0817720c90eae4998fcf02ee428a1cfc31122cd0e0e0c18ffc869f148c2908072869719fc45743358d062fc2194cb7922c9088611093a70e010c960bc8828864705dc7e8431182ee40b2187c6530e010c0e0bc816d21c5077e1818140811f186c04784ed2db21f3c04881de861b0f7428b430ba892049217dc4d32ed50bde0f486d504fd0bc61f384a885a70d1412d809b0db6210a164c3490d410a7e4108bb881a70a7c0698030858f1fb46b842c1855602f215fc2b10b2e31ca158c34b06820d3c5cb429f853e1f9c018429f80ca00c43f59863199d0a666ef8c911b022eb49438dbc852344140b79208851f0a3c0bd9102851f43740b7915c844f089c8ae8177204d089e0bd95a883972f0c65a8d9f03963802104d02302ee455a0dfc2170de6184c165877d037e24e4aec888309be0c42103c3ad101906fe37d82cb289e06fa061d0bd0f690256666875d1cf900c604a80710062005c103820901863532104c031012a08240328226840f16e40e693e88187348c0618d551a82159c25b80651ae2142cbc48d672f9a081a104c017006201c404a85b9039a4fa406180650fc608246a842858f76347c5ca8c711aa2358c5fc84010dda5902104cd711a7a14f468f409580e200c404a801683f7096cb6f88630a5249dc4a7417188022e441a28034812b02542dc81cd27d201940b881fb04120a1416a828f170a05ae2b3816a851f019414c42858ace2f640b58dae841301940aa948906b21dac088820884c336bcc0a8c48841332146669693198907ee2b385b9039a4fa40aa86ed03f6287c2b3806504120b545be816b19b908262b38bbb02d6364a0fdc6ed00ca0554a44874f0fc607ec6c996ff185107ee2b38155143d02560b885b9039a4fa403281550a6a1efc0fd80951b2253a45dc829108020d1412d809b11ee20d434e89e8812b16e40e693e929120d64613876b193e364412e86f106821b3404a41fb80ca055437687e3041207ec2d28df283f716e40e693e900ca07ecb298d8d176e02cc7508b90841301944668559143e53a20e5d2871c9905c60e58065018605c20e5c065039612bc1048ed32f9a0d6412184e30c221d7c3f18bc119ee0d1448142439caa0b5467d42098396030c104830f0b7207349f480650fc632c46cd8bc1059a5fd4619420980ca52243b5830f095e1df43f18cb1186639241a08611078d07ee5d793f4818716e40e693e900ca161492e97ad303e))))) (q (q (q (ReplayFast.packedGroup 6 0x4eac31a87b50ae6094452680e70342008441240878352034c2e085b700460254032835f010e108cc3783290fce0f2a043c06501a617042db85bd06be06bc0318423010e0b1439887370fce1fb42808ccd1ae24a6c1a09212812b034c2db85bd0b1e02540038186812b034c2db87e50f1a16f42c7812f0b82008c26887b52b4e48cc1af81af1336486c8b4921504c60f7406c93608127025473e8c49277635c2048c9b50029023e249830b0245018e21187e70fda3b546b88e551bd2055437781752989008e0318023038a0734069818f032a0d840ce80870926048c1f48180810f4e5c3e887d30b1a1ac497340638046073406984d1031e06640ca836100c60af413b808708ae022c885908721a2477c0668574811721ac3f3899a810f008c0c780d3039a018c15e8277032a021c9d585212fc607240e282910552232c60f4087833a008a031c023039a1f92011c08700ca018c0118091011606840d2808f2802181c14a87170125023e058808b034a06840a9808701a602442e2802300c60dc41ab80650f820cf426885590f961f342c285890bf65c3c405857309fa59b41d0804507ce0284047820b01721664c3382850d1a0cdc44e87fd29aa02f40ac4093967e520c1238092817b2b44b7d8ad304a902c604581a50342054c04380d30122008c031837106ae01943e0833d0c16182428d85590f961f342c285892e1e202cb36839b016214b464986670d161e2c28284ad017a1f8c14285990d1a0cdc0a8889f29a902f64fb8299110a072c7a481b707fa0e34b668a7d106a359a058c4e709e22e9c6cc82288117021c06980910046018c1b8835700ca1f0419e8825170e248c08284730f961f342c2858904762d842fd83c90ae602f43cc81350e2e049c04581ab12ba04240d8829f10e635c4058826082130fd441285fb017a16242e284d127ea232c21792fd00762b4c05f96c907a604240aa815d19aa085c5fc41099fca05dc870408b836613f43d380e30116119a05ec43f10590246011806306e2021c1ab80650f82034c0038109017a06840d2849309fa05fc211858108921f3404840bd924611cc2a580bc8213034c043806506e20d5c031802316c206840d284d1000e2a8c27e80bd0141008e0318371010e0d5c03280d30212008cb438121280a03a4285968f0c7a125405c813530ce06c62d3815984020ae40f5413597820ae461940b98fc60a7c05c82d50222317a05ccb6917f902c60aa82428047021c069837100c604240328357017253e43e086090f961624059965d016201a40d9802305b613a427a8c530e990426069806506ae001c05cc1090172108a084caa302420caa048c265011e00a4aa38091096a128205cc60b0242181a031c371010e0d5c03280d30b6e06a403180070171018e0318922817306bc06985c10b6e0dc404383570f8202e4250966b01d254b4a92844302fe4a6c94883a307ea009411040b981a616dc0438065084606a40d881af01a616dc2de80870f8213442a2838b2baa172c26880b9148a091c32a858d190e555205ecb390fc626ea05cc2872faa2912043c0d303c2021c0d083eb0ade089cc3380a7945a1f7c0888cca8143257453c80a10382211c41883aa8143453c8519145014e03d409b864f07c244dc1409154812704d40bd829512ba29e46568134811324cc536408783c217141f5837106b6099c06984d1010e1e343c4851d0aa215bc31b87b10ece13ec3da8607079215cc0d594f10a7201f4217895d1246041423980892d5227bcc4181d10c8e024c1dc939f26c63efc0b3905a812708bc15584850436217443a4089845e02244a8850d10960aac44683b926c60562044d39f105a121443c83d910ea44bc44686b2810f078405e8087104a248c2fd82f2810f034c1b8835b07d6078405081ab044e02f428d812b2b3a13a4094811b008217141338297010e17ec07497ab2d1e34cc1478717047602246ce8e87015a08242c58b6b08f6115c013807511960aec160839b08c22544423884b2b82206444683cf01720562044c23b01d201cc69985c504ce1254049843d1d1a00bc044846101ae254409f803d108e212c28695c1103222341e78321063e0b2c444815908c6042410f8de082b31acc836410988c60aac57c94bb21e50226699844d119615b4044816f20b1022657c846308a1021e1b8835b053a0a5c06983eb03c202840d58227017a146c095959d0082171413384d10c1226ac5f9852d316204242c892e7010e2bf420c9255098a00bc310864503a21d3c0ac8a6501121c6c1f88407027208ec01e81c12b8221241e7885303da46aa044c5971622022411b816521d902262cb813f038221341458089162505666418c7119962f9c0ac8c8c82130fac0f086090142034c1b8835b03562fcc4d58297044e02f428d812b2b3a04a402085c504ce134422280a900e6232c1158af102120a2c38d83f1080e04e41808541079e1434155908a8517165c09f81c110962134446832116220e3c04491e4844f1fa43f18156821326ac8b78a650822617438d87df11220cea05ec0d306e20d6c1f581e1014206ac094812b00820cf4303860b079201f4491810508e61c5c09383f5017a1644973925b08362cac20c84a5278a5a940178531098902f64918717024e08ec4ae85c504ce134453480930dce35a421c824d048e) (q (ReplayFast.packedGroup 6 0xc9aa8f7680df0d8c39d806f02bb515caf1406f84a61ab4ad89885149a0dac08b81590b8a1e3435f82a12b2201bc0ae94f9135505760a880d30f1a000c9848a8d11d63c34090934a80df000c271806f1dca3d4a05ec0bd314608d478d400f82b2034c3c6800f0005056600183d707b23e6a0a8c1392c6d0506069878d00060124007cf0d1e16003c745412381a61e340018e8f1e76003c79c4121abc2000a08bc73b0e6a09f2084c003070a186430d8f0f1e0a62ec77d87c71cd9034e00280d30e761cd44c84105849a61c2069c0d30e92186430d80051d8e61c2069c73b28ae0012066c4c9022d02f6c518f4481730da433c40b3a6524fc2058c5c5006102a6033860a812701942c8408b9b3a313a043c6bf0d5a0a84c4280b2810b1afcc42894880fb166cb10816d1dc101be11a822f1e2d019e2e285b70061018e1a281fa809f017402b84aa804b2f646d78d7105a63952011d4a515c900862f28db08023322c90c871723b500160028365004100160118005004a00841b182952a762e22002c0050046233401280630042004404380b880470084012800506c6008c2fd814f0b1201f403287c1301e0cc405980ad04960d5ca4386e525020212011c021004a0014008c065029e02c2002c02106c6034c01280050a3a001c031801116e2008419685a30a42053c02780e90046213a027c0d300c60014012851d000e168c0d0802100221eac5bb808b10f6013c09791ad0611013e8b491df21a24854098823d07be6272008c02106c60084012800501a61eac28e8007002202f44ec401181a60094002851d000e00843d485210f56163c25c878900c61f0c56b85a302be05844da8a57122a5a942ef86431362164c2ac80e901520ac443d81f31a522c7c0339864800b0084012806306c61f9402780110c1209e46688021009e00940a7806301a60d8c3f280110c120064125824504f253e400296b080230044037407daa76324a008c02501a600841b187e50bf6013c28d85c5029e134452c94f92d62094c1258267083a11145f98a45033e04e40448839106620c442b88ab108e070406b80d9158a00448cb404f804200941b1953b009e3344027806f804200941b187e52a7617ec649404f804200940a780d300c60cc412583630fca146cc078a552a76013c30480b92d0e213c002c43d0c8218b41ae928116ee514c6a7866f0e2e15fc0029150809f009406980210fca17ec027980f053653cc3168021004a053c198824b00c60d8c3f285fb0ab20d7415f8227014e619a027c021004a0d8ca9d8bf2804b034c031804f0c1600940108607065e0194196806f034201f2037c4fd274201146b48590804b00841b18093004200941ae928513b201bc05e409380fa06840698063009e181c2ac860b004201f40a9802509fa0f9c1ae836313b2024c2c884b909fe1e2c9f780bd8e2e2db2049c62d092a089c38980a70125013e010807d01a60094031804f0342019405e835d16e102561218d54809f018c010802506ba013c21185d10bb20e0c1cf407d804a00841ae8936804b018c01080d3012a182c30380e902424ab4220928b2c36535cb58802503660d741b1812915b226bc06684bb00f903360ef80d300c606cc09480210662092c15092810dca1b84a29866f0fd21f7cc408e72812b025406980630042033405c80830f12068426e970f096d033604a806500c6034c15e81a1017b1e2429d40b986ba061a04ac02100c6108c1958aa308821e82031c1a9033a018c03280948163512419840638162034c2e085b70b7a018a058c1a9033a034c01080950b6e16f41ab88cd00ca4a1449b858d088201bc1b18bf280df094c34a806f06610256010835d01a616dc2d14087ad0e4f9cb2e4023a35a0052010c02306ce008c1af80d30046021c01080b9019a02f428f851b012a23c494292652896330463d8b6d126e2dc438a81530bf602c477b8c8317ce31c464d96ff1961033601080d3017a147c28d8023010e02e404a835f250a4994a258c7b16da1e5c0bc40bd80460d7c0698023010e008405c80950ae6182c3038589017a03bc39683c90b8a13449429475126e05e45b681a1034a5c3c3cb849309fa4afc3e89489256a24949a1945310520c943388b5326c20c4205ec12118f652241f384a8817314742a8856f0f6a15cc0208d24812b008c1af8094814f28b43ef8ae91a1e394c050c77f12f1025604a815301a6008c01089d7044e028428d851f15124c0449e82b10ab217ec0588711014e024a058d02b02ee4592050c095034a06840698023010e00842b9860b0c0e124c27e80ef255a34941f38073009e2db454482492d3253c4269409580460d7c01080d30046021c04a851f0a36147449b818701ce01f419489d70e2a2a2403982b104a2050204ac60b0c0e01f41af893680430084048c065022500860698023010e13443f2878d0042001c29185210116168c0d08091260224f40bc858f012a16ec94684ed0c9e0c8a04ac0d30046021c3f28021000e168c2918521012224f42ac93010116569443d80950ece1e949a18b6d03e634a438a806705ca32f204ac08701a61f9401080070116148401195a50b4606843c48523012224f42c784b90a0a4c040bc804f034a1e3426887af044a13b432781dd20a2117c867409185860b140488a888043034c3f28023010e) (ReplayFast.packedGroup 6 0x6de00182728363000c159408d800602320ccc00305dd063e001956a8303000c272417f80061b120bec0030e9905e63ef8049015212542e28005006251ac13d82271c3a35c4688834902aa0b4474d416d8f1207da054c5350b2101260248583015205b4598858302eb1f7c599417185a22b320b6c0a90ab205b45a88b17010a12c42a8860b164a1df42dc84a7160d05b605480850152182c3ef816d02e216dc59341718d9616543de85b9161210149c8876911ee1d94a2b945f0ee2081c5a5416d8fbe2c620aec373076505663f18af282a31dcc3bf8ac8829705540b8414186920d445ca402d804e00b420c894a827f1fa46d7413b8d1229bc1a18a6a826735bc1a28bd680d74b9c92d8515083601ac5cf412797e604cc0ef8c57024d04ce38a8bf30652315c4de4085810a617a091c7730efa2c8a090c7391491046624a8454822f1d842f040bd8ab602f2084c57f090d0416099989c81f31d8417040d38eb639ba05ec75f1dd502e61e983b480df1b4c485400f8ebe3ba2001c06f023202e40fe8003099a003a05cc0b903f9003e0078a2c8173003c30d86190d1601bc05e8fb280df01bc00783a680fb03bc1f98b7280df01bc2fd81fd0d5a01f4a3c8005001e186c30c868b000657347d584c901171f8c58a407d801e1f7c30d86190d16000c516866f028101be045807d03fa003c30c86ad0c361cd403798a906be1f4405c80bd8fbe19ba05cc895001e000c7d18ea5084202ce3ef85e481171ab439a808b0fa207f400787490c32187c03794ab05fe02cc78f87df080502ce1b1806e81271f7c4f18a2d071a179203ec07d0d5a1cd43e8808b86be01ba03ec1cd00f9021e0958030810b1f7c3f18b4c80fb022c03e81a90c1501f6043807d001e1d2430c861f00de52ac17f8093010a57345bd8e330fd22ae2049c00f3161021e043808b912a0122043c74900de0a34149836905fa0d6a037c00f0c32186c34586788093182c2d98590801f02e400780490c0201ba024c09300060e145e28049007e02e419980570036034c35e808b055e262c4c189810916107c7ce4061868e1d02024c087001e04140a680bd01da0fcc03980b30d5a03e43eb80d30e761d2439a80610f5e091c126819905f23c7c13b8049150d03e60078087020a17fc07686bd033a063c0cc986d057a03e2082c2a5017b003c04380ed017a0fcc4d840bd801e052c04380ed135e4ed2043c0b9001e1cec39a80bd021202e404980b3017a000c1c28bc5001e1cec39a87af020a021c577408b8a3a022a084c0eb0f5d024e04980b8817b003c1b7812081731cec39a87b106ca003a059c00f022e053400380b30c0205f2059c117000e024c356967d01a635e4045c6ad2cfa000c1c28bc5001e034c2fb8c6f0115024e00780d30bfa1de2024cf551e7a0aac75e400f801e18a41b1800f80920dc41938049001e1eac05e95b901661ab40498003070a2f1422980e907e61f5c05c952d2fba497c2af89b08173003c3d580bd2b22585402486ad0fae034c30d861d0b8a14745fb836b086e02e408440bd801e02f42fd80490d5a1cd43e880d31af1041639d86190c361cd408287ae82431eac33c40b38d7e1ab41508003070a18647bd8f551f663ca4c3d826e8127012435687350fa2003c39d80bd07e6024c3d7812102461284bee925f0165048e090800f0e6a024c35680bd00921f4435e87470bea153c0594121801e1cd405e86ad00921f442fd8592817b19e4049c0492552003a045c6bd0e8e153c6ce8b1b1f5d0126634800f01261ab4b3e80490116001cc0e8aaf025d01260498f55001e001c7878c650006186c30e8bf71f2a0f3c01e804901a61eac7b2813f18c102e602481391519022e00785c50126186c30e800717ee034c00186bd0e8e1ab4b3e808b0bea153c05c87ab017a3c3c7b28f951eaa0824024803d079e3c8205ec61b1b3a19ac0f2849516364e3457c40b98d7a1d1c2a780030166125458d8faf1f6a1334ae440b39b3a319a045c0930d5a59f40078003070a1afc3a48bc50cf2314cc42824d1d8e022ca7982b48117000c1c28bc5262a022a003c51d000d024e00780b901661cec39a87af016618a4037800f01662744ae28121027602f404980d30c3618742e2851d0bde2fdc63788050246341458d413b8c32186c0824093812604ec059874905fa019400183850d7a1ab41ad8293062d024e09d8251001e0fdc00183850d7a1d1c29385ef12b2155c049413b816602f4090806f0166274400780d30d7a1d1c30d861d0b8a14742f78bf70aae31bc4028b1b02473c4c7b3813b158d02ce00780b3017317ec03740b3801e1eac05c406f81a61de2007c2a500de003c001838501662f14ae780d3024502ce00780b300ca054423c961282a30c9c032835d01a6262c09188950712266c079816c828313247d540b386c602ca091c0030c325ebc587412180923c2c06d8efe8167575400780d30f1a000c1c28b0f0242622438d8f9b2c0e3bba007c73b0e6a1ec4007806f8e76186430d873501661eb2007c73b0e6a1ec49da85c500de1ab408b8ab50c1a182c00781590282000c1c286bd089e0544069873b0c3618742c885af0a925bc41b58ac702ba1e34007815900065644091822d1e4e581c771406f80de4ed2042cf7714263e02037c73b02ba01bc041811706c602120b6c0d30f1a))) (q (ReplayFast.packedGroup 6 0x15c02cca390fce28c202bc1fd00ae056452089e70ace028202bc01d003607f40b18015049a123c2b087e705a20c0c29f8a2a809f06744db817900b2017405b401580b2015c02d805d023a061c027801503fa001410a93cb136d061e2e2811d03fa015c00e801b00ba06a40b1803102f218b425c85fb24ba129208ec18704ae04742fc85ff04960d843ea411d84ae061c0fe805d023a00140ce8a7328f1095e4db818703fa011402085c50bf2180427e8030830f07f4002818706aa07f401f80410366019c4db418783fa24dc0c384412c35095602c8045008201742de89b505c509363f389ec8497015c02e8a730dc61292112c6d3044908b62e287e70fda26dc0328a6083fb07f44cc8065073907f63ef899e82fb2ba46f540478496011cbff8149290a528c3c586ff2e9e52141fb92fd048e011cbff814900e61e94116965b092e0064930956d086a104c20b817d11f5011ea4283f725fa091c3c586ff2e9e011ca518073000e1eacb2d80ef092e41d41b8404789d212f439b948525fa1e2c37f974f274607f423e9465008e1ac452e81d50c8a5c6a0fed3a30e861cdca42971b1d9e102c36f81fc849752141fb92fd048e1e2c37f974f0a3e2b442594243800a04d20bec215194e05f2116c3c128c508a63b19770844b12c420094148443001455b40258fda1f9c012414b8ad6052a10fc6d71941082e0b49356822b1c8c08a4209aac252ea0b9c07902e60bd2102c0cb13862bea101c3f51195002e09c816500150806235941683fb1bfc97e817f25f6321a0fdc20f042e4bf473b41f78af6516a0f5c2e91a3907960f2851d039d079628e85b702f107663c181d883c32b2c5a88b25160e28fc5a441df898e14420eec3f70dfa01ca0ecc6f7042e4b8a061c2b101850126024860c839f0084303419981ea133408a418980421812011c023126505e602093b082eb158c20089c904ae5b3a0b8ceaf0ece190cacf97590332297a0b6c1590a3a38720acce0b14b618fa0abd2cd144d0506942948f14f904fe25c8f0925cd04ee16e8004826b04d454b813b026a301454b413b8fda019454e413595262a82099c1410265048e0918b270eee2d3a063c0c7067504862dc8552818f1f7c3f48c48818704ec45b40958bde0082049d59508fe1bfc5fb40878042149c292851d0ab2021c54480b10f8a024c3ef8f18810f008429385250a3a02c42ac8087050605d2043c08701271f7c0b84087867a33b43e282b1027501ae09f8db08093030c1b84021809200842c2806b166601942bc406b8042161402480c70b1200141ac82dd128a025410187e31b3601ac6198cf7026a2002024c0870042048406385890ab2022c0ac853d009216dc305809302da1f8c04581590a7a01242db86cd080212c40a88ac9156e0b442538763014a4fd424c826904ba055c4ef86dd0ed62d1cb3c92fd290a13f409488ca82db1f8c56f40938d9a0d64be6840d0126096c3f181578f7a2b245a086110ebe2a9a049cadb01262b7a090c087018e1092043c00500420d640108589010e04840a384b1000a0194be687e31a3e2e8466f8da7068a26b20a3c065315d04866c880650311021e002802106b2021c01085890ab2019c002860b09125014200947906aa5f343638121118614a4b688153126d0486213842b071a026c53e40878042031c2ac800506b2048437687e3010d04866138bb919e225f46a040c780ca0082054cc7106b22e52053c25903b1024e3aa8401071a19cc38493770b2a60f2043cd3d02962eda035cbc106b232c2024cb2315822c2c16a8ad4804301242f88559014e02a40108b310b0601ac0428b51160e2bd458b8489010e2c9451e96c909122bd45838ae1010e2c9451e83e727421be43dd89f5153e09740d092e712861ac41a580c71685021e565877f07fa1be425794470b52258c4b088c7119e2384513846516860eb4a0d8b4880d7008405480a7166201242f8808509361f0c7408ae1159604843da86370cce38540a9806b16921e1c19a817d03424e72035d7e5153d008605480a70092171401880050042160c24f849d1cae05b41ff40218092171401881cf028e02a42f885910042055c57483fd0912156401881570042001433087e302f201ac01692e7010e1ac420d96751ce219bc049937f26ed073e00285c5006202a40248499093605b42c884b90cc2534c0bcc1530676055c3f18d0f1cee35bcc2892d482e32c9c58c8acd2ea62b8a054c171010a02a40b8855928d605d636587df15760eec57141718fbe1fa405481471c3a34446b883490212253493b983b1891051ea2e80048153029c2e280a90b0600c40ba40a98fbe02c42ac8b19164e2bdc0428ae3095e1d6c3dc8171159a1e140548abb0eca516c4a985dd289e2d145a587670cfe073a054c32728be1ed45a5866706362a82053c0a70a6a01242f884890ab202a45a88591162e125424f849d0dda2c1c20285a725be23dc3fe88cf12ca11943f183a5169a26c431a811ba88e2c92054c0a7009217c424480a9092a127c24e8147010a51744d885730f6a15bc19a866702361f7c5668aa1169621cc4444147810a14d458d89b10f6a199c3ef8b1916124e4437786cb11ee1da4484833d30061c72053c0490ab205e405484950b8a0014018946b02ae14d411380a68007000c0a341d1800608120e5c0032e39) (q (ReplayFast.packedGroup 6 0x12c42b19725022204f4267842701aa0ba41f0899d10064cb4b15809d00f65c4a04cc287051e095c166801f0c46079c31280990a52247cb8f87610c221ef425888a7013e158c25884010ec218443de899d13fe2d440fb895512a6231c46d84272e4a04f426783df0b9e03543c782fb017d027e14782cd0ec218443de84b1114e095c00f80990a525c7c48f85630802188c3338535013e4be43248b4b01f22c9ca4286af161212ec22e8b4f0f1e089207cc56309ae1c14112409f851e0264294971f04ba04d204cd2770a52364457b86990d4e02f200fc0990d4e027c294801f1b222bdc05ec4b10ace5dda00fc09f01321a9c34d828f059a003c13382570ec20a1c29486110f7a12c41c68563017a27e49f5825f1a3a5c7c453824d121a135c3c788c911be109c09e80d5003e0c3204fc28f120a2f449f5828681330264258828681330264147890517a24fac58c9819113e1a6204cc28f24ee1a6457b828f24ee1a6412b86110f7a100436992f916320e342b193eb121a2324b9d400f84ae0a3c3108f49001e283c5d18d230daa07a419f825b0cea027c9d9948d047a043c04c409f867e0b340f486d50962199c3b0886510ce240443e85dd12aa18bc1758771099a0c4c3c894511b5e4c646d8409984b60cfc0f486d5100e204c04c827f134a218a04cc111013e0cfc03c84090519003e3108f490962095c14787610f7a1004369838d0ac6092c2e2821f03d24a1c319825f1a3a003c486809907c2232446f8427027a056c4ce810b00aa03e447784d70f1e0c320adc23d047e2834571410b8c66243446f810b0ec204f436984010ac60e344648427096207a400783e104be27e403c92870c6220f438c82a704b6056a10fc6211e92158c1c686d30802095c147876113720a0c3fc8bdb0f92087c08882908507095c339806517b1092e3b0824b0da607a414180bd25a21202141c1e90da6241c05e8e6884970a0c5dc8bcb0496175450d429192aa254c9b788c711b64fac2168921027a079c03c83df01aa4d2212bc257051e1d8430887bd08020a1c258838d0ac627f4384924f0c96241448685292da2044403c810b0522135426b8377114e0b34167899d0fe90a46147828713fa1c242b187610802088c06a8491249e241429496d102221234148962b101e23f42d64291850e0a3c0888291067e2b8a148c2870ac612c4147924f0222192c14889050f7a0a4c3b08611070e1e4c4534293859a2b8a148c7bd096227f438485630c961d84200822301aa12441ee924f120a14a4b68890d11be04f408882910a2e23b449687ee85230e3436489070fd2629cb1580f91026135c2df428f800a2aea09ec4b10ac60e3409e84ce851b12c412d82cd0672226c44e936f0ffa494c266854285171f9c0ac4287800a2c62142c1cd004102562f98094850715742b1815885030284002427d8b6e073a13dc51d031109e665d826904e70194176426984d209beabd800484d301941ab8b4f24ca09963f6836c84c71fb45a74261800a2bca12bc00515ed09561ac8004849b1d7c9e684ce8497286c2e88224803f007c47341fd83fa3642116c7670f0e502c75593732d3a518c19696c9155907f63ef87e31b1e01946c640a59c020294032894482a31fac0ac40a58fbe37fa023c24d03fa011c045851d084a02940a887e304962334116840c849715642c28979165d08b656f825b2b065004af28ab71d5225d45a040478b6a011a0fec08b0a3a07f456f822d0c5a2cbc258824b049b1474042424b8f7e2d1c30985892af6503c5a79401119a2adc3a7877b16822d9454082cd153508b628e81fd15be1efc5a386eb0c26022c57986cd045a092c2ac8563280223345978b4116ca2a042d784b90a9e493c12d83fb2e05092e045851d0a0e092c55b8763059a2d1c5a7877b0dd6184c1268b2f2a561614582940107fa12345a08b65044509363df84b1080224a4460982716824b74540424bab063b4cbe68559165e2d045b2876c845b14745a687df169d07f60fe87e3169507f604587e9060a184c3ba81fd0c5a0b543df87550fc62b2c2c4957b166650044668abb09622d1454282cd2d823b720fec6eb0c26022c3f4830505aa141c3f18af715961b340fe8b331da616bc25c85852572153c55d88f1119a054c1fd82cd067a2cdc54241fd8d9a1bac3ba86130f7e1d54258856308025e245a297cd0ed62aeca4482cd2fa62a12045cb190a3a022a023c3c1008d07760028d78823b052408e4015802a077204ac0150129062600a8188839f00540e7413f802a04fa043c015010d008600a8020805b0054016407d802a01f20e3c01509c106a600a8334833b00541a74187802a0a0a0bcc015038d058e00a8b56818b0054062411d802a28ca075c0150d0102de00a80ea814300547844073802a1302038c0152ce9017600a8d5880b700545b94059802a34aa02bc0151a49013e00a930c808b00545814041802a2a2201fc01514c500be00a802e803b0054039401b9362005600d804103fa00fc0228015003a11fc00d85c500e1007600d801d008308b400b401d80ce07f200dc04f039a013c2db8041008a4c9400a801d003600fc0d989d70c1216140b1404f809e0054022801d003600fc0208d8b04aa058c0d9859500ae28443f38a1680af07f402b805b02aa016202bc05700b728043f389f080af) (ReplayFast.packedGroup 6 0x4c24426817181c225da08ec3791e9a10ec08e40ab845e02aa077c04f1e8e065478180d701f239fc02983d31ede0de4a7a8f4d08763df42e9811d1e6203bc036411daa32196c0ed93b902fd01b630b861302e101a60278f47032a3c0c06b80f90c2e184c034806d045604747bf82031e6202ac1e98f6f06f253d47be85d30382211c42c817184360aac07f411d8456035c07c86170c220f840558f31048a09047ad8f1d02e2246c45c8853109607bc09d81b88157035c07c80ab01ff06ac75840ef90be0702055c03b0c2e184c155821b10b21fda02fc07f0fe1013e0278057832a3c0a027c04f00be3d6c02b80e101563dd408e8b8d045609247738f1d2ae253ac0fc40ab809e03840da805f01f217ac0778f79098e03fc20e843d1d2a034405540ff809e017c7ad805701c206d42f580ef1ef2131c069850701f2185430986070f3208047b783d30a3223b447288ff116a05c41d88f7f08ae09d2077c5071eb610e401095311efe1ed42874057809e017c7ad83ed00ae3dd42f580fe80af03bc0a4811d00ae010c11582491efe3cc410f8f1c80bf093c02f40ff809e13440da80ff02860f847bf812900ad050e28380f9001a077c0108f7881ff141c0c784d101f223b447288e910ae23fc45a884b02e23dfc07f804d038503fe0c781b5009e185430980ff0766012c0688f6f03f23a541bc898f1e3903860bb816502f63a5477392ad1ef1013e1b18f5b032a3c0c02780e109a2050c0c7c17702ca05ec74a8ee71ef2039c18e41439e063dc47ba85e907ba036407fcf751e0603e499a8f7900420034474884b144503860ca8f031ee2013c7ba85e901b203e430b861503563ac401b814301e603fc773816500fe03820a1c1ab1d6200dc0ca8f031ee2013c7ba85e907ba03641b18f5b01f2050c42580310375050e07c8e7f0286201c7bf823704623c740db8f308263185c30a812d01e603863f888470375013e0ca8f0306c63d6c7b88e7f02920fbc0708f7f04a22dfc0278eb101ce3a54098812d031e14ba098c61509a213bc2798f7d1ede29ecaaf84ea81c3052406c80f90c2e185411f83df044a3c74124801d01c2039c7588e95006e18c403b81310fe203cc0964225847e04c45c68ee703f253ac4d9421f8c26184408d813103a622f202fc3ed01de017a107c3d902b507e630b861105ce07ba0b8c6130c221e6c11f83e10cf9056e30a8611072d055e7ad863b1efd04f606c83ae82730fcca82413189e63dbc01e80f902360f54a63411b8c2a184c26884f31ede0f541d941178c2a18441c9839514ee0f3420e8f710c0241d207cc0f902723c0a07cc131032a3b32069c36d19a501ceb1687290e421c9439596f6808b045c0428117083a034c5a88b190f7215ec3ad80451af216cc11181cd164e2b8c04384af2c9201cc30385072de62b343c282d1125201845a28a850ece07e2022c0d31666107408b8591027a056c58c8b5107fa1bbc6bc81cd008a23dcbb49249164e16543484045963215ec1fe841d118e233c5138b4503ee2d2c0228b1b247e2c9a069c11702b60ff4377813d083a034c07c85910fbe083c59888f70b4e055c4678465168635e40e681f716920eb4592821f1e5503e63ef817101a6045c0ad813d083a046ca238b250b7a088c250859301f2168491b42238b7a0734103c047039d046e2ac857104ee03e42d986070a3a046a0b8c0d3022e056c09e841d12c6257c463891711e61f7c10782070b7a05c42ac85712f5603e40d093a082e312e43c487c30d9a289c40b8b43070a087c5488171074a199c33f89311691087e28e87e701f1083e6ce92df1661081e4b187bb022e056c1fe86cd083a35e43ef8b2515c21df42d48207026a2d248e081f71685034e08b87df162d01163b386130f121474a3593730f622aec3438acd059601143c181cf0b2a16bc0698b3283ef3aac33f8327045907a62db81cd039d045e0f4806502b604f40fb8b4f05da2c54107857716822d3c1c68157165e15dc5a087d50b8e23c437285af1502048c59184af022e2b7a0abc56302ae4b7a107cb4f0ab216145978b15250a4b7c0ab8b4083ef07a40ad813d0fc60ff437786cd250a2d1458c87530ce6088c2ac87d32f8a23340fb831883d3087c3b5821502b60ff437786cd03d20d5c107831883d3087c3b5821500ca056c1fe86ef067a0d5c0f4421f80ca056c377813d0d9a107410f85590f9a092c0f38585012a08945978b15169e169c96f8f9f11ee3a441ab8adf04b62a020dec7c5037a03e2125c0650fc61092112cc972c06008210fc33d00ca056c1fe86ef06ae0d54a0081e9060a0ff437786cd041f1f8c0fbc7bf150a2aec5a2825b0c225c0c76e41e995be2a041108b410f7e096c33682b90269079e032836d04ca06f20adc1e7021f2c1c087815a83cf1f7c584413d891a2c243ef848d160e04f40adc065160904f6246810f8fc62c22085c20f0a2503e61b68b3a817f14dc0b48b28817b131c0c28100813f2c9c04f80650fbe2c9204fc7e3164502762ff8020803f3314a008cce801f003c00f409980ca35c2007c005050e003c29a8abb0d9202645a88a19132604d204cc099167a0194131409990122d3c13c95f3150901ee29492772a1a02f2007c00f003f0014571400f851e2f4404c88d91186095c00f8625051e079c31182cd001e099c3b08401050e)))) (q (q (ReplayFast.packedGroup 6 0xf740008ecd01b217a401b8f7d09b200a201bc50700123dac0008ecd006e3a5401484d109b63dbc01e84c72d9211147bc403d80023b3407a81b52b463de401080168053000476681b52b7a24cc7bc8029107500de0bb80011d9a03d401c80f90c2e18540dd884710621fc4499807700163ac2014c50701f223bc010800c801700247b580011d9a134426d964d1edd0026004800b041e3dd2005c0090c2a18440058f7107e600dc781860100520e4420e90748053002c7b883f3006e3c0c0a680ed003a08ac1ed83cf00523dfc7b7885b038e5aa4429803b9eb607e478e403780163dc40008ecd01ea002430a8611006e17142fd8f79099a4ac40268392806f002c7b883f3006e3d6c0a7807d0a663d1c3d587171efd00de0058f7101c200240008ecd0c2a184401b8f79099a0e4c4d18213115a0f6c7b7830709a23dfc94e8f30806f1854308800900763a5401b841d07220f3c7b7800b1ee2000476680f530b22124a0c82f11d6100de068800b1ee2000476680f5006e0f3c7b78da11d625064051403b80163dc41f9952e806f03840008ecd007203e463080371e8e08fca988f7e806f03840008ecd00722c82005c0090c2a18441eb8a770722133420e84211ef23a540058f5b00563c0c2f680d90c2a184400483d70722108474a841d00023b3401c85411e8e256c77381652b26598418a8aa880171854308800907ae0e442108e9514ee13347bc841d00163c0c015c0e50bfa5f3c2c9858d00ca10c4281400b829e1854308800907ae0e442108e9500163dfc1fb8253003a039c38d8f468017036430a861100120f5c1c884211d2a0004766803901f2184c005878d102208ac11982391e6255dc78e400b883a000476680f5007203e430b86152d623ac400580ad29e601d477387f302ca212440d8a1c8017000476680e72d3e3d1c2e2823d02090026455884900123c0c005804d07ae05c47b840198c2a184c01d400b91660024781800b1eea22ac42488a9106222d40008ecd007203e430b86150c2603d43f8893309a200ac02a801900263ac47a380771d2a039c01b8f5b00fa016c7b883e91ede00ee22d83b0806f08dc1188f1d10823cc2015c0091e0622cc41788b110ae000476680f90096035c06880d91e8e3a547b880e100fa26fc0cc8f5b05ba3de40fc8441015e3c7200cc1a51dce05944bb4013847608f40ab400b80123c0c459882f00023b3407c80f5019a132409d8d388013004c00484c91ee9002645480011d9a00e430b86150012037c0728eb11d2a01dc07a87f0801300247b8814d1162218401488a9116a000476680191ede040c0058f7c803322cc45880011d9a00e407c86130c220fa4092822b00aa033c06d8eb11e8e2dfc021805b04923dfc7988f5b03a63c72004c14d1162218401488a9116a23fc0008ecd0c26184407683f30c020074299826d04561e34268867d00123dfc7b781c711960062014c0011d9a184c1ec83d707b60f3c7ba8f711efe3dbc0a680ed0406071c00cd6a91e623d6c5738f1c802722cc41780011d9a040409d8ae48017000476680390c2e18540c8819b1dce3ac407e805e8003002c0c58ee7028a00047b586170c2a03dc0c98eb1006e01fc3f887f31152206c1078f75022e13347bc85fd002609b409c83e91ee2025c7b7401380023dac30a800b03163b9c07b81931d6200dc30b807f0fe222a41078f75002622fc30984d109e600247b7400b80ae002c2ec8f028017006477381a3033e3ac40008f6b00163dd41ec8f0301f213240ad88ab1092239c57d851101c213440c48016803300047b5800b1eea0f6478184c902b6549ca9e400b9e0603e40a4800b121e3b9c0b280191efa06b47588037019601fc09840198292002c4878ee71e06059409680f3005200ac0008f6b01f200647b783c307d2115c1028eb109ee03047b8801d07ae03641158a8d00762b64798401981f218543098611079e04542668f7902723dc409e84592c6a211a005cf0300023dac30984d109de13cc7be8f6f079e0574451881d00163b9c07f80cb0895002e0008f6b079e184c0ae88a31e0603e40cf86271d6100060d080571dce00647b880011eea0f742e7803d1ede002c0c98eb108be464c352400b9dce00647b88f030356002c758403d80323dc40008f750b9e16541ee804f1e8e036c07c8615277a116426a88b504122394758800d03260622000c1a11dce065478183ef0292013c7a380191ee2036c07c8165007a000403f80791d623a5452c822b26160f442b48f6e807b03dc0ca8f0302ca0fbc0a480191ee203e430b861500d23ac40d68f7d027a211c3f8803d00763dbc79883c30ad2030453a406980323dc40058057835e3df200cc05700d23dd40a483ed0032171429580691eea13bc2ec8f7c803302ac7b7803d009e3d1c06b80691eea052407c80e10376211c45a88592a963df400c812d121e04c40158ee7153201e474a40198292185430984d102360ecc1db8f7f00a6118c0368eb11e62091c00c40ab80d23dd40a484f3138d01a60558f7f07c2013c7a3823d00d2065478180d707da03e40bf8f6f06f253d47be85d301de1344094801d01d2038c74a8eb10a1223ac0a140ef81f213dc75880e1104502ae0ca8f03009e3d1c73f80ef01563cc408e8f6f02fe08ec11a8f5b1e3a07544f78659036105fe01e80d701f2) (q (ReplayFast.packedGroup 6 0x9403281dd00fb1e24a2b8015132900960e681b503e21f94089957b2b060d642ac82ed004a2cd46d28d5f1cb62f2a03dc08f291d01e600280d301220ab203bc0d303e201941564075800a016a011c023027622b2008c8f903060042036c17d0fbe290a02bd25b14d2015a035c065044635e2001c4f32b361ea40014069816601aa02fd78316a1016e55d87e30442019455c87df1575015e0228af480ab560c00240538f7e1b02027c15500f500d63518034809b17ec04e404b8f7a2a9a021c78d044d00f63dd81be80770604234403986a6058a01bc1cd022500ae17682d8805307340f381cd1af1009e3fc87e70699007600e8e630fbe398200ec7e70fd639ea00cc7eb0fda1f9c04c8d7280270b54567400b945a5f62004c37d1585001e003945c80071e8c0014001803a004c7ba801900023b3407a800b00123dac01c86170c2a183c41987f3004e01d47a58e94804f004c7ba80011d9a002c41380bd013a3de200ec0011d9a03d40098f750032183c41980091ed6002c309801d08ae02e47b7802923963a5200ec6150c2e000476680f500721fcc41380131eea00247b5800b07da0b7c74a80bd00ee3de475884390945004e009800b006e3c0c070801d1d2a03440158f6f00023b3407c85c50bea06ec7be884709be167a009c00b004e004c6d98eb0806f009c0098eb100563dbc00e8e9500123dac00580011d9a03e4a8b818d08723b9c0cd8f7902e63df2013c00b00263ac40158f6f00023b3430a861308ae11c47be84df076e22fc41d89328027185430b80011d9a03d401c801d1d2a01dc3f9883310361fc40158f6f001603e401389332c6627cc26883a91342084479893c51e3a004c11b8f4700fa3d6a013c0011d9a03d401c801d004e3a52015c01d1d2a000476680f500123dac01c86170c2a0de401496b509a200ac7588077264100ae01b80091ed60de400e8e9500165a5c7be80292d6a134449f8f7929b610740154037803a3a54005802901a233ac781402b830a000476680f91266313441980fb265a3c0cb7c818d1dcd00a60008ecd01ea002c01c845708de3ac4013c0c900ee00f200ec0091ed6002c54c8027001600247a58f6a8033134400580091ed6000476684d909b63df41008f6e801b1e1c3c5852e80173dc400e8f0301b2002c7ba80091ed6000476680f90c2a00ac74a800d1efa175c07a81770376211c424884d116a20c442988d5051257d47b784d10031003600681a7005100ae7b8801d1e0600a40048f6b001a037418e8f790bc6002c7ba817b00023b3407a80d901f236144238849109a20c442988d52bea13440258f6f00330de4a0b96c908ae10749b5975d00a63dfca7d863b00750036014801d1e063dc40008ecd1d6203d400680771d2a00ac7bc817b003100ae0058f751ee200247b580011d9a111418e96c91ede010c26f84d11efa17bc93e401980023b3407a801d1e063ac47b880091ed6002c7ba83ef01f239fc6c28847109222d441888272bea26fc26882dd00323dbca0b802b00a216e4281401987a20062015d4171fc65b24a78924729c6014423b88f5088e4bec0e840299ee200047668ee701fa00a4758807f001900a600e8f0300023b347738f7101b200247b5802900ea01e474a80dd005600dc2ac85e3041613440258f6f2c9a505c7be976d0c1202fa025cf71003a3c0c07c8d85108e22d430a861307a201341d84037801200dc7b5402b8012012c7b54029803a3c0c0008ecd01fa00247b5803901f2185c30a87f3109200a474a80dd010200ac025c169006f4d7c7bc402b803a3c0c0008ecd1ee203645f0402982ce4ada00ec0091ed6002c7ba83ef1ee20004766803901f2185c30a814d006e3b9c07e802b1d2a035403c87f30fe2203c0258eb101be0074115880307a200a4b7c404b80023b3407e800c805700247b5800b1eea00ac7bc83ef01d600dc7738055174a5e3cb3f942d0aee1b842aa8d97009617dc027405580123dac0058f7500563de41f780eb006e3b9c0a684470096013c2fb826d0a662c343eb812e809f05bc7b880011d9a03e47be85371266610441d8eb11142130c026c45729dd012e0a680091ed60fbc0008ecd09a209b429785f71efa137c7b7837929e2491cb4883be80571114015403780123dac0058f7507de0004766803709a209b42fb8f7d09be3dbca0b818d00a100de0008ecd01ea00e430b8615126620cc41b87f30096013474a8077006d01360048f6b00163dd41f78f7100023b3401c80f901d606341158eb1019e4c22025c0091ed600047668f7100163dd40218f6f2d9210741bc893310664cb441c88570c2e184402983df1efe02dca7d8f471e3a07b4397826706ea3a52021c6150c2607fa01bc18d1d6100a620e96c91edd002e0148f0300163dc2006c0cf00123dac0008ecd007203e430b86150fe600f4419845708b6047c7b784d1282d002e0048f6b00023b3401c80f5006e3df400684d109b6002c7b78eb1282e033c22b803d00fe0644773403d8c2e18549f0400d806e3df40008ecd01ea0f740048f6b0072185c30a8933106620ec3f988ef00ea00342ed8f7929ee3a5403b80791d62069c773400d81f200340ef85f31ef100de0008ecd01ea0f740048f6b0c2a184c26c85cf126604dc10e88371ede5b2446a841d26363ac43cc87951eb643dc7bf40299ee2) (ReplayFast.packedGroup 6 0x1a600f8e1e80cb007c7304063803e39a202ec01f1ab9015e00f8e2a80ab007c71f404f803e39ea026c01f17b5012e00f835a808b007c6674043803e2f2201dc01f168500ce3e184bf15ad00be00f8b16805b254c10c402b803e1642011c4af00231d7c029400d812a0734006800b010e003e0078b50801b007c01087df009a021458b827b0a4a2c9400687ab0f520c9c3d1801b1afa16942d48b31160e1f0c20a80c12cb6120c37f8380801b1df425787bb06e20cf4565813515c260ec46982d111322d2475594951685002e008802b010a003401187df0dda004401587070fca00c43168e531a1e1dfc0058567096235bc0aa84a71bce519c6238e7725aa5f940fd889b0e2e5c62006c0110056021403486cd00461f7c38387e5006200347298033080235bc0aa8073188d008e008802b0fca0734008802b0fca008c03380848047004401580851cfa1c1c3f280311a22073c006816d1caa35c416883490212013c4a64013867a0f1a006c025005e00b49d085af0c5a12e40e7851b0a3e004c026884f24e2497c65c84a5008e0a5438b8b3f12da00341404013805e16bc0e7851f0a3600b49d0862d0b8a18242a680132d62256cb2e8083015a26ac01d84d1000a0114536804300450116025896d287e00342e6404381122914418810d2df900ee2d78206802716bc0e7802d274218b401d8043008a022c55f801315e5010e02a803b0085012ebc780c50d15010e01685af0c1216140e7851f0a364e84316800500da01a4063804300820d4c64980f10029010e021800b009604cc15c80a680ab0694017403b805e05840af85af0c1216140e7802d27421f0c0428005034a085413882d7007500be2d784b90aae18b495c802500422e9428d86b90d620134c15802d27421f0c2e284d103665ac402a8057005e001410a805d284e345a017c5af2572161425c982b0c5a00ba02bca6d1eba23e40cb8a4480ab02340d9402d844600b44b79271031616bc09584b9000a028427a81ce805b06842c2862d097260ac016802f808a015c3ef8af6805b16bc016812b25ce106c01786b1009a18b40028055027e01c43c584f509f20dec345802107f25b9c0bc80bb049e07d202ac789027d012e008802b00950046008804280972f643ef8bd6806f0c9c01ac0350fc9007e01580118fc6003e00780650849003e007841d0056019400f8037006a0154026802104aa00141aa97cd28f21aac018851b00225adca258a7f16da514c339968080230dc4a8d81272cba004201bc1cd006b296c00fc7ed0055003e0a3800f0f8a00d4bf58589003e50047098111168900d600780352f9a024201ac26f1689003e01a8d23006e355402597eb001d012e01587ed1abd00de0258ae2806b051c01a80372af6003a01ac03504d2012c5424035881e161cbce87bf00561d4c30880650096016c1668edd006a24140a98555161a12b409188a680975e740024037aaf600145994035859a3b7412d833f2f8500ae01a957b000a00d4015806524ca06f2015c037006a0194abd8221067a0d5c0258b1515022b7c5978b4f0ec612c412d802b01a6503c3b58b410c2201aa015c02b009709bc01a4037806a0194abd82210dc64e249e58587081e0cf41ab87370ed6499c0a9800506322a045a0825b059a0ce444d936f10ce494caba82f6806b019401a8adf006e00d40328d3d1a3e15f402a85851aa212c42008005039a0b74be680210152358c283875f071a237446b403780ca00d41768d70806b019401a8037009601540378063167101be032858504aa2f02031c063006e01945ec82550095018e2e28272809700dc01a806515022cbc03188cc806f00d40328037165e012c76981f08097019401b8b150096099c110806f168218cc48292771d5101be0328037006a2cbca0080638b0a06f201bc037000a015401a806500c602942c282ed1c39018ea3c86b100ca012c02a803500c639242c282ed1ce5018e032855901360d1412d87fb12e649dc031933b19ed018e1c6855900ca161459c82ed1a22124448e842902a6231497388db248a38f2025c03500ca2bcc6cd813b04423b4c1768dae806f5f34002403580ca14d401a97cd2802163401b826100ca5f3411094010ab24a1419e804b162a2d3c0e68021008e14f404f404b84b61dac36e86990296018c44d870d1d2500de01a97cd250a01941ab8005150100d629a8065009600d401b815500de08541ac83552b0649bc0a08ba114a2141c142406f809600d401b80650222088201bc4b10f7e01945798b4115022d3c308875f06ae0d643728221059a05d447b88c10fb2247a01ac04b096200dc032825b006a2d045a786110ebe01ae4688ac8806b012c2b3815504b612c401b806502d6369c3af803519be23446d7404b80ca2c540fe804b176e052c38580628097019412a8b14806f01940358037162a0d141a0804b176d01ae5a08345068229f4025c359044100de03286110ebe00dc12d86d5068a2d3c0258ac8806f019401b822106b22a045d0806f2e3d00de19e853500ca0d045798a81169e07ac37288cd0b2a16943a2804d013e07340238188805701940eb402586c206540e681c50392009403580370fca16f4bce807b08461fb40f882ed17b20b1c6d7802b12fa312201bc03700d700941b081c5039201f4002806a804b0d840e681c50392))) (q (ReplayFast.packedGroup 5 0x646af40118fce004200aceab00fd004e3f3804280231f7c02e400f8052073428180050392003c0a68361002a2dba007c1cd004a00d4007801e801b0034050400f864e0012006c7eb0fce0112001c09f010a01dc000c1cd000600040378053001e2264375800d00722d2a007c00100062b34037805310de22640068353007233b45a582b7026a085c970400d8006029402d400380021344037877d010a0274069800f0fbe01c40e685b9026a073c2928527005e01040c384af00b600343d48763065a006c3d1803d00b2596c060806d264e1adc00183bd03661bfc04981ca801b00340098370801f0214000806f001e016c3ef82cd09a21efc038810f288e2584008806d0a8e00ec004802e802308a4017400f826a0004042809d01a613440e680390fbe026a006c6110c2600ec755806c801318440114001800210940008a85014601dc566806f04b6003c0e680871632014c016805f11325d9448e840f2dd5000603b8001010a1f7c0378073021e096c0388009013200bc0378071288e2584470825b001216a43be84af001a0eb4036941b0022022a004ce6725ad00063ef800100de01cc12d86ed012a16e4004806b00f616940178081005628147d689e48013125404287df000201ec037896b0b4a01cc3be84d10a0e00bc0048033074a4b4c4708961293e04d2019c49527ae60d4a7c95568013149424a825b00a202d409a949f258e4bd2000c5b10002160c9b69345092a50d408c8603010a0dd42928008801b0c9c4b088e1095e1df49ea92d300da141ca2f4001839a1f7c03981350df601bc01784af0b62096c3be84d1010a073c15c852500e20b440008313065a0c9c3d5801b0f461ea444380590066042cb2d400180e2149c03982b9039a096c0068371000202649cd8249041a07dc5b7806d0cce0762000c02f11a6000403688d103ee02a2006c33d06be012c469800d042a01b4090849b014d0046308801081531d7c01d406f80de2b8a053c78703521eba023c04704f901be3ef806e805b003c3ad80530059029609a800f28f62b8a029cacd05a22c64257800f0eb621f405280532ee618445a58b450cfe5a743b381e30f5e0c4c504899500b50296007878716962b341689772803f027400b401d803e007202fc01f00bd009e00f80268147007c78c40a1803e261a04ec01f0559026e00f81e08133007c0614085803e021204bc01f2d09025600f86ce8123007c0f9408f803e041a046c01f0865022e00f8eb68113007cc5b4083803e4cf2040c01f1b3901fe00f8e5c80fb007c73a407b803e2cc2039c01f150501c600f8aca80df007c570406d803e2d22035c01f15e9) (q (ReplayFast.packedGroup 4 0x5200ec01b006a005c1b182490122004412e835f001a023410a82b70f121ebc33381d9003a3aac106401b801a002ca3580b10005005e0058021001a0d8c15b80350122005c3da945f011a199c00e81d904ba004200bc2c3006a0b140ce801b0fd6005a00dc01b011a0084005401b804e002c01080110122097400682b70fce006c00e81d90cce515404b401b804e1f9c005802100220b443df82c50586003410a83631d56517c3c3807d033a1ebc01586110d92008c034866703c61e14257875f0035009e00580210022024412e82d10f7e0b14161800d056e018c3bf8159005a0194a2f8027033a12bc011402d83b2276c333945500fd009e006821506c63aac3c3807f0f5e00ac308875f0d92199c0f1801b91824dbc7c1400d801600340108078802b076400e4013851601a2006c00500de026403a802d0016001403882b706ce0d8c016824311a6020c9c0889b10ce0974006800500361dfc1f1859503ca000a006c00d011a00440138091006a60ec12e88d31136219c00d80130fce4ecc00a80648037013402793b31d5601f2008c011003500b603c800506be0d8c1b3800b010e0084024851d0005008616182c5004100ae1af939b001500861b3803f039e008479580670005008e011801f00ad008e3ef87eb1c59007e3f380548037) (ReplayFast.packedGroup 3 0xc0058005001a00040044005800a001c0028011001e1e72008c011000900361a98009800a000e0148003008e01da000c00b0002005c2e287e7006e0134003808f0032023400f82b904b20054007800d067a60ec4698899009e3aac03e80090025005e00580070062000a003c025000d00063ef87eb001600046af8bcb011a0b44009875b01120182000c017006200045934007800e004200bc51d03d100060588000801b00341b8401199da00360068363056e005c00d801104d6346c048808d04ba0054295801d0055004e0a88012802b00d43da945f0cce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39752 : (runProg 6 (evenMask 217) (s39752,get4 s39752 0) p39752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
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
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 39] [60] 0 0 (by decide))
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
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h10 h56 h64 h78 h79 h95 h96 h106 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u10 Z440 10)
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have good : Claims4 f s39752 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z6790,(R u1 Z8 1)⟩,⟨Z905,(R (R Z4420 u93 93) u127 127),Z7691,Z905⟩,⟨(R u53 Z1879 53),(R (R Z5248 u87 87) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2498,(R (R Z5767 u106 106) u127 127),Z2498,Z2498⟩⟩,⟨⟨(R u65 Z202 65),Z3570,Z6980,(R u65 Z202 65)⟩,⟨Z1102,(R Z4765 u78 78),Z1102,Z1102⟩,⟨Z2026,Z5357,Z2026,Z2026⟩,⟨Z2695,Z5923,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z427 65),Z3757,Z7347,(R u65 Z427 65)⟩,⟨(R Z1340 u74 74),(R Z4853 u78 78),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2239,(R Z5492 u91 91),Z2239,Z2239⟩,⟨(R (R (R Z2857 u87 87) u120 120) u127 127),Z6304,(R (R (R Z2857 u87 87) u120 120) u127 127),(R (R (R Z2857 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z668,(R Z4004 u78 78),Z7475,Z668⟩,⟨(R u65 Z1700 65),(R Z5096 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2368,(R Z5662 u127 127),Z2368,Z2368⟩,⟨(R u57 Z3013 57),Z6562,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3388,Z6827,(R u65 Z27 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4578 u106 106),Z7764,(R (R Z964 u87 87) u91 91)⟩,⟨Z1937,(R (R Z5271 u87 87) u106 106),Z1937,Z1937⟩,⟨Z2560,Z5790,Z2560,Z2560⟩⟩,⟨⟨(R Z251 u2 2),Z3613,Z7189,(R Z251 u2 2)⟩,⟨Z1124,(R (R (R Z4783 u78 78) u87 87) u127 127),Z1124,Z1124⟩,⟨(R Z2077 u120 120),Z5382,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2729 53),Z6017,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z517,Z3799,Z7386,Z517⟩,⟨(R Z1420 u32 32),(R Z4871 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,(R Z5530 u93 93),Z2276,Z2276⟩,⟨(R u57 Z2916 57),Z6370,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4122 u87 87),Z7520,(R u95 (R u79 Z743 79) 95)⟩,⟨(R Z1763 u106 106),Z5135,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2409,Z5690,Z2409,Z2409⟩,⟨Z3087,Z6662,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3446,Z6872,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z4672 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R (R Z5302 u87 87) u127 127),Z1965,Z1965⟩,⟨Z2609,Z5820,Z2609,Z2609⟩⟩,⟨⟨(R u79 Z316 79),Z3652,Z7232,(R u79 Z316 79)⟩,⟨(R Z1203 u32 32),(R (R Z4804 u78 78) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2128 121),Z5405,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2749 117),Z6090,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3841,Z7419,(R u4 Z564 4)⟩,⟨Z1506,(R Z4891 u78 78),Z1506,Z1506⟩,⟨Z2319,(R (R (R Z5550 u93 93) u106 106) u127 127),Z2319,Z2319⟩,⟨(R u121 Z2939 121),Z6438,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4214 u87 87) u106 106),Z7593,(R (R Z783 u15 15) u32 32)⟩,⟨Z1808,Z5169,Z1808,Z1808⟩,⟨(R u79 Z2445 79),Z5718,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6726,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3505,Z6935,(R u68 Z165 68)⟩,⟨(R u117 Z1056 117),(R Z4728 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1992,(R Z5328 u93 93),Z1992,Z1992⟩,⟨Z2661,Z5845,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z366 68),Z3719,Z7300,(R u68 Z366 68)⟩,⟨(R u10 Z1294 10),(R (R Z4824 u78 78) u93 93),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨Z2210,(R Z5452 u91 91),Z2210,Z2210⟩,⟨(R u117 Z2786 117),Z6234,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3883,Z7442,(R u79 Z640 79)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5073 u91 91),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2352,(R Z5572 u93 93),Z2352,Z2352⟩,⟨(R u57 Z2955 57),Z6510,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z859,Z4308,Z7649,Z859⟩,⟨(R u4 Z1838 4),(R Z5200 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 Z2468 64),Z5744,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨(R u64 Z3267 64),Z6768,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3355,Z6803,(R u1 Z13 1)⟩,⟨Z914,Z4506,Z7727,Z914⟩,⟨(R u53 Z1891 53),(R Z5256 u87 87),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2504 u128 128),(R Z5772 u106 106),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z3579,Z7009,(R u65 Z212 65)⟩,⟨Z1108,(R (R (R Z4769 u78 78) u87 87) u91 91),Z1108,Z1108⟩,⟨Z2030,Z5365,Z2030,Z2030⟩,⟨Z2707,Z5966,Z2707,Z2707⟩⟩,⟨⟨(R Z436 u74 74),Z3778,Z7356,(R Z436 u74 74)⟩,⟨Z1351,(R (R Z4858 u78 78) u127 127),Z1351,Z1351⟩,⟨Z2243,(R (R Z5498 u91 91) u127 127),Z2243,Z2243⟩,⟨(R u64 (R u56 Z2867 56) 64),Z6322,(R u64 (R u56 Z2867 56) 64),(R u64 (R u56 Z2867 56) 64)⟩⟩,⟨⟨Z676,(R Z4022 u78 78),Z7480,Z676⟩,⟨Z1724,(R (R Z5105 u93 93) u106 106),Z1724,Z1724⟩,⟨Z2388,(R Z5666 u106 106),Z2388,Z2388⟩,⟨(R u121 Z3028 121),Z6610,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,Z6840,(R u65 Z31 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z4587 u106 106) u127 127),Z7806,(R (R Z969 u87 87) u91 91)⟩,⟨Z1946,(R Z5282 u87 87),Z1946,Z1946⟩,⟨Z2581,Z5796,Z2581,Z2581⟩⟩,⟨⟨Z270,Z3632,Z7196,Z270⟩,⟨Z1128,(R Z4788 u78 78),Z1128,Z1128⟩,⟨(R Z2081 u120 120),Z5388,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2736 53),Z6046,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3805,Z7399,(R u79 Z526 79)⟩,⟨Z1435,(R Z4876 u78 78),Z1435,Z1435⟩,⟨(R Z2289 u106 106),(R Z5536 u93 93),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2926 57),Z6386,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R Z4134 u93 93),Z7529,(R u95 (R u79 Z747 79) 95)⟩,⟨Z1770,Z5145,Z1770,Z1770⟩,⟨Z2418,(R Z5697 u127 127),Z2418,Z2418⟩,⟨Z3094,Z6678,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3470,Z6881,(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),Z4686,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1970,(R (R Z5311 u87 87) u127 127),Z1970,Z1970⟩,⟨Z2618,Z5825,Z2618,Z2618⟩⟩,⟨⟨(R u4 Z335 4),Z3677,Z7242,(R u4 Z335 4)⟩,⟨Z1235,(R (R Z4810 u78 78) u91 91),Z1235,Z1235⟩,⟨(R u10 Z2151 10),(R Z5411 u127 127),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6182,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u68 Z581 68),Z3866,Z7426,(R u68 Z581 68)⟩,⟨Z1510,(R Z4896 u78 78),Z1510,Z1510⟩,⟨Z2325,(R Z5556 u93 93),Z2325,Z2325⟩,⟨(R u121 Z2943 121),Z6454,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4246 u87 87),Z7627,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1816,Z5176,Z1816,Z1816⟩,⟨Z2456,Z5723,Z2456,Z2456⟩,⟨Z3183,Z6748,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3533,Z6943,(R u68 Z169 68)⟩,⟨Z1081,(R (R Z4751 u78 78) u87 87),Z1081,Z1081⟩,⟨Z2007,(R Z5332 u93 93),Z2007,Z2007⟩,⟨(R u56 Z2667 56),(R Z5852 u127 127),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u68 Z373 68),Z3727,Z7304,(R u68 Z373 68)⟩,⟨(R u10 Z1305 10),(R Z4840 u78 78),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2219,(R (R Z5463 u91 91) u127 127),Z2219,Z2219⟩,⟨Z2806,Z6254,Z2806,Z2806⟩⟩,⟨⟨Z656,Z3888,Z7449,Z656⟩,⟨(R u96 Z1643 96),(R Z5078 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2356,(R Z5578 u93 93),Z2356,Z2356⟩,⟨(R u121 Z2976 121),Z6526,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z882,(R Z4362 u91 91),Z7662,Z882⟩,⟨(R u68 Z1853 68),(R Z5206 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2472,(R Z5751 u127 127),Z2472,Z2472⟩,⟨(R u64 (R u56 Z3275 56) 64),Z6774,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,Z6815,(R u1 Z17 1)⟩,⟨Z922,Z4528,Z7751,Z922⟩,⟨(R u117 Z1907 117),(R Z5261 u87 87),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5777 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3586,Z7018,(R u65 Z219 65)⟩,⟨Z1115,(R (R (R Z4774 u78 78) u87 87) u106 106),Z1115,Z1115⟩,⟨(R u56 Z2044 56),(R Z5372 u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2716,Z5982,Z2716,Z2716⟩⟩,⟨⟨(R u10 Z459 10),Z3784,Z7373,(R u10 Z459 10)⟩,⟨(R Z1367 u31 31),(R (R Z4862 u78 78) u106 106),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2264,(R (R Z5507 u91 91) u127 127),Z2264,Z2264⟩,⟨(R u64 (R u56 Z2873 56) 64),Z6336,(R u64 (R u56 Z2873 56) 64),(R u64 (R u56 Z2873 56) 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4032 u78 78),Z7501,(R u79 Z735 79)⟩,⟨(R Z1735 u2 2),(R Z5109 u93 93),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z5671 u106 106) u127 127),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3061,Z6630,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,Z6845,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z4624,Z7830,(R u4 Z978 4)⟩,⟨Z1952,(R Z5286 u87 87),Z1952,Z1952⟩,⟨Z2598,Z5805,Z2598,Z2598⟩⟩,⟨⟨(R Z279 u78 78),Z3639,Z7200,(R Z279 u78 78)⟩,⟨(R Z1151 u31 31),(R Z4792 u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u57 Z2089 57),Z5394,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2740 117),Z6061,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u10 (R u4 Z548 4) 10),Z3823,Z7405,(R u10 (R u4 Z548 4) 10)⟩,⟨(R Z1444 u91 91),(R Z4881 u78 78),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2293,(R (R Z5541 u93 93) u127 127),Z2293,Z2293⟩,⟨(R u121 Z2930 121),Z6409,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),Z4170,Z7554,(R u95 (R u79 Z751 79) 95)⟩,⟨Z1788,(R Z5149 u106 106),Z1788,Z1788⟩,⟨Z2429,(R Z5707 u127 127),Z2429,Z2429⟩,⟨(R Z3101 u128 128),Z6692,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3488,Z6907,(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R Z4706 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1974,(R Z5316 u91 91),Z1974,Z1974⟩,⟨Z2639,(R Z5831 u127 127),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z345 4),Z3689,Z7253,(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),(R (R Z4815 u78 78) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R (R Z5423 u91 91) u93 93),Z2189,Z2189⟩,⟨(R u53 Z2758 53),Z6202,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z595 u74 74),Z3875,Z7430,(R Z595 u74 74)⟩,⟨Z1520,(R (R Z4903 u78 78) u127 127),Z1520,Z1520⟩,⟨Z2344,(R Z5563 u93 93),Z2344,Z2344⟩,⟨(R u57 Z2947 57),Z6470,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z811,(R (R Z4252 u87 87) u127 127),Z7637,Z811⟩,⟨(R u4 Z1825 4),(R Z5182 u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2460 64),Z5729,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨(R Z3206 u128 128),Z6754,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3540,Z6965,(R u68 Z173 68)⟩,⟨Z1088,(R Z4756 u78 78),Z1088,Z1088⟩,⟨Z2012,(R Z5337 u93 93),Z2012,Z2012⟩,⟨(R u56 Z2672 56),Z5860,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z384,Z3733,Z7326,Z384⟩,⟨Z1319,(R Z4844 u78 78),Z1319,Z1319⟩,⟨Z2223,(R (R (R Z5472 u91 91) u106 106) u127 127),Z2223,Z2223⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6274,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z660,(R (R Z3984 u78 78) u87 87),Z7462,Z660⟩,⟨(R (R u96 Z1658 96) u128 128),Z5082,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2360,(R (R Z5585 u93 93) u127 127),Z2360,Z2360⟩,⟨Z2999,Z6545,Z2999,Z2999⟩⟩,⟨⟨(R Z890 u2 2),(R Z4396 u93 93),Z7670,(R Z890 u2 2)⟩,⟨(R u68 Z1860 68),(R (R Z5224 u87 87) u93 93),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2482,(R Z5756 u106 106),Z2482,Z2482⟩,⟨Z3317,Z6780,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,Z6822,(R u65 Z22 65)⟩,⟨Z938,(R Z4560 u106 106),Z7757,Z938⟩,⟨(R u117 Z1914 117),(R (R Z5267 u87 87) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5782 u106 106) u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z244,Z3593,Z7031,Z244⟩,⟨Z1120,(R (R Z4778 u78 78) u87 87),Z1120,Z1120⟩,⟨Z2061,(R Z5376 u106 106),Z2061,Z2061⟩,⟨(R u53 Z2724 53),Z5998,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u10 (R Z466 u2 2) 10),Z3792,Z7381,(R u10 (R Z466 u2 2) 10)⟩,⟨Z1398,(R (R (R Z4867 u78 78) u106 106) u127 127),Z1398,Z1398⟩,⟨Z2268,(R Z5524 u93 93),Z2268,Z2268⟩,⟨(R u56 Z2878 56),Z6354,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R Z4044 u78 78),Z7509,(R u95 (R u79 Z739 79) 95)⟩,⟨Z1744,(R (R Z5114 u93 93) u127 127),Z1744,Z1744⟩,⟨Z2403,Z5681,Z2403,Z2403⟩,⟨(R u64 Z3071 64),Z6646,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3428,Z6861,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R Z4648 u127 127),Z7838,(R u4 Z986 4)⟩,⟨Z1961,(R Z5295 u87 87),Z1961,Z1961⟩,⟨Z2602,(R Z5810 u127 127),Z2602,Z2602⟩⟩,⟨⟨(R Z303 u15 15),Z3645,Z7221,(R Z303 u15 15)⟩,⟨(R u56 Z1186 56),(R Z4797 u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u121 Z2121 121),Z5398,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2744 117),Z6078,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u10 (R u4 Z557 4) 10),Z3835,Z7412,(R u10 (R u4 Z557 4) 10)⟩,⟨Z1472,(R Z4886 u78 78),Z1472,Z1472⟩,⟨Z2302,(R (R Z5545 u93 93) u106 106),Z2302,Z2302⟩,⟨(R u121 Z2934 121),Z6426,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4187 u127 127),Z7575,(R (R Z779 u15 15) u32 32)⟩,⟨Z1797,(R (R Z5156 u106 106) u127 127),Z1797,Z1797⟩,⟨(R u79 Z2436 79),(R Z5714 u106 106),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6716,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3498,Z6917,(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),Z4723,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1982,(R Z5321 u91 91),Z1982,Z1982⟩,⟨Z2648,Z5838,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z352 4),Z3707,Z7294,(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),(R (R Z4819 u78 78) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R (R (R Z5430 u91 91) u93 93) u127 127),Z2196,Z2196⟩,⟨(R u53 Z2762 53),Z6218,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z619,Z3879,Z7438,Z619⟩,⟨Z1544,(R Z5067 u87 87),Z1544,Z1544⟩,⟨Z2348,(R Z5567 u93 93),Z2348,Z2348⟩,⟨(R u57 Z2951 57),Z6486,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4286,Z7645,(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R Z5191 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2464 64),Z5736,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R u64 Z3217 64),Z6762,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3550,Z6975,(R u1 Z180 1)⟩,⟨Z1097,(R Z4760 u78 78),Z1097,Z1097⟩,⟨Z2021,(R Z5353 u106 106),Z2021,Z2021⟩,⟨Z2680,(R Z5867 u127 127),Z2680,Z2680⟩⟩,⟨⟨(R u10 (R u1 Z395 1) 10),Z3739,Z7336,(R u10 (R u1 Z395 1) 10)⟩,⟨Z1336,(R (R Z4849 u78 78) u106 106),Z1336,Z1336⟩,⟨Z2235,(R Z5486 u91 91),Z2235,Z2235⟩,⟨(R u53 Z2820 53),Z6286,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u10 Z664 10),(R (R Z3992 u78 78) u91 91),Z7470,(R u10 Z664 10)⟩,⟨(R u65 Z1689 65),(R (R Z5088 u91 91) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2364,Z5655,Z2364,Z2364⟩,⟨(R u57 Z3003 57),Z6553,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z897,(R Z4414 u93 93),Z7676,Z897⟩,⟨Z1865,(R (R Z5232 u87 87) u93 93),Z1865,Z1865⟩,⟨Z2489,(R Z5761 u106 106),Z2489,Z2489⟩,⟨Z3331,Z6785,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z6791,(R u1 Z9 1)⟩,⟨Z908,(R Z4474 u106 106),Z7718,Z908⟩,⟨(R u53 Z1881 53),(R Z5250 u87 87),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R Z2501 u128 128),(R Z5768 u106 106),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z3574,Z6986,(R u65 Z206 65)⟩,⟨Z1103,(R Z4766 u78 78),Z1103,Z1103⟩,⟨Z2027,Z5360,Z2027,Z2027⟩,⟨Z2700,Z5954,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z428 65),Z3763,Z7349,(R u65 Z428 65)⟩,⟨Z1343,(R Z4854 u78 78),Z1343,Z1343⟩,⟨Z2240,(R (R Z5493 u91 91) u127 127),Z2240,Z2240⟩,⟨(R u64 (R u56 Z2864 56) 64),Z6309,(R u64 (R u56 Z2864 56) 64),(R u64 (R u56 Z2864 56) 64)⟩⟩,⟨⟨(R u10 Z669 10),(R Z4008 u78 78),Z7476,(R u10 Z669 10)⟩,⟨Z1706,(R Z5100 u91 91),Z1706,Z1706⟩,⟨Z2376,(R Z5663 u106 106),Z2376,Z2376⟩,⟨(R u57 Z3014 57),Z6602,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,Z6829,(R u65 Z28 65)⟩,⟨(R Z966 u87 87),(R Z4582 u106 106),Z7797,(R Z966 u87 87)⟩,⟨Z1939,(R (R Z5274 u87 87) u106 106),Z1939,Z1939⟩,⟨Z2573,Z5793,Z2573,Z2573⟩⟩,⟨⟨(R Z254 u2 2),Z3620,Z7190,(R Z254 u2 2)⟩,⟨Z1125,(R (R Z4784 u78 78) u91 91),Z1125,Z1125⟩,⟨Z2078,Z5383,Z2078,Z2078⟩,⟨(R u53 Z2731 53),Z6018,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3800,Z7392,(R Z518 u15 15)⟩,⟨(R u96 Z1431 96),(R Z4873 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2278,(R (R Z5531 u93 93) u127 127),Z2278,Z2278⟩,⟨(R u57 Z2918 57),Z6374,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4126,Z7523,(R u79 Z744 79)⟩,⟨(R Z1764 u106 106),(R Z5137 u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2412,Z5691,Z2412,Z2412⟩,⟨Z3088,Z6666,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3451,Z6875,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z4674,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R Z5305 u87 87),Z1966,Z1966⟩,⟨Z2610,Z5821,Z2610,Z2610⟩⟩,⟨⟨(R u79 Z322 79),Z3671,Z7234,(R u79 Z322 79)⟩,⟨(R u96 Z1219 96),(R (R Z4805 u78 78) u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u10 Z2140 10),Z5406,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R u117 Z2751 117),Z6094,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3854,Z7420,(R u4 Z566 4)⟩,⟨Z1507,(R Z4892 u78 78),Z1507,Z1507⟩,⟨Z2320,(R Z5552 u93 93),Z2320,Z2320⟩,⟨(R u121 Z2940 121),Z6442,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4226 u87 87),Z7619,(R Z784 u32 32)⟩,⟨Z1813,(R Z5171 u127 127),Z1813,Z1813⟩,⟨(R Z2448 u127 127),Z5719,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6727,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3527,Z6940,(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),(R Z4730 u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,(R Z5329 u93 93),Z1995,Z1995⟩,⟨Z2663,(R Z5846 u127 127),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z367 68),Z3722,Z7301,(R u68 Z367 68)⟩,⟨(R u10 Z1296 10),(R (R (R Z4825 u78 78) u93 93) u127 127),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨Z2213,(R (R Z5453 u91 91) u127 127),Z2213,Z2213⟩,⟨(R u117 Z2787 117),Z6238,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z3884,Z7445,(R (R Z650 u78 78) u93 93)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5074 u93 93),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2353,(R Z5574 u93 93),Z2353,Z2353⟩,⟨(R u57 Z2956 57),Z6514,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z864,(R Z4310 u127 127),Z7650,Z864⟩,⟨Z1839,(R Z5201 u87 87),Z1839,Z1839⟩,⟨Z2469,Z5745,Z2469,Z2469⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6769,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,Z6806,(R u1 Z14 1)⟩,⟨Z915,Z4508,Z7742,Z915⟩,⟨(R u117 Z1900 117),(R (R Z5257 u87 87) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2505 u128 128),(R (R Z5773 u106 106) u127 127),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3581,Z7010,(R u65 Z213 65)⟩,⟨Z1110,(R (R (R Z4770 u78 78) u87 87) u93 93),Z1110,Z1110⟩,⟨Z2032,Z5366,Z2032,Z2032⟩,⟨(R Z2713 u120 120),Z5970,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u10 Z450 10),Z3780,Z7358,(R u10 Z450 10)⟩,⟨Z1355,(R (R Z4859 u78 78) u106 106),Z1355,Z1355⟩,⟨Z2245,(R Z5501 u91 91),Z2245,Z2245⟩,⟨(R u64 (R u56 Z2868 56) 64),Z6326,(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4024 u78 78),Z7483,(R u79 Z732 79)⟩,⟨Z1726,(R Z5106 u93 93),Z1726,Z1726⟩,⟨(R Z2395 u106 106),(R Z5667 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u121 Z3039 121),Z6614,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z6842,(R u65 Z32 65)⟩,⟨Z970,(R (R Z4588 u106 106) u127 127),Z7812,Z970⟩,⟨Z1948,(R Z5283 u87 87),Z1948,Z1948⟩,⟨Z2582,Z5800,Z2582,Z2582⟩⟩,⟨⟨(R Z275 u78 78),Z3633,Z7197,(R Z275 u78 78)⟩,⟨Z1135,(R (R Z4789 u78 78) u106 106),Z1135,Z1135⟩,⟨(R Z2082 u120 120),(R Z5389 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2737 117),Z6050,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3806,Z7400,(R u79 Z532 79)⟩,⟨Z1436,(R Z4877 u78 78),Z1436,Z1436⟩,⟨(R Z2290 u106 106),(R Z5537 u93 93),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2927 57),Z6394,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R Z4136 u93 93),Z7540,(R u95 (R u79 Z748 79) 95)⟩,⟨Z1773,Z5146,Z1773,Z1773⟩,⟨(R Z2423 u15 15),Z5700,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3098,Z6682,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3471,Z6902,(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R Z4690 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1971,(R (R Z5312 u87 87) u127 127),Z1971,Z1971⟩,⟨Z2623,Z5826,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z339 4),Z3679,Z7244,(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R (R Z4811 u78 78) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u10 Z2152 10),Z5415,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6187,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z589 68),Z3868,Z7427,(R u68 Z589 68)⟩,⟨Z1517,(R (R Z4897 u78 78) u127 127),Z1517,Z1517⟩,⟨Z2328,(R Z5557 u93 93),Z2328,Z2328⟩,⟨(R u121 Z2944 121),Z6455,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4247 u87 87),Z7633,(R u79 Z793 79)⟩,⟨Z1817,(R Z5177 u127 127),Z1817,Z1817⟩,⟨(R u64 Z2457 64),(R Z5724 u127 127),(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3203,Z6749,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3534,Z6944,(R u68 Z170 68)⟩,⟨Z1082,(R Z4752 u78 78),Z1082,Z1082⟩,⟨Z2008,(R Z5333 u93 93),Z2008,Z2008⟩,⟨Z2668,Z5854,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z377 68),Z3729,Z7305,(R u68 Z377 68)⟩,⟨Z1310,(R Z4841 u78 78),Z1310,Z1310⟩,⟨Z2220,(R (R Z5465 u91 91) u106 106),Z2220,Z2220⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6262,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u10 Z657 10),Z3891,Z7450,(R u10 Z657 10)⟩,⟨(R u96 Z1644 96),Z5079,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2357,(R Z5579 u93 93),Z2357,Z2357⟩,⟨(R u121 Z2977 121),Z6537,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z885 u2 2),(R Z4364 u91 91),Z7663,(R Z885 u2 2)⟩,⟨(R u68 Z1854 68),(R (R Z5207 u87 87) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 Z2473 64),(R Z5752 u127 127),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6775,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3375,Z6818,(R (R u1 Z18 1) u2 2)⟩,⟨Z926,Z4546,Z7754,Z926⟩,⟨(R u117 Z1909 117),(R Z5262 u87 87),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5778 u106 106) u127 127),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z225,Z3587,Z7020,Z225⟩,⟨Z1116,(R (R Z4775 u78 78) u87 87),Z1116,Z1116⟩,⟨Z2052,(R Z5373 u106 106),Z2052,Z2052⟩,⟨(R Z2717 u120 120),Z5986,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u10 (R Z461 u2 2) 10),Z3786,Z7375,(R u10 (R Z461 u2 2) 10)⟩,⟨Z1394,(R (R Z4863 u78 78) u106 106),Z1394,Z1394⟩,⟨Z2265,(R (R Z5508 u91 91) u127 127),Z2265,Z2265⟩,⟨(R u64 (R u56 Z2874 56) 64),Z6338,(R u64 (R u56 Z2874 56) 64),(R u64 (R u56 Z2874 56) 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4038 u78 78),Z7502,(R u79 Z736 79)⟩,⟨(R Z1736 u2 2),(R Z5110 u93 93),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5677,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3062,Z6634,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3424,Z6846,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z4638,Z7833,(R u4 Z980 4)⟩,⟨Z1954,(R Z5289 u87 87),Z1954,Z1954⟩,⟨Z2599,(R Z5806 u127 127),Z2599,Z2599⟩⟩,⟨⟨(R Z280 u78 78),Z3641,Z7213,(R Z280 u78 78)⟩,⟨(R Z1153 u31 31),(R Z4793 u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u57 Z2091 57),Z5395,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2741 117),Z6062,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3829,Z7407,(R u4 Z551 4)⟩,⟨(R Z1469 u31 31),(R (R Z4882 u78 78) u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2294 u106 106),(R (R Z5542 u93 93) u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2931 121),Z6410,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4178,Z7567,(R u79 Z753 79)⟩,⟨Z1789,(R Z5150 u106 106),Z1789,Z1789⟩,⟨(R u79 Z2431 79),(R Z5708 u106 106),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3102,Z6694,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3489,Z6910,(R u4 Z157 4)⟩,⟨(R u68 Z1016 68),(R Z4707 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1975,(R Z5318 u91 91),Z1975,Z1975⟩,⟨Z2645,Z5835,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z346 4),Z3691,Z7279,(R u4 Z346 4)⟩,⟨(R u57 Z1253 57),(R (R (R Z4816 u78 78) u93 93) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2190,(R (R Z5425 u91 91) u93 93),Z2190,Z2190⟩,⟨(R u53 Z2759 53),Z6206,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z599,Z3876,Z7431,Z599⟩,⟨(R u96 Z1537 96),(R Z5057 u87 87),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2345,(R Z5564 u93 93),Z2345,Z2345⟩,⟨(R u57 Z2948 57),Z6474,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4266,Z7640,(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),Z5185,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2461,Z5730,Z2461,Z2461⟩,⟨(R Z3207 u128 128),Z6758,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3543,Z6971,(R u68 Z174 68)⟩,⟨Z1090,(R Z4757 u78 78),Z1090,Z1090⟩,⟨Z2013,(R Z5338 u93 93),Z2013,Z2013⟩,⟨(R u56 Z2677 56),(R Z5861 u127 127),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z387,Z3735,Z7328,Z387⟩,⟨Z1325,(R Z4846 u78 78),Z1325,Z1325⟩,⟨Z2224,(R Z5479 u91 91),Z2224,Z2224⟩,⟨(R u53 Z2817 53),Z6278,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z661,(R Z3986 u78 78),Z7464,Z661⟩,⟨(R u1 Z1663 1),Z5085,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2361,(R (R Z5586 u93 93) u127 127),Z2361,Z2361⟩,⟨(R u57 Z3000 57),Z6546,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z891,(R Z4398 u93 93),Z7671,Z891⟩,⟨(R u68 Z1862 68),(R (R (R Z5225 u87 87) u93 93) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2484,(R Z5758 u106 106),Z2484,Z2484⟩,⟨Z3319,Z6781,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,Z6823,(R u65 Z24 65)⟩,⟨Z940,(R Z4562 u106 106),Z7759,Z940⟩,⟨(R u117 Z1917 117),(R (R Z5268 u87 87) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5786 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z248,Z3594,Z7173,Z248⟩,⟨Z1121,(R (R Z4779 u78 78) u87 87),Z1121,Z1121⟩,⟨Z2065,(R Z5379 u106 106),Z2065,Z2065⟩,⟨(R u53 Z2725 53),Z6002,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z493,Z3794,Z7383,Z493⟩,⟨(R Z1415 u32 32),(R Z4868 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2273,(R Z5525 u93 93),Z2273,Z2273⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6358,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4046 u78 78) u127 127),Z7510,(R u79 Z740 79)⟩,⟨(R Z1760 u106 106),(R Z5128 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2404,Z5684,Z2404,Z2404⟩,⟨Z3072,Z6654,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3430,Z6867,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z4666,Z7840,(R u4 Z987 4)⟩,⟨Z1962,(R Z5296 u87 87),Z1962,Z1962⟩,⟨Z2606,Z5814,Z2606,Z2606⟩⟩,⟨⟨Z304,Z3647,Z7227,Z304⟩,⟨(R u56 Z1192 56),(R (R Z4798 u78 78) u127 127),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u121 Z2123 121),Z5400,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2745 117),Z6082,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u10 (R u4 Z560 4) 10),Z3837,Z7413,(R u10 (R u4 Z560 4) 10)⟩,⟨(R Z1473 u31 31),(R Z4887 u78 78),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2310,(R (R Z5546 u93 93) u106 106),Z2310,Z2310⟩,⟨(R u121 Z2936 121),Z6430,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4190 u87 87),Z7576,(R Z780 u15 15)⟩,⟨Z1802,Z5162,Z1802,Z1802⟩,⟨Z2438,(R Z5715 u106 106),Z2438,Z2438⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6719,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3500,Z6924,(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),Z4724,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,(R Z5322 u91 91),Z1984,Z1984⟩,⟨Z2649,Z5840,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z353 4),Z3710,Z7295,(R u4 Z353 4)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z4820 u78 78) u93 93),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2198,(R (R Z5444 u91 91) u106 106),Z2198,Z2198⟩,⟨(R u53 Z2763 53),Z6222,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z620 u15 15),Z3880,Z7439,(R Z620 u15 15)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5070 u87 87),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2349,(R Z5569 u93 93),Z2349,Z2349⟩,⟨(R u57 Z2952 57),Z6493,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4290,Z7646,(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R Z5192 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2465,(R Z5737 u127 127),Z2465,Z2465⟩,⟨(R Z3237 u31 31),Z6764,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3563,Z6976,(R u1 Z181 1)⟩,⟨Z1098,(R Z4761 u78 78),Z1098,Z1098⟩,⟨Z2022,Z5354,Z2022,Z2022⟩,⟨(R u56 Z2683 56),(R Z5868 u127 127),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z3741,Z7337,(R u10 (R u1 Z396 1) 10)⟩,⟨(R Z1337 u74 74),(R Z4850 u78 78),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2236,(R (R Z5487 u91 91) u127 127),Z2236,Z2236⟩,⟨(R u53 Z2821 53),Z6294,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u10 Z665 10),(R (R Z3994 u78 78) u93 93),Z7471,(R u10 Z665 10)⟩,⟨(R u65 Z1692 65),(R (R Z5092 u91 91) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2365,Z5656,Z2365,Z2365⟩,⟨(R u57 Z3010 57),Z6554,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z899,(R Z4416 u93 93),Z7682,Z899⟩,⟨Z1871,(R (R Z5233 u87 87) u93 93),Z1871,Z1871⟩,⟨Z2491,(R Z5762 u106 106),Z2491,Z2491⟩,⟨Z3333,Z6787,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3352,Z6794,(R u1 Z11 1)⟩,⟨Z911,(R Z4476 u106 106),Z7719,Z911⟩,⟨(R u53 Z1885 53),(R Z5251 u87 87),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2502,(R Z5769 u106 106),Z2502,Z2502⟩⟩,⟨⟨(R u65 Z207 65),Z3575,Z6988,(R u65 Z207 65)⟩,⟨Z1105,(R (R Z4767 u78 78) u127 127),Z1105,Z1105⟩,⟨Z2028,(R Z5362 u127 127),Z2028,Z2028⟩,⟨Z2701,Z5961,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z430 65),Z3775,Z7350,(R u65 Z430 65)⟩,⟨Z1344,(R Z4856 u78 78),Z1344,Z1344⟩,⟨Z2241,(R Z5494 u91 91),Z2241,Z2241⟩,⟨(R u56 Z2865 56),Z6310,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u10 Z670 10),(R (R Z4010 u78 78) u106 106),Z7477,(R u10 Z670 10)⟩,⟨Z1712,(R (R Z5101 u91 91) u127 127),Z1712,Z1712⟩,⟨Z2377,(R Z5664 u106 106),Z2377,Z2377⟩,⟨(R u57 Z3015 57),Z6606,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,Z6833,(R u65 Z29 65)⟩,⟨(R Z967 u91 91),(R Z4584 u106 106),Z7800,(R Z967 u91 91)⟩,⟨Z1942,(R (R Z5275 u87 87) u106 106),Z1942,Z1942⟩,⟨Z2576,Z5794,Z2576,Z2576⟩⟩,⟨⟨Z258,Z3621,Z7191,Z258⟩,⟨Z1126,(R (R Z4785 u78 78) u93 93),Z1126,Z1126⟩,⟨(R Z2079 u120 120),Z5384,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2732 53),Z6022,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z520 79),Z3801,Z7393,(R u79 Z520 79)⟩,⟨(R u96 Z1432 96),(R Z4874 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2285,(R Z5533 u93 93),Z2285,Z2285⟩,⟨(R u57 Z2920 57),Z6378,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z4128,Z7525,(R u95 (R u79 Z745 79) 95)⟩,⟨Z1765,(R Z5138 u106 106),Z1765,Z1765⟩,⟨Z2413,(R Z5692 u127 127),Z2413,Z2413⟩,⟨Z3092,Z6668,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3456,Z6878,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z4676,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,(R (R Z5306 u87 87) u127 127),Z1968,Z1968⟩,⟨Z2611,(R Z5822 u127 127),Z2611,Z2611⟩⟩,⟨⟨(R Z330 u87 87),Z3674,Z7235,(R Z330 u87 87)⟩,⟨(R u96 Z1222 96),(R (R Z4806 u78 78) u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u10 Z2143 10),(R Z5407 u127 127),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨(R u117 Z2752 117),Z6170,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3859,Z7423,(R u68 Z577 68)⟩,⟨Z1508,(R (R Z4893 u78 78) u127 127),Z1508,Z1508⟩,⟨Z2321,(R Z5553 u93 93),Z2321,Z2321⟩,⟨(R u121 Z2941 121),Z6450,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4230 u87 87),Z7620,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1814,Z5172,Z1814,Z1814⟩,⟨Z2454,Z5720,Z2454,Z2454⟩,⟨Z3158,Z6728,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3530,Z6941,(R u68 Z167 68)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4731 u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z1998,(R (R Z5330 u93 93) u106 106),Z1998,Z1998⟩,⟨Z2665,Z5850,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z371 68),Z3725,Z7302,(R u68 Z371 68)⟩,⟨(R u10 Z1300 10),(R Z4838 u78 78),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2216,(R Z5458 u91 91),Z2216,Z2216⟩,⟨(R u117 Z2788 117),Z6246,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u10 Z653 10),Z3885,Z7447,(R u10 Z653 10)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5076,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2354,(R Z5575 u93 93),Z2354,Z2354⟩,⟨(R u121 Z2973 121),Z6518,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z871,(R (R Z4314 u91 91) u93 93),Z7660,Z871⟩,⟨(R u68 Z1848 68),(R Z5202 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 Z2470 64),(R Z5746 u127 127),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨(R u64 Z3270 64),Z6772,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z6808,(R u1 Z15 1)⟩,⟨Z916,(R Z4510 u127 127),Z7745,Z916⟩,⟨(R u117 Z1903 117),(R (R Z5258 u87 87) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2506 u128 128),(R Z5774 u106 106),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3583,Z7013,(R u65 Z214 65)⟩,⟨Z1113,(R (R Z4772 u78 78) u87 87),Z1113,Z1113⟩,⟨(R u56 Z2033 56),Z5370,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z2714 u120 120),Z5974,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u10 Z453 10),Z3782,Z7359,(R u10 Z453 10)⟩,⟨(R Z1363 u31 31),(R (R Z4860 u78 78) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2254,(R (R Z5502 u91 91) u127 127),Z2254,Z2254⟩,⟨(R u56 Z2869 56),Z6330,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4026 u78 78),Z7484,(R u79 Z733 79)⟩,⟨Z1729,(R Z5107 u93 93),Z1729,Z1729⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5669 u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3052,Z6618,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3418,Z6843,(R u65 Z33 65)⟩,⟨(R u4 Z973 4),Z4614,Z7815,(R u4 Z973 4)⟩,⟨Z1949,(R (R Z5284 u87 87) u127 127),Z1949,Z1949⟩,⟨Z2584,(R Z5801 u127 127),Z2584,Z2584⟩⟩,⟨⟨(R Z276 u78 78),Z3635,Z7198,(R Z276 u78 78)⟩,⟨Z1141,(R Z4790 u78 78),Z1141,Z1141⟩,⟨Z2083,Z5390,Z2083,Z2083⟩,⟨(R u117 Z2738 117),Z6054,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3808,Z7401,(R Z543 u91 91)⟩,⟨(R u96 Z1438 96),(R Z4878 u78 78),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2291 u106 106),(R Z5539 u93 93),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2928 57),Z6402,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4150 u106 106),Z7541,(R u79 Z749 79)⟩,⟨Z1782,(R Z5147 u127 127),Z1782,Z1782⟩,⟨(R Z2426 u15 15),Z5705,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R Z3099 u128 128),Z6689,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3472,Z6904,(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R Z4692 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1972,(R (R Z5313 u91 91) u93 93),Z1972,Z1972⟩,⟨Z2634,(R Z5827 u127 127),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z340 4),Z3682,Z7246,(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u10 Z2154 10),(R Z5416 u127 127),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6193,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z590 68),Z3873,Z7428,(R u68 Z590 68)⟩,⟨Z1518,(R Z4901 u78 78),Z1518,Z1518⟩,⟨Z2330,(R (R Z5558 u93 93) u127 127),Z2330,Z2330⟩,⟨(R u121 Z2945 121),Z6456,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4248 u87 87),Z7635,(R u96 (R u79 Z794 79) 96)⟩,⟨Z1818,Z5180,Z1818,Z1818⟩,⟨Z2458,Z5725,Z2458,Z2458⟩,⟨Z3204,Z6751,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3538,Z6951,(R u68 Z171 68)⟩,⟨Z1084,(R (R Z4753 u78 78) u91 91),Z1084,Z1084⟩,⟨Z2009,(R Z5334 u93 93),Z2009,Z2009⟩,⟨Z2670,Z5855,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z378 68),Z3730,Z7308,(R u68 Z378 68)⟩,⟨Z1315,(R Z4842 u78 78),Z1315,Z1315⟩,⟨Z2221,(R (R Z5466 u91 91) u106 106),Z2221,Z2221⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6266,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u10 Z658 10),(R Z3978 u78 78),Z7451,(R u10 Z658 10)⟩,⟨(R u96 Z1646 96),Z5080,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2358,(R (R Z5580 u93 93) u127 127),Z2358,Z2358⟩,⟨(R u121 Z2979 121),Z6538,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z887 u2 2),(R (R Z4368 u91 91) u127 127),Z7665,(R Z887 u2 2)⟩,⟨(R u68 Z1857 68),(R (R Z5220 u87 87) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2474 64),(R Z5754 u106 106),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6776,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,Z6819,(R u65 Z20 65)⟩,⟨Z932,Z4548,Z7755,Z932⟩,⟨(R u117 Z1911 117),(R Z5265 u87 87),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5780 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z228,Z3589,Z7023,Z228⟩,⟨Z1118,(R (R Z4776 u78 78) u87 87),Z1118,Z1118⟩,⟨Z2058,(R Z5374 u106 106),Z2058,Z2058⟩,⟨(R Z2718 u120 120),Z5989,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u10 (R Z462 u2 2) 10),Z3787,Z7377,(R u10 (R Z462 u2 2) 10)⟩,⟨Z1396,(R (R Z4865 u78 78) u106 106),Z1396,Z1396⟩,⟨Z2266,(R Z5521 u93 93),Z2266,Z2266⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6342,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z4040 u78 78),Z7504,(R u95 (R u79 Z737 79) 95)⟩,⟨(R Z1737 u2 2),(R Z5112 u93 93),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2401,Z5678,Z2401,Z2401⟩,⟨(R u64 Z3069 64),Z6638,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3425,Z6857,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z4642,Z7834,(R u4 Z982 4)⟩,⟨Z1957,(R Z5290 u87 87),Z1957,Z1957⟩,⟨Z2600,Z5808,Z2600,Z2600⟩⟩,⟨⟨Z281,Z3642,Z7216,Z281⟩,⟨(R Z1155 u31 31),(R Z4794 u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2093 57),(R Z5396 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2742 117),Z6070,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3830,Z7409,(R u4 Z554 4)⟩,⟨(R Z1470 u31 31),(R Z4883 u78 78),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2295,(R (R Z5543 u93 93) u106 106),Z2295,Z2295⟩,⟨(R u121 Z2932 121),Z6418,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,Z4182,Z7568,Z758⟩,⟨Z1790,(R Z5151 u106 106),Z1790,Z1790⟩,⟨Z2432,(R Z5709 u106 106),Z2432,Z2432⟩,⟨(R Z3103 u128 128),Z6702,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u2 2) 4),Z3493,Z6911,(R u4 (R Z158 u2 2) 4)⟩,⟨Z1018,(R Z4708 u127 127),Z1018,Z1018⟩,⟨Z1976,(R Z5319 u91 91),Z1976,Z1976⟩,⟨Z2646,(R Z5836 u127 127),Z2646,Z2646⟩⟩,⟨⟨(R u4 Z347 4),Z3692,Z7281,(R u4 Z347 4)⟩,⟨(R u57 Z1254 57),(R (R Z4817 u78 78) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,(R (R Z5428 u91 91) u93 93),Z2194,Z2194⟩,⟨(R u53 Z2760 53),Z6210,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z609,Z3877,Z7432,Z609⟩,⟨(R u96 Z1539 96),(R (R Z5063 u87 87) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2346,(R (R Z5565 u93 93) u127 127),Z2346,Z2346⟩,⟨(R u57 Z2949 57),Z6478,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4274 u106 106),Z7641,(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R Z5186 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 Z2462 64),(R Z5731 u127 127),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R Z3208 u128 128),Z6760,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z175,Z3547,Z6972,Z175⟩,⟨Z1093,(R (R Z4758 u78 78) u106 106),Z1093,Z1093⟩,⟨Z2016,(R (R Z5339 u93 93) u127 127),Z2016,Z2016⟩,⟨(R u56 Z2678 56),(R Z5862 u127 127),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z3737,Z7332,(R u10 (R u1 Z389 1) 10)⟩,⟨Z1329,(R Z4847 u78 78),Z1329,Z1329⟩,⟨Z2225,(R (R Z5480 u91 91) u127 127),Z2225,Z2225⟩,⟨(R u53 Z2818 53),Z6280,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z662,(R Z3987 u78 78),Z7466,Z662⟩,⟨(R u1 Z1666 1),Z5086,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2362,(R Z5653 u106 106),Z2362,Z2362⟩,⟨(R u57 Z3001 57),Z6549,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z892,(R Z4400 u93 93),Z7674,Z892⟩,⟨(R u68 Z1863 68),(R (R Z5228 u87 87) u93 93),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2485,(R Z5759 u106 106),Z2485,Z2485⟩,⟨Z3323,Z6782,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z6825,(R u65 Z25 65)⟩,⟨Z941,(R Z4564 u106 106),Z7760,Z941⟩,⟨Z1924,(R (R Z5269 u87 87) u106 106),Z1924,Z1924⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5787 u106 106) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z249 u2 2),Z3595,Z7176,(R Z249 u2 2)⟩,⟨Z1122,(R (R Z4781 u78 78) u87 87),Z1122,Z1122⟩,⟨Z2067,(R Z5380 u106 106),Z2067,Z2067⟩,⟨(R u53 Z2726 53),Z6006,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3795,Z7384,(R Z514 u15 15)⟩,⟨Z1418,(R Z4869 u78 78),Z1418,Z1418⟩,⟨Z2274,(R Z5527 u93 93),Z2274,Z2274⟩,⟨(R u56 Z2882 56),Z6361,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R Z4047 u78 78) u127 127),Z7514,(R u95 (R u79 Z741 79) 95)⟩,⟨Z1761,Z5130,Z1761,Z1761⟩,⟨Z2406,Z5685,Z2406,Z2406⟩,⟨Z3076,Z6658,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3441,Z6870,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),Z4668,Z7843,(R u4 Z989 4)⟩,⟨Z1963,(R (R Z5297 u87 87) u127 127),Z1963,Z1963⟩,⟨Z2607,(R Z5815 u127 127),Z2607,Z2607⟩⟩,⟨⟨(R Z306 u15 15),Z3649,Z7228,(R Z306 u15 15)⟩,⟨(R u56 Z1195 56),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2125 121),Z5401,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2747 117),Z6086,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u10 (R u4 Z561 4) 10),Z3839,Z7417,(R u10 (R u4 Z561 4) 10)⟩,⟨Z1500,(R (R Z4888 u78 78) u127 127),Z1500,Z1500⟩,⟨Z2316,(R (R Z5548 u93 93) u106 106),Z2316,Z2316⟩,⟨(R u121 Z2937 121),Z6434,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4198 u87 87) u93 93),Z7582,(R (R Z781 u15 15) u32 32)⟩,⟨Z1803,Z5163,Z1803,Z1803⟩,⟨(R u79 Z2440 79),(R (R Z5716 u106 106) u127 127),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6721,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3501,Z6933,(R u68 Z163 68)⟩,⟨(R u53 Z1038 53),(R Z4726 u127 127),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1985,(R Z5325 u91 91),Z1985,Z1985⟩,⟨Z2658,Z5841,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z361 68),Z3712,Z7296,(R u68 Z361 68)⟩,⟨Z1288,(R (R Z4821 u78 78) u93 93),Z1288,Z1288⟩,⟨Z2202,(R Z5445 u91 91),Z2202,Z2202⟩,⟨(R u117 Z2784 117),Z6226,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z621 u15 15),Z3881,Z7440,(R Z621 u15 15)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5071 u87 87),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2350,(R Z5570 u93 93),Z2350,Z2350⟩,⟨(R u57 Z2953 57),Z6494,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4302,Z7647,(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R Z5197 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 Z2466 64),Z5741,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨(R u64 Z3265 64),Z6766,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3566,Z6977,(R u1 Z182 1)⟩,⟨Z1100,(R Z4762 u78 78),Z1100,Z1100⟩,⟨Z2024,Z5355,Z2024,Z2024⟩,⟨Z2690,(R Z5872 u127 127),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z398 1),Z3750,Z7339,(R u1 Z398 1)⟩,⟨(R Z1338 u74 74),(R Z4851 u78 78),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2237,(R Z5488 u91 91),Z2237,Z2237⟩,⟨(R u53 Z2822 53),Z6298,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z666,(R Z4002 u78 78),Z7472,Z666⟩,⟨(R u65 Z1694 65),(R Z5093 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2366,Z5657,Z2366,Z2366⟩,⟨(R u57 Z3011 57),Z6557,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z901,(R (R Z4418 u93 93) u127 127),Z7683,Z901⟩,⟨(R u53 Z1874 53),(R (R (R Z5234 u87 87) u93 93) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2493,(R Z5765 u106 106),Z2493,Z2493⟩,⟨Z3337,Z6788,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z6796,(R u1 Z12 1)⟩,⟨Z913,Z4502,Z7723,Z913⟩,⟨(R u53 Z1888 53),(R Z5255 u87 87),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2503 u128 128),(R Z5771 u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3577,Z6997,(R u65 Z208 65)⟩,⟨Z1107,(R (R Z4768 u78 78) u87 87),Z1107,Z1107⟩,⟨Z2029,(R Z5363 u106 106),Z2029,Z2029⟩,⟨Z2706,Z5962,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z431 65),Z3776,Z7354,(R u65 Z431 65)⟩,⟨Z1349,(R Z4857 u78 78),Z1349,Z1349⟩,⟨Z2242,(R Z5497 u91 91),Z2242,Z2242⟩,⟨(R u56 Z2866 56),Z6318,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u10 Z671 10),(R (R Z4011 u78 78) u106 106),Z7479,(R u10 Z671 10)⟩,⟨Z1723,(R Z5104 u93 93),Z1723,Z1723⟩,⟨Z2382,(R Z5665 u106 106),Z2382,Z2382⟩,⟨(R u121 Z3027 121),Z6607,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,Z6835,(R u65 Z30 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z4586 u106 106) u127 127),Z7805,(R (R Z968 u87 87) u91 91)⟩,⟨Z1945,(R (R (R Z5276 u87 87) u106 106) u127 127),Z1945,Z1945⟩,⟨Z2579,(R Z5795 u127 127),Z2579,Z2579⟩⟩,⟨⟨Z264,Z3629,Z7192,Z264⟩,⟨Z1127,(R Z4787 u78 78),Z1127,Z1127⟩,⟨(R Z2080 u120 120),Z5387,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2735 53),Z6034,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z523,Z3803,Z7398,Z523⟩,⟨(R u96 Z1433 96),(R (R Z4875 u78 78) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2287,(R Z5535 u93 93),Z2287,Z2287⟩,⟨(R u57 Z2922 57),Z6382,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4130 u91 91),Z7528,(R u79 Z746 79)⟩,⟨Z1768,Z5140,Z1768,Z1768⟩,⟨Z2415,Z5695,Z2415,Z2415⟩,⟨Z3093,Z6674,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3469,Z6879,(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),Z4682,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1969,(R Z5310 u87 87),Z1969,Z1969⟩,⟨Z2613,Z5823,Z2613,Z2613⟩⟩,⟨⟨Z334,Z3675,Z7236,Z334⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z4807 u78 78) u91 91),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R u10 Z2149 10),Z5410,(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨Z2753,Z6178,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z580 68),Z3861,Z7424,(R u68 Z580 68)⟩,⟨Z1509,(R Z4895 u78 78),Z1509,Z1509⟩,⟨Z2322,(R Z5554 u93 93),Z2322,Z2322⟩,⟨(R u121 Z2942 121),Z6453,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4242 u87 87),Z7621,(R u79 Z791 79)⟩,⟨Z1815,Z5175,Z1815,Z1815⟩,⟨Z2455,Z5722,Z2455,Z2455⟩,⟨(R u64 Z3174 64),Z6729,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3531,Z6942,(R u68 Z168 68)⟩,⟨Z1076,(R Z4732 u127 127),Z1076,Z1076⟩,⟨Z2004,(R Z5331 u93 93),Z2004,Z2004⟩,⟨Z2666,(R Z5851 u127 127),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z372 68),Z3726,Z7303,(R u68 Z372 68)⟩,⟨(R u10 Z1302 10),(R (R Z4839 u78 78) u106 106),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2217,(R Z5462 u91 91),Z2217,Z2217⟩,⟨(R u117 Z2789 117),Z6253,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z654,Z3886,Z7448,Z654⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5077,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2355,(R (R Z5576 u93 93) u127 127),Z2355,Z2355⟩,⟨(R u121 Z2974 121),Z6522,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z879,(R Z4344 u91 91),Z7661,Z879⟩,⟨(R u68 Z1851 68),(R Z5205 u87 87),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 Z2471 64),Z5750,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6773,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z6814,(R u1 Z16 1)⟩,⟨Z917,(R Z4511 u127 127),Z7746,Z917⟩,⟨(R u117 Z1905 117),(R Z5260 u87 87),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2507,(R Z5776 u106 106),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z218 65),Z3585,Z7014,(R u65 Z218 65)⟩,⟨Z1114,(R (R Z4773 u78 78) u87 87),Z1114,Z1114⟩,⟨(R u56 Z2038 56),Z5371,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z2715 u120 120),Z5978,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u10 Z456 10),Z3783,Z7360,(R u10 Z456 10)⟩,⟨(R Z1364 u31 31),(R (R Z4861 u78 78) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2258,(R Z5506 u91 91),Z2258,Z2258⟩,⟨(R u64 (R u56 Z2870 56) 64),Z6334,(R u64 (R u56 Z2870 56) 64),(R u64 (R u56 Z2870 56) 64)⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4028 u78 78),Z7486,(R u95 (R u79 Z734 79) 95)⟩,⟨(R Z1734 u2 2),(R Z5108 u93 93),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5670 u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3060,Z6622,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3420,Z6844,(R u65 Z34 65)⟩,⟨(R u4 Z976 4),Z4616,Z7821,(R u4 Z976 4)⟩,⟨Z1950,(R Z5285 u87 87),Z1950,Z1950⟩,⟨Z2585,Z5802,Z2585,Z2585⟩⟩,⟨⟨Z277,Z3637,Z7199,Z277⟩,⟨Z1148,(R Z4791 u78 78),Z1148,Z1148⟩,⟨(R u57 Z2086 57),Z5391,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2739 117),Z6058,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z546,Z3809,Z7403,Z546⟩,⟨(R u96 Z1439 96),(R Z4880 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2292 u106 106),(R Z5540 u93 93),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2929 57),Z6406,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),Z4166,Z7542,(R u95 (R u79 Z750 79) 95)⟩,⟨Z1787,(R Z5148 u106 106),Z1787,Z1787⟩,⟨Z2428,(R Z5706 u127 127),Z2428,Z2428⟩,⟨(R Z3100 u128 128),Z6690,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3475,Z6905,(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),Z4704,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,(R Z5315 u91 91),Z1973,Z1973⟩,⟨Z2635,Z5830,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z341 4),Z3684,Z7251,(R u4 Z341 4)⟩,⟨(R u57 Z1244 57),(R (R Z4814 u78 78) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2157,(R Z5417 u127 127),Z2157,Z2157⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6194,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z592 68),Z3874,Z7429,(R u68 Z592 68)⟩,⟨Z1519,(R (R Z4902 u78 78) u127 127),Z1519,Z1519⟩,⟨Z2342,(R Z5561 u93 93),Z2342,Z2342⟩,⟨Z2946,Z6462,Z2946,Z2946⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4250 u87 87) u127 127),Z7636,(R u96 Z804 96)⟩,⟨(R u4 Z1822 4),Z5181,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2459,Z5726,Z2459,Z2459⟩,⟨(R Z3205 u128 128),Z6752,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3539,Z6964,(R u68 Z172 68)⟩,⟨Z1087,(R (R Z4754 u78 78) u93 93),Z1087,Z1087⟩,⟨Z2010,(R Z5335 u93 93),Z2010,Z2010⟩,⟨(R u56 Z2671 56),(R Z5856 u127 127),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u68 Z379 68),Z3732,Z7310,(R u68 Z379 68)⟩,⟨Z1316,(R Z4843 u78 78),Z1316,Z1316⟩,⟨Z2222,(R (R Z5471 u91 91) u106 106),Z2222,Z2222⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6270,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u10 Z659 10),(R (R Z3982 u78 78) u87 87),Z7461,(R u10 Z659 10)⟩,⟨(R u96 Z1649 96),Z5081,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2359,(R Z5584 u93 93),Z2359,Z2359⟩,⟨(R u121 Z2981 121),Z6541,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z888 u2 2),(R Z4374 u93 93),Z7667,(R Z888 u2 2)⟩,⟨(R u68 Z1859 68),(R (R (R Z5221 u87 87) u91 91) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2481,(R Z5755 u106 106),Z2481,Z2481⟩,⟨(R u64 (R Z3287 u32 32) 64),Z6777,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z6821,(R u65 Z21 65)⟩,⟨Z935,(R Z4552 u127 127),Z7756,Z935⟩,⟨(R u117 Z1913 117),(R Z5266 u87 87),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5781 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z242,Z3591,Z7025,Z242⟩,⟨Z1119,(R (R Z4777 u78 78) u87 87),Z1119,Z1119⟩,⟨Z2060,(R Z5375 u106 106),Z2060,Z2060⟩,⟨(R u53 Z2722 53),Z5990,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u10 (R Z464 u2 2) 10),Z3789,Z7379,(R u10 (R Z464 u2 2) 10)⟩,⟨Z1397,(R (R Z4866 u78 78) u106 106),Z1397,Z1397⟩,⟨Z2267,(R (R Z5522 u93 93) u106 106),Z2267,Z2267⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6350,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4042 u78 78),Z7506,(R u79 Z738 79)⟩,⟨(R Z1738 u2 2),(R Z5113 u93 93),(R Z1738 u2 2),(R Z1738 u2 2)⟩,⟨Z2402,Z5680,Z2402,Z2402⟩,⟨(R u64 Z3070 64),Z6642,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3427,Z6859,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z4644,Z7837,(R u4 Z984 4)⟩,⟨Z1959,(R (R Z5291 u87 87) u127 127),Z1959,Z1959⟩,⟨Z2601,Z5809,Z2601,Z2601⟩⟩,⟨⟨(R Z302 u15 15),Z3644,Z7217,(R Z302 u15 15)⟩,⟨Z1182,(R Z4796 u78 78),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5397,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2743 117),Z6074,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3833,Z7411,(R u4 Z555 4)⟩,⟨(R Z1471 u31 31),(R Z4884 u78 78),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2299,(R (R Z5544 u93 93) u106 106),Z2299,Z2299⟩,⟨(R u121 Z2933 121),Z6422,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z773,(R Z4186 u127 127),Z7572,Z773⟩,⟨Z1791,(R Z5154 u106 106),Z1791,Z1791⟩,⟨(R u79 Z2434 79),(R Z5710 u106 106),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R Z3104 u128 128),Z6714,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3495,Z6915,(R u68 Z160 68)⟩,⟨Z1023,Z4722,Z1023,Z1023⟩,⟨Z1977,(R Z5320 u91 91),Z1977,Z1977⟩,⟨Z2647,(R Z5837 u127 127),Z2647,Z2647⟩⟩,⟨⟨(R u4 Z351 4),Z3696,Z7287,(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),(R (R Z4818 u78 78) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2195,(R (R Z5429 u91 91) u93 93),Z2195,Z2195⟩,⟨(R u53 Z2761 53),Z6214,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z618,Z3878,Z7434,Z618⟩,⟨(R u96 Z1541 96),(R Z5065 u87 87),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2347,(R Z5566 u93 93),Z2347,Z2347⟩,⟨(R u57 Z2950 57),Z6480,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4276 u106 106),Z7644,(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),Z5190,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2463,Z5732,Z2463,Z2463⟩,⟨Z3209,Z6761,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3548,Z6974,(R u1 Z176 1)⟩,⟨Z1095,(R Z4759 u78 78),Z1095,Z1095⟩,⟨Z2020,Z5352,Z2020,Z2020⟩,⟨(R u56 Z2679 56),Z5866,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z3738,Z7333,(R u10 (R u1 Z392 1) 10)⟩,⟨(R Z1335 u74 74),(R (R Z4848 u78 78) u127 127),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2233,(R Z5485 u91 91),Z2233,Z2233⟩,⟨(R u53 Z2819 53),Z6282,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u10 Z663 10),(R Z3988 u78 78),Z7468,(R u10 Z663 10)⟩,⟨Z1680,(R Z5087 u127 127),Z1680,Z1680⟩,⟨Z2363,Z5654,Z2363,Z2363⟩,⟨(R u57 Z3002 57),Z6550,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z895,(R Z4410 u93 93),Z7675,Z895⟩,⟨(R u68 Z1864 68),(R (R Z5230 u87 87) u93 93),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2487,(R (R Z5760 u106 106) u127 127),Z2487,Z2487⟩,⟨Z3327,Z6783,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,Z6826,(R u65 Z26 65)⟩,⟨Z947,(R Z4566 u106 106),Z7763,Z947⟩,⟨Z1935,(R (R Z5270 u87 87) u106 106),Z1935,Z1935⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5788 u106 106) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z250 u2 2),Z3596,Z7186,(R Z250 u2 2)⟩,⟨Z1123,(R (R Z4782 u78 78) u87 87),Z1123,Z1123⟩,⟨Z2071,(R (R Z5381 u106 106) u127 127),Z2071,Z2071⟩,⟨(R u53 Z2728 53),Z6010,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3797,Z7385,(R Z515 u15 15)⟩,⟨(R Z1419 u32 32),(R Z4870 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2275,(R Z5529 u93 93),Z2275,Z2275⟩,⟨(R u57 Z2914 57),Z6362,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4048 u78 78) u127 127),Z7516,(R u79 Z742 79)⟩,⟨(R Z1762 u106 106),Z5132,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2407,(R Z5686 u127 127),Z2407,Z2407⟩,⟨Z3086,Z6661,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3445,Z6871,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R Z4670 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1964,(R Z5300 u87 87),Z1964,Z1964⟩,⟨Z2608,(R Z5816 u127 127),Z2608,Z2608⟩⟩,⟨⟨(R Z307 u15 15),Z3651,Z7230,(R Z307 u15 15)⟩,⟨(R u56 Z1198 56),(R (R Z4801 u78 78) u91 91),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u121 Z2126 121),(R Z5402 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2748 117),Z6088,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3840,Z7418,(R u4 Z563 4)⟩,⟨Z1505,(R Z4889 u78 78),Z1505,Z1505⟩,⟨Z2318,(R (R Z5549 u93 93) u106 106),Z2318,Z2318⟩,⟨(R u121 Z2938 121),Z6436,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4206 u87 87),Z7586,(R (R Z782 u15 15) u32 32)⟩,⟨Z1805,Z5166,Z1805,Z1805⟩,⟨(R u79 Z2442 79),Z5717,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6723,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3503,Z6934,(R u68 Z164 68)⟩,⟨(R u53 Z1043 53),(R Z4727 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1986,(R (R Z5326 u91 91) u127 127),Z1986,Z1986⟩,⟨Z2660,(R Z5842 u127 127),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z365 68),Z3713,Z7297,(R u68 Z365 68)⟩,⟨(R u10 Z1291 10),(R (R Z4823 u78 78) u93 93),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨Z2207,(R Z5451 u91 91),Z2207,Z2207⟩,⟨(R u117 Z2785 117),Z6228,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3882,Z7441,(R u79 Z638 79)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z5072 u87 87) u127 127),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2351,(R (R Z5571 u93 93) u127 127),Z2351,Z2351⟩,⟨(R u57 Z2954 57),Z6502,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4306,Z7648,(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),(R (R Z5198 u87 87) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2467,(R Z5742 u127 127),Z2467,Z2467⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6767,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3568,Z6978,(R u1 Z186 1)⟩,⟨Z1101,(R Z4763 u78 78),Z1101,Z1101⟩,⟨Z2025,Z5356,Z2025,Z2025⟩,⟨Z2694,Z5914,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),Z3756,Z7341,(R u65 Z424 65)⟩,⟨(R Z1339 u74 74),(R Z4852 u78 78),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2238,(R Z5491 u91 91),Z2238,Z2238⟩,⟨(R u117 Z2844 117),Z6302,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z667,(R Z4003 u78 78),Z7474,Z667⟩,⟨(R u65 Z1698 65),(R Z5094 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2367,Z5660,Z2367,Z2367⟩,⟨(R u57 Z3012 57),Z6561,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z903,(R (R Z4419 u93 93) u127 127),Z7685,Z903⟩,⟨(R u53 Z1877 53),(R Z5247 u87 87),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2495,(R Z5766 u106 106),Z2495,Z2495⟩,⟨Z3339,Z6789,Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39752 ok39752)
