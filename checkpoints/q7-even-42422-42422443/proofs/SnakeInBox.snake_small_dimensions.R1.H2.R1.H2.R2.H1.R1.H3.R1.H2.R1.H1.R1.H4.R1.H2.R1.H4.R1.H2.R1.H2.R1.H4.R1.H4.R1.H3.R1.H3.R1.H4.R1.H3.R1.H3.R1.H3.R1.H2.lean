import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s31598 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3227973) (lf 936830091722489876) (lf 90119)) (node (lf 7046832169) (lf 1026938371845161046) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 8855355989767643299894) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958115) (lf 1022425977131155478) (lf 1958115) (lf 1958115))) (node (node (lf 2885787659) (lf 3359091) (lf 8117396137233185439766) (lf 2885787659)) (node (lf 12550856883) (lf 7527091331768779194412) (lf 12550856883) (lf 12550856883)) (node (lf 16443416725) (lf 1117004865827618892) (lf 16443416725) (lf 16443416725)) (node (lf 958547) (lf 96763667513392) (lf 958547) (lf 958547))) (node (node (lf 1220629) (lf 14227767301) (lf 882809985133166624) (lf 1220629)) (node (lf 101717107974313) (lf 12214452278) (lf 101717107974313) (lf 101717107974313)) (node (lf 121510733455565) (lf 9371927890719907987540) (lf 121510733455565) (lf 121510733455565)) (node (lf 9372063017957162926262) (lf 7674485122781442850828) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6375612431) (lf 1026922978548154426) (lf 936856480001851452) (lf 6375612431)) (node (lf 97926090784102505085681668) (lf 136355548954736) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798886) (lf 124808529403984) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293449) (lf 8191048001141289992206) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3211601) (lf 7305793440084505690132) (lf 1597579)) (node (lf 11611234443) (lf 1144034161180262490) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 9371927874227233570870) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 1022431474957811738) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731940491) (lf 3416479) (lf 7305793441184017317910) (lf 9731940491)) (node (lf 101716973740181) (lf 8486421102795223040044) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430036119) (lf 8855419052257054507084) (lf 14430036119) (lf 14430036119)) (node (lf 2056403) (lf 1130525564609478712) (lf 2056403) (lf 2056403))) (node (node (lf 118209782145171) (lf 16107217008) (lf 999913472794427424) (lf 118209782145171)) (node (lf 34638710399003) (lf 126456320278586) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451407) (lf 8412697199984778100822) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007707) (lf 936825693675978764) (lf 1007707) (lf 1007707))) (node (node (lf 3422855203) (lf 1035940073407561804) (lf 8560226107782356140102) (lf 3422855203)) (node (lf 98531217785703672605851654) (lf 9371783757939645825076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 1044959917515800588) (lf 62129454243913) (lf 62129454243913)) (node (lf 3211553) (lf 8117306060842591354894) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3391835) (lf 8117261029244364079126) (lf 188423)) (node (lf 90673421238059478307602444) (lf 1135039056553410672) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948553) (lf 9371864826031473524794) (lf 16174948553) (lf 16174948553)) (node (lf 1957999) (lf 124809334456352) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 136348502523909) (lf 999883785980084250) (lf 1140973581)) (node (lf 65425170161703) (lf 9371900847131911159852) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711852185) (lf 9298276018015710412876) (lf 16711852185) (lf 16711852185)) (node (lf 7852433461) (lf 124809468690492) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 963869285364187188) (lf 936838887815741476) (lf 12416393365)) (node (lf 68723570860077) (lf 15435874382) (lf 68723570860077) (lf 68723570860077)) (node (lf 14899970256) (lf 9150612001129799385178) (lf 14899970256) (lf 14899970256)) (node (lf 139105000063196) (lf 8117459182130410602508) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 99517413499043) (lf 119855827861582) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 8855401024664405458996) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 1022431474152505358) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375405) (lf 936826793187835918) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3408231) (lf 738672806287671318) (lf 1384583)) (node (lf 11879686313) (lf 125355869110316) (lf 11879686313) (lf 11879686313)) (node (lf 51132995625029) (lf 9150566947541339553850) (lf 51132995625029) (lf 51132995625029)) (node (lf 7583965233) (lf 1044959919126413348) (lf 7583965233) (lf 7583965233))) (node (node (lf 936845489248256140) (lf 1116987274648551468) (lf 999890383049900064) (lf 936845489248256140)) (node (lf 135802505322663) (lf 9371981911925203976236) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675162) (lf 1117018059967332430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121147447) (lf 1022431477910601798) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832328845) (lf 1026920779659116598) (lf 7674737344151785357360) (lf 14832328845)) (node (lf 1556656) (lf 138552827412566) (lf 1556656) (lf 1556656)) (node (lf 130307766132933) (lf 9298240002412830916708) (lf 130307766132933) (lf 130307766132933)) (node (lf 8523849841) (lf 7010438366023221690382) (lf 8523849841) (lf 8523849841))) (node (node (lf 127005875314855) (lf 1026937272199315540) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 9298194940028278063156) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 1022425976996937748) (lf 893027) (lf 893027)) (node (lf 3211577) (lf 8560226076996030562318) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 7231862348601457147924) (lf 548899)) (node (lf 12416524455) (lf 1144031962157006934) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 954863182198456374) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 1022438071759241238) (lf 1859787) (lf 1859787))) (node (node (lf 13624254603) (lf 3506547) (lf 882787994900594710) (lf 13624254603)) (node (lf 12550824083) (lf 9371765739143089799212) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 8043735291414593568844) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 1130517867491098672) (lf 679987) (lf 679987))) (node (node (lf 83418980840614172431630340) (lf 14362386518) (lf 999903577189629984) (lf 83418980840614172431630340)) (node (lf 12416639129) (lf 125356540198966) (lf 12416639129) (lf 12416639129)) (node (lf 16980353237) (lf 9298185950421209350228) (lf 16980353237) (lf 16980353237)) (node (lf 8121032761) (lf 7305577262904345001996) (lf 8121032761) (lf 8121032761))) (node (node (lf 6375563287) (lf 1116994970222804997) (lf 1044957166320730172) (lf 6375563287)) (node (lf 125907840311491) (lf 139654620758136) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 124803965255692) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244301) (lf 828740400520101902) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 8560181044298291658772) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1117018059967332357) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 9298194941127789690934) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315497005) (lf 124805575901216) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835723) (lf 3539325) (lf 8560181045397803286550) (lf 112711552835723)) (node (lf 134702591025301) (lf 9371864818334892130348) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 8486529206778466173004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 124807723647036) (lf 1728691) (lf 1728691))) (node (node (lf 963870386017198214) (lf 16644104312) (lf 1044957166320730144) (lf 963870386017198214)) (node (lf 94905178124558541550600218) (lf 139650460008506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376054863) (lf 9371927891819419615318) (lf 6376054863) (lf 6376054863)) (node (lf 2056411) (lf 738667308729532428) (lf 2056411) (lf 2056411))) (node (node (lf 12013838499) (lf 1117004866700378188) (lf 8560289163674697580624) (lf 12013838499)) (node (lf 1035937878814244998) (lf 9371864822732938641460) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454227497) (lf 1022401787338113038) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326241) (lf 747675607495917582) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1237127) (lf 3539291) (lf 747680004065984534) (lf 1237127)) (node (lf 97318390243469) (lf 1135043454599921784) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1116994970222968890) (lf 5839167571) (lf 5839167571)) (node (lf 8523735143) (lf 1022408385884373028) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 810742499986800684) (lf 828746997858500634) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 9298122878036193493036) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1117009263874179150) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 138004279394364) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107389979) (lf 1116991671687872517) (lf 7674728330355460833316) (lf 6107389979)) (node (lf 4228341815) (lf 17046683726) (lf 4228341815) (lf 4228341815)) (node (lf 811075) (lf 9298194960918998990938) (lf 811075) (lf 811075)) (node (lf 8523604031) (lf 666610812324053006) (lf 8523604031) (lf 8523604031))) (node (node (lf 125906229502117) (lf 126452763508814) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 8412697181293080428596) (lf 1646789) (lf 1646789)) (node (lf 132506789388489) (lf 1022399588717477908) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211569) (lf 7231979438893234110478) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384581) (lf 3228009) (lf 6789149499130388987926) (lf 1384581)) (node (lf 132503030833297) (lf 139649520484396) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308438262509879316) (lf 9150611983537613340730) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856721) (lf 124805710315558) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 12080685108) (lf 1044931877552914464) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 9372062976718496792620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1117024657037197390) (lf 1810525) (lf 1810525)) (node (lf 7986798679) (lf 1022438075651555408) (lf 7986798679) (lf 7986798679))) (node (node (lf 14765211796) (lf 1080963975187660854) (lf 8560289146082511536176) (lf 14765211796)) (node (lf 13356277955) (lf 136354072559706) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 9372081021903331885156) (lf 128108474179749) (lf 128108474179749)) (node (lf 211114689265776) (lf 8117243010447808053262) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 8486322021408760414342) (lf 1080980467862077524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (node (lf 1007727) (lf 1044959918052671508) (lf 1007727) (lf 1007727)) (node (lf 3326265) (lf 5682272796012252938260) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 7674638249566820237332) (lf 1335429)) (node (lf 15637749925) (lf 1080983766262743130) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629901) (lf 9150539923744552026166) (lf 130306960629901) (lf 130306960629901)) (node (lf 1663147) (lf 1044959918186889238) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 3408249) (lf 999881586957058070) (lf 11476885643)) (node (lf 33538930286613) (lf 8043618180232095678508) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 9298113888429124780108) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 101161714024504) (lf 2007267) (lf 2007267))) (node (node (lf 14295408787) (lf 14630838362) (lf 990899676335603744) (lf 14295408787)) (node (lf 12416622761) (lf 138550679928886) (lf 12416622761) (lf 12416622761)) (node (lf 2072797) (lf 9298194957620464107604) (lf 2072797) (lf 2072797)) (node (lf 16712130745) (lf 7674521151578461880332) (lf 16712130745) (lf 16712130745))) (node (node (lf 4228046863) (lf 1144016568860000314) (lf 7674737355146901635140) (lf 4228046863)) (node (lf 8412634141899923931268) (lf 9297978767246163886132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 1022418279878557708) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3178773) (lf 891790796242812942) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3490133) (lf 693636808134836246) (lf 303109)) (node (lf 33538393350181) (lf 1144039658604183652) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 9372062982216054931510) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 6644269088) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 792718200034033690) (lf 7527046280383705464964)) (node (lf 1098979476296319124) (lf 1080958476085739564) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14430150809) (lf 9371972922318135263308) (lf 14430150809) (lf 14430150809)) (node (lf 8121131109) (lf 138001997414460) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214797335) (lf 17046683653) (lf 8560036937906308562980) (lf 2214797335)) (node (lf 105015911211163) (lf 131955086458956) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587355) (lf 9298194958719975735382) (lf 17114587355) (lf 17114587355)) (node (lf 8389566525) (lf 8560081960708442816524) (lf 8389566525) (lf 8389566525))) (node (node (lf 1351717) (lf 1144026463994478597) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1144013269854961716) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 1022408384407977998) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 8560081961807954444302) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598033) (lf 3318163) (lf 855766396733489174) (lf 598033)) (node (lf 1062946280693907620) (lf 1144052852273938439) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698586323) (lf 9150539925943575281722) (lf 14698586323) (lf 14698586323)) (node (lf 17114734831) (lf 137999715631140) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436088337) (lf 918828890909671468) (lf 8560226083593100328986) (lf 5436088337)) (node (lf 105015777091751) (lf 9150566939844758159404) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 1135024762163740750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443547861) (lf 1130525565012131902) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698111123) (lf 918834388467810358) (lf 8117504231320823922724) (lf 14698111123)) (node (lf 12819325111) (lf 131955623329876) (lf 12819325111) (lf 12819325111)) (node (lf 1859779) (lf 9372026973210245202010) (lf 1859779) (lf 1859779)) (node (lf 140204310257855) (lf 7674512145478718750734) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412526040113556504708) (lf 136348368306254) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908937) (lf 9371927873127721943092) (lf 1908937) (lf 1908937)) (node (lf 136905372803273) (lf 1022408384810631188) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391797) (lf 8191210130727875624974) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646737) (lf 3391851) (lf 7010555464011580047382) (lf 1646737)) (node (lf 1466419) (lf 7822230229749414133804) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 9372026955618059157562) (lf 14832804051) (lf 14832804051)) (node (lf 1085498367919587536) (lf 1022425978204897318) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 12214919222) (lf 1044936275599491104) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 112162266251316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 1144052852273938510) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712130791) (lf 1022439175968505948) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214813719) (lf 1135007170716205110) (lf 1044936275599523896) (lf 2214813719)) (node (lf 14161600707) (lf 131956697071716) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 9298276032309361573990) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227907) (lf 6493947546356924235790) (lf 3227907) (lf 3227907))) (node (node (lf 2751782949) (lf 1135023663256404052) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 837769591484006454) (lf 51132727140365) (lf 51132727140365)) (node (lf 811051) (lf 1130494776001740822) (lf 811051) (lf 811051)) (node (lf 3473723) (lf 7010438369321756573716) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335431) (lf 3359055) (lf 8560117993903508357140) (lf 1335431)) (node (lf 1400875) (lf 1117012563415990362) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 9371909859828724056118) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389533805) (lf 84669039607834) (lf 8389533805) (lf 8389533805))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 7674701301061115166742) (lf 9887652990688889487364)) (node (lf 93091568025198314593337364) (lf 9371783753541599313964) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 8855401037858544992332) (lf 14967038151) (lf 14967038151)) (node (lf 2023651) (lf 1022425979412856888) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 15435874309) (lf 990900775847247904) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 116560715481146) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 9372026969911710318676) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 747674506507845644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 158331889188880) (lf 954875280248963148) (lf 8560226106682844512324) (lf 158331889188880)) (node (lf 1630279) (lf 7822257255745224917044) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1022425976460066828) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293461) (lf 1044913185855111182) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1351813) (lf 3473751) (lf 7010456384819777716246) (lf 1351813)) (node (lf 90671650296583557193433100) (lf 1135033558861054054) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027432137) (lf 8412634134196832010298) (lf 14027432137) (lf 14027432137)) (node (lf 16980484301) (lf 138001460477984) (lf 16980484301) (lf 16980484301))) (node (node (lf 79174434898054) (lf 3244417) (lf 882790193923620890) (lf 79174434898054)) (node (lf 1499191) (lf 7896161321232462676012) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 9371981929517390020684) (lf 1745097) (lf 1745097)) (node (lf 8389566549) (lf 120952923586620) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825475609) (lf 837768495797583924) (lf 8117396144929766834212) (lf 3825475609)) (node (lf 1126002723126591642) (lf 14227767374) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827037) (lf 9298276023513268551766) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 7674701295563557027852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274378863047984037892) (lf 116557292929102) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 9150539922645040398388) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205353373736) (lf 78071969841166) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211559) (lf 7674674275065304383502) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 990874387567869974) (lf 79791760605869320014184452)) (node (lf 1062946280693858444) (lf 102266124582956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 9150548933142830039098) (lf 14698569923) (lf 14698569923)) (node (lf 62129856913489) (lf 1022425978070679588) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940559) (lf 1026915282100977708) (lf 936838887815544864) (lf 14026940559)) (node (lf 135802102669463) (lf 9371972904725949218860) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350171) (lf 1135026961187029070) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023543) (lf 1022431477776384068) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 100064618463286) (lf 8560280133385698639910) (lf 120409073868939)) (node (lf 139650796044470) (lf 119861129461846) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 8855473108646722584676) (lf 57731139018789) (lf 57731139018789)) (node (lf 1148555360443547838) (lf 6124994650483552600078) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10847144904496058220550) (lf 139647037456462) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107553867) (lf 9298185932829023305780) (lf 6107553867) (lf 6107553867)) (node (lf 8855486620552901755048) (lf 124804502355988) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408183) (lf 8191246159524894654478) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7379454317793767374980) (lf 3285391) (lf 828744798835245078) (lf 7379454317793767374980)) (node (lf 12282405043) (lf 8855247897879028072492) (lf 12282405043) (lf 12282405043)) (node (lf 14832804037) (lf 954875276826361932) (lf 14832804037) (lf 14832804037)) (node (lf 1085498367650955440) (lf 1130524463889874982) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161207443) (lf 13691314252) (lf 114354578489376) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 138550545711156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853205) (lf 9371909876321398472788) (lf 14832853205) (lf 14832853205)) (node (lf 17114783959) (lf 5534662810227242549260) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214780943) (lf 102263507501114) (lf 7674737348549831868472) (lf 2214780943)) (node (lf 55531042021443) (lf 131956831289446) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 9372081028500401651824) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 7231817309306648477710) (lf 3178761) (lf 3178761))) (node (node (lf 3288670245) (lf 1144030862645379156) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939107644646129676) (lf 9297996782744185028662) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941731) (lf 82470016352278) (lf 1941731) (lf 1941731)) (node (lf 3350935) (lf 693635708623208468) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 999880487445200916) (lf 155655)) (node (lf 7046897705) (lf 1035945571099918422) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849485) (lf 9150503894947532996662) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 1130512368188047382) (lf 2056431) (lf 2056431))) (node (node (lf 9597722763) (lf 3391859) (lf 8191183113528157863958) (lf 9597722763)) (node (lf 12282388643) (lf 819749695416352812) (lf 12282388643) (lf 12282388643)) (node (lf 134704470204565) (lf 1135019264605536332) (lf 134704470204565) (lf 134704470204565)) (node (lf 974931) (lf 1022424879364341808) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 14228168788) (lf 891817184522125344) (lf 46732801155093)) (node (lf 101717107974297) (lf 116560447045686) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853205) (lf 8486529211176512684116) (lf 14832853205) (lf 14832853205)) (node (lf 2039929) (lf 8117206980551277395980) (lf 2039929) (lf 2039929))) (node (node (lf 6375858209) (lf 1026922978682372154) (lf 990899676335603772) (lf 6375858209)) (node (lf 97926681079912863791333380) (lf 138554572243056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 1022395190134030348) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326217) (lf 738668406630514702) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3244369) (lf 7674728321559367811092) (lf 1335443)) (node (lf 12550758563) (lf 1035953267681312868) (lf 12550758563) (lf 12550758563)) (node (lf 61029271347279) (lf 8486529194683838267446) (lf 61029271347279) (lf 61029271347279)) (node (lf 7315693613) (lf 1022439171539320858) (lf 7315693613) (lf 7315693613))) (node (node (lf 112709673787531) (lf 3441021) (lf 7674728322658879438870) (lf 112709673787531)) (node (lf 99517816152213) (lf 8855355984270085161004) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 9150566957436944203852) (lf 16577650839) (lf 16577650839)) (node (lf 2056371) (lf 1044959920468590648) (lf 2056371) (lf 2056371))) (node (node (lf 819738705199775878) (lf 16107233392) (lf 1044949469739221024) (lf 819738705199775878)) (node (lf 33539064422427) (lf 131953878499386) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087631) (lf 8855419057754612645974) (lf 6376087631) (lf 6376087631)) (node (lf 1007675) (lf 990868890009731084) (lf 1007675) (lf 1007675))) (node (node (lf 87650737709102135901454371) (lf 1035940073541779532) (lf 8191345269503022563398) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 8043699249423435006004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 1022398488803180558) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244321) (lf 8191093037137563779086) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3440987) (lf 8191048005539336503318) (lf 319495)) (node (lf 97318390292645) (lf 1144046255673950320) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948497) (lf 954865381221711930) (lf 16174948497) (lf 16174948497)) (node (lf 7584211047) (lf 124809468690464) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 11543814188) (lf 1044919782924877850) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 8043744281021662281772) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2040009) (lf 9372062994310682837068) (lf 2040009) (lf 2040009)) (node (lf 16980582645) (lf 138003608223804) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253525) (lf 1026919680013271092) (lf 990882084149493796) (lf 1253525)) (node (lf 68723570810925) (lf 16107044942) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 9371972930014716657754) (lf 1859683) (lf 1859683)) (node (lf 1139548161054703836) (lf 8560226075896518934540) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125906229436579) (lf 125351037091845) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646791) (lf 9150548929844295155764) (lf 1646791) (lf 1646791)) (node (lf 132506789404841) (lf 1022439170734014478) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440941) (lf 990869989521588238) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646727) (lf 3424615) (lf 7010501420816051503126) (lf 1646727)) (node (lf 132503030833321) (lf 131952938975276) (lf 132503030833321) (lf 132503030833321)) (node (lf 64327672045637) (lf 9298140900131284402234) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225344864161882050265136) (lf 1022413883576811558) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1204243) (lf 1135001673023848492) (lf 1044926379994693664) (lf 1204243)) (node (lf 135802505322647) (lf 9298239971626505338924) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029609626) (lf 1144039658134208590) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800679) (lf 1022438074980466758) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832279693) (lf 1035927978779656246) (lf 8117504237917893689392) (lf 14832279693)) (node (lf 12752191664) (lf 139652339056726) (lf 12752191664) (lf 12752191664)) (node (lf 130307766132901) (lf 9372026978707803340900) (lf 130307766132901) (lf 130307766132901)) (node (lf 8523817073) (lf 7231799294908138962958) (lf 8523817073) (lf 8523817073))) (node (node (lf 127005875298467) (lf 1026937272333533268) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698504387) (lf 9371981916323250487348) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 1022431474555158548) (lf 893003) (lf 893003)) (node (lf 3227961) (lf 8191345238716696985614) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7674584206371291693076) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1026940568519524357) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 1026920777310126134) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859755) (lf 999881587292880918) (lf 1859755) (lf 1859755))) (node (node (lf 10403045515) (lf 3539315) (lf 891795194289553430) (lf 10403045515)) (node (lf 6863008549520194945170) (lf 837764093925867564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248672326) (lf 8486457149184428113996) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 111830139851395718072385586) (lf 1022438073504071728) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981059645083369476) (lf 14362402902) (lf 1044939574134423584) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 126456051843126) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 9371972926716181774420) (lf 1810645) (lf 1810645)) (node (lf 13872496543863466164280) (lf 675616912067182604) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228079631) (lf 1116994971095728186) (lf 7674728344649111994430) (lf 4228079631)) (node (lf 125908377182403) (lf 139654889193596) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 1022407284762116108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 78069352366094) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3391829) (lf 8560226080294565445652) (lf 1089541)) (node (lf 33538124898341) (lf 1117018060974129252) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 9371981917422762115126) (lf 1712209) (lf 1712209)) (node (lf 16175177957) (lf 124805710135328) (lf 16175177957) (lf 16175177957))) (node (node (lf 11611021453) (lf 3359103) (lf 8560226081394077073430) (lf 11611021453)) (node (lf 134702322458773) (lf 954857684640317484) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761493) (lf 8855464088253328293964) (lf 1761493) (lf 1761493)) (node (lf 9224480056518695862450) (lf 138001863180348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963870385950048390) (lf 16912449541) (lf 747687702123823140) (lf 963870385950048390)) (node (lf 94905178115550791936065562) (lf 116561923440716) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523604055) (lf 9298185951520720978006) (lf 8523604055) (lf 8523604055)) (node (lf 2056379) (lf 7231862344203410636812) (lf 2056379) (lf 2056379))) (node (node (lf 11476983971) (lf 1117004866834595916) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 1080962874132250676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 1130488178395004942) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359011) (lf 8560036925811680657422) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1368199) (lf 3195229) (lf 792716001010778134) (lf 1368199)) (node (lf 130304007577765) (lf 1144050653720461432) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 1135009369000886330) (lf 6107603027) (lf 6107603027)) (node (lf 7449927759) (lf 1022418281489170468) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 819749699241558060) (lf 999883785980313626) (lf 3288473613)) (node (lf 105015777091763) (lf 9371909854331165917228) (lf 105015777091763) (lf 105015777091763)) (node (lf 52233044189211) (lf 1135023662652096590) (lf 52233044189211) (lf 52233044189211)) (node (lf 16980549861) (lf 1022424880303865918) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738707987) (lf 1116991672695062580) (lf 8117450188125295378468) (lf 50031738707987)) (node (lf 69823216705591) (lf 117661971955796) (lf 69823216705591) (lf 69823216705591)) (node (lf 811043) (lf 9371981937213971415130) (lf 811043) (lf 811043)) (node (lf 69826975227999) (lf 6789068429939049660430) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6641602578041397330052) (lf 126452897726542) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012101) (lf 8486484157588052852788) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 1022401787740766228) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260721) (lf 7305766415188206534670) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1646725) (lf 3309929) (lf 747680005542428694) (lf 1646725)) (node (lf 16174686377) (lf 6715425585324827770924) (lf 16174686377) (lf 16174686377)) (node (lf 12544308434414017740820) (lf 9298185936127558189114) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507057856689) (lf 137999849848870) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5570207763) (lf 12080701492) (lf 101159096746016) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 9372080991117006307372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294605) (lf 1135039055815114830) (lf 51133398294605) (lf 51133398294605)) (node (lf 7986798647) (lf 1022439175163199568) (lf 7986798647) (lf 7986798647))) (node (node (lf 14765211788) (lf 1116992772072472630) (lf 936849882932019256) (lf 14765211788)) (node (lf 13624713411) (lf 138553095848026) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 9150666050922397696102) (lf 130307497435301) (lf 130307497435301)) (node (lf 211114689233008) (lf 8191029986742780477454) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 1035927981128999046) (lf 1117009263874179077) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132458688581) (lf 9298276004821570879540) (lf 51132458688581) (lf 51132458688581)) (node (lf 909387) (lf 1022401787874983958) (lf 909387) (lf 909387)) (node (lf 3359035) (lf 675621310113693716) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 8560081965106489327636) (lf 1597573)) (node (lf 12416589993) (lf 1080983766396960858) (lf 12416589993) (lf 12416589993)) (node (lf 8707854109071898132676) (lf 9298113876334496874550) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 124804904779802) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13624369291) (lf 3424633) (lf 1044917583901851670) (lf 13624369291)) (node (lf 31339638464533) (lf 8855274919476792344620) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038163) (lf 9371900864724097204300) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 124806918275128) (lf 2007251) (lf 2007251))) (node (node (lf 12147957909) (lf 15301640197) (lf 999906875724562464) (lf 12147957909)) (node (lf 12416622745) (lf 139650191573046) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717709) (lf 9371981933915436531796) (lf 139103053717709) (lf 139103053717709)) (node (lf 16712114409) (lf 8117243009348296425484) (lf 16712114409) (lf 16712114409))) (node (node (lf 6375530511) (lf 112159112151116) (lf 8117459212916736180292) (lf 6375530511)) (node (lf 8412670170696942895236) (lf 9371765743541136310324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076843046387410583718) (lf 76972458213388) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195157) (lf 936826793187606542) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3359063) (lf 6493947550754970746902) (lf 565253)) (node (lf 26941055082509) (lf 1144039658738401380) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396576851988690042896) (lf 9372080996614564446262) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484325) (lf 15234203680) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 3473791) (lf 828746997589868570) (lf 1171471)) (node (lf 9002839869819446395028) (lf 1116987273641574444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761481) (lf 8855473095452583051340) (lf 1761481) (lf 1761481)) (node (lf 8121131093) (lf 114355853721660) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825410071) (lf 17046741118) (lf 792723698397610020) (lf 3825410071)) (node (lf 1126004372998078634) (lf 136353133035596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17114587351) (lf 9371981935014948159574) (lf 17114587351) (lf 17114587351)) (node (lf 8389501021) (lf 7231952416195958210572) (lf 8389501021) (lf 8389501021))) (node (node (lf 55528894308389) (lf 1144026464464650316) (lf 55528894308389) (lf 55528894308389)) (node (lf 4899528773) (lf 7896161325630509187124) (lf 4899528773) (lf 4899528773)) (node (lf 108807456308923179341512744) (lf 1130494775464869902) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260709) (lf 828740400788733966) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335897) (lf 3514795) (lf 882787994900365334) (lf 335897)) (node (lf 8707655931444491223180) (lf 1144052852877934716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 9298113878533520130106) (lf 14295916739) (lf 14295916739)) (node (lf 17114718439) (lf 1022421580024102948) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 94566926106668) (lf 8560289133987883630618) (lf 5436219409)) (node (lf 105015777091735) (lf 9298140892434703007788) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357895706) (lf 1144031961552699470) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443547829) (lf 1044959920871243838) (lf 16443547829) (lf 16443547829))) (node (node (lf 12550627467) (lf 918834388602028086) (lf 8560280132286187012132) (lf 12550627467)) (node (lf 17114325179) (lf 136353669906516) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 9298276025712291807322) (lf 1859747) (lf 1859747)) (node (lf 140203773386943) (lf 8117234003248553295886) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526040113757855876) (lf 136348502523982) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 8486529193584326639668) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1022413882368851988) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424565) (lf 8560145012202737745934) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384601) (lf 3457387) (lf 7674638250666331865110) (lf 1384601)) (node (lf 3691421747) (lf 7896017206044386557996) (lf 3691421747) (lf 3691421747)) (node (lf 14295916741) (lf 9298276008120105762874) (lf 14295916741) (lf 14295916741)) (node (lf 1085498367919587504) (lf 1130512369261789222) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161191059) (lf 12483338298) (lf 104457765879840) (lf 14161191059)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 1567303803656110156) (lf 8855401042256591503444) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 16712130775) (lf 1044959922884509788) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214813711) (lf 1144014369836744758) (lf 7305793459875714990136) (lf 2214813711)) (node (lf 14161633475) (lf 136354743648356) (lf 14161633475) (lf 14161633475)) (node (lf 8707908163813707907236) (lf 9372063008604333998182) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3416479) (lf 6789095451536813932558) (lf 3416479) (lf 3416479))) (node (node (lf 3288670247) (lf 1135023663390621780) (lf 3288670247) (lf 3288670247)) (node (lf 51132458639373) (lf 8412553067204515938358) (lf 51132458639373) (lf 51132458639373)) (node (lf 614443) (lf 1022413882503069718) (lf 614443) (lf 614443)) (node (lf 3506491) (lf 7674521155976508391444) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 936830091722719252) (lf 1597575)) (node (lf 3959791659) (lf 1135026961791287386) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 8855419040162426601526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 1130507970409906202) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 8117423158830949711894) (lf 9887797105876965343236)) (node (lf 93091568007182266614972436) (lf 918828887218683948) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16577716439) (lf 9150548943038434689100) (lf 16577716439) (lf 16577716439)) (node (lf 2023635) (lf 1130512370469748792) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 15436128358) (lf 999907975236206624) (lf 1237015)) (node (lf 16711622809) (lf 117660227125306) (lf 16711622809) (lf 16711622809)) (node (lf 52232909938767) (lf 9298276022413756923988) (lf 52232909938767) (lf 52232909938767)) (node (lf 2056315) (lf 76969840738316) (lf 2056315) (lf 2056315))) (node (node (lf 1335331) (lf 981896877879017548) (lf 8191345268403510935620) (lf 1335331)) (node (lf 56630687899719) (lf 8043618184630142189620) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 1022431474018287628) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326229) (lf 6789140487533087719438) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3490135) (lf 7231817313704694988822) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 1135033558995271782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174948557) (lf 8855355991966666555450) (lf 16174948557) (lf 16174948557)) (node (lf 16980484269) (lf 124807723647008) (lf 16980484269) (lf 16980484269))) (node (node (lf 9664848006) (lf 3277185) (lf 891797393312579610) (lf 9664848006)) (node (lf 65425170178103) (lf 8855392013067104190508) (lf 65425170178103) (lf 65425170178103)) (node (lf 2040021) (lf 9150666036628746534988) (lf 2040021) (lf 2040021)) (node (lf 8389566517) (lf 124809334456380) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 98961281417221) (lf 8560118002699601379364) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 14362001486) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967087313) (lf 9372062999808240975958) (lf 14967087313) (lf 14967087313)) (node (lf 1139548161054703836) (lf 7305793435686459179020) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414891845003001860) (lf 117656670355534) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 9298113875234985246772) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 137998239236110) (lf 132506789404901) (lf 132506789404901)) (node (lf 3227943) (lf 8191183109130111352846) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1106053) (lf 3457381) (lf 999881586956828694) (lf 1106053)) (node (lf 1450033) (lf 11543363628) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 9298122885732774887482) (lf 14698569875) (lf 14698569875)) (node (lf 7584161873) (lf 1022431475628900388) (lf 7584161873) (lf 7584161873))) (node (node (lf 11879456909) (lf 1035922481355735084) (lf 999889283538255904) (lf 11879456909)) (node (lf 105015642841239) (lf 8855473077860397006892) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 1144034160575987790) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523817079) (lf 1022438074846249028) (lf 8523817079) (lf 8523817079))) (node (node (lf 981886983751221386) (lf 954863185486839862) (lf 990888681219260464) (lf 981886983751221386)) (node (lf 12819308721) (lf 126458199326806) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304280644) (lf 9150621013826612281444) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1148555359906676926) (lf 6493929531958414721038) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88859811120682653817520134) (lf 981901275925528660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 9371972909123995729972) (lf 6107521035) (lf 6107521035)) (node (lf 9150634525732254580904) (lf 1022421578950361108) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424567) (lf 8560181040999756775438) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3375473) (lf 7010591492808599076886) (lf 1138699)) (node (lf 12550840499) (lf 9150395803058917769260) (lf 12550840499) (lf 12550840499)) (node (lf 14832803989) (lf 981896874993238092) (lf 14832803989) (lf 14832803989)) (node (lf 1085497268139327664) (lf 1130525563401519142) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013756563) (lf 638981) (lf 120952453562400) (lf 12013756563)) (node (lf 11511308765289750265880) (lf 139650057355316) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832853197) (lf 8855419056655101018196) (lf 14832853197) (lf 14832853197)) (node (lf 17114783927) (lf 639588115048153100) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228128791) (lf 102263641718842) (lf 8117504242315940200504) (lf 4228128791)) (node (lf 55530505183301) (lf 136354877866086) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427989127207) (lf 9372081032898448162936) (lf 65427989127207) (lf 65427989127207)) (node (lf 3211529) (lf 7305604285601620901902) (lf 3211529) (lf 3211529))) (node (node (lf 3825541157) (lf 981902375571374166) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114897932) (lf 9371783759039157452854) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056429) (lf 124804636573718) (lf 2056429) (lf 2056429)) (node (lf 3547567) (lf 738671705165398036) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155659) (lf 3293509) (lf 1044916484389994516) (lf 155659)) (node (lf 11342766245) (lf 1080981567373705302) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301381) (lf 9298077847537477845046) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 1022431474689376278) (lf 1958091) (lf 1958091))) (node (node (lf 10403029131) (lf 3424627) (lf 8560117995003019984918) (lf 10403029131)) (node (lf 12282388627) (lf 9150404810258172526636) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1144026463994495052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 811091) (lf 1022425978875985968) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 14228185172) (lf 936853181466918944) (lf 10182836929063844724740)) (node (lf 136901614297269) (lf 117659958689846) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853197) (lf 8855464092651374805076) (lf 14832853197) (lf 14832853197)) (node (lf 8121147497) (lf 8190993956846249820172) (lf 8121147497) (lf 8121147497))) (node (node (lf 1812127759) (lf 1035930177937129530) (lf 999913472794427452) (lf 1812127759)) (node (lf 97926681115941660810297348) (lf 139654083887216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 1022398488668962828) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178765) (lf 747675606019473422) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3260753) (lf 8560172037099036901396) (lf 1597587)) (node (lf 12550758539) (lf 1080989262411497477) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 9150611981338590085174) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 1130525562596212762) (lf 8389501005) (lf 8389501005))) (node (node (lf 11610988683) (lf 3473789) (lf 8191237156723686408214) (lf 11610988683)) (node (lf 101716973625493) (lf 9150503889449974857772) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 9298140910026889052236) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 104460248924220) (lf 1859795) (lf 1859795))) (node (node (lf 963853893275631750) (lf 16643981317) (lf 999920069864292384) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 136351925076026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604059) (lf 9150566962934502342742) (lf 8523604059) (lf 8523604059)) (node (lf 2072827) (lf 999876089398689804) (lf 2072827) (lf 2072827))) (node (node (lf 11208532131) (lf 1080976069815566412) (lf 8560280150977884684358) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 8855355988668131672116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 1022399588314824718) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277089) (lf 8560027918612425900046) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3473755) (lf 8559982887014198624278) (lf 581639)) (node (lf 97318390292621) (lf 1144046255204073479) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080978823225868432) (lf 981886979388588090) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523751535) (lf 138003608223776) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 11543830572) (lf 7674638252865355120666) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 8486466138791496826924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2039961) (lf 9372081008709192351820) (lf 2039961) (lf 2039961)) (node (lf 16712114405) (lf 127550328954940) (lf 16712114405) (lf 16712114405))) (node (node (lf 1515673) (lf 1026919680147488820) (lf 1044925280483246116) (lf 1515673)) (node (lf 1423171021246464044) (lf 16643981390) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 827491) (lf 8855473103149164445786) (lf 827491) (lf 827491)) (node (lf 2089087) (lf 5534689832924518449166) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 125353251864654) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 9298122882434240004148) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 1130525561790906382) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457325) (lf 999877188910546958) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3457383) (lf 7674584207470803320854) (lf 1187973)) (node (lf 11879686289) (lf 136350985551916) (lf 11879686289) (lf 11879686289)) (node (lf 51132995510293) (lf 9371927876426256826426) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074417) (lf 1022418281623388198) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 1144008872278605868) (lf 936845484885409824) (lf 1543675923)) (node (lf 135801968320663) (lf 9372026947921477763116) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 1135033558256894030) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800663) (lf 1130524466037358662) (lf 8523800663) (lf 8523800663))) (node (node (lf 10335977612) (lf 1035927978913873974) (lf 8191291214212866113584) (lf 10335977612)) (node (lf 1507504) (lf 126458467762266) (lf 1507504) (lf 1507504)) (node (lf 134705812644037) (lf 9298276031209849946212) (lf 134705812644037) (lf 134705812644037)) (node (lf 8389599345) (lf 7305586271203111387150) (lf 8389599345) (lf 8389599345))) (node (node (lf 819747502366670982) (lf 1035944471454072916) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14698504331) (lf 9150666023434607001652) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 1022438071625023508) (lf 892971) (lf 892971)) (node (lf 3277113) (lf 8560280120191559106574) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 8117306064141126238228) (lf 1138821)) (node (lf 11879653541) (lf 1026940570734198874) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 1116992771199713334) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056395) (lf 1022439171270885398) (lf 2056395) (lf 2056395))) (node (node (lf 11476787339) (lf 3252619) (lf 936831191234347030) (lf 11476787339)) (node (lf 1482805) (lf 7822257251347178405932) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 8855392030659290234956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023669) (lf 1022439173015715888) (lf 2023669) (lf 2023669))) (node (node (lf 10182981059645284720644) (lf 14630469637) (lf 891820483057057824) (lf 10182981059645284720644)) (node (lf 136901614297257) (lf 131953610063926) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353229) (lf 8855473099850629562452) (lf 16980353229) (lf 16980353229)) (node (lf 16712130793) (lf 6789077436038792790028) (lf 16712130793) (lf 16712130793))) (node (node (lf 6375563279) (lf 1135009369605242938) (lf 8117504245614475083838) (lf 6375563279)) (node (lf 125908377247941) (lf 6863008549512073887796) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 1022408384273760268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3326221) (lf 855761998686978062) (lf 3326221) (lf 3326221)))) (node (node (node (lf 106501) (lf 3424597) (lf 8560280123490093989908) (lf 106501)) (node (lf 24741897609229) (lf 1135032459349426276) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 9298239977124063477814) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980517101) (lf 124806381305888) (lf 16980517101) (lf 16980517101))) (node (node (lf 13758505101) (lf 3383707) (lf 8191345243114743496726) (lf 13758505101)) (node (lf 828761849185206420) (lf 963864884029276204) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430150857) (lf 9150611993433217990732) (lf 14430150857) (lf 14430150857)) (node (lf 2007157) (lf 108858295500860) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 16912523388) (lf 7010510435711887654948) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 117661435084876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604047) (lf 9371972927815693402198) (lf 8523604047) (lf 8523604047)) (node (lf 2072701) (lf 8560036924712169029644) (lf 2072701) (lf 2072701))) (node (node (lf 12013887651) (lf 1135019265209892940) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575462789254) (lf 1116991671688085556) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500738601) (lf 124804099473422) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178789) (lf 7674638246268285353998) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1630343) (lf 3244381) (lf 828744798566613014) (lf 1630343)) (node (lf 130304007577741) (lf 1144050653854679160) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 1144016568389845050) (lf 5704933395) (lf 5704933395)) (node (lf 8523735119) (lf 90166597746724) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 837764097616855084) (lf 8191210137324945391642) (lf 5435957261)) (node (lf 101717107957927) (lf 8412697176895033917484) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 1080981565829988430) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980549845) (lf 1130512370872401982) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738707979) (lf 1144013270325116980) (lf 8560172045895129923620) (lf 50031738707979)) (node (lf 8523341883) (lf 119860995244116) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 9150666044325327929434) (lf 1876195) (lf 1876195)) (node (lf 115457101795695841518534718) (lf 666610814203101198) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412490009117514285188) (lf 131950321729614) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712329) (lf 8855419039062914973748) (lf 1712329) (lf 1712329)) (node (lf 136904835899593) (lf 124804502126612) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309873) (lf 7674701296663068655630) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253521) (lf 3342697) (lf 7674593214670058078230) (lf 1253521)) (node (lf 16174686353) (lf 6862999537914772619308) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726246480931749908) (lf 9371972912422530613306) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057660081) (lf 1130507971215212582) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 12214255621) (lf 855785088431357984) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 100067638165556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725718605909) (lf 1144046255204073550) (lf 68725718605909) (lf 68725718605909)) (node (lf 7986667575) (lf 1044959922079203408) (lf 7986667575) (lf 7986667575))) (node (node (lf 120956615032972) (lf 1116992772206690358) (lf 990893079265771576) (lf 120956615032972)) (node (lf 14161584323) (lf 139652607492186) (lf 14161584323) (lf 14161584323)) (node (lf 134705543946405) (lf 9298240003512342544486) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162371) (lf 8559964868217642598414) (lf 3162371) (lf 3162371))) (node (node (lf 1035927981061849222) (lf 1117009264746889300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 9372062981116543303732) (lf 51132727140421) (lf 51132727140421)) (node (lf 909355) (lf 124804636344342) (lf 909355) (lf 909355)) (node (lf 3391803) (lf 6789077440436839301140) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 7674674278363839266836) (lf 1138823)) (node (lf 15637815465) (lf 1117012562409111557) (lf 15637815465) (lf 15637815465)) (node (lf 8117504253868195217548) (lf 9371900852629469298742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 137999044313114) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7231979443291280621590) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 9150422824656682041388) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134471) (lf 8043744298613848326220) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 138001057808440) (lf 2007219) (lf 2007219))) (node (node (lf 14295441557) (lf 15301910628) (lf 1044942872669356064) (lf 14295441557)) (node (lf 16711622837) (lf 112162668904506) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 9150666041026793046100) (lf 16980353237) (lf 16980353237)) (node (lf 16712114361) (lf 8191029985643268849676) (lf 16712114361) (lf 16712114361))) (node (node (lf 6375858199) (lf 112159246368844) (lf 8560181070686570725444) (lf 6375858199)) (node (lf 8412670172895966150788) (lf 7527109350565335220276) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 1022424876948422668) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227925) (lf 990869989521358862) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3408215) (lf 6789095455934860443670) (lf 1155205)) (node (lf 33538393350157) (lf 1080990363466727526) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716465226540187664) (lf 918836583800078394) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 15906676941) (lf 16844816416) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593089371192508422) (lf 3506559) (lf 84666422132762) (lf 9961593089371192508422)) (node (lf 1098977826827436180) (lf 1135001672419491884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2040023) (lf 9150621000632472748108) (lf 2040023) (lf 2040023)) (node (lf 8121131061) (lf 124808529051708) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797333) (lf 17046757502) (lf 828752495416639524) (lf 2214797333)) (node (lf 1126004372998078618) (lf 138552156323916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202699612375) (lf 9298239994716249522262) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389500989) (lf 7305739392490930634764) (lf 8389500989) (lf 8389500989))) (node (node (lf 55528894341157) (lf 1144026463994478599) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 8412670159695316156468) (lf 5436416071) (lf 5436416071)) (node (lf 108807751456828358694338600) (lf 1022413881966198798) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309861) (lf 7010591488410552565774) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598041) (lf 3375461) (lf 891795194289324054) (lf 598041)) (node (lf 1062946280693907596) (lf 98967589650476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 9371900854828492554298) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 1022424878559035428) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 954857687928700972) (lf 828752495148040224) (lf 9731956877)) (node (lf 135802505339063) (lf 9371927868729675431980) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584816600607743361050) (lf 1080983764853276750) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443416757) (lf 1130531062570352702) (lf 16443416757) (lf 16443416757))) (node (node (lf 14698111115) (lf 100060793061381) (lf 1044926379994873894) (lf 14698111115)) (node (lf 17114325175) (lf 138552693194836) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 9372063002007264231514) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 5682272792713718054926) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 138547391594574) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 8855464075059188760628) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579048063176) (lf 1022418280415428628) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473717) (lf 7305793436785970806798) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646745) (lf 3506539) (lf 8191147084731138834454) (lf 1646745)) (node (lf 3959857203) (lf 8043591158634331406380) (lf 3959857203) (lf 3959857203)) (node (lf 14295916693) (lf 9372062984415078187066) (lf 14295916693) (lf 14295916693)) (node (lf 8892402629997261095088) (lf 1022431475763118118) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10403111059) (lf 12483354682) (lf 107756703416352) (lf 10403111059)) (node (lf 66524279136309) (lf 131953475846196) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567320846287716428) (lf 9150548947436481200212) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 16712130743) (lf 1044959923018727518) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128795) (lf 1144014369970962486) (lf 7674728341350577111096) (lf 4228128795)) (node (lf 8338874188302428700867) (lf 138553766936676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 9372081023002843512934) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3514795) (lf 693632411967373326) (lf 3514795) (lf 3514795))) (node (node (lf 3825541159) (lf 1144030862511161428) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947140) (lf 8486340043499488362550) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133264657432618) (lf 828744801452490774) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3522875) (lf 8191029990041315360788) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 990873288056471572) (lf 1204363)) (node (lf 11611234467) (lf 1135026961925505114) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 9150566945342316298294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 1022424877887946778) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 8191210135125922136086) (lf 81000834017446539126980612)) (node (lf 93091568025196665124454420) (lf 7896125292435443646508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14967038103) (lf 9298122895628379537484) (lf 14967038103) (lf 14967038103)) (node (lf 2023603) (lf 1022431476971077688) (lf 2023603) (lf 2023603))) (node (node (lf 5838921751) (lf 15436144742) (lf 1044943972181000224) (lf 5838921751)) (node (lf 9150418326558640242840) (lf 119859250413626) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 69825364451415) (lf 9372062998708729348180) (lf 69825364451415) (lf 69825364451415)) (node (lf 1024123) (lf 882782497342226444) (lf 1024123) (lf 1024123))) (node (node (lf 2617548835) (lf 981896878013235276) (lf 8560280149878373056580) (lf 2617548835)) (node (lf 56630687948871) (lf 8855274923874838855732) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498697) (lf 1022438071088152588) (lf 57731273498697) (lf 57731273498697)) (node (lf 3162391) (lf 738668408241160206) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3539287) (lf 7305604289999667413014) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 1144040758115811430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027432081) (lf 9150503897146556252218) (lf 14027432081) (lf 14027432081)) (node (lf 15906480301) (lf 124807857881120) (lf 15906480301) (lf 15906480301))) (node (node (lf 9597698182) (lf 3309953) (lf 936833390257373210) (lf 9597698182)) (node (lf 31339772698647) (lf 9150539918246993887276) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745049) (lf 9298239989218691383372) (lf 1745049) (lf 1745049)) (node (lf 7852564565) (lf 138003473989692) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393367) (lf 98965106835508) (lf 855774093315112996) (lf 12416393367)) (node (lf 33539064504365) (lf 14630469710) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827025) (lf 9372081014206750490710) (lf 1827025) (lf 1827025)) (node (lf 139105000128748) (lf 8560172032700990390284) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88255274414894044227608580) (lf 117656804573262) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047094345) (lf 9371900851529957670964) (lf 7047094345) (lf 7047094345)) (node (lf 136904835916005) (lf 1022424877082640398) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309863) (lf 8560117990604973473806) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3506533) (lf 1044917583901622294) (lf 1187975)) (node (lf 1369155862660448272) (lf 117659287601196) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 8043744303020015894674) (lf 9371909862027747311674) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584161841) (lf 1022438072698765348) (lf 7584161841) (lf 7584161841))) (node (node (lf 14026940557) (lf 1116987273641295877) (lf 828753594659684384) (lf 14026940557)) (node (lf 100617327796375) (lf 9150620983040286703660) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 1035953265466703950) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147495) (lf 1022439174357893188) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 981884783251111990) (lf 7674728336952530599984) (lf 10403094669)) (node (lf 12752191664) (lf 131955757547606) (lf 12752191664) (lf 12752191664)) (node (lf 107598678076773038304280612) (lf 9298194966416557129828) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9408965512754617893054) (lf 6789077437138304417806) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144912192706764806) (lf 981901276059746388) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13758980291) (lf 8855473082258443518004) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579047833768) (lf 1022424877485293588) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506487) (lf 8117504219226196017166) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006739467) (lf 3408241) (lf 7231952421693516349462) (lf 1006739467)) (node (lf 12148170915) (lf 9371756731943835041836) (lf 12148170915) (lf 12148170915)) (node (lf 16443416773) (lf 1035940071326990412) (lf 16443416773) (lf 16443416773)) (node (lf 974965) (lf 1044959919260631078) (lf 974965) (lf 974965))) (node (node (lf 14161240211) (lf 1089614) (lf 122052099407904) (lf 14161240211)) (node (lf 11511308765289616048152) (lf 102266795671606) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353243) (lf 9150566961834990714964) (lf 16980353243) (lf 16980353243)) (node (lf 16577781943) (lf 639588116927201292) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375612439) (lf 954865384510095418) (lf 936853181466918972) (lf 6375612439)) (node (lf 55531042054213) (lf 138553901154406) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 16845135932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227913) (lf 7674539167076483022862) (lf 3227913) (lf 3227913))) (node (node (lf 7046766629) (lf 1026938369496236037) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 918834384776822838) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941707) (lf 137998776107030) (lf 1941707) (lf 1941707)) (node (lf 3178821) (lf 828743699054985236) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286739) (lf 3342661) (lf 738671706776043540) (lf 286739)) (node (lf 11879653543) (lf 1135024762902249558) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 9371864823832450269238) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 990874388038123542) (lf 1958059) (lf 1958059))) (node (node (lf 11476770955) (lf 3473779) (lf 855766396733718550) (lf 11476770955)) (node (lf 12550824099) (lf 9297978762848117375020) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 7896161338824648720460) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 1022431476434206768) (lf 811059) (lf 811059))) (node (node (lf 10182981044251920580612) (lf 14362001413) (lf 990896377800671264) (lf 10182981044251920580612)) (node (lf 12416639145) (lf 119858981978166) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 9150611997831264501844) (lf 16980353243) (lf 16980353243)) (node (lf 66528440295481) (lf 7231790286609372577804) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 4228079639) (lf 1080966174076698682) (lf 1044949469739221052) (lf 4228079639)) (node (lf 117111747289283) (lf 138555109113976) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288199) (lf 1022399588180606988) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195149) (lf 792711602964267022) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3342673) (lf 7674737328758622568468) (lf 1597603)) (node (lf 837764100167843978) (lf 1080989263955099748) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929465414) (lf 9371972910223507357750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389500973) (lf 1044959918455324698) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758472331) (lf 3506557) (lf 8191246163922941165590) (lf 13758472331)) (node (lf 134702591025317) (lf 9298077842039919706156) (lf 134702591025317) (lf 134702591025317)) (node (lf 122609976533143) (lf 9371927886321861476428) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 107758783856700) (lf 1859763) (lf 1859763))) (node (node (lf 7896026202252887867526) (lf 16644087928) (lf 1044956066809085984) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364418639) (lf 9298140915524447191126) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089211) (lf 1044912086343483404) (lf 2089211) (lf 2089211))) (node (node (lf 11476967587) (lf 1117004865827602437) (lf 8560280156475442823248) (lf 11476967587)) (node (lf 963880284776317062) (lf 9150503893848021368884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454227529) (lf 1130485979371716622) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293473) (lf 6789149494732342476814) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1171591) (lf 3490139) (lf 738672804677025814) (lf 1171591)) (node (lf 95119232770189) (lf 1144046255808168048) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1080966172667134010) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 127558583386144) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 810742499852582956) (lf 8560081968405024210970) (lf 5435957263)) (node (lf 93696104730989123407757334) (lf 9150548925446248644652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117010369560772760) (lf 1080980466318344270) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16712114389) (lf 127558583386172) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 7674701308757696561188) (lf 1269787)) (node (lf 1564735) (lf 16912449614) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 9150621008329054142554) (lf 843875) (lf 843875)) (node (lf 8523735103) (lf 5682263785514463297550) (lf 8523735103) (lf 8523735103))) (node (node (lf 125906229469349) (lf 125353386082382) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399365) (lf 9371909858729212428340) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803301) (lf 1044959917650018318) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522861) (lf 1044913185855340558) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253509) (lf 3506535) (lf 8191093041535610290198) (lf 1253509)) (node (lf 16174686381) (lf 138550008840236) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262509879364) (lf 8855464078357723643962) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507191877809) (lf 91266109374502) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 1144008872412823596) (lf 999895880608120864) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 9298276000423524368428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1144040757645852750) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800631) (lf 1044959921408114758) (lf 8523800631) (lf 8523800631))) (node (node (lf 120956615032972) (lf 1080963975053443126) (lf 8560280138883256778800) (lf 120956615032972)) (node (lf 4765294659) (lf 131956025983066) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 9372063007504822370404) (lf 134705812644005) (lf 134705812644005)) (node (lf 211114689265784) (lf 7674521152677973508110) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 1035920284480454790) (lf 1080980466318344197) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 981896882577490058) (lf 9298239976024551850036) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909411) (lf 1022439171136667668) (lf 909411) (lf 909411)) (node (lf 3309881) (lf 8560289127390813863950) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 8560036929110215540756) (lf 1204357)) (node (lf 12416524453) (lf 1026940570868416602) (lf 12416524453) (lf 12416524453)) (node (lf 130305886822541) (lf 1135007169977630774) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056363) (lf 1130525562327777302) (lf 2056363) (lf 2056363))) (node (node (lf 13624270987) (lf 3375481) (lf 990874387568099350) (lf 13624270987)) (node (lf 33538930286629) (lf 7896044227642150830124) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248573974) (lf 9150539935839179931724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056437) (lf 1044959919931719728) (lf 2056437) (lf 2056437))) (node (node (lf 12147925139) (lf 14630821978) (lf 936856480001851424) (lf 12147925139)) (node (lf 136901614297241) (lf 136351656640566) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810637) (lf 9150621005030519259220) (lf 1810637) (lf 1810637)) (node (lf 136905775456441) (lf 675616913946230796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6375858203) (lf 1135009369739460666) (lf 8560226103384309628990) (lf 6375858203)) (node (lf 7822338331541218279556) (lf 7527091336166825705524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 1022413881831981068) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162383) (lf 882783596853854222) (lf 3162383) (lf 3162383)))) (node (node (node (lf 172037) (lf 3473749) (lf 8560289130689348747284) (lf 172037)) (node (lf 33538124898317) (lf 1135032459483644004) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843434513) (lf 9372026953419035902006) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177933) (lf 124806918242336) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758734477) (lf 3408255) (lf 8560289131788860375062) (lf 13758734477)) (node (lf 1098979476296319140) (lf 981879282807193644) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711868629) (lf 9298185946023162839116) (lf 16711868629) (lf 16711868629)) (node (lf 8389599349) (lf 124807857881148) (lf 8389599349) (lf 8389599349))) (node (node (lf 1677910037) (lf 16912539772) (lf 7674593222366639472676) (lf 1677910037)) (node (lf 105015911276699) (lf 119860458373196) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070935) (lf 8855473100950141190230) (lf 14967070935) (lf 14967070935)) (node (lf 8389566557) (lf 7674638245168773726220) (lf 8389566557) (lf 8389566557))) (node (node (lf 8338730055520019054755) (lf 1135019265344110668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035945575395639430) (lf 1135006070466002996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642313) (lf 1022407284896333838) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 8191147080333092323342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335889) (lf 3342685) (lf 82467398877206) (lf 335889)) (node (lf 792728653582860428) (lf 1144052852743716988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 8855392020763685584954) (lf 6107619411) (lf 6107619411)) (node (lf 16175194343) (lf 124805576097828) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288604689) (lf 837764097751072812) (lf 8191246166121964421146) (lf 3288604689)) (node (lf 101717107957911) (lf 8855419034664868462636) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 1117010363385823310) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980549813) (lf 990896378270679102) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627475) (lf 1144013270459334708) (lf 7674737337554715590692) (lf 12550627475)) (node (lf 8523341879) (lf 125358553464916) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 9298239996915272777818) (lf 1892579) (lf 1892579)) (node (lf 140204310388959) (lf 7010429358823966933006) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8412526037914533249156) (lf 131950455947342) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 9298140896832749518900) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899561) (lf 1022407285298987028) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375413) (lf 8117423154432903200782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384593) (lf 3359083) (lf 792716001816215574) (lf 1384593)) (node (lf 1080961228892078224) (lf 810742496161595436) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308438262509764628) (lf 9298239979323086733370) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132506789224625) (lf 1022424878693253158) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 12214902838) (lf 999900278654697504) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 102266661453876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 1144050653250650190) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114800375) (lf 1130531063778312272) (lf 17114800375) (lf 17114800375))) (node (node (lf 14765162636) (lf 1135007170581987382) (lf 999900278654730296) (lf 14765162636)) (node (lf 13624729795) (lf 126459138850916) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 9372026979807314968678) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195139) (lf 693632410088325134) (lf 3195139) (lf 3195139))) (node (node (lf 1384489) (lf 1117009264881107028) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 9372080995515052818484) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 1022407285433204758) (lf 811083) (lf 811083)) (node (lf 3440955) (lf 675621311992741908) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 8117396136133673811988) (lf 1204359)) (node (lf 15637881001) (lf 1117012563281772634) (lf 15637881001) (lf 15637881001)) (node (lf 8707800064226900869260) (lf 9298122883533751631926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 1022413882771505178) (lf 7584194661) (lf 7584194661))) (node (node (lf 1155085) (lf 3473785) (lf 7305766419586253045782) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 9297996777246626889772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134423) (lf 8486466156383682871372) (lf 14430134423) (lf 14430134423)) (node (lf 2056439) (lf 1022424879901212728) (lf 2056439) (lf 2056439))) (node (node (lf 14295670933) (lf 15301927012) (lf 936857579513495584) (lf 14295670933)) (node (lf 136901614280873) (lf 12482887738) (lf 136901614280873) (lf 136901614280873)) (node (lf 16980353229) (lf 9298239993616737894484) (lf 16980353229) (lf 16980353229)) (node (lf 16712016057) (lf 8559964867118130970636) (lf 16712016057) (lf 16712016057))) (node (node (lf 6375858191) (lf 954875280114745420) (lf 8117504248913009967172) (lf 6375858191)) (node (lf 8412670172896167501956) (lf 837768491972378676) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1908841) (lf 1130511268005314572) (lf 1908841) (lf 1908841)) (node (lf 3277077) (lf 999877188910317582) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3424599) (lf 693636810013884438) (lf 1220741)) (node (lf 33538124849165) (lf 1117019160485757030) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716465226405969936) (lf 8043699252721969889338) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676909) (lf 124807320944672) (lf 15906676909) (lf 15906676909))) (node (node (lf 79174434898054) (lf 3539327) (lf 855768595756744730) (lf 79174434898054)) (node (lf 1098979476296204436) (lf 1144008871808450604) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761433) (lf 9298194953222417596492) (lf 1761433) (lf 1761433)) (node (lf 8389566565) (lf 138002668585020) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825410069) (lf 819754097288069172) (lf 7674674287159932289060) (lf 3825410069)) (node (lf 1126004372998013082) (lf 139651667968076) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139652943790294) (lf 9372026971011221946454) (lf 139652943790294) (lf 139652943790294)) (node (lf 8389369917) (lf 7674674273965792755724) (lf 8389369917) (lf 8389369917))) (node (node (lf 88253503491431971867082756) (lf 116557158711374) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 8855392017465150701620) (lf 7047028807) (lf 7047028807)) (node (lf 108807751488355205487591464) (lf 1022418280012775438) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162407) (lf 7305739393590442262542) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598057) (lf 3391845) (lf 936831191234117654) (lf 598057)) (node (lf 1062944631225090188) (lf 100067101294636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698602707) (lf 8855401027962940342330) (lf 14698602707) (lf 14698602707)) (node (lf 7584211049) (lf 1130511269615927332) (lf 7584211049) (lf 7584211049))) (node (node (lf 11879456911) (lf 1026915281966759980) (lf 90163980304416) (lf 11879456911)) (node (lf 101717107859607) (lf 8855464070661142249516) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 1117012562409111630) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9298276040562678857908) (lf 1022425980218163268) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14698373275) (lf 100064484245558) (lf 8560226090190170095654) (lf 14698373275)) (node (lf 140200551866551) (lf 139652204838996) (lf 140200551866551) (lf 140200551866551)) (node (lf 59930430971941) (lf 9372081016405773746266) (lf 59930430971941) (lf 59930430971941)) (node (lf 1148555360443678910) (lf 675618011578810382) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10846928731713944436742) (lf 138547525812302) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107537483) (lf 9150611980239078457396) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063144) (lf 81370504724500) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522869) (lf 8191237152325639897102) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646761) (lf 3539307) (lf 8560081966206000955414) (lf 1646761)) (node (lf 3959873587) (lf 8412526040109193527340) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 9372080998813587701818) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919390896) (lf 1022438072832983078) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013723795) (lf 13691297868) (lf 108856349261856) (lf 12013723795)) (node (lf 66524279136297) (lf 136351522422836) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567320846287667276) (lf 9298122900026426048596) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 17114783975) (lf 1130531064717836382) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612443) (lf 918836587491065914) (lf 8117450199120411656248) (lf 6375612443)) (node (lf 1613893) (lf 139653278580836) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 9298276037806919712880) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3383707) (lf 7010456380421731205134) (lf 3383707) (lf 3383707))) (node (node (lf 7046766631) (lf 1144030862041055239) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947084) (lf 9150422830154240180278) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958125) (lf 1022418280549646358) (lf 1958125) (lf 1958125)) (node (lf 3195197) (lf 8559964871516177481748) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335435) (lf 3490127) (lf 1044916484390223892) (lf 1335435)) (node (lf 12550774955) (lf 1144034161046044762) (lf 12550774955) (lf 12550774955)) (node (lf 52232238784583) (lf 9298140897932261146678) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 1022425977399590938) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797121270329483268) (lf 3391869) (lf 8560145016600784257046) (lf 9887797121270329483268)) (node (lf 101716973740197) (lf 8043699245025388494892) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650887) (lf 8412697194487219961932) (lf 16577650887) (lf 16577650887)) (node (lf 2056419) (lf 1022438074040942648) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546404981246148614) (lf 16107044869) (lf 990906273405468704) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 9372081013107238862932) (lf 6376087639) (lf 6376087639)) (node (lf 1040507) (lf 891789696731185164) (lf 1040507) (lf 1040507))) (node (node (lf 2885984291) (lf 1026932874287022156) (lf 8117504250012521594950) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 9150422829054728552500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 1022439170599796748) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211543) (lf 7674584203072756809742) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3359067) (lf 7674539171474529533974) (lf 122887)) (node (lf 90673421238057828838834188) (lf 1144040758250029158) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178579089) (lf 9298077849736501100602) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007367613317292) (lf 124808529051680) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1187857) (lf 3342721) (lf 990876586591125530) (lf 1187857)) (node (lf 34638307581975) (lf 9298113870836938735660) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711852233) (lf 9372026965513663807564) (lf 16711852233) (lf 16711852233)) (node (lf 7852564533) (lf 122052435230780) (lf 7852564533) (lf 7852564533))) (node (node (lf 1253527) (lf 954862086109429812) (lf 882795691481989156) (lf 1253527)) (node (lf 68723570860085) (lf 15301640270) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810641) (lf 8855464095949909688410) (lf 1810641) (lf 1810641)) (node (lf 139105000128732) (lf 7674737324360576057356) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 125905424130211) (lf 119855693643854) (lf 125905424130211) (lf 125905424130211)) (node (lf 13490512069) (lf 8043744285419708792884) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803303) (lf 1022425976594284558) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326247) (lf 855761998687207438) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253511) (lf 3539301) (lf 6789140491931134230550) (lf 1253511)) (node (lf 11216124826914660876304) (lf 119858310889516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1744981) (lf 8855419042361449857082) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1022439172210409508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 1116987274514333740) (lf 91263491948576) (lf 14027202705)) (node (lf 105015642742935) (lf 9298194935630231552044) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 1080989262411497550) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147479) (lf 1044959921273897028) (lf 8121147479) (lf 8121147479))) (node (node (lf 14832328853) (lf 1026920777309929477) (lf 8560172052492199690288) (lf 14832328853)) (node (lf 1556664) (lf 136353804124246) (lf 1556664) (lf 1556664)) (node (lf 107598678076771388835266596) (lf 9371981942711529554020) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 8523849849) (lf 675618013457858574) (lf 8523849849) (lf 8523849849))) (node (node (lf 100616656707747) (lf 1026937269984591877) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698520779) (lf 9150620987438333214772) (lf 14698520779) (lf 14698520779)) (node (lf 9150666052578913616040) (lf 1130511268542185492) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522871) (lf 8191291195521168441358) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 7674674279463350894614) (lf 1812045835)) (node (lf 12148170899) (lf 6863008545114027376684) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 1080976068271784012) (lf 14295802005) (lf 14295802005)) (node (lf 958563) (lf 1022418282294476848) (lf 958563) (lf 958563))) (node (node (lf 7748434236364146507923) (lf 1105998) (lf 127550328635424) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 112162400469046) (lf 12416639157) (lf 12416639157)) (node (lf 1810651) (lf 9298140914424935563348) (lf 1810651) (lf 1810651)) (node (lf 16577650871) (lf 7010402336126691033100) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128783) (lf 1026922976333217797) (lf 999903577189630012) (lf 4228128783)) (node (lf 55531042086981) (lf 139653412798566) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 124807724097604) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260681) (lf 8117261024846317568014) (lf 3260681) (lf 3260681))) (node (node (lf 3825606697) (lf 1026938371710943318) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 8043699250522946633782) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941675) (lf 1022424877619511318) (lf 1941675) (lf 1941675)) (node (lf 3195205) (lf 81367887249428) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p31598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x264646d85d311b2250c39487270c06278433b89911ca3131494247db912a1f6a5ecc6bf14ef2254442868a8fa322843e8478f91321e3a517c92f24f528b6374848b245615fa4f0c9430e4e2784529927e93ff13ac66249e191b61c5c2df859711b215144a18729098a12d44f189ff24f61b9438d872b0096263c51d89e10c921d3494189d6941b2084500c89b0f0d27fe503927a93c7278c28e927c93c7349c2938cd893c31a8c34b834706960ba458848db91b2250c39487270d2e180c34786730ce21c64506821301be236c4f0807913232874529801b0aaa10ec29e853f097626bc1c889d7132227ca4f0c7290e4e00ec50d8a4f087614f429f84bb135a27544f8899186fe1484275919a91b71a3c34b871911b60c541338991007200ec7648e510ab23aaa4c8c72b130b23cc4c1c341067e231a4b2c8e50682264246dc0df0d1e1a5c38c8213141a1c9c34f86030e5601e48fb8019009a163c18a830b04ce0d6c4f088db1306259449a87370e92261429f8e78930b01344c2857d0a7e3b924c2c53d1ded259676a8e6d0afa3b3246dc985147e251c4b288db036a0cfc1a5913c91b3250c34f86970c061a3c26288d90b8e19cc338856f0e3215c410980df007601e400c89e184260c5413381ca93073b24735857d1d61236646c89438c06174448bc3cd0ce12366262891711b2180c38b867291b32364262868f0d2e1c642e985d106ca250c5168a2f24f5250e394872704da278c94484b5097627842768ebd0a723b0c28e8a0113fe01e246cc4c50d1e1a5c38c85d30ba2250c46c833f16e9250e395898306c92366351860f0d1e250c158803711b228bc50748d9868200dc4a288d9141f49ec1b2494584ce0d924a1c94517b2250c1a0807924f629dc0558254941b1a5c34781450e31278e5078a0d24f527864f189e124f5245e48b891524f5260e4c1898124f54a3e02c81b9251b1ebc3bd528b84d201e23d8c88d0f614a265188a3300f14a1e06c8078a50b110c03c5283916621949325281828a01e293fc4c524f549f62908cd0a4f709b41358078a4f3086c1a08328a4ef0ca426b87f58fea1fec42452758e4e1bdc329875685931bb416445098e4a142292bd2570ead20de44a8836903f214c40f527381be01e2938c7fb0fe9219643f8864a4471c8c1a59222a4df1c8c13b8349064949b62a28855101e157c11b83faa4d7474444e4819915a2062934c0d70171499e30486a509c90b2608e82c8a4cb0e742bf4387870e00a2931c62d0e794986395828106a20cea918c3cb00f146ae39591ab067246b4143828924614736395873f0e821a548e6477f8efe01628d5c72b0c22088c11291aaa4bf1e8c3f1c88d0fc549761e880788fcf21443f3525b889e123292cc62f0ce1491e3958651248d495e34e8332a4ab099c1b0525390e617d2928c6510ea9493e27e873f0d26137a44fc6b917711dce3b9889ea47748ec41b524d8c7a4922925c21f249302bc12a483f915a20fa0acc72b044a056419c524786a61d6a922c6cd0a2a1cfa921c6510eb5490608e909c8fcb01643f282fca47f03d4095523d88a61154014523b912a22c291cc6f90ea948de10582050ae148d62a7855303cd21be184835e8d0b20fc43784cf0d0a17d23bbc77710de17d2423c7390bea2274456886e8eeb1dd44235233815e095a420c8a1108148c61f283e3005148be1f083dd0051473e8e78840a38315442a98028902b21fc40a450d8a1a4702916c44b09d6133a438c8710be948ae432887f107148a626985f5108a21fc43952278c0e180c1a88332a44b099c128522384ee0c92910c13f0245487e224848a8a1314243a151698cc2196c8b4521d907e22b444e521b81da046290cc04b03c9485e17d80590fcb1f943bfc8790efd48561b483a88b0b012c2c281e6856f00e410281a5039d0ab61568695056d484e025820703c903ce22b84e081e303cc07886aaa42309ec199520f82461bfc092520d84f20baa24dc49309361aaa905c0fd08e6136c22e5209806e050403c458b8a9e162c3095207834a07340e586d3056148160d281cca40708442ed520185621b542b28392a3fb01348fe51fb8a9a15441c85115a3f644541dc9122a21b44341da83b3221d443688b83b9221947fe71e83b51c7d47f61b783a6a3f70ef41dd910ea3f30efc1e08412a3ef012c1048078a3eb07fc17c51f382ba3ffa8f8c4dd0c2547be44d87c8a3db01341e28078a3d7197433091228f5f226c3d751e9840a012c0d281e8a3cf012c10381eaa3cb10e403c51e38eee227439c51e18e3a1fac3f987770eea227442384d109a61a042f18738a3bf1c9431986cb0e79477639285110d861cfa8edc319063601e28ecc71f0dce0d3c3a651d7879e01e28ead1d50e7222743bb87eb11020c942f8868aa3ab17842f2868b064a474e44288950fdd21d640b85f50eea21d28e8c8ad0fd5473e3b988aea36b151435f8623236947362ff8332a39709ec15a51c9907e112c1bf87771052119a8e3c54d0add471612d823aa387045c0b451c18c721d028dfc315056146f60a4832ca3770e2401451b98a9a0e342bb51b7915e1fb645087eca36b06d42af4871914221c28d9c721089613b426751b18e42052419451af915a22aa3a1c6cd0e8546b627286a9067146ae272845908b600a22ebc21b14c917562ea80770bad) (ReplayFast.packedGroup 6 0x2f22cac54f0b2904960248124824f0124093412b809204aa094c049025102ee02380ba8173011c05c40b1806a02c208cc0370231048e02481228ae315342b845758a9a15d22c9c54f0b2516462a785908b1f153c2c7458d8a9e16320e5c0390395074e01c81d2839f00e40e741d1807207421c8c03b07210e3e01d838e872b00ec1ca439380760e4a1cbc03b072d0cce3958332866b1cac19a43378e560cda19cc72b067115ce2a685728aef15342bb47418e4a1d0239ec7250e791cee392873a918f1c74463485b8e3a216a307c0390c1d15be315856e9caf1ca49334a09809648d24c9c03b23f526161a0814923c246c23b6c76d001502de05b89850cb643947d681732189261686390e902e63ec205bd1eb0cba19847f0817321a1023e05b808d011e184a49cc3ab0aa20dc435548d782de05a404280b091ab0dbc1d448c78e421c8c63148ab8a5a14ac66848858662184a439c623036a08ea42dc7210e3e355a3f5c6e30dca34c2363c4c312710c3637a85d3061a1c62307c0610032073a230d1031f1a108488244478092012c17842539f1e414c0c290b883cb42fc82c81851f29016e01b8039133623a401d856f122a24b4307885b130a111c02d86270d76383c0da825304e623cc499834b0dce079423082f3052d094e307892d10b62614223805b036a383c47788f312660c2c13a834d03cb23cc10d86270e3a0c943f588ad06c61f048e2405b807615bc02d899311ad016e35d8e0f10b61c7401a805b002200e403485450c3e1b1c15c827303ca282446188f31266246c13388c704a60d2c32485970432181c19286770fd61fc4456887f10aa2274439843b0ab61ce42fa83eb11ed1b1e46188ef04ce0c2c1b1444791d200ec2b78915125a183c42d898511aa22ac31382730d76016c03480110572079450483470e3a00dc01d8545036a23cc48d821b064a1bac3f587ef115a225444e8e6b110a1ce4481868b09d21b1c2238484930b00d401c89db1309235642d88ab11d223544774a1b826e485a46ac03b0ade245437a86bb0c4e0d1c38e81b511e609d410d83250fd622b47358e7b0d8e240a455c0350072276c461485b9436016c034801100d6004c46a8039006a395c01d856f1156383c4778e73118624cc47489150dce189c02d806900220794033800f036a048c1a782730d7600e48969063057a0a5c230c5450e3a00dc01d87d50fae21fc3fd885b1152222c2af87390d1613a4223846112061b1c24248ab80b601a4008806b0026235401c80351cae23bc4558e7391860d0c47448ab807615bc48a806b00d2004c008805b00ce235401c80351cae079450483531266003c09188c311d206d448d82730dce0d1c01c864911561bcc484811d20c122ae35b861f0e3a39e473d88ad11561d342958e729cf7151442a87cf0aba0a5c2cb82f30e3139e635b85450e3a1b1c4818e6b115a220434584491ce712d44844e6b8d6e187c2a2871d10aa1f3c44e855f053a119439c4a098a9e282272bc267043e094a46ac6f506160a041a888d505d648d40f385bf0c9e163425083a69c1f1bbc4644e03a26a418415e912a9bbf1f543e2c87f0f89365e01a803b0876107251cc3d92365286e01b80390d92472a504c5bf0de2218a4f8c5bf13cb193c339481d90fe207226cc037006a003c006816f02ca13640ad49e185161aaa4edc26704b126ce01b8039133526b614b89a190b621fc3ea499b862a0ab24cbc859112a1f0a4c9c267007200d412c497d8c0e19da4bbd1d30d15236e0f88e7c91b30164504809e91ab0c2c1a882e891a310ec33848c98ca21d5a463c035007219cc303825290c7193c2c7471b88a2140c24246a386161bd438c456f8a9a15ba342c863112a206a2b7c6c50b8e15ba307c8c9006a00e446d88d90c1e231c3378253087616fc2a287290e4e1c6c39586850c421a8c50d8a4f131a28e447183d7043619242fa887310fe211425d89d513e2148491646a38c42165c2a287290e4e1c6c39586b70d462352423c87f10b51a162a289b3134225dc4d688d11336192410d861f0d6e0d0425d8993108e14841ec84ed23c61a12463c8c9006a00ec46d85bf0b2e23642a287290e4e1c6c30686030e5619dc20b892d0c3e1adc13388c711ab12ec423c97d11aa265c4fa89e513b60d0410d864907ae13bc42348c791ee1a8e35b861f006e00d401c803b0a8a1c6c351868f06fe13c42ad8d971bbe395c42c889511461ce411b8295056a231a3bec88d0efa01624c8c059251a06da4a1c859112a228a467c13d00f1232646c88db1322233c46486030cee250c93f430f861e01e23cec8990f3924e626280789193180c464867691072284441868a9193011c026804b0092174c2aa86a30d2e1c5c17688c91d6e3a546dd8e6b1d6237f415e842112b1232600c86a30e561a3c13381cd055e2322467c8db12862782464c8c9119e0d0c49c48c9867e0d044644df1819e06623c9c89b0f251e1e3c391ef04bd36ce53e8da7867e2a62504ca010ef527ee3d1819893c3110c38b85d3098a14f425a8e5123da012402389e11c1e369c701842511fd27866d980490d2e1a8c02582ed141227ec4f08ea093f712244fd4a0980921a5c351804b05da278474d49fb8e521c9c4de8a090a4227ea6d9c04b008e01246d98df11ce639ec736c489084a26f24f0c2bd11e1)) (q (ReplayFast.packedGroup 6 0x1aec31392eca61b20ac41a52d186a61d643ad869d25a14c2e3778758a613020c0144d6b8dd61b846b5530786a61d6c3038e78a60b1bc42ca53038c924bac980c8b123b14a9e36292a6a5ff03440cc52fd8c9a476297dc1c905594be63128738a5ef047424652f58c4a4872697c6eb0dda34ba979c13b02454bc60e48570a5df1b9c421877514ee22d42f391d8a5db0d0c39c52eb8a8e1bac53b52e9869231c2937c21b068249ba973c12b1cf603dc19a52e584ee0b22971c11d24b546fe36491bea5c3113c2258cf2a5bf0474376925aa5bb09dc19352db827e04a296cc34916454b5e2fb85ff11154b56346869525a71d5c968c60706654b3e0d68028a59b1b5415852cb84f60ac2964c1c9258f18dc2bb52c58c6a0e4a961c21b04ea0caa960c44908cd4afe10f8332a57b0f7c28284e4a57709ec35552b9862201e295bc21f1cf1483e1ef920e8b271bc42c952b586da0e3a959c6f70ca61d52958c63d015e1062957c6c114ed48ee91d848c89170e6424552a586fe188435e844908ce20bc41488471066156c2458597073216322c9c5bd0b1a164c2fb8ea125494ab60d481caa557055c8d552a987be13ec0ab84e4a54f1bc42de87190632122c1cc858d0b2617dc952d219034a15c2951c369074d0e1e08b827d070e1212950c37f253f119c1fa8815105d4a7635b861f108a211c2ae81b105594a6e41d87aaa533194c37b83c307a2163294bc6530dee16542c6820b0bbd4a561d3802724314a4e0b080e0a523082c90c46cb8c661b2c39d528d8a0e1cfa944c71f069a09d43a68883115d4a0e3ba87aaa4ff0dfc92b527d8ee6224293cc2170bb1218610f8338903f085c2ee442987b2113c43088671082207c41d84d7085206142485277908246ca936c44f236649a62459267906e210a932d21d09a5498e04580bc8f9b1dec3e6825ca35b18848d6525789d6475442b5253915e49464208856a43b487439c524f8c4e1ce2925c6c905614916288873e9def022c77b5243811602e291fc6ef0ea948e6366873ea25b1ba489688b08a03140491bc45109bd48d62ad923388ce48b6418885ca45718d4368838d238d489e06c80ba8a2718e4289873aa44318e43a0521b8c72145c39d5215889e13bc908c3d7099d483e27d84dea41718143aa5207841a074a902c6c30e31480610a85d8a3f7112c8f7c3d9099d478e132826100f1475623391d3905a210a8e2c0f5024546f63bd87cd04bd46c6297845709bd46b61bf855aa337187c39c513d842a177289ac81b225b20dc245510381ae02ea728c369075528b623c84c693b714e43aa485787ae215a46cc02d11b126163919276917f188c93648bd80764802456c71d23a9228610d8984811f011c047489b8a8e28b244cc4411ca1225601c920691271ba4932488d8e52493a445c72724ad222639591ac910f1c8c8de48818c62276a43cc72324f121a631e923290af1c8491644938926482a194c7230651156e2a2855a820b00bc082457f8a8e15fa0dcc031037106ee01881ba836f00c40db438380660e0a1c0c03307010e160198384813b00b404e4099805a026204dc02d0135027e016809e823f010408f4109805e042205ac03f0169076602181d883b7010c0ed41d78086075a086c02f021906f601881bc83bb010c0ee410b805e042a083c02f020d0e8602283a0874701141d1439f808a0e7a1d2c045074916062a3858090232284408482b914220aa429c8a110ad1e064568780834722b40d14833915a20ca401c87910051ece43c87b28f1721e43c547cb90f21f2a412c8791049002e446800a9003223443447fb911a20023ddc88d0f751e5644687948fbf1fec3ef47d78ff61f5a3e3c7fb0f8d20ee429883a9063214c418481790a6205a43fc87f24a5216644a88928fa722543e9482d912a20b2427c89510b11fe63fc884e900f1fe4403486d8ff221b2413c7f9104d21ae3fc88be901b1fe4406485190a221aa3e6c8510f991ef642887bc8f6b21443da487790a222f23b7c89b0edd212e44d884a8fff226c3ff47f791361fda3b6c8990ed91ede44c87b68d17222c34547ab91121a2a3c1c8870d151e06440868a8beb21dc2fa41a38f56068a02cc78300b11dee3c080588ef31dec02c47718ef20162005c77100151dbe3b7800aa17f0dfc31086bd07f2025c12b90b98362157a192c72306490cb6391832c864f1c8c193432b8e460caa39cc71d0e711d3638f874c89a71c8426944d78e42135a267c721099d134639084d089ab1c8426a455d8a8a15722afc5450abd235602688d4a0c701249104e0f8e4e383a464c72711913bde023926890c7153c4314ee58c7a492a6cbc62f1b2d3b5639392429d9b1c949314ec98e4e4942761c72724713af6024920e8b0b081c2c24eb7840a4862758c281244d1d0e39287429d571c949224ea18a9a48da74dc03724353a5602692149cf7012491f450d8e4a1432079c72901e539e639592109ce7081490241e78096079a0f4c04b03d107b602581ec875701341d543af809a0eba1d4c04d07510e9e02683a6875b01341d647598e4e1d623abc7270ead1d6e393875a8eab1c9c3aa475d8e4e1d720f5c04b03d5073601c81cc89c71ca427144e18e52138219dc72b0675139e39484e689bf1ca426f44e58e52139239fc7250e7d06be2a981ae86eb15441ba40bd808e) (ReplayFast.packedGroup 6 0x159c15b549b827e1274092549980e601dc2418393004a0462252c4a501f20492a4bc0f520c552560f8819d0375524e10b820f0ae152461df92a2a3af037c8eb548f8c765236348873ca917022c8e0548986fe3b7aa43c305288d5216024804b2701392e6ec8e4b1d260a546ea548381863702681c59f1a0551fe14881370209519e2a7947f28ce0dfc65d94818b3232d2a3fc5a50b3632cc1bf8d0ca8f315342a78bd317ae167c5ea4e49a8f23b7c1dc8eec91b7392446d8e60a6c70a549b1547d807200d412b547b80fe02629bfc54d0aa64dfa5f2cbe517bd3766a3d8dd9051e373aa3dc2910526393a724c1fd03ee3922a3cc3bd07763b624c8c19d1321366e06480d11b3551de3be87790f124e763c9939ca8eb0a94a235473810602e2a38c65f237951be7318e8f03e639f2731c20103ee398aa2ac3c328a951b63379278a8d7195493c546990fe1fc419554678a9a153c68a8d0f9a0e16646874be58b322f92a23c54d0aa6511aa32d1d10f9d518e2ac8e3aa8c301140208e00a8bf17cc26a545d8a9a154c10881cea8b7474c23452358c420dfc91a426984d219da4c9c54d0aa20e4c1438992a8b315342a884790725515e428877aa8ab153c2a884990755514e20283c70721514613182170ce5513e2cc944d9cc237a41498ea2a8973bb43308e8ea89311249445447841e073aa22c20703cd510e348873aa88321249388326a87f05540a88028a5e31b4c978543d8c6e471aa1dc13f0942049aa1cc3c3098d50de1b48392a86b08240f44e9b82763a6a289c1a503950a1e366851284470a1c1118332a8671654948858ca86315dc10891c6a85f18d41c48576a85b18f412b53f58d624fd2a15c6ef283550a606f8360a84f036c06f8416a84b19b43338612a847113c26b41d3841e074aa10c64f0b7e19c2998c67903624cc299ed33d10fd4bd690a84ef25e9507e29e84c3098a19ee93d86798cf617dc33c48d18c5e2342449c547112550763618ecca8370d4c3ab41b983fa06e2a0cc13d0251505e1a9930a93f71df44fd5387843a08849c351b98da246e2079c52f01e550569f9855ca82714bc907541184fe03c415a540f8b76193c338540d8ca23b0aa05c53325651e0e43f8782a813211c4225407902e2172a02c5310ea9500e10881d2a8030f2c1cb53ff84e61e02340c3cb072119f633e8681106e12329fec2790d554fee10d8324a7f308442ec53f7839218dc12853f58b4a156a9f9c85311214fc613f810f05614fbe13e82aea1730ddc85c52f18c6e4bc29f6c5d300b601e29f5c7130e1a1aaa9f4c293036d4f9e09393e581f203dc35553e3827e128409253058bee181420b441d8bb24c142ef4411883a17f420a44038822100c30953e1850e088c19c53df820a4f7617c93c78fce1e621c0c3b306ce041c9e38380a4bb085c92e53db8afa07629ecc6370ae14f5e2c183a88b0f161c24f83aaa7ab4e443bc53d3842e051438b93b2a7a317fc3088418a4bb0064008814524b94f3e1528118a76f0f2c31793b6a79b18ac2ed53cb8a7e19da947c6d30aed1eb61b383808373010c018819d251e07643db87ad0ee2169c0dc450187be14029e4c5f70c0a10629e3c8070f354a3e01885a10b324a3a9e2c7170bb94f0e1db877ca6f709e49bd53c18df61d62205c6cf0e750bbe1ff840b0c250b9e177869d05cd4efe10b83d10e2e177a9dec47308fa1aaa9ddc01b00f14ee61cb838f098e006c2e786c6a76f15841c853b5850a09fc18e53b384fa0a0c18e537981aa4de29d8c369071e4ebe25592a2a75b15a41c953ab81f61aaa9d4c0d901714e9e0728106a74b1c342ef843b08860e4400d9230a74706a40e753a18ace073a9cfc5690bbd4e76082800501314e6e2c385daa7330b6416786aaa72f1ec43c48098a72b039c0835393894e0e9a9c8c793020d4e3e02a805703764e2c086538d83b61edc3d6538b8f6a1e629c4c2bd033a076a9c3c27f005115962b2847d07254e16041938381aa02e29c0c6a70d320bb29bfc20d039d4df636a811705620ad410781cca6f71bd41745231807648c29bcc08301614ac628792b097731af435f86b117714dde227844919fd4dd637086df182d4dce13b88aca6e3031406190e4a6df03440638f86a01300bc019803120114db60f981dca6d70b4c09445b98ef621442dc5369889e112468053678d661ad45de4e51877e39429b2c85911614d8e0ce81b6a6c309240e6535f9bd20a54730535d8d2a0ce29adc4490f014d660c28f8ca6af1b3c13d873d26ab17fc19c535384e64baa9a8c1fd0efd4be635c92f8a69f0a041a88334866f0d4c19b534d88924bda927c6b9249d0cde19a83370d3a181c3ab534b8c424c729a4c78b0f2d4d1e1eb83f8a68b03d4092534384e60b12925c30524954d0631d873ca67f0a041a88332a67b051c10c8338a6770f442ef5339836a1afc2ae533386a24cca966c2ff04f24b32925c27924954cde1a8933585fe0d7a989d31317094cce185835ea663165c2ae52d786a64b5496b873ca65f1b3c39e532d8506079a995c5e50e714ca613c8305055d4c9e36986aaa64b032404f532382920caa990c1b5052d4b4e1ab82810df64b4a98fc44b09a14c761bf855ea637072415a5319822e4b3298bc7df0d154c561ac835ea6271d7c5c053118da6471a2c9c6c50b254c3e2f784cea5db))) (q (q (ReplayFast.packedGroup 6 0xdb4355425f810e422c1da908d209e015402880570762132c04280dd0812103c114856b20de06643d287cb04be1954222456d8bee181c128456b810e422c1da908d0996102406e83b721260ec433784448997021c84583b5211a14fc080816e893f00ec06e840900f2125600d8390880b1bcc25441ad892a027a043c3b106d2021c0d6845f071e101481b94b1212210f41fe904e880b0ec404381ad08be051c2024495845208cc084906e880b0da41c78405081205aa0d6c08706d201441d881ad206e52c484884951e1e01fc9d883e9080a423c265809b0f1a1fe4279449586d2102420694d708fe05a2207c0dd29e9101e10a91d68803024c0488612835b413c0d68369010e52c484883fd8302490c7af41ad86d2021ca58909101b2028c827410981be0854337826e816719bc89e40a9a122028e0c08f5e810f37f4846836907620ef484985871bf6021ca6b93bd014603ec23f8fef072215842aa845f01524184026803b016600a4049808b01223d7c309904f0302160c84884991ca1028e846808729ae11e4847847f1fde117c02a8051206e039c08387970f16028ca698f0e814702a4830908d077a424c04394d708be37f41b483b10b0e37ec9de83910aaa11fc7f79037016615842b2804d0076028c01480890106160c7af8e510932063484840b383364f4c9c7829320f1028e02a8fef206e039c08387970f660ec42c390611bfa37ec0119411050a0424a7294e320f241ac1499494810f0da41d8908d077a424c2b28587007637f46fd80b3081a100420780a308fe4ef404393ab02d104267f780550416085c8359079033a0a4c08487910f6e015c1d881d90af20ea2043c04d035a021c96741ada7ae184a051c0b3081e0da41d8908d077a424c2b285870152013401d8dfd1bf650dc0518fef028603c408c80ad014e48c4014949327dd028e82783b1286e42341b480b3081e10041de90930aca161c0549061009a00ec6fe8dfb080e125424c86ab035a0a4c83c94930e2e05149d993b523da028c01441ada122155484683bd2126015402b81ad07fa52540dd906b0336105675081e687fb01541d88dfd1bf61ecc3cb81050302038c1fe8f5e835b01346fe8dfb0b12160c83580890c2652540d687b300521e5c0718104880f0ec4a1b8555077a424c054906100aa0144a6e8e5120f21624149906b292a1ebca6040b38a1e02ca1fec04d27ae184c0d6808d005102ce1b483b1211a0ef484985650b0e013401d8dfd1bf602cc20a92a307c21254355816f028603c408c81c784fa00a2059c47f02dd02a61b4804d00760ec46fe8dfb015202cc84683bd212652a42b482110b0e4eb49de847f08f206a438793c927a20734917863d0c2502ce0548369009a00ec1d88dfd1bf6101c9d88405275e0ff4a1b93ad0ada127c9518e95092a1aac0d480b3005203c49d5816c816702cc9138f5e816701ec00e8dfb1bfa125435581a90af20fa478783b1016615ac048858b20d6071c993825501be12dca5b41c780e6071c08c816ea64f06a402a805703960a341518fef29da1e243ca87bb020a001c0ec456ba9f20254303858f0a2608149939218880f101c2b58390a75f0ec49d753b187624ec2054c3b10152423420493b081530da4a8c804d00760ec46fe8dfb077a424c23f94a90ad208442c3870f277a06a40e680a9005154661d8838f275a102484983bd2119545e31283d709de0fd295dc72b2575545628b840aaa27054c0a791c0811f035c047551189e24b02a87c3d507e95436361921aaa170f041d45509aa12334c2918d28aa1314a428f8cdaaa0f18b428455058a8e190c3bb55038e7e1b0c3678af6aa0309ec8df54ff85020d4495f52c5a58a106220ac415083218d4a1b54fd8aa215341c944a5894a4d1427254fb88ae14d426f520d85fe4832a7cc0a90442025244dc39d0b36226a9d3c12f274d53de09e82d3024553d620480b0a75703f49d554f387e253c603e94eca9df17548dcc635237153b6060809aa9d718d42b8439f883e0e7aa74c19d03ad4e6e01983b90efd49f61e18078917b1c4438a80f084b349f4385424f849e17fc12c470f878a007400b800f004600949d68569247a073c13f86d5117a1aac387939aa9cf14f433b54e5828a1c5c18e54a38746528c1c254e38b1207a2a70c3cb0725537e0e5943d039d53760a2871707a2131aa6dc3c5074d53662438128a64f09e499354d786d20efc1c754d5819a0fbc04d54d387e2534603f809a873f0ed41cf54cf842e01e2a66c50308a21392a65c6fb0ead53269f28124a98f05148fb54c585b60b8c35554c387860e9aa60c7a103310b56076812485970b5416586aaa97f08448f654bd88a21382a5dc045278552e6007801700f152de006801500f10a9e153829f0d5552d61da841f08654e76500939ca3eb04dc14891f5278f4f1c08654b386d60e42a58c3cd09320e9a206c40d08f20e3a154c2170bb50a8608c82a105521aaa24fc369093e0e9a9cac1352729022604380890c2552be24e94a4a95b00bc0cc87a10f461e4ca55c77d0006041aa54c56907214eb61e593aca94f1cdc27b4513840a144a9eac02f27a9027603e83ef013909a63188268a94b04fc9a254a38ffe20224ffc9ff1aad52862328380a93f03741ff8089016109060738293020908e611c85e504814e7e1e5939ea93b) (ReplayFast.packedGroup 6 0x43d678d90f907de43d2ac8c15702d53cde0e4928f1e6e4c6aac7d4d7238d329e27884ed194d5506aa0841a915b09dc35c88ac8d0f17c43438324915b1124456558d8a3628e2ac5c5590705562601a803702cd4c7e276931eaa3313b4a8c54e38d8a538aac3c27b067156161de877ca1531664854558386fe543aac0c6f10b1955ae1bf956aaaff18d42c1557d87aa21fa3d8c7b10f1251ea456c6ed115955ee025804d0b294dce3709372aaf313b4abbc52323f555d65068432aae706940f345818c86167c36e8580aae318dc2b9556f89fe055c079556d829235da4f0c025004e2782916d22d0abd55ae23693470202025c0b2465986fe1af42a283d709d6186c423881510fe46b432c83f4a6531b249945407a80e4d1aab4c46710621eaaab3c3e70c2555962a3864b10fd225644a82acaac7115c35555618c961dda9a3c4eb268d557e013838929c5557626a85f306514e961bf93a49e6f0ddc080846c9e673cdc1f68f32aab7025c080816c9e1f3c3ca9655598fde13542f78a76aaaf5544a96542d8a1e02bcaa6942c838309f40e055558ca61bdc2c7555381de0462aa8c7231086212453b92710be20cb2aa7c3c9071d54b6275952c88530e742148892aa9b044ca99542d8c7a181c9e4942d28fa07148f2421da2523e640c9905c838308740e0554b8bfa184412b5549a70a05aaa72d4e502b5551e01c8035049d55160ad80ef02dd550e36f848ca377071c8dd554188720e4aa9fd2c925e20f2c1c7553d804a056aa9dd3ab02b54c6e369931aaa5313aca94553981b602c2a9bc2ad0562083436981ccaa6b18a443f54f79f1e064c82951259f16413c0c990fca10703d4a7b4fc59f2a41640c99124815302a40be81791f893eee7dd90ef209a064c7c44fbb9f76420c0c08f5caa67143c057816e9e933fac80181931e9154c67928efb03263c2a6bbc44b0a460f6426b45718da615c26b6cd771ac2166c6b6552f8b4a35c2a94c6bd06fe54a4a96c44b2a5942fe4238815217d54b61eb84d4aa4313aca90552b8f022152a94d4090abd549e2fb95258c0a104a1b5c36b0729548e1e48392aa431af430b85a508960dfc1eb855b281213528ddc1c3055d423e0b780db11ad3f0e7e190fb02f2423a2b8c635238e46ec2b843bf86d60e3a1b4c6c50b7a164c2b88575077e0da431a838eaa3f050c08c551d8412079aa8dc13f024950bea1784de9abf167c6af5519889613521b9c37308b954466aa8cef0a3634eaa7cc5dd0ae153d61c79431a86217748e354eda9c601dc1e581cb0ae15396010845ca377070c8dd54e38aee50c40e554d384ce52c63188676a95b0d2460a408da4c602f40468338a9534c9c094813b0561524e13b8149089e25dc96e54698362157630f86b70ab9516627f83e3287e1384271845b28a30f9401443e388b20f8c26f5437804e0dc494041c1838206baa17c6a50c254f4613d8860a17310ec05793d1082242e443451e5887a4792a09c62d11921a3439e54118e4651a2a07c2170bbd4fee316863b15754fd63778756a7df13fc95553ed88ae504a932c3d709de49929f4c7410e7e17dc3468756a7bf13f4298888d8e8217f4446528588824a129edc275067a4fea9ebc6bf0fe21fbc42387d30aba1c2414b4d038b4a340a9e9c13529594ee62e893eca3af0f249dc460d8c1a475a051c03b01450a860a082a0a79f04dc9ef44298a4610a2936c6df24d94bde37692f6a5df1c7c97753038e3e4c0a49cc04d12714f1635c9510a69b1bb49a652578896495a93fc6bd24fd22561028894a54709dc95152818ca64a02265c1370995127e1e3849e848304dc120409d818e02729b1c1f126c54eee3189450a76b04d408353b383ee4f6a9d8c1fb27d14ebe10b93c48347152c0d14a2d879228b2251c13f0945097e108825e81670f3c05953a184224e8216ac13b05a94e7e108939ea75b085ca72440d879210329d2c61727e94e4e0a093cea6f70c149bd48938c96224a9c7c62b281d4dc61e093928acb0f2c2b25361841a4d829b7c0c726e14dae069936ea64f04f49b552fd8a5a4bf2249c36d09254c461df9436a59f0f24a2c52c98da64b2246ac3c111a93ade0d28eb69d2b0efc74a4e73807239ca951c21b06960c92940c6f72865475e9d5809302b53eee0bc817d1f75071e13f81c6a1171bbc76442218da60724434942f04420874014827f021e0ad2844c5070d9541be10f906b86a6222a787c7f506553a8637e85949bfb057407047cb84264a023d9c20d03951e2e10a85de8947128c093470f871e53ac1c94483879a131a23bc47709061aaa2c3c1cb262207322c1c6c50ae10ff606c924284bf15a40e740a38876110c9dd838e810f021c84483b9211a097c81b853d209e42441fe808721120ee4846904f0a7a424406c80a289970a4c086425f810e42241dc825e835b4a5c2ea4087835a40dc043908b076a097e846853d209e05dc84841bd80360e4a0d6c08721160edc84983b5211a00ec02b83b11bfa37ec827825f1fde03bc23f8143023205741468f0f099641840d685550b061e843d781bd292a08cc835906f0096082c939458380aa01440cc41ad9bf637f41d8808721160ed484683b72126097c7f780ef08fe050c08c84cb20c20574787904f00aa01441cb83e9035a15ae50094c08997050c23f856904224eb415182ab274a)) (q (ReplayFast.packedGroup 6 0xc7c98a85410882110c0a288ab04d658c4a5c8ccb822e53e2455c31f2c490b0e558875f0dc2574c45582c2957f1d1418f82b92c3a0ae418f87450e064c541798ab1099234d427f867f0ebe1b841618451157e051c0b5816909ca045c1f295c101612afe1a58277065a086c5334591823a2b22161c34b04ee4f5c6488ccb157e22c4b0393db0fb615142a38bbb0586342468881d50da6193c2c848b7823a349a455c6b32bcd19fe4559271116e2ac43af834b0dc258f495195d327ae19fcaf348aba4e222dc558875f06961b8418f84c91a6a4f5c455963eac8b0ddc242564386264c52b1dc3132509574e558875f063e34d467f52a395621d7c1a586e10fde49c445b92a319fe58e466552a395621b8413b8723063e1acc69a844b14ed2ac694685110e8218ecae88ab10ec64a8c19e8a62a54714443a0863b2ba214343b18ba514f2477c5ea85452c0e2eaa558cab1251b1b3c9224ab18a22337c55887630e8218ec5314cdf8a225742558cab11d5614348ef876306961b8413b872325461fbc3e985112ba21d0439f86150d5a4a34ae98bb705ea337c14b55d3889629dc2a28eb909d632aa946cd3f2ba62f32558d1df06961b8413b85072b1e4a343a086930bfa18ec27284df028e14641939271116e58ec3a6864d156158ee3b186e109fa2234ae8852f2c75223627e888cac8349c445b87f30eea113c28e874d0bd6135ab1fd6270e9958f693888b70ebe58f4455874cac7b1d7cb1348ab895622aa9ebd2fd1995337e3b181b51a092ac63b1827715624f5c66f563b978258d45d553d7a54606d431193d6ac731934290874cac6b1934293874cac57534c33985c32509586e27f962d262934d63af8d34ab1357041b24d35ab12586c69a962b0e8a0ae43819634ac6f13ecb0a563584d64c54b18c145063958b60a2962eac37586c15c962b2c52099c135826d0e8a58c2b14c52f09fe58b4b1456338bfa181433955eb8ec62f9aae0c06f00da0c72ac4d5c12b122d8269ac763069609dc38f86e10d6634d429584492bde20d441b95eaac5f120c2a055c1ac361d8cb15962f2b81092e121824b0c2557063a282b906b258cc133826b04da57041af563395c60994b14562f8e8a0ae41ac962f04da09ac15c8745045258c698a95c1a7da14bc22b84ff2b8254e4259816f125e4822b17c2290a5e0d7c188826f09fe58b606f8540ac571d1415c9624ac534fb429784ff0a8212cc22253f3a35a4fcc38556278c9a2d1ab12c35906c10d761ac835cac47484c1b2562181de547ab0fc43b0cf158761ac9254ac371d7c5b55589869609dc3a286e105720474af79315107a0bccac45619896649eab0bc50f2c2b10ec2a056138c9a57a2b08c2f304b60d92ab4c54506fe55a2b07c399084d583605383e10831582e0a182b0a37704ec09343898da64fc431a84190826029c1c491bb00514d0e17a9342a4a3147c9288834abe31acc2a295f0ab131f7c16252e38dc2147c97151ab82ae56248d5960b02d6005402e93d10161582e0ab958902d246acafcc0172bf155660ab958902d646ac02e80b0a8bf09dc39081492bc25564a2f443f84ce4934303843eac1318c43394325a4d60c92af5c8b12bd6220ab03c64d25fa57a44595605868249bc935d26b0e71493e327924eaadb5784ab656038a3e578a21fc63104ce19cca6983cf087e0d92b00c6930bfa1392affc5451105116e0958e7b08b557f63e98296abf7141c95555938d66564aafcc05f023157de0ab8336abeb084c90455f380da09ba977c52525dd10fe189831124f601e421f8676a5df4bbc26845918c5616ec2c855f1aa564e92ac7c5072ba14eee107856d27751646ac78590abdf14ac9a655ed8d1a3b32987c8a3113a29dc41f930ea6571fb43b9932b0649493e315924eabd7179c3a6545fa8be0cb2af4c723043654d61ea9534abcf1494af155e5841607aaaf1c34904ee1c8c22581492bc2135c4bbc5f30bde25dc44355e1869209dc0a49550abbf39cc17655dd932e21caaedc25b05e60d8aaecc1b52672268414e546584ea086c0da832b28ca0a72aebc3512399575631195d2899f29dc42184cea3a711a48e984cea63b188498e91ad0362165c2b68672aba709d419e93db036a4f5a997c62d265d57463168740ab9f39cc17355cd8656572e8e8885485d309e417f82e8ab931b3c39f524f8b7619ca43cc34110f2493aae3c7390bc65462ae2c60704a9570e31591c6a8a30f8ca2884deab8305541f284e6ab7f18c412a55618a8e5582adec157269d4c8e8e89322a9f305a40b7808502b553b60e594ed29f156ee37d8355119156e60ab8860ab6f06a435555b58a6a5032905c62d0e7521e6935887889c31384271869b241556ce16287df107956c613b95afa69a11243438834ab5b141c39f86930d2a56b2a7dd4fb0c0a567aad6c1570a0e0ce4ad5c61109c956a601c803705693cde31b8f36a3f714848fd55a790824c3a343c7230fda1a1aad2c6fd10c5473e8e791eeab471a4c25455a18802056aa8ac6392a29567e29a8ec28d0f1a1c44151079f9e426c0bc9106ab3b0f1c1cb559b8202051c0b44adb829254b256bcad70b362b6aaa5d54b08354ffe37093fe860709e4089830305615666329858cab2f0f241cb487590ea543aaabc44b2aad56560a49520a4ff112c93f445b88b64af2ac9c44908d1) (ReplayFast.packedGroup 6 0x1acc16186e104ee1c8c9ed8d350fde32c453b84eb1d710e2631d874083b31eac0ec833f09b21acc37082770e460e24af396170a3214c442685e1889613b498787390bc2178c53b884323650e263d5850f0eca076419f84d905ea1acc22f86e10e061f741c48cd10a3210fc2988a108f5714343d584d903b20bd422f86e10e0609dc50f850f0692334428c85311a4e22dc22495b299a358b42a0962f244e04fc7dd47ab8a1a132426c86b30dc21eacb018cd09f6b143c057863d2a6605ac07795a097571bdcacc44d98692136415c831f06b2143c21d8abf0c5e58345d581d905ea117c3818cf127da116c26380bd028a3ed4876817920f533c61618b6c89b32eac26c876503b20cfc1618d5127da34dc6768529087d2eae26c8a798d661b843eec44b09da58f226cc1d905ea0b0c13b84d90a1a355c1a486e127da34f4224811d19e20b1429487dd1076550a26cc50d09b10f7621d841908224f241ee94e111a1290e21d8676943f4fb45b545f19086212453b92710be20caa110c3c9098d076611081d9143e13b43b2873714860e24579843f0a3214a4b0b8baa9487287c161822103b213b439b876517a22fa49f69617178e146421f4a1f83b2143457c42c98a32578a0ecc22109d2117c38181d909da1d9439b82c90712553428c8531109b2d6421fc3490d661b84ad84389a7da0bdeaf38b6685931acc22f82c30dc21c0c13b831f05720b249f6961b0a324bdc69b83492b5d0b266a88a21143e590c1ac8abf24f60d820ecc2212a2a13a41f486b308be1b8438182770e460e243d5843f2a9a112428c85312bc613d445b884d06924d343dd8835107a220c3ef85470a960b2416282f703b11eae35986e127da3b0cab68b468713545427486b308be0b0c370870304ee1c8c18f82b9149e294c1a484d92c9a0f7c9f6961b087e1464224811d269a20d441e88830fbe15141628d690a7a0bcc1c444d9858610e635986e12ada33c2110c2210872112435986e109b21eac52186510876585ca6985312c7a581453a4a438e06117c28784d90872121c3d587650442112435986e12c0a58f453c8bcd0a6254cc0a1962e8f57136428782210872112424386b30dc20ae4286811d2c7a2f3c298845b215a14a45d744d984420b0c57d42218872121c22f8703063e143c3d595ff2a9a136428c85312a6e1d943598a432c0a0882affc7ab0a1e545421c8449090e1acc22f86e10e0609dc39182b92a9a14642988a43116e550c41a888325b6381aad9d5b32a854c5e98b82c48f57143c21c848708be1c0c18f82b92bfe1eac97bcabf2c86131a3d5c48708924bdc3b2850f0d66117c16186e10e0609dc391831f05721eac6a855ff948610e297bc50f2a2a112424386b308be0b0c370870304ee1c8c18f82b91486355c3d5c45b023a381c3d5883b2c36146497b4a4388921acc370963c887310e457986b30dc2290c3b293ed2bfe579c5e6956d175557fe9f686b305861b84b298bd0948757fc9f68a42abff0b0c2868bee88731acc22f82c30dc21c0c18f850f087210fc3b28b632a9a14642988a112a6f194421d862f29a6234433b83d129ba131c0a194f902d2008c07d95369423578c691443faa2a143c359845f05861b843818d3d2bfe553221cc50f07d21acc9f6843f0df2579c29987550eb215042fb8607068e10e425b8a430eca59542258a112c0b189cb0256558c0e17dc1f486e126e60d04b1e8a1094871acc37096531d8510fe9f6850f058659543b28a430896288450f8d51087618bc21f96172c1a2b5424e8341017a3f0a521d6550eca143c35982c32cb6585c2a09659148e290c21e8439096e0bcc03c835f06ca0d1c130965726e5596eb2a876527da1acc16186e1063e13641a4945f26e628846a88341087e2b52b2cc50f2c2e15045238a43087a10e425b807906220d948b682612caf0d045725655aa2a4fb435982c30dc2355cb29c44b2c795946298920eabff14c46684a13867a2baa110c4490d661b8413b872314262b3c9a68221106a57fc69f554d8a8258bcb169617087a01ccaa6964f84de0d92668cd272ada3342b26c4e92b92355ab05c53109fe5014b17962d0d1a1a74b0552498a8258bc03a9248ac971944a695649841a0d92245c6f72566566428c848a9a53112c2248d28aacf581c19e963890eb0f5443a524980da11120d5c72725021654013801f0356559a508ca131422328456791e324913b0e2998ec30bee591c5b5557d9a9e4fa4365873f0e820d1c367863b2af9591e2888740ac7b0d24a2f563995ca2b64af88aa8ac3b1b2c1618d4315aa34d439f86cf17a1581e94685110d962fa45ed95f10a1a2ea2af3c533281955b6225956caba717bc26b557d9a7e2b3c69a8bcca5f7045c97d4ab18fda21045584aa78c362a9aa9ac64d2a6952f628194bca387142c8e15525818606629ebc48509720e42951c02529f1097e0d2825ea4a71894abe51cf8c0a106a69ac6b104ee0bd40da93db067a57f43f74d098e46086c30e887e9563135c2f98886945f0f2424242c38ebe1d8c5588b830586143c558875f0e8a0c7c15c8d97157e4c541ac8145145e0d8255fc62f08760f441e4952511a10b0e558875f0ec60b0c5c148aba4a61d3233fd6390a42473a161c745063e0ae4b0e82b9063e1d1498a82f3157e19fc38182c3115612ac29b48ab8a16)))) (q (q (q (ReplayFast.packedGroup 6 0x5546407868d2ad61a344078651280a1b245b4880f2b76554285cc50f2171554640795e70d922d7c35686d50d92203caf3868d2ada0f64764851911920d1c227957918a230440a482770dda554426b55798d922c943569567161d55b66648ccf1892559c606556b86a62322ab3c6ed2c05557e225837f09d611b2aacc6310ada19da282c5050825501e1bf9407178d555e215954d89fe1502407c80f0d923534a9dc76117013ed6373867e901f1b245a2880f2a761b2468a8b24901f2d3c6a6861f101e1b2435686910d1e0c7c65d954d099213b4abc8775114e1ce41a089291f6a2992aa6c80f2a761b24349965116d147561aa93349a9b1b243678b8688531ba4214480f8d921b3c5c3880f197533a606f844499771b543648b529033147c90a480f997654ec364880f09e2287c651480faa7633a465d8b4f0c3e1b246a68cd71946191c21683d506fe543c409880f109e20645df85970b32351c9598bab0a32583a6a6ca1f2a7533a665d953b0d92287c6a64cbb969e54ec36486ad089613b4aa68cbb06fe4754abc8ce8aa9b2d3c364954d108a211c40a949f166555365a7868d0d9255e4640954310ae14643ac83531891550e0a4952d108a211c40a949eaa771b245c4553789e22efc4a18738a99f112cab5549f86fe2efc32d9516a8af0d94153856c9a1f0bfca528895912a0bb25a7c6c90da62dcc68786d50da62d3aa16c66b0c254eee95495589f6b50b47da53af8a1e02bc31e83dca70f1944a024d0f8da64ebc6878b76943f1a4c3468531143e5012687c68d0da6343c3b28b712b764e1a9d7c75f1a1d4e1e5848b71035623241a98b1e9ac31d8c6b052d586aa1d6268ac35325a9343e36986cf16e934366828d150b363432681cd031a1d4dceaf084d6a69b167c2cc8d64a697194499cc6ef28094c5e13385c70cf108b611683f8a62b515c2db530f90ae50245e352a384ce56fa94fc4012a754a7600e8124a4db022c0ad5249879e533a8d9c6c30e7946b62a0842b253d2fd6283874097e7114427c84de97e309cc360888289172fc422484ed0ebe2fec35786df14720f64422884324da211c416883710b20e74ac98bf50202122c2cb85bb0e162fcc179855d253a0a4c5c6499183e22642876c62d20f71b0c39d4ecf879200ec02380d70f953b0e38a84970d5534d69768343036a57f44514d21889e146c8f74a438c5e290a508c1172592284498d838b270d33c607293d499a30f5c43f426384c64eea64ac3bb2b152f2e31a955e97931b94b1a4bc78d7a4d2a5dfc6bd23592e8e311933894f30f449d743878d2a0e1a508c637022e4b240e4825726360e2c05281c6935b01bc2ef47438c464ce40da89ac8a2b145431d8742915b166c6b145e186fe4f1221ccb6116fa0e745a342c98a6217dc2fe81d9a80a1a6c26f41ab83b2117c3818439035613fc29894fb2c5a58bc033806d02860b2421fc36504ce235a164c53109fe53ec92441ab88720b243598a792bce06ac5d1843f0692178427888ad2c0a2b0a2f0c43914f2579c0d58a11087f06ac53c843905921acc37082770e46178421f8519068e3b525d1c1ab059210e453c95e724aa0d1c21f8a1109e222b45ac4a1183b231ec64a8529142110fe359844b09da4dca0d5c2c9068206ac21f8a5e89b30d9433b83112c7506ae164833f087229e432895e703b20c7c15c863104ce534c33983650882110c10b843f09b2153c37b92b3035655ec29d83a724124a8a26cc2f314f210e432882670c6219cc10b94d3088249541a395e70d66117c37087030bb62e8c5df8bcb0a8e13625d1c4410626028c9644a7985921d9435986e10fba2d9a3d5c4ed09e2328221cc2c903b20b0c21c84f1166d10e616182b9063e0b2453c83490f560d6492a84ff03b21acc3708ba30c4a2f1c21c8ecf06824c5456582f309b12f1e15c831f06b2495427f82770a5e46c40798541293e051c259844306c209ac5e38739113a47441a48326978f0c7c1a0931502de239c904443984ee0c944568438974758145544a7985921acc37087dd19e11eae16482c30eca2e1221fca7905931eac1648651087e117c38195e7178e13fc298960b2c5a1504b179227027e3eec17a8af885931eac16481d908be1c0c5d18bc709fe14c49244bc7859210fc5b54ba39d862b3622b85352b3e287e27f860509bd1eae21f82c31715136613b87230892047498b443f859213640ec86e104ee1c8c8ef928d0a220e2466f884d27be4fa476185192afa0d1c50f87ab17462b34690833d087d2e8e37082770e4657c469a844915851eae5e487ab177d287e64f8a9f1a6a2e8a508c1d9087e325226cd1df03b20b0c37082770e46337c94685112c8e0e242fe84d9111a46c428c834914221124ab3843e94230b0c6968acb1a6a2f1a3d5c4492be113661a4961c8873086c56542c989b20b2416187ab087122de35995688f57337c26c42c98592112c35986e12bce1eac275963c8f57076435986e12c063272164c6b30dc21444905868d05923b2226cc44b0d661b8413b83492bc60524b1e85192aae13a426c87ab109b591c2fb873f0d1a1d5226cc2c303b21b84359834904ee0524aab84d919891eae0ec8b3489b3112c0ec82c30dc21c0c13b87230572591c94685110c6618ecb03963909b20d1c1af836104260c740338141211d136619e844b03b2) (ReplayFast.packedGroup 6 0x13b40ac81ab11420d5458682ab15012ace36a8b2a954b283c0ac86cf0daa324461f81ab180a285e1aa9274941f25bc4f6c323166d25be1a99274864705643af83230a5a1b3c5a3446998c60b0c60f433596b2149c59e423b847e032c11d432382b21b3c191876317060c8c3678335164e0c8c23486cf0d264cdcb1389ed116622bc4b7884110ae22fc5b549eda3b22c424b7c6cf06462d1c15586cf0646589c99b84690e3e2d3c2a2869514ce2cd4588862323b222c44578837108257bc5b093ed16d60f6499e8d7691c31a4c45fc4ff117d237e3268b16917f055cad5958690eb04e40cc925f05f10ca61b2832906c10cd60ac86cf06460b0c5888875117e099c18f874511be143cb0b8d97157e1b2429b849d096e0cd246fc1590d9e0c8c1a686db2c7e21d445f82670d9e2d3c19185451166589c4708a672bd22d1a45fc15910ea2d3c191834d0d5a25bc521864f11be27b445f496f92de27b6179836492df056423488750d9e2d3c191834d05861b6c356868d117e237c327957b12de0d924d4c64f0c62551cb15496f85fe0c44189896f180a4a1433c859727e523863678b3491bf056416186cf09f630a245fc6db0b36192438593650e9921d60ac83230ec61b3c5c146c98da61b2436a86950d261a3431792bd27da0f740ae8d0f25ed203e36786d516a913ee17f836489b31d8c68b44698daa1b3c5aa83238ebe0562116c64516a1056636481592aa22e22115c5232ad905661918159045608b43648b44845b08b45e486c908d24fb45af4469901e1934aa886c90a1e585c6cb8abf0a3214dc24e874d096e1b9c58783358d2a1a3417f82ed06ca012c93d422d9a9a1b2436a8469066a562c1164469868e203c27d869327da554436486d525524cd497b43358d922da2116c3470c9a2d3c6a6861f0e3a151436486d50d5a1a541ec8521045a2c945a98a65068255b2116ce79066a08640a392288457056440786d30daa4eba0acccbb064608b43f8882f108a22940ac86c9101e0aac47088df08d24fbc1158a9488d31b2440782ab2ab63532155c6d30d921a4c348868f0d1a18c4133954706ca0a9c18883132ab215b494284410ce655ec2ed422b8d261b54364880f1a9a0aacaa88b4f0c3e1ab4348868f0d1a13fc11584691566274c4e890b888d30dfc27f831f0c9a0f541fd834d0a5a2f243a68ac70d0614bc8d643fb84ce49541b2832985fe0d62115c9ab13522a9464084d9069a181411542ab89d255f427889ab1352328c55284d908d20d343028c8104572f248d88c9a82b335345a7861f101e1b4c36486d50d5a0564215844108860e5c1fd822b065213b48fd9599190108ae6a68b4f0c3e1b2436a86ad08d21ce436a86c91a9a11a41148b4f0c3e1c742a284ff235630f4624898b06fe193446b8875055608ac8a5446989d213c48d58c3c87f708a41a0821b24461ce427484f1135626a460188d705fe044c50741599a9a2d3c30f86c90daa1ab40ac873909d255f42788ca30a8246ac2978c3d07f632020acc2291a9a1b2436a834102b213a4abe84f1187a46ac651415982b25534ad0832882b335345a786c926620ca429789ed0d2a1a4c0ac84ff27750ca63648cd718c24cdc97e8c1c845b211c5a78d4d0c3e1c742a286c9065211a41bf8bc7117e08b45a248bf8d5a2d3c4078847112a1b24532422d902a0f541169534912b18c4133931c90e317cc11644698d922cca1fdcc9b069a2f22194cd4d0d920fea191cb4f1a9a187c40786c90daa1ab445988af235e211c40a8773065210ac21d83230e722d4c1fdc4f116650c8e4208b4f1a9a187c38e85450d921b5439b83fb191e55e466483d519fa193429084d310e2051c10c83232b0e31421fdcb4f1a9a187c40786c90d5a11a4640837f178e22fc1fd81b11566025c44044699a9a203c5a786c90d5a1a4c348868f0d1a47ec234837f135626a465193ef187a0d0490744698c3e157ca8781b1135626a465193ef187a0d0455282670ada1362194c8b3115e2104458882d1a9a0ca439b8a171976203c28788471a9a1b243569617112a14642348b68942f1b2436a8a1716a556662928856942f353445988af06521cdc42088b1105a211c50b53318a321b248fd88571901285e35686d50d922d3c4078d4d0c3e4cc4acc84ff2b42285c50c8ca306fe2efc9e285971a4a19e425b9618ab432d3c36486ad089647ec233837f190156662a085192b325684234c44b263e566c23455a1942e328c1bf8bbf08de165c080908f0cf156668d5852f13da0d0455285e1158d27b661e85e118b10ca63b987ed108e2d3c6a6861f0e3a203c2a286c90d5a1a4c39c84e92b3256844f684f1135626a4651933127de2a946408c3d0c9a086c1a6832910e2051c1e984e493db211c5a78d4d0c3e203c2a286c90daa1ab44f789ed191e33f499893ef157a3324b098c50ab431b2444a8b68a5734ae41b2555b95662b442908a38a663099c9989558a8af051caad520f954a42e6133945709b12256aa88b4f1a9a187c40786d30d921b5435686950d261a3431792a9257a483c9f690b907ba4bdca57815d05fe2252abcc80f0d921b544f689ef1a9a1a4c348868f0d1a4fbc6288341157a099ca2b9578ab33353436486d52b1713b45a9557d89da13bc64744d98c621362abcc63113de27b426cc26709b155b651c84ed2439)) (q (ReplayFast.packedGroup 6 0x47026a2c54f0a9a0d94699c3d12401345607a948a9a1f081c1b14cfd8a9a153c1058ceb87a21762672c2910526450a669c60b267d32ee33b8c9b879e203a5f1cbed17b6166c5f14c8197de31f63b28bec988f1d7ca9d44d989b2346a61bc3cd250d30b62e885d300f130a63468693147d307e222853f2415305e37c8457147d303e32986f72af52d3e2df9580969700e4a5f4b398412486251fc049009a12a24e7c9cf139a00a2510c1c92401283e15e81da93eb03b497949ed809a49f24c8c34f161d259609e934491c3084c137463b8c76087c9ae873a917f14a408e90a68eb314cc3ac48b786924b9244dc53128b122560b98fd08bdb1474227964115620cb445785ed0e990f061e083aa911f1b94295874c90c70cf4a81483d8dc61d320f1c1e31d4120e69ed91b7179120ce22592ae9057029c20d480f8a9e15342ed47dfa4be06623d8c8a5108e2e8a3bdd27503cd0dbe2ca858f06de536a369c21706391b3e10881cc8d0721dc3bd45819fde05e47a6455b9f7e43cc0bc908689a73ecc0bc9078891720fc8d784d309a217ac341874c8647194483542e9810a00a2163c7292ac50aae0ac8039006e0aca0d0c3552781056617486cf058e122c66c868d0342122c163832302b21b3c1558c4b03561b4c607439586aa4832163c48b02b20c8c2ad844903422d3c367868d058e160429483948b031604369c53125a9160650b8d4885d3122c17482c6872b192c44d42e983421a34191855b0892056436f8b4f0d9e0aacadd835505d2483450b87590eae075408d85190c82496c41c883510ca21042c083d911360e54590458199d61604672448b858e068434681590ab61b7c191876509160aacadd8355241a1d6408d851924b620d4420958d263e0524623448b8646156c224815903422d3c34695bb06aa285c3ac87570a3214c43208cd511363512163c1590da61d9424582c705560c8c0ac81ab16460684346832302b206ac9c38b1c858f1b4c19184ed02b2122c0d58765169e156c08e851f25c649fc41c8835107a20cc423884110561f7c447958d2b2604043d882c70556311a3d8c2f30e1251a415642c78d1a068446483470ca205642ad86df169e1ab4163870b03aa165c2cd88d10b1e31f2245c1590da61d940d0868d161a55ac0d0868d02b21b4c3b28b0d270e2c1c0d0868d02b21b4c3b28b0d1d9214645a7855b064649fc245832309da06843468b0d1d92146446483470ca2228460f8a4304ce295a2adc55b064606840ac86cf0d1a1ec436987652bce14cc586930703562c8a3d8cb610eca2d7458281ab2ad62c6a382c1ab16391b263648c168dab30b40d58c6e8da70c8c0d081590d9e2c440d58d15164d1b260d58c5a8b5b010c4c8455b83420d542ad81a102b21a343ac853311921d945ae455b83421a343ac85330d9e2d8226bc37d0b56156a237c65124b1113631e954a87f3113c1cac14909ad0c8e36a8b3903421a3419193870daa2d341ec81a10d1a0c8c76485192b76579c15581590daa1ab458c8b4b1606052436f844f26e50c8e40781590daa1d945a842ab9a2a068619186d516ae1ab45a782ab06fe113427881a1177e217441892c1102e11bc1ca861f0646334c2d683f919b516b629791b107a6555c1fa42ab8b5a27b43d8846f06461b4c36a96170c5e365c1ee8abf015a0aac5108537096e1c12155c2ab08de1a4c45f86c88f6313242d6846f06461b4c36a89ed2c2e18bc6cb853707ba2afc25b80ad126a1c1693d92b88b5b11340ac876506462e12282c1ab06822a22237c4ff0a1e13a45a781a106461ab459b8b6d07f3112c91a43df8c9e50ca1ccc34706490dae1ef8504834330a461b844d0b2e0c8c0ac8b4f0daa0a34356868d06d60fe432788632af61634507839903421c1423785ad096e33e22d6c4c926d2147c934881888df27d423783c30cf511be220844324f647dc1b241a186fe112c277861f0e3a16b438288b708ce20bc414882d108e205441f88a3178e545c9a3952d0e72068406682370f6206da1fcc61f0b3632e468984eb08960dfc233882f105a211c40a88a3178e2254470934686d72d3c0ac859b064611bc673844d169e05642cd8323186e11bc65c86d51a2613c41bf8a3f147a352c30f85970da61ab41ea870909fe0dac8d88d33278a20bc4168847102a228c5e3889507f2238639c823715c10dae2fe860506d619c4339917708820c4c93d446f990211bc1918b6c88df193c470846f11c2113461b8a0f09e22d3c1bf86d30daa1a3432785970b1a4c44abd886306460564349870909fe137c8bb85fd0c2208240a2867123064a14a3e896488df113461b8a0f09e22d3c1bf86d30daa1a342cb858d26220c8c0ac85190a5e11bc62e81ab09fe306438482ff22ed320619186d516ad30de6148b4f02b2166c1918c370c9e2dfa61bcc290b2e2342614c32302b22d3c2d28b84956731dc0d58c32954b13fc8d8446f8dbe4a92226c6cf06462e2a1cac6ad169e0e543419234872b2d3c1bf86d307d21b543108bbf10ba205cac1839528020f541fc80cd108e225c41886ad246a056414686ad089a11bc3858137020a1e4c3d0819922210e568ce9311072a0e5c8d2802100e2108405c8fe4941f27b43468653141e05645598aa5280a30dc0d58a1717fd2a960ac8ab3154a283c3b292b324ea146458a8c1f868e) (ReplayFast.packedGroup 6 0x73c6ec4853851a0afc749854d0a9e154c2a880ed1bb251740e78ec700ee15f41d48eae86bb0d74879860b0d4e2e2c57d833f165232ec19c4505974231dc5098bee86bb24d41ae82bf0d4e0aac2e98b2886bb1a4415f86a7055e14146d3830d063e0d72282c691057e1a9c15782ab0c1617e40e2850504aa1a9c15586911a951416a47826704ca2e2c5c287650d8e2e2224fd1831d8d0afe1869229129a182c353854d0bf21a440a2873d115a39f4763849f04260d6c1998ed30a0a4dfc18e920d1cc20afc5a58e1128fa012457d91e326be12fc74d4505929a22b424f835b1da61a9c305833304261a442fc873d028a0c54ad488531b4e0ad47308ec7061a1a9c2a6855326fa141411b8da102c605747798e270e6e0c8463b4853861a099c1328935171201e425c920f0eca15765598d1e893f25344568ec70d2217e439e82f3061a1804305854d0a9e19cc7479259062a0c4492d82510362127c6b18d7917021adc2ae8853112230bc6b5870a893f17e4305825128ea09541888315028a1a64352854d0d22512c1e6853f0a7a127c7f28485147e58b292dc54d0aa60734730823124b62b9292cc94d115a3a3c76385f90c164962456d27d028a253430086a70bf21a44943821325160c54ad488ad0ce209b41e6893500f14a2e1098145061a0c745c286910bf21cf44a686010ce209b402d83cd126a476a943d27d0bf225343008673170949f632a854d0a9e2dfc5c2859916ed496e574876515d54966a238e6104a208c45344e2b9a3e34643b28d1c9adf2c4c1a48b288a0b14145754d5f9c5638f2456cd5f0a9a153c5c088ad1add49362a6855128a538ae715857d1c8d48a62a78553286948962a785510751488e1d48ed6a41f30bc5c08c710356346263ecc7d1c8d36a635e8da89fdf358c7f78be88ba7182c35385d2a41b30cc5c9833f17f547ee2a78b7e929b1c5c4a651f58a9a153c1e7946c8a0b2ba454c8505158125362a7854d042e25328dbcc071926330c0d58c40a35b1f1c11f519d9746572c9ed518387a236ca85cc217193536ce10a880e9b4f15342a9906a861f36541f88ed8861b43cc186830f042e15342a7830b129b0f442ed430f861a0c3c6d3894d05fe42e4763494d861a0c3c305894d05fe3b1c99f8ba0929b0c344a6860b0bf20bfc133944704a1369e186830f129a182c353854d1d8e460ca238e611b4e057419c919d16972e845a58bee97432e846d9519d8c1617e49124ba186860d045d04da7861e0c34a238e611d8e182c2fc8da104ae08dc5758a7d267e369a8c1c2ff061942e6a23935f17dd37ae2a6854f042e0f2c2ed4da98c3e54da65dc933126a544a525cdeb1b5205e47094917840e28222e9d513067112b630085f90ced0c364a6836504ce29a4353894d06ca3514305933f0d220c3415794850ba6392c01b8e9b05aa04ec256927a8ba71a4418686a7055e0c3c4a682b917de2e841a08ec71c9e38cc749866f03f63ad40688874861b25342a68553061a083413381cc861b0c344a686010bf2292c1088cba861b0c344a686990d221c6401c94850c0215342fc85530ba2174c36782690cee01e409f8d44861b253401c94850d220c3444c430f8d321a442cb830f0e32245a7f2c0390c1617e412a81c501ba01e2669c4090721294e2a685530072083494581cc947b153c2a884a1075528c62be9314922f165c4a686010bf219cc2a68a3d14620c3c2cb8917129928f61878597129a153c51e891714a52b8623f8d72922f351409f94850c0217e448b927a94a7165c4a68a4b8c0217e43394a3d947a166c525430f8b2e253430085f90ce60bcc1878597129a1a6430086a70a9a17e42a7825b0426294c17f830904ce0d6c5f1867119a6111c5708a3125092b8685c859b16423f9457050b995d231d47f2c3431fc9294e2cb86910d450c3e2cb894d0d3218042a685f90a9e1a446b48a53149e35d42cd8d7b0ce219cc1868719079a037c1874d458a9e154ca22938098fb518c714494da1e625345c54b4b9ad206d4575494d970a182c2a6854f129a0c2c17f85d51abe31f499f8ec7067e1d9463a494d970a0ae42a685530aa252145a590b91a8a25348c18ea31bd204dc8ce944d1cc22f6c0fd82f9279e1f8407180e714021e4c8e08e27021a50fc0a9808501162f445d08da11b8e550ca78519d8c1615342a9855126fe073c0e88e8f00ee3b1c92691f505220e445d4948917b5460e5c28d45230525362a6854f00722534518944f147942e6353869105612d2e5a5919d2172153c2a685d5235712bc16a519d806e52145a5811123822e148ce8ea30976142c7238e571de604e48d587651aaa13bc66151ab80f60fa40538da1019215ac04d51a5806207ec4fd482b8c1217e4415519d970a460e34886a31abd2d2e5a58b850a9e154c3488e9b270242e40f38073023203bc3518d5f1c22389c0b88e4696972d2c843cb8519fb1d945c44b4b8d221a9c15781130c0215343518cfd210e08445a583d10839395e2a985511cad45de0678874a17342e49c050f38bf2523285cc20b1411421e2a6854f00e201bc2ec4d5f8a9e357a72bd43f1cad35ce1e494fc9abf357c2d285991ae5357e2a6854f1abe359a835c20d03993fbe0da8ae49fcb09d435f821b036a21cc6ef82969f6739742ac8eda9e9b00149da4d4d8a3e4bd26a5d3f1014a))) (q (q (ReplayFast.packedGroup 6 0xc0048e97020207fc0fd8e8317c63952001c0eb00123a5c09b80031bfe039408f8105094e001a08fc00910123a5a003c0e500823b640048e97026e00bc2a785510f221e5c3ce877f076239241da8ed70756121c08f82b9057a07b4737400381d63b640048e97026e00bc02484d70f921e5c1cd80031b7a00fc3bc87af14a639541498241020a38740718007036e0ba465d8d9485d3154c2a8803505d1294e0758ed90736135c00480031b7a04043538691056200240808be31d0600fc74b8137005e15342a9945d03a23b7c114947080071f243cb804900123a5c09b80031caa00e468a8e1d01ce0414404c2911d51000e3e4879710123a0c0758ed90736135c02480091d2e04dc01782930482041470e8003000e34543bc80350f5e365411981b69013002474b810117c639541208ef71c391f2607584a701d63b6426b80091d2e04dc017877f008639bc3e4807714111f2601780eb1db2135c0048e97026e1dfc02292251dad135e1d883b5186103ae07583219c3a38ec0b992271b790be638482fc84bb01fc065809881d738ec07580c307fa36f2075c0091d2e04dc0cc80091d2e04dc080802f1afe150c2a6854f0f421e8c3c987e301d239545f18e8303fe03ac146810505fa000c38187090efa3b7c1d8920281d7002474b810117c63a0c0ff8137005e15342a785530aa251740e78edf00ee52ec91140e98f461f8c3d087af0f2604dc01781fb0526132c08282fd05f2000c00380eb01d21b84359877d036e06ec3c0862310aa135a004c02f04ba20240048e831c7604d40678df10f461f2476f82171936127c737832103e627ea3e4c0091d06080471d80cf026a202401783210ef91d7610094ba80131f2400487930a9a154c3ae8d95006a02149b08e551d520a5471d8135020a038c07291c1009237fa3aecab3001228043ae8dbd00fa02641148da7197639523aecab314a600243ae8e551c7604d49ce8cbb846e3aa2559c25d01be1f2406092431b79294e14694471caa0a5475447c99c76387409a87c91d5120260218d65245239ba3e4c0e700121e4c082828d052a511c72a469f82ee3b7212ec02f06ba39bc02184a70d3e3a0c0f98e3b026a3b64330825d0f991e7e1f8809e8d3f38ec34f8dbd02fe3b2c6b081731bfe420c70e469f8012129c3c980470eba395471d81350d3e00d404191c101c63aa414a81048d3f0d7473780090f5e129c3ae8e551b2a1a7c754475d808e084c0048a010a9a154c01c9447039a4d8414682291b2a4e74a3d812f1c3a34546ff469f846e4d8a253ced90737034471d425d87620972004c00906bb082450443218a9e15441d8825d03ae3b7c1db922283af085c38b8c9a801339bc0048dff025e294c021802f03ae01c405f877904ba03646da425d8a9a153c12e41d7801237646ff400980123b2c0eb835b1d05075e0eb80bf0196031455941d79cde07cc09e81d706ba39bc021802f0a9a153c1908779076232ec1548ede84bb392438b82a8801339bc3e4839b1d0607cc0048ed901a6198412e40099cde0e6c74181f30c020d1c09e81d70f921a642a6854f0eae04ec3a48edd244e00246de8edf018a0f3ca35825c801332ec3dc88090aa24dc476b857d27660024a6c83a287370d1c34c860107361d5c09d439b868e39bc3dc87a10c161a9c2a785510e923b7471d8333026a294c25391f526e20e6c76f44a7a5fe3b621cdced70afa07741a58b2083af39bc34c860107360b4c765875d03ae0c8609a8e3a83af0b4c76582b90f7200bc2a6855314a61a7c76f8cbb1ad6075c0ce8e550072511c10781cd256e3aa41908dbd018a03046a543218092153c2a88d151c3a0c84590857d1dae129c1d7469f8f3e04f402482b900861ee434f82170a9a154c01c948700f2326c1d88ed90ef203340698d4b9b2a4d847414a53809e352a3cfc13d009215342a780710f3e07c40f981f71caa3a0c76f8a5324f11e7e05f80710572010c3dc854d0a9e1de465d8edf0552521c34fd4e91ca90e6e15c8e6f00861ee43cf802f0d321a9c34f854f0d2237fc09780e5023e121c6b08e8303e6376403880bf12721de476b839b26d937666ec8db59b6a36f26ecce3b02e2490c70e4d619ac236d60bc8e3a9ad7010c0fb87789acb010c0208e6f05ae37fa6b0d1031b79352e3d081991c7534ce04180bf017132ee1d883b7186328f476b4be38d4e1a44158937e96970ec46d98e48956736f4a398d948ebb3b743ae87490275284e06180cf1b6922b66238d611ac9127e1859228861b166c2cc8b80857f22b40b881731b4904ee09d82bf06c904ee09d830d12e625d415f86990d4e15342a98691093e1c644a682150ba2099c1368079039a050c1578e4b1725127e18686910bf21cf4619854f1856153461382bf0d4e154c618859b093e284c133826b151207341a182af1725284e1868c310eca30ba4a6c6990a9a153c3488d330e3107a62a78553040e07a2456cded030a36b2448c0370aa6154404580ef0051214e13b832584360c921aec4b5025107b62a78553041607a209dd1fb06ba0afc18686a70d2207b46fd813b13ea0ac209dc13b15f507b609d82bf1d260c3434c86a70a9a153c2a98691057a39a40f491e904160abc763871917c504ee186854f0aa604ec0f68e6882770afc749828d061a15342a982bd1bf6214c09180730276) (ReplayFast.packedGroup 6 0x33c56b4005876e00040018ae11ba608041878d8501064b3c02280cf094e0fa401d8145000a368c0238c37041e373c11988d902ce04c468a8dc8800b000c57083c9028a00ec8fb8dd10afa361425383e90a9e53c43c4891d0f7601e49d9820f033a373a000c003259e2b8425383c9007618242fc82090832037c3c280011bd21e746f08005040607dc6ea94c71ba10016041800100062b840028dd5027208246c280c9005a0f242fc92cf094e182420c87851bd2037c1f494bb0f1253c4a688da32486372a002c0830412000c57080011b0a032401683c90bf24b3c253860908321e146f480df07d200ec76787cb1b46012401e804d29e237246f0878902624f0a000c003079217e49678ae1094e182410484190f0a35cc04186a70d22000406480c31b42360c7678be3056636446c58293087612ec05a4001800635cc22f80010ad64b3c25383e90f1a1fe427b85f90c12082420c843b0bf2000c96784a70c12082420c8d730d32180429e84bb0eaa0eaa000c0030412153c621877900023a546cc400198861de46188083026a000c1e485f9259e129c304820908321e141f48d7308be00ec5ee94f1013601ec000800527aa31140be810b009228f48e080f51c3d042e2a78e9502153116001854f188a3a541fe8e1e988b36fca2a8dc29887000c1e485f9259e129c304820908321e141f48d7308be020c6d08bdd29e2389c1fe8dc6986b3bd40be8e108ef301140418135005e17e400192cf094e1824104841901be0fa46b9845f079200ec1db8c310f1e1de49ea8793000a043404d828d1b0e4dfc0248d8b0f96132c6c84c318bf2000c96784a70c12082420c80df079200ec10181f718623644a638d8c9863000c1e485f9259e129c304820908321e141f48083264a08a46d3891711b515ae00183c90bf24b3c57084a70c12082420c878507d235cc22f80831bca3674779879d026a03247718045076e15ac04d9325000a08a448b93d51b4e236a2b5c003259e2b8410480831b3a03246f281350ad51e763ce800297bb03249ca934929a12ace6e5938502e6368a104c0db0aa615349b08003061e0f24570808300761a9c34882b504122f7476787cb064201240268c31156638046d28def1bf6108414a893c9567020c09a80031ae6117c55993a69863020c5f2cdc102f238125eec0030106036c1878bdd28e60c825eec0031ae6117c1048083026a154c2a6936115c2392c5cbc10d15671e4ca60420980062b842a9854d26c2082406d830f0792020c01d8de301a22acc024813f147a1f2c03c8de11baa07bc02283b515af04e44fd4ab38106000c570830f1bc603442a9854d26c2373c6e48ab31a8a392c6ea81e903f6374415e88749567020c0018ae11d9e05e46d14a6f8a9a154ca37936111b51a7e3d7869f28c1294e07393d4941308040fc81ff1cc251d4751411f8092047a4c9c6bf2bb1224606780c91b1d1ebe02280431ce10e460f78a0911b50c860689482841300bc0188dce821738441db8e00816b153ca3c87af061a16945ee4083816a000c6d6808301b20c3c9268ae12486059a083c2172411020e023803b0c1215342fc854f0aa6154471f81070796538419083911326117c25784c10e2e2b849678e511c5e373420c8e3d23fe04dc06a8083008a4ee403c8029240207bc0718e2d01a64f52083ce3f008e00ec34c86010c1217e42a985510d22391c338865b15c20f249678d731b9a129c20c845f01aa020c01480e3020e38b47678e2f0e321c245c0410787d238fc72383bd0c1215342a780d3040210dc41187951002042c08393a7025a04dc6f680791c5e28f4104820f1abe38a46ac85b7036a4ac456b48098cb6512a3d7c54f17ca51e205ac0030f5e02d23e4ceed08423b9a3d7c54f1d2a38f421084251c7e390c2a68551078e0e441f4830f1b1253c43c4879529fa117c9268ae11b9a059c9d394af1bd902d6001854f016a3a5471e479d8a9e3a52219ce951dc102d6001843301691e3e0978cf08f0b15342a7879c816b15342a88e3f078e0c3c1c88d8907d201f4060809b0f0a1e3c05a479d8cde480234fc2d7245110ce0018433259e390226bc3410e7110ce1da80030866135a27acb97175e0d0453744a78a9a154425344d79c26135c0638d8900fa0fc4aba809a89af13a4063803f007615342fc85510d2205740758dcd1bda1cec09780e509ae275c1e48d730722117c25e80ad27aa07bc03c44d78e6e38ca219c4330aa215341f484a787920e42219c4e90d4a18240a384e508560ed4063803b0c161a9c2fc85530aa21a442198821109638cc19c873b094e135c61a897b188a5834276802902d2044462144d782920d0463d92b1155d129e27a814918950f0633b85d48757311c09d439b988e278a190c6010a9a17e42a785d51b6619da187c54d0aa20f1c66942e99de23b8c2448e0881d7012407a82e8800738ec0758edd000606046de40eb81d638740018dbd295e38ec0bc8dfe81d7000c6de81731c75000e0758dff008e000c6ee8891075503ae1908ed9008e000c6ee839b1db600dc07680eb23823b7403d80831b2a0c3c066809b0f1a209ca5a8ed7078628f2190c047000637744488320875738740b88e3a8737000c6ee815f1c3a38ec29c869e83db011c984411f81da4702075c0ed293500262fc9442800f153c2a883c08007)) (q (ReplayFast.packedGroup 6 0x44ac02180351e5200ec89f8037200e1aec139806700ca00ac007800d0172048c7ce8e0320c20304179812f0e86435c1dd81f713f5266e0348067192a56ec18e8037006a003c006899b06be05941a9815a992b2f744994c7b8df60d543ab4c458d7e4c82621c21b118503a60749171052a406261bd2b3186b14cc1d344ad8c4612b25eecbdd186322444964c23848209ba074c28f01d12f763b08bdd0ebe17d648184bb124d0fae1f583f3235a17d25a7c64f169d2f8e25d8c4697bb2f744d9892117ba00ec2b7891517ba2f8c474872d00b618c452988c297c72f74396805b0c5e23da5eec75f124d266e01b803509fe05ba4c1c0370072266c4c14bd9806e00e45e9c15923952b5e1398850956713b435c8625243a215a529c37f09e2236251ec6c51425288e18a8718942700e401d86350aed15ae01c803b0ad5214e1a5834110a52366976894323691e3e020878e9123144401b803502dd0aae13c82aa8e3700dc01d871a90f3147497a48518a8a2f62413c44f25364b7a405c62524c91ed60c6818520b51e767cb81891ead1e1686a829521d51de685b935920a11d7686c91230ab2443a268d44109a11cee361873e8ad71b1496345438a7a104227bc44f06921b8439186af28be1cdca4944cb873a487a192c627064912be0da84eb06fe452a256c5450eee1f0443944a78d7a48d2219c3a909510eae5d1833d2bb90c3e13a86c109e2189418743a389e221e2190c37f23690c3e19f926b064d0aae17f82aa848314441c442098a5614b44de41eda9e21084aba410f81b21112085d3b127160902075ce9b08ea120435540e98526407a028c3550eb1001e0038003017e014471f80c728e636b2028c003000e03a4075815d1c260afc2a9854d26c200041bb800518fa1a9c0ae860b067238cc2fc869102c61cec2a7891700a2020c6af810f16422f4c19f8d5c81d7001c00180ea81d3001c001800106ee1a94348810b02c23734720848508ca03a4075ce2d018a4e146d640e9800638cc6e6800700020ddc353854d0aa61a449b080e91c520ad40758dac8217001c00186a50d4e03fc02882bf1c2503ae14a80c7176a38fc0028c7c81d3001c05f86a50d4e014492180fe80a300d42a9855103d9001e02880cb019a000c00083770c1217e42a780eb01d2001c29f853d1bda38b471e8e411c86001448b848907e6357c20d8c9681d738fc34c86a50a7a020c25440e9819a000c71f40519b12000e00180c90186360c9138d9a8007000c69983208007030c69980831b7e000400180051b8e154c2a693611b5e156401a80bf0a9e0f340288da501d236c42be8a230f9635146db82bd184501461e68001018634cc0418dbf06ce000c0028dc70aa615349b08daf0ab200d402880bf0d32153c024813f0f9601e46db82071b6215f466e80eb100a32541f484450a7a3b244058dc30276149c1d140eb833a014402787bd0f6a21440ed949505ea16d2074c04b03d21f2c6a240838a9e1544a854005879e1e12001ca13270a2242000c083000a04d401780010006129c1f48d7308be03a4187889102161e7410487a10f4603ac6c7875d1b310826041800301d20c3c00088910755042e041800301d20c3c0008891000a04d4104810b2982020c00180011122001409a84a707d235cc22f879301d604346c8828d052651746c5410b8106000c074830f000222440028135094e0fa46b9845f02150826041800301d20c3c0008891000a04d425383e91ae6117c0eb810b9b425304075ca010f263d3404d40e98002000c96784a70c1217e420c820901d2042c2198eed1d1e03ac0ff8ea28867042c0008433095a080c1008e7e8867000c2a783bd076e10ca256c209000600146b9845f27a6020a085c5f901d2082400192cf094e182420c810b099612b4075c4af008a0ed407544cb8002153c2a981ef03ce51ba075c083000a04d40018d7308be294c3c78e2701d63842256c10b09960ed402281450bf20004074820900064b3c25386090832020c002813507d235cc22f83c9007602b48fb8a6f14a61e3c2568e1701d637ca265c10b028a17e400080e90412000c96784a70c1210640418005026a0fa46b9845f079200ec2a784af015a47dc73184ad0956394474244af80060f240418ee728aa28f461a44ad805e0ef432f843710461e54a55410b828a17e400080e900064b3c2538609083235cc1e4803b0a9e3a1c7768201015a47dc73a8043095a0edc0858ee0895b020c00192cf041217e425386090832001409a8d7308be294c3c78e2101d63812074c00301d21c5c6f540e98412000c6b983c90a9a153c25685d50bb212bc0f782111ca203a40418005026a000c6b9845f03324f4c3d083b50f26132a074c209000a150c6c08e9d1cb603a427b44ad800212b2265c005000635cc22f8e5909963a6227bc20901060eae002813503310826000808301a2033c7434005800635cc2a78005021712ac728400580064b3c57084a707d2020c0008dd3019e37840028de3076a042c21b88270f5217e43048419033204c46e480eb1565042e000800315c219846e94005810600040018ae11ba6033c25383e90a9a154c1878d85000a37a40eb8dd5027206643d08a01013e08a411986cf1b9d00160018ae1094e042c6ea843d0009042e1db800100062b846e98201061e36140168083008a) (ReplayFast.packedGroup 6 0x28e2296c52d10ce0e7425a89fc90cf12ec4ef86b90dc600cc01784b513fa112490f930d08d520ee3b08919124a269c293839d0dc627ac2cb85c71126219c41d84bb243e279a4f5c9250d8a1a8c48c89a713d64bf447649eb8a4e0e7437188b1106e123c08e88ec934f12d448349898a5647624a8c919118224944958033005e187c35b8bbf10ba20c44a884b508d611244834951897624024a4c71706c9237618a836491834774460850d134d23068ee91df145223040178951142a13f4ae483891292237451d958f13120c344318c1692a3477c514802d0062254475589ea982f09d44ad4bdd806200cc35f855e97b30a746ef823e9287250c5dfc03100661adc2af4a9f8dd20e74325851b07b2113c89a8426823f467c1f78f40801b003408f45d3801a174a527c00d1cad28f60068c2c9137003444d49ed801a27b233dc00d0cf510fe006843e942300345084a3b801a57ea509c00d28a1279600694588ae300342b849d5801a423a4e8c00d23c9273600693ee9393003494241c7801a071a3e5c00d0f95271600692aa937f0034a1f4407801a101a4ddc00d283d26de00691d6870f00341c348d7801a235a4d9c00d23c51b1e00686c69133003444c49a9801a49ea4cdc00d245d264e006923c931b00348e0498b801a47b2014c00d005101e60068078930f00348ed498388522a7a4c0ca1d140e275c2148a3a92f31a94b22800092e71adc8cd496b801a0f34939496784ce26a2379c6f31d8520ce390883285f3080c17c48538c4e214a26ccc4709b117b637285ec8b5b00c42d6422b8d7208aa438c5e510e1258e35d8d3492bb1ae4ab647dd8d721f724adc62313250aa602282a880a31be402843ab84360eaa404c42b1011135e31384d686df18141b749578d7a557a214c64b0851254631094069273147c96f484d8a22213247bc33d11ed24ce310952891cb04bc47248c38306230a496c27b055d1d6637c8758872b1bec1ca430382b20c0a493c159259524860ac92ba92370564a4c491582b24fc215ac15905690ac60ac82b08daf056436b45358a6a305a347c68f0d221a4c34684810541243e391949292131af4ab443dd8c5e0f72481c159295123f638e92528e871afc3a148f78d7e5192479c6b527fd1966390865891df1ca4a17460d8c121832051c441014523a6a33800091cb0394082458991c6162449c48e382b25272444c1571111234e0b98f68919f05fc0c8905687031194072812f07012336791911f07de4442319c39d214d102e319840a880b013402484570809230e0238049113f05fc0bd8f6a9123013402391211f2e108488d419d90ae50245df410b833a042a159c15905651c6e24e92da8acf170c4f2425d846a0972155c00d24910aa61db82aa854f0d9c1d9838483c7083c35582a72742159c2ef82a90c9e078a387c47f028604640ac93930792131ca6e87110e1e0db4150468580e201bc2ee457f8afe1a1421345f585ce4cb417545738d5e1aec44f456b87720ef48ca42af82b20aba1ccc13102723d72155c03126a1048e0ac827f056901ae00680790f96085438c4069801a037c20387cb0e31019e31585c70b050196a2282ec8073003402488ce806b1ae4276921d2a3100ae01083e12a825832009c15906b60ab4158820d03520732008c5c10ce1003e006908f06c1003600682ab11de00ac0078c3100221adcb028013186200d401c876511862204490403b8bee181c12b40138026249a015cc310e6e13a400682ab002630c400886b70c3e05645ee803b12e625ac015876512c6259c2cd8d9712a254dc277895b0e36257201dc013124e003c61881ab0eca13a4618800d02b2240c4908d970e3623dc277890e801f003c479403786824bd2008c00f001a004401b89b3131500de0078011007600344c08039251e18ac4c387651861004e4d9800c802330c4006815917ba00e401d8933122a0aac9478a13259223bc2fb86150c5623dc4618c4304ee24841a08765124e17d49fa86b909e20e62007cbd9001b00444488037125a23dc472800d00ca3252006c00d006e2244472892c801b15ac64a835500ce003c0918037005612d4035801307520044006806911fa23dc48d8909147a0e7408e89150bb242a22b5cc9506aa23ba032c03500764c2c9fa85f70c0a4c1429d841a806f0034490401180ca00344e6889113aa3254015803700221d944e8401191d222444ea800d192a00ac2b588d3068627242a386bb0e3a004401d86ef29c612d42fb89bb0eae506ca0286e9068e0d544bc89bf2926255a01bc065139200344e6889113aa189447486bb006e00e401d806900d617644e285990eca274425d89b706fe54dc8a68295204915ae01c803b00d201ac2b586370bba15ca032c06500d600341f48445192a224401a8013007201a44968921085a233413788c30eca249c25a802b074e242448d839d1e7e453c1199160919b0194035800d07d21114490842d119a224449688e311cb1d9449348e38ad624541bf84bb120523364748037007200ec8a49023052a460202dc17f0322412a015c011002601ac50b8c37250100364cd88e91122016c2fb8035007222045ee802b001a233452788e328560cf44c648cd97ba260c1a188cd28562392015d5bb192900364778891125a00d401c8881118600ec2b78915007201a40089219036a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e47a54a75826629d26ccc11702b2142c25d8d97a73e12122b0c5610c7d365609b93c705f936467a38ff902f23fa2050c07100ba0284a0781c3132503160628f929b1f02840e34d8da73e0ad26c5c27f0d52029c1c34d358bba303c03c45c38c7e170a180c301022e117c32e91eb051a34d468a4d879efa36160bc903e8467026478b409f8466027a6c1c03f1ec9360600e80b09aff430c82e81851f310c0628583009ad706040bc90ae9acb06040bc8ff49ac301f40c08d5982f23c52690c17902fe3fc2503c4891fa605ec7b6448982f205fc84f440fa96e103a180cd211d56051408b816f01ba0f340b4845f095614f41808a07028a0f3414683111a6a01e44f6865d224e44a482e90ff09124472503cd21022e05a40b780dd079a12ac29e8eab140d0c0601c83011ab1281e0a292cd062239ec03c89ed0cba40b48178ff7203e40a4244c4890e6e281a6acc0f5024d348632e8d209a9705ec7a74d458a3e2972690c117051a117c69090f1203234d60678b97826a2e5a690c117051a117c6908d35026607fc6a28cf1274e0af43c990e30f4237c26a2c1ff201e401415e91769a6b470c1468d35026e117c08687930f424c6413c94971be2417269ad31904f2245408b8ff7095604aa690c117263209e46904d338cc23d0a690ceb705593456330902a99e304dc9ee810c99bb1b148e34cd38bf2182420b4cd182b20a8c3554cbb849254e2658c61309ba4a7a64bc139234932561019584988b0a341498f9f04921eca621c1791dee3c0a296c6e50a5930de2d2919c8e8709d419e83ab2bb61d0a618cf8b216a06148274c2da07242dc0bc8f76982f305c0c58175030e3d5a60bc77902e605c47b047b58f3a1ed40b881771ed51e7660b87b50f39305e7b79031032643025ebc19321c1047e2158bd7023e464a5ebc3f107da3cea511c375038d1e3e232878e8b9f1a7434a8a228b9b1a7434a87190b9a173c03c499b81863f02470c44f24d234823c6c0db11c11bf60ac854f0dfa4ff2344c6f10d1116162a686370c25076630886070a620762123c247034e072a1d0c02f28ed0d9e09794a0813b0ecc1b38421013a0e84406878c849706942c2804b079615a4739824b133652ca5dfc4b7080d2ee658682f517011ed60b987b4973f01ccaf94b9b9ee242c40bc9032932f06d44398997178d2d061ce8883106a487a519c01f14652b6608d81e502e205e47bf4ab9a21e0fcc7904a75826e04e47f54a4781ae01e251cc569280528ce00e828a8417012c105807894531af48e4952c8c87191c3218b40944b113c2258ab8942b1af43608bda8fbf080c09c87df05f9221e13b821b110d268662289a12369282e11b855914c127f6038807704dd27c64f886610cba43424f8d0c50cb6431a4f5c65d22c9279e0198031005a3caa4efcb29069e2bf24e1ceab1919269e8ef8cb0931311e4acb497f8042009c1134975a08605e47c0494f8d9e0aba484c31506bd23ce0ff89fa91cf1ae4ae3463b86a61d6214dc29b25ae4a3457d4639839a0c44b24429ba3be4774120829a8bbf0dfc9198bc68537144496b829b15b218e496b8ae90bbe488455445df828e4b5cae88ae50bbe2b54a90923915810a6e96b829b16ed18e639f87410d2a4d5214dd2d7036a0a6c0a3863b11ce48e43a08d1d0c7224cc66148e78c760a6c0a381b52ba24b5c47392390e82346431c8933197d239eaeb85a51746215439081b50a8a4b5c91c87410c722d5c22588f31266301a31dc623036a57442ef92d71aa235542d295d718420bd4370890c85374b5c5c4934f2ba2177c96b829b1aa22c3413986e10e4248e42868d19197e112c275890885374d3c0da86bf25ae16945d1885f0fae2c4c13982f5053604040b445dfa5ae253c1468157147656f4283873b2112563c31d806300c2017c473860f1466291c52689750bbe0c740da85a505ea44ea4a7d2d702ae28ec9ab894e8567084410b82b292e729d41a08b9a92bf09d4428495597722f5c3608d068c9319243228b7886db0f2c1b6839292a324ec157827d2431179e072947e899f17ac2f384ce9287153436286aa927709e415746c38de216f436287188d131b0c2df89f1284255ec90283cd028a01a2193c689064d24c66348b9f17462a5241ec649107924ae3168670840b0814ab945c3811202c20f0c1e10b865692492c9a90ced244e9e8821f04f64c6c31b81c902ba095a486c6b1282a1c2a483c72119a124062e3867091f7037422248c1878e111245fc61f128625ca296c52b023a48ec4c4446b81b609ba051c919118224ac49289510a5a028c45f8931123200cc00087270dde12ec48986c50d461c6426184b5062a0eb448f890712021ba438e85470066000401786b9089211ac417882910ca1e0413886ab11f62554139893a91f700b4019802f073a224c8108f09256a196c2049026917f22fc48948ed8c0a2fca45fc9310b9a246425a83ad117e23ec2988597120e10a448648bfa6160d5496d890711f623b41ce88be923f03c4a8f483b873a14a47ec40a3923224c437780a30b2e20ec2e3891e9077270c51295e7270e27f42148a0a81471bbc48c84bb014628944ef95e7270e55acadd89fd141625fc4af86e90fb9028e25d86ef0d8a1c642628319123e15bc3158651014619c2296c8fb124a254448c883b0a59219e38e844b2506) (ReplayFast.packedGroup 6 0x40f26b9c08501610f866b98e6e8043104401083e12589055652784dd02a939c607882a3039a1aac013845c9ca30d54728438da9220e3494b4e6f8bf21824209441b8bf2182420d40ff8d4e1a9407f4e6981da46ea511d385038905560aa84db14461aaa2d7cd9513f635ac2d74dd9876a37649cd81791fa9360e0208d82877f0f241df4e6382fa3f9a039c07700e5396e031805f098d01b6038806d098d395e1e885dd00e701cc2634e5595b24102728d29917564a54aaa4e3b876e469a70fc2150a291f9609c87e49c3b081c4a84e178bf2182c12b42558bf2182c12a4e138bee57122c5c5a50b3e32a214fd2990b1504be14f812e9b5b0f0c1d6409d8002357c6d68e3f1c7a02746c4458b8e4e55545d591fd0b15380e10d94109c0352e4a5b815a9bff1b449ec480b8292202a6fdd08d230a064c7e04ae795ce0cfc54a49938052264c1ba43b787760edc8c841cfa9be1b440e747858f0a3fec7fe828f1ffd37ae6fd8deb20360a4c8a04dfb9bd60a44147900a9bdf0a4c67840e981d24512553c6190c3a2a9a5e2d34d2a5e35725d7cbaf17c22f3c54f8bc498b72c8462d8c4b153e318a6f5d137202a0a548b54dbd803e36f2016c02f006600b47834de18b4215ac8d083b32331377e0bd81791f9902fe05f92430181377609881392109360e0228d829bb30ed41dc90a0825f04bc7f581331ff9375609881391e1a417c83e9085141641e26e8d0d921f2282c8874dcf87ce3736010953c9b97372c0b88177215d372e822817d21a525e67cc897920b9356e855817b231d25e60c8910a8ad70ed42b545af876a3f6a2d0c5a70b5e16846ad4367a22e4004887905706ce447a3bcc69112f107160e287789b87036c6e0801f014a1ecc4fe8b9f1b3215d26e0d53919764b1a6dfc2271b7b008c0ad46a18d423e4a4c6c131027241fa2fac6fb0be903fe07f898c93c315444f04d4b82ba352a6d2d3a71b49363e0208d8e9b6f3de40bc903a9b6b410c6d9c1811ea936c67b388cf2131365606883bd13f5311601980d11b29048e0678122933703444cd4c1781a2030c7a88c451f711de63bc8c171ede0644818427da3e643e487f8f8b21ae43dc097878504f9031606281229a971e146a54daf82e205ec0be90cc9b4b30b4086429f826a0a7a062c0d30189366610a8d349b2f537c01383a69b2b0ee44fd4231846229826c8c1fb05263652519ca3302b5363e021803f1eb136369bf820d2b6e537a6c5c04b040e01e2616cc2d20be0a5483c47858f0a0a4414990d69a9747cc7fe828f1ff5348684281791f7930b6148829320c12f5e227963c972f4394862817120e5291e7c28bd7209104de0fe81f7225d02262858088825f04dc09a812f209916c61dc83848b4716c42d485a31ab528be6f4865b1bc514560238a46860352dc05841c79e42196c79341c5982e30b40bf817b1ea9028692f82fc811302241e68117014219540b780af01561112044c1170142071404492f106020a3422f816f015628bc25e84b9038e048c28a41c5838a0c441564a2f822e02bc124849582b20ad415686a9028a1214517849500f1284632d9076921f083410982ac8adb3eb432d8fb088a73cc432d8f2e8143045c050816e8183114c48780c0881715b420546818d023e4a487c0cd018e3bea060cf2101823e4a229c0c901a2030c78040a188a60282460cf930cb63e62367c7b51b21114e0378061022e114c6c588d68d43415c0c991208d03233c882456d82f205f47d7440b9eb6060483a40a1822e02840b742a9a002196c802429f827204c47f641c7808e035403c4123a6de4dac7d640a18112045c0b48085038e0c04146845f097212f4091829f014201e405f80db01ba1452091c117097a056415a812317a61aa4242840b0552150429894f8855312f408b8159056a1aa4242840b0972491425d808906020a3422f82a9149a01e405f8515870e2e5c238d0e50cb643a21c3d0130cb64042154c11702d2048c15a86a902b2491425d808513aa29341c3427d818e0aa20e3c11702b20ab498c86a904fa12140e6922b0716071c46b44559a42352c7a2445386224c62207c4091181102e1e3840e85530434154879687973e1c825819321cd016e02d817920e1028608b801900ba4df491588d681130224050811702de045c0ac80af01561c5c1e884c125f60ab498c82110d5201e4242801b0d010286050808883871bb448740a1822e056418a91bf055a1aa413e84850ad21b3a044c6550112145423893bf14f228446078a4c811315b410b8159022e25e432a831307a24efc53c840b07961a84354845308aa0ad42b181c302de02240508d8c879729e49df8313042e045c0ac8485273e045c15a8159090a0e344ea83ca8adb19542384089981e194c044802888e3045c0ac9319055a1aa46cb43019b320c54180440f81ba103a180c56d0caa0c046cc8471028a0f4435482171d56045c15a816f014234d46c6c079149b24bc32a8c470eca29322b6c3011b32085c12d8655277e29e40a2856d053e142c1e5d1b9022e0564242816f07160f2a2b6c50b0caa045c18081591b1a12121e5c69d079601746c743cb879648c4a5b957b0ada02c26cccd990d524c62044c0890802059a6d1d2750eae17542fb94309b3b40047f981791ea1071e02e81c69b330c0408b86551b320ab26cdcfed1ffa)) (q (ReplayFast.packedGroup 6 0x52bc393865508be12f425c8779050e48ac06280db1b1602246c79555240e36b43c6812f06be1d4413781ef04fa0d4c1aa8dbd062e4ef46f09009146627ec22a80d1182e0aa639b8bae84fb04bc15481d104fa3694a5387f90f35031605b8531295e14f406280fc853f09340578982849b02dc4c18085009e12541269539016201b404483552b11093605b89830a6212543a987510a7a021402794af0e4e0e1c03983890efe32ec122824d077e0a7cacb86d71b5a37848048d8306a60d541ad8dbd253e4864097800714de246c3c7477f8e4e33ac231c46302b24eac2b6c35329f10efe1228585077e170a1c3c727016e260c29884950ea61de429e8085018a0914126861306a6373a062c45f08e203141c3813506a60664a7c87a101c64e4224ac531016e260c042804f0e4e1254039806d1ae64fa42b686d706be0d84122824d0efe18043a793ab29f24cfc73c96308eff1d5c34c877e8adb396c64383610792170a24ac00f097212f429880b713060214027856d190e0d7c1b0806100ba32ec1228e01092a4cfcb18477f8e4e222c6e786128adb37fc124836088c70d54b188364885f0f2420843679e2205e478041ad87a206b21a2cd1520e50afe13780fd88e2016e07e805a83a3449c32d911e820b0f4489e881e81fb198432e8d5a80b727c402d856c818f46344678fdc809f02dca5787270e8a1c0c37785310a7a14e425d84c3098a260c0429385009e37340ad94c30046038c07e80fb0e76360c4a19523057e04bc48a834507d20f84056953327d638040e881ef2012031c1b28a3308aa1cdc3b388b910d61ea40cc8c1708c5031e804812f1b0644541548d4b06ce04143cb877f085e031c27a8f8a88ab266c4fd856b076e461a1a2c7270dde130c262808502b60afc00b83651366275215fc0170e2e1c5415f404f93061954525804f2a661e340dcc35306c1013e5258717063e260c9c280b7010a130c25d85390a7a14c438194af0e764b4c18c8353190e0d846cc81eb001e006c0268cbb014608a4aa789f103723f0c22a81351466013c0cc87a10fee0d1414a91510cb6454a0dcc9810cb606e24c0c98109121cdc7e34a4b86a60d7a519ca3301a2030c7ee4a339b0606644fd87a51bb238ea3c7c001055239043c78dec94470fb41f8865b1e7927c64bc865b0d01260e29c816e923700044fd8c4507663b823cacac915be2ad42148ad28b8b2a8454d89831539118e3f1879505fa04146cd445d82f23e6a1c6c4db29c90dc637787130e4e4eac197835727d650dc22e431781f6022451942bfa75601ac40441b99bbe06e2078c33d18b502de32a80b70a6214f429c82bf02860b54231875101e20c5c1e885cf098e0e342089385172e2e6a18bc2d50286195418b807300da131c1e48411015e4e141378b9a862f0b540a18655097211fc2089385015e02b456c8b9b04a617140688d8b04de00cc1dc8d8f03de084c31a89fa81e355241b88dad05aa19545cd8a2317362b646c184bb0e4e0f8432a80f102d602bc056831704de1c640f7891b04a6171431a8c448b8b196c6bf437189760f842618143181e0dc42e286c7015a05aa1b8c72717560e9c0128371023205644f84a23842a05ac06d8a228c6b377432d898c862f12ec38a88bd0542247c22e831700361b1a078c6c50c6a160c07893930e31118e15f82d5028614e429e80b708c626dc9c28411044311fc1104a23815e09ba4dbc2d50389173e1e88e570bba0844a7744638a7214f49fa8a2327910afe29c816885170afc52541238bee473a062c123018902de14580b70a7a01b4298853902d205ac0a182d5270a131c94c83c9083a0cdc23145c3849255c2231c1c515b2094c0f2835507da196c63c8463191613b43b28ca2883b4a341c48d81023102de14587270caa1bbc8ee853d0a72130c262816902d64e1420e80b70b9e036c030821304c2321c035894d0ea61b142e1441d8dde1c5c389836506be01ac06d8753002a26dc20e45cfa70a195405b80db04de1b1c12495f90b9e0c541574ad995b2370c0b98d849b873df40b88f669b33394493a41b9a0da3fcc7b39065026a030c0dc4c8983ea45524f8c71901e20a82145c5390515107606d835b1b1601ac6e0871900c2013420e428b81123aac3938655097614f40b58169028611fc2408475022212e49c282d5066e2e6c4f88b970ea21d4c1aa8dc31912036c35585c3051600644d94c8786c20d7c06d87ca972f036c6cc49f186be321c0e2406b81b601aa469c47113e205c44698a118cc22842469c471172e19744694d3380de02ea229c4530cba34ca68ac65d2155207e93a881f06c50e1e1c3865d1a29322e64e8c3f180a559c6524c89857e388432d8e26990f084c28a4c79991231e46438429191536de7418e8684a7094c6db817302e23d8a6c3c0c11e463e5488c9111221a0fbc0f64b9b9736361a741c6611d1d234e46989f099d719542a7854d19d620226c3cad91d06361a5cdc66117353a167d6865d1fc13a0e7428e829d1f196c8b34e87a2c619748d34e8582e605c43308f6697372e6c741ce8302e605c47ad4e839f0e06148254e5581ae01aa56cd0571f26061485e48d382e242aa0f2ce5515b2234c0f24809a896202432e8e8688e347ac2384e7f82f605fc7af4e758d725812731d05903223e526b5cd6b1cc63db2739d0cf02fa) (ReplayFast.packedGroup 6 0x12ec30286072566190c6d683470caa0ac41568719124e09c435481a904fe08442cb83d10bb207242b4810506ea2a9c1b2812f04b62e7c6748e1f04de03042a0805d09d200a403d8095028e553446380c50466091421683d50d42198c0cc887d10f61e843f68811140208ba122c5ad162e0d045a342338b8a0f9c1a08b14818b02a4062422f87ee0264117832d2a0a2c820e8c44b09a1073e393813f299102de05b81c78a1e05ba082c6050bee048c29f8416816f12ec010923f0bee4acc6d6930b0dde1c0c393865502ca529405b8ef702de14fc06091dd06a60d541ad91e7025e04dc0168fbb020a02a426184c509fe06646de81ad0f421ecca7187932402071c6ce8deb0bce1f7c85541c783321e8c6c1856b0b5e325464b81f5226104167dd812f224a3d243508105052208a427a842d15e106b613282611c0104de1e492b51312553c36289e0820b03046c1910d224a54c47a48291074207d452340c787ae00d2062cdfb221a030487a8254816f0084985816506a6498c0b7853f01c2130c26284ff06ca0c64700409d89fe3802027c40b079500ee3ce8ad90cb6372a010c0b7009e057401d80b7009e057c0a18021013a131c241842e813b11fc2a14021807602dc027815f01de050c25d81190dde14c429e84c3082200841f084931242056a02dca610b322b7a01dc0b7009e057432a80c50a7a02dc0278143295e00ec039806d098e50e4921929907a203046c1805b0aa615340008ceb03ce00cc13782291c2e0274a3a86351236168c6e381791c21016e32a80c50a7a013c05b803b00da490c06080ef028604640ac828d098e0f241e892990762057cae4853100e652bc393805b0e9e1d441af93930aea0d844f8810502b636f420081e70c7e08a409b865b178a093439b80c6826f12241df4105a56e09ba02dc0b7295e013c0a180c5007650e403692431b06195429e80c101de04640ac828d098e0f241e892990762057cae4853100e61c9c02d8753020a15d44f3941b072a0e340ad929f03d60a8403d863f045204dc31a89fb0332168c3d083bf140205e4119413786e2071a082c03b00b61d4c05b804f028603bc08c81590e4e0a8c355941b0719016e02780b701de050c08c87270eae181c73c838d05420d7a01dc0b724c614c40278655018a14f405b815f295e00ec2a69455035a016c2fc860b04ae11fc2a6854f0aa61a6430087570caa06b4404944511b60004019800728c20d6c0828dd5123504161b88e3e80b7202408b937e80771954062803b0dee1d44082803b0ea21bec02780c50a7a02dca57811713e2016c1af80bf842658c201dc04f08ea120423f8655018a02dc39386ab097200ec0e88da2807702dc02784750e4e1204355815f247211fc32a81cf0aea00ec05f863f0ea6091205fc04f016e00ec240847f0aea14f4a5780bf01de49d43ab8dad0c0a0a7c18b89f106be0b34503865b026d0a7e32a81530446264c030805d057d00ee05b803b0eae07461978355062d073e027848108ea11fc39386ab054606a46c681cf041e0d92062c0b7009e057405b926303a2154c02780b701de050c25d81190dde03142a686a7062a05644a7871883a302dc02780ef028612ec08c8315009e02dc25d87270dde0e1c29e80c10a6203143a980ef028604640ac829f0e06057c08094af028e14643a286550e32165c0e882af12761aa413d824502b637342b0863f002a530c2de85cd1b0637f4218849508aa2ae44c6824d03321cdc3d388770ecd12568bd9151233e447c8cb83b3192d10c66c180c10a62051c28c8455086210b424a856d1f8616b43068c431e25183611b83ef229516b6555879515162a0c5568aaf0b0b1ae4ab3456d87e20fb47958c971e6512566c3846387e20fb478e445598f20f9c35c8b2f263e112c276945a87cf320c64e8ca5085232da12acf8b1e3607b487b41d182b203bc15182110d5639c41b9838d0ac62212062c04f0caa031470b825528ea2532062c0b7070e013c07781430976046432a83150189071e0e381d10eba443c87c83f30e6e32ba1dfcf6d1f563e9409885ac86e3196c2b580c1038e0744460911d144607b2062c7270dde130c298875301de050c08c81590e320dc494f838d1b9a18dc35594c3018a093c70e859524010dc637781590e320dc448993f912590e1e02780b701de050c25d890902310a7e0af873a849b3f040bc908c848b1aac197929e826f279c6c18137076e0914126813113f509368328f112146282c84642459ba2071a062c2a304224e8a027c983270a02dc4c181610caa013c0628983049a01cc03694dd048a02bcb2742458caa0314027824d1cae1bdc329927500e64cec298806d016e260c04287271ae60a7c122858507ce0dbc6e7802706ae484a14fc0c5049a09f6a6e8364849b195405b804f018a1de412685cf24ea1bdc13e85310ad909f61e88727004a4eac36883a7035909363bc8655016e013c06283d113060214393824d2a7244f4122878b24ea194c37b85850da213743068dc1065e4ef2126c655009e1de405b80c51306021412680b100de1a1429892750dee09f2126c655009e03141e88983015612f469a80fd842e0d92062c0b71306058405b804f0a620314039824d0a7a0f8414f806d0caa09bca5780fd0ea209f63938462818b0a7c12683e90a7a14c405b8983009e))) (q (q (ReplayFast.packedGroup 6 0x15dc6d79043030640e22bfc189031e414216dc0f705b604aa2bbc17502e242722bac17302e23d7a2b6c21f254515ae7928d591e0915867e8909d02f244222aec2751c050f861f08e63220d150e17f95cf127513d632284490dca15149444187a182061c82d44e39f46419c0bc90da88f33c6423c8f26892b1254271407180e226b2271d2e9161912561a78b0c8913164454343f787ee2e1223dc15927f911e62be8f1e88d303746b944638d721adc35d8bb488ab0d041a18b98887b19bc1b2443381560382218c55d1af510be184830700f110b661f8cc10586301220bc34d164d103e2a2872304ea54ac8da440b8e46257a182c279060a4ca437a95de8813046446b41bd8ba206f21ffcf970322416a173c35524ea17d468782e687ef0d3459143eb8ca252c21f3d0351ee605e485943e187c205ec0bc8fce87c3426c0bf8f688797354c2348d56877f0f441e68678876f00041dd83b31dcd0e8635a86b317750e561f781ec871b112c8e943878bfa181433b41bd8b8e06f451e4381808e39521b8c58f086508be7e2822f215a05e47f14367831a3e321a2c3451f2241540c290ba868b0d147bd817920790d160b981711ec90b36166879d12ea05f46d9432d865a38940c08daa865b05cc0bb8dc483a305240e8431794220d12122c2451c8a38540c78e38814f0074a8f402b814e00aa17ccae10e1d07b61da81ec815302a489240cb819a1e7a04fc0cb013d0b360a387b4857f13ac51442ad8692221a154c62d0d110a7e0f89388850f0ef41db427f8c42533a12bc62907d501a61e6806884ab486c60f42538c9615fa0f6c0cd03d9091612281770306386a122ced102ea3892119c34d13bd08be0be81811ed1073e10881ae83931a34ad141c787a21c3426341a9a2d227ac8d4403b8b1600ea085d0c121de400c86d810b21c104dea8881370a421474667413799ae149c692410f821e2332091cf3307e20fcc8ba410f88c62ae2064c13902624202061c0c301923bf2084c32f06b1031680e9017051e403205bc02f1435016e30b861d14c1013e1fe8540807752046564021804202dc0a192b30caa016c02780f1018a120cb17815f05aa440c01d40c58caa0084959805b009e03c405b82d508f603149c28109050e48ac0ae81e5043a1e745e287370151042601080b7009e11ec0e440c5816e11ec23f865500424acc02d804f01e20b540a1811703521504143922b0246440c3ad80c506b60d4c226821d1f762f1438482f915ee02a41a18ae6818b0834307896a809f016c05b8143009e120c32a80212566395cb17815f05aa234a027c05b00424acc05b8655018a0b549c2829f009d031605b847b08fe016c01092b30caa0b54087804f804202dc16a847b00b64acc32a8137018a04240274137804202dc23d8540821f173c208843d04a904261e88685045d03161e6810e80b702dc084816300424c2c32a80b705aa04dc08492b3247e17dc0e3815d06a60d6c8d991030c0a138c06281590d8a1c4ca8f80252a46073c057952708561e740f2821d01521cdc02d41cf8caa008415f8136818b4acc91f85f701b61bbc38c80c5081e15020e3c6ef08fe1204062835b0e3104260108137220602dc16a86550212057c28781cf038e1c4c01d41c780424acc98581370caa02dc16a810906aa0d4c1ad9103247e180439386ef08f6143c0e785f72366181c0af871909fe071c2cb8ad90f3a02a4122842d0465071e38c83d104ae247c5108718821304dc010923f0c021814303930b0dde02dc0a192b30e4e19541ad835506a6071c0b580ef0232056426185410e32073c9008109024615a443441c7890211d491b86ab062e05aa09bc021247e1c9c05b860102860d9446e88bd01c712ec08c40b7816e008413f40c581b60f443898215240209bc1248576816f031428780b7018a071c0b0802125661954881853f01c600ec078c3d12279038e32a80b7018a14fc01081c72206036c0b092b30e4e1bbc985923f0bee00ec1e887170e260854900826f04924b441aa82ad0aee11e409b40c58caa038c01092b3059a173c1f480b7038e036c6d691031b060874062842b08120ffc129850d015e09bc3c681ef00e6243c106812f1f76117c5f9922b20120aa42d08bc5015227ec3b28737018603c46c88fa084a7079436787b50f3a094c73983811b690b3616681c685f33f1439b9124859b008432a82bf839e1502071c0b7038e036c01092b30caa1bbc985923f270a17dc83d80c50856073c2048169010a0d4c1ad812f1f7602bc1378109121e083410e871919ba287c0ad80e3055202a402d873701e251fc67287990fce0be2078cd651ea5016e5d780f100b50aa67e291251a960aa20e3c0b700424acc32a938506ca29e402740b7838e02da14fc5cf009d02de01080b704ff068496d41678a16150205bc021016e4acc32a81672206073c13f850b00e601b472b826f0452030410e865b0d4236741b3813503321e8450080991ac23d9c0be8fde84ff19540b381cf0189059e01092b3016e19540b3806d1cae095605d804e82cf02dc01092b30caa059c1e886850a1608be222854082cf142c010816724c6013e027865d043b35ac10e41cf879a33a20e4c6550353150425c8ce8820b457c3309198818b00842a040b7816e0c54010923f0bee02dc0ac873d24961bbc9858601039e) (ReplayFast.packedGroup 6 0x15342a78d0c812b0d04192403d8002393c2ac8ec6800f001c10181f71cc9001e75181f51cf90016069854d0aa6001c3538005055e4d84305894d2546369a01cc53902be0b32002c039002e001425d951e800b034c9bf80071c9600e406986990d22001c38c8005127a153c4a3937f0092231c026803d000212d44a0839d1d323b8472c8e3d03f6311201cc0d30d321a44003871907a2253426289a8800f0c5426184bb0072001c0a280d30d321a44a8f95f901de01ac0b540398c16001c0af8691028a034c34c860909860e040b18094800f0c542fc86910e7a034c1098717028a00041bb860926fe083c01c94271cde27b41e6835d0d3e0edc0034039841e034c4ea820f01a64dfc2fc86910e7a084c38b81451c2e036c4f6869f076e08c41e6835d000f00e446d891312be001c000803313f508c60698213028a4dfc70b80db13da083c2fc86910e7a1c5c24f88db1226000c0a289ed0d3e000401984c3123600e44af420f8a7e083c069937f0bf21c5c3008671093e236c3c6890100060c2c38b800106ee3924019854f0aa212d41d7869f1236247c09892db1b91083e069937f1c2e036c0b080d30426051434c8691098614e41c080390599034e1b2831501a600041bb820f1cde0f34118841b01ba12ecafc89868463511c38b80d300020ddc1078e6f06ba51bc2fc907b0c021824352854f0aa212d429e83af09be48fc34f83b7122604ec48f894e841f143c06941e78c1617e4128800106ee153475d8e8b1de639747d9823081a7079c34c869112921c64a3a85f90c0219cc39e800100661824352854f0aa212d41d783b70d3e083c069853d06ba137c91f946f122604ec00189fb02621a8c7348e0d1c2224ec6f940d383ce252425a84bb041e1a6434887190a9e15441d7869f28ea17e430086730e7a000401980d31012245c52786a3093e27d4a378913123604c47048e0507da1eaa107c5f90c0219cc34c86090d4a057c29c853f13b6139c069880902761e540b18ec11d1a388c6cf8a090469079e10789490bf2180433981e7079a23ec0b7420f8a7e079e14586010bf219dc4a488090ef205bc48b86990d221c642a78551096a0ebc34f81e7041e161c05586c683cf153c2a883af0c0217e433b88090ef2245c527800106ee392406986910e7a182c2a9825111ae01bc0f3946f122624b43d583ed1bc611949e9428b9292202434c86910e3218042fc8677000200cc2a785530aa212d425d853913b60ebc48b89e502761a7c3ca894f1dd63a3477a8e43026a234c6ca4095812a0034145495f826a04c46e447ab991a1eac65e491f800200cc48f494f8bf218043398dd31bd2379c49dc65d0f2924b600080331c82379448fc003026a27ea48bc0010a9a27a44d2837f144d1ebe48b87ae9203385c000854d1201161e00083770bf2154c107858681a7000c71f80d31c59244e00083770a9a153c7208e331abe31f439b8d5c920338a47198d891416391a470ce5f0e92394a469d46f040207e491494871cc1233e2be8a02919b0bfc49d480f80c6018440748c7918e38bc0998dec918f04c409c8df68cdf194445c4665a71e22e231ac6652859134e96c8b0c878f080c0fa81fb2261097613686070bfe26a412e8671078e570a1f3c66f18a5061639491f082e70f9c0b98f89030a41320b9c17302e23d72175c63505d50bc626990ea80ef0bc4173407580ea01dc18e48c1a06e05e47ba42f186aa0c1c37d82f0917319e49e68676885b10b466248958cee1dee33c864f0bb50bc63bd82f0911706ac5db4887a3f20ea2387c70f18c921ee370887a8dab2e049078c470da915962b28410910b17fc4be487d8406322243dc6dd18551b4e0a086d290ef2f2c01481bf29d5197e32f8436806300bc0189006903f29b45388a7b035629aa408c5bd19b900fe020803f1ebd1fe65aa8b1103562c9a36ac6d51a2d1fde5918b5103562c322cfc59f0b4a2dba3f3d5ed1d911f7e0da8623047d132e37484ca8f6b1d8c14d47a784361c8cab042a98c9e0aa23cfcbc10eca2f0a389c71323391d9e2cb87668f3b1b7c385479b8c5624023ccc26f06c11e563ca85210a3a33323caccd50a4e348a3c7c3350a3a148459d478babd62faa3c3c6af0d762f0a3bfc6ed15ad1d9e91586ce8ebb32f43b18cc08e9f10ec31784188e871abc5f686bb1af51cee61b85a50e270d1c3a1470f9aaa06ac610470d8dca147445546c99a721b2467b46cf978a35b235bcb8b17061d8c5c346a19366237209ec13d27cd1a2636d86e518b11a163af8c608cdf346c1618c128cdb1d7c5a2466780f226a42b3466396922d141618b008cc31d9469d46438892102a31fcd510eca3552193c3272ab9146e36f851b073a238231bc8b1115e569c4194635aa3a0bc230ec5a51745094e1ce82528c1b09d42f645f184ea1ad439185f08beb3e3c7c58f8314163bea2f3d1890e1245ba2ecc5fd0c0a19c22e8c1590562173e34e87188aef1a4c34d8718831342d40c4904e830f061c2bb91088b9b15fc85b8195206106367c5818d2169171659c96228b5f099cb0445ad80020ddc66945a3812236fa12ec5cb0b9201e20d3c1a720d5023e3368667011d08d611a878704b9061e2bb81868b43463c8a3917d1e72282c8c5459184f20ac2177c015003202bc11382ee8b17162c0ba88948b1743340bf8f808aef)) (q (ReplayFast.packedGroup 6 0x344c9538d0a8b172e2c57d8a690b130d0c55945879a3e324c5de8cf915821aec1a18d4c8aff19f44214553971e06ac5d3455196ae2ca40d58b128a9f2c3c373899116662da44558b528a9b0b5416644e7988e18fa0c2c35b066500060008184899f000431a413d800204f2177c00105dd127e00094c4811f0004047449b8002334223dc00108f511de00094c8883b0004658424b8002092a0f1c00103c5106e000939881d7000407542c780020b1a207c0010de5100e000929e8803000420043c5800211da1e1c00112410f0600093aa8543000415043b7800222f21d9c00128490ea600093e487430004201439b8002126a1c8c0010c250e2e00086aa86cf12d4623435d8c4e1894554433b86220c4c4e443258d5e1ae468e42e98c6e476216dc5ff0c0e19c20e6c38b03990b2e000836106ca0b2c1ac428b93c608ca13fcd510a3e34da12ac89316c9090e3158674846b1a0c3b542339a7a147c6ab42318eca1d846aa420f8e8a08ca0f4c52b248106260c4817702fa40da0aac18702aa17346d79038831f060c2e6418b83d2062c0c78183032e3dba0c5c1e90b1643040c58f9683d307a41078367216d083e0bb81811eed07a62c5910883cf0bfc2c840038772000a0ebc3bd0cbd070e35f840e834f0b6c481415582ee15fa09dc6db10f504de35783a081ff090c0d340d38e520552052c6bd04fd020e288841c80ef1bb441340658bd2133a022c6b910cd00f61e2858880770f3412a400d8692070a004c0931b9d001e27688e6800b1af42ef400387de0334a6a8a0d086d000601e80050d321804352854f0006001c29e8009147e1d5472d813b008a000421d820e8003000c003853d008a00ec30086990eaa04ec30486a5147e00f426f8009000a000400683f300ca04dc6cf4065800e000c002880f0c0201740318445002a16bc0584045809a011c3528699147e001440780491c22371c7738e6d1de900ee3528699147e0014407804d0096012401e854f1de639dc77182e9119d001e0028003101e18042fc8671000d0036002854d0a9e26ac4d1859b133d001e8798003007a00041bb8e6f0092011c03b800700760fb45f28e3e800f011c026803d00020ddc7378005101e3bb46e383ed0f922652001c03d001200f400286990c02182435285f90a9e154c069853d09be1d5409d804503ae000c72380a5087619cc04180b5288a357c71787091ae232d42778d468007075c0698045001a020c1db85f90c0219cc3d780b5079a26a4001800100661a64353854f0aa604b409f806503d2001c4fd400d807a18242fc854f0aa203fc44380ff0c021a6429e8755027600142a7800d0956079c107cc470ecd079e30086990eaa04ec30486a5007a137c002839b1de9003630086990eaa04ec01e800500020ddc352823508ca079c0a18483095220ac00641e7800a15342a7820f1bd103fe30086990a7a1d5409d83cd000203fc1f988fb000a15342a7820f1b4103fe00280fe83af075c069413793c61d7c09b41d7800a153c2a683250ba9011630080d30d3214f43aa813b007a000401985f90a9e154c7208231000619540418ee3008a0ecc0eb8ef30ce602d4a228e9f1cee001c09c87091461075e000803d01063b8c1d980450caa390400180050066460c0eb8c9b1d163a7c0f781390f99034e2a7855101a60f0c1d440d386ba01dc01e800106ee39bc30085f901a6391c71f83ed0ce200ee002854f0a9a00ec655830d1965034e01e854100060d7403b8001000a18042a685f90a9e19c4069845f0956079c19d83ed1dda0a2c75a433b8c0217e4338800106ee392401e8e6f000a153c07f813b004231fc19d8ca119662a7c64c40d386ba18042fc867100ee00f400083771cde00140f380d31dda0fb43d580ff027614cc010433b800a00042a6854f07da0cec6558cb310460c343fd87ad1dcd079e01e8a4e80ef00f42a0803d1c820d7477980011dd20ee4001800500661a6430086a70a9a17e42a994550ce208c4771865b027601145c085330eae1c2474f932700ee0d6c70485c503ce3a2c098946f288e18e411491bc86bb0014300854d0bf2153c8c183c086770fb421b40d3800a15342a786cf01a623a427884ed193d0c9600290b908790a2e39b86ce846b001426c4231800a153c2a685d5007a083c779403d807a001434c86a50a1614e451f8e5a816b037c1e687ca807b14fc01e40a5800a15342a7820f1c8d00f601e80b50149083e62386ce81ff311c3ae40b58c0217e400291830ce216b434c89db027600042a685110a1608c2052c6990c02276c002854d0bf2153c34893cb0baa202439e820e807b058c2fc86910e7a1a6430089db02760014353854d0aa602949b09183056a19c401e8e4b188e1e2a01ec6990c02276c2fc86910e7a02942a6855326c21a9c15a8005230619c409d803d01b600041bb8b4b0a72084c1ad814513da1ebc0b0813b11c218042fc8671000a0e4411a8a2f052a247c05a8e46814b17e4348873d0d3218044ed8539000a15342a793cb0baa20241b083650a1e142c0b085d3014a4de436a82d3059902962e9836506c200142a7854d0baa20242fc86910e7a029407f82d30da908d630586a706760fdc71b891f1bb508c662388ad09b20dfc3ae420f800a04ec6238b8281a700142a6854f1a06034a01ec0050a9a00f445640d3800a) (ReplayFast.packedGroup 6 0x142c0aa806d00e6029c1a894ff0f31029e116802d02aa0894285853909fe13a405394a500da1cb492180a9188e139c39a80b90eca18fc64040b99a3231c42e68be8814f08b40168155044a14e427f850b0a1e01b439684e9046208a405382cd031604fc16a951b05a60b7c1718a2d098e05941b283d10492170c36b83a9066a0cb408540a7a70a02e405381648463311c39684e704621a442c342258a720bfc27d891503ce546c0af82248463139c62385df04fd07a627d830313510556016822d0a1614fc036853909fe143c27481e902be5294921815503ce02a4133823106a24cfc758835f0bfe537433842318e5a141422a875f16d2149434c41e98a1614fc29c850f03d20b540aa8225a2060b320f4c06d01760b3409f951b098e00741df82672a720592016c539045a0024016850b25a2143c27f872d188e07a411887651c5608cc66141e9961a2e046a88cbf0c0234da016c0090a7208b428584ff188e197c67e920e801308b427f80090a1600b4287875f0a422da2016c06d0a72491c395853f25b613a428781e902be05840a7924302aa15b4054802d028a249c7dd835f065e0cc4112821d0e122ba41a18bec844b0c943968597099e0f4c1b9822507161b5c9c78b6d0b0e2cdc19a838d0cc60a445c942258e024e3c903833509c60a3c5e88ba9177a49fc5ed402d818201cc923865525b650e451684c71b0600b41d883d1066a08741129631025e3eec38482031aaa330c68e927f0b7108960ac827b17a6249cae180ff030907a616693850172059400e82250286561c08c415584fa19e201bd3ad06c50026285800909d208b429c853f09fe0554039806d25b6143c01b86511d924acc3ad964b0d3a0afc05d835b059a02a40af82b108a900de68091b7064a33e41fd83a2801308b427f815509d214e429f807300da195496d850f006e1c9c3288ec925661d6cb25869d03d60afc1ad80bb059a3eec6c780091b5a057c0b08dbd1b9a168c53a82b10182553c26787b3005a08741e38709050e08d201bc3590e1e495401b41558a724b6c1168745041e0d640aa875f03d105563a2822d041e01b427f853925b613a435c86370e8a0d640aa875f248619d42928560857f0efc33741e9982207a467a427f8f2a09fa116c6a5045a14e40d084bb096a13a428784ff26660afc1878d01192633e41bb83a38a3e17e2187c4e90d4a14e425a84bb0986131411681a10616143c27f9333057e1cb41878c5d18ca0ddc28f869f0d210c3e27486a50976130c262822d0a72068428784ff266612d415f830f0c3213fc29c81a109d20ddc5b683818b9a2bea1bbc6f5098a130c25a853902b209e427d91bf0702057c2a6430f98e20fdc68c8cbf1aa218940a485cd0746198215fc76107ee2d44591879516ba112435c8b67166205242f6848b057e2284187827110522dc45318f3715e908b625a84ff045a01f426284c3097614e435083770a1e4b6c010871d0e5a162c35385ad1a011a9e96d80210e3a2d8c69486ed023a2db428f89391c1620d44208bf110ae2ea22c5c31504f62374a8082af02be083428a82cc86ef1a8427f822d096a008403e84c5098612ec39684e9182a306461086b90a3e143c60383d724ae49fc1c68377184e040436295010b1626cc4a4943c8d431d84116469f93660d92116c4ff0d4a14e403e9417097612d4586850f0d3e33ec6798d19045a4b84296469f8d3e34dc6a88cbf24a224e234fcb5d0a562d9c2f5c449127214b441a85eb24ed198657286a117d101f627f86a5097612d429c807d0cbf4acc0108b0d16ce2d4469787dd164501f627f850f098a130c25d84b509d201f434f87610cc200de01b86ab0cbe0d24353465f8cbe147c67c46ab98823174305c51f0c164852353c6b904ee559c04a8aca806f2fec60a8c0718322a2435c851f006d1a7e35284bb0986131427f807d096a13a4586869f18e2346469b85850cc11a7e3528495161a12d496d84ff0a721e541ac8909213a04748bf8c57067e2f0203ec9b32c49000e03e8002831f4ad44a14187830e063c0aa4335aa121a7c19a46a5898a130c29f89a9129219ea34fc5252a110c9e0a483268c73323c4058c508b13162431c46998d2216263af85888d230d742828ab3188217345d4463986ba141431c458996662bdc2c48a648cff19fc5b446838c961e0a33fc75f16d9184e3098cfe8cfb27d4a0c82b08c27184c648466390ae2acc421866315e618045d6842917bd198e225871d06864d4c562860115b90fee60a8c552c0a0fec560454f88820cec4938365022626a2115c625174208ac6264521968a1934290854e8c6f49541a384e90c6e19f43af8663089619fc3738b0e8cfb112c3af867d189118de27f86368cfb3ed45fb467598c230744298ad088ab1154546833f14e119866808c2115aa39d4632465f98aa52b462a88a1158118fe19f8c748bf331545de8cf90d7617e231ccab312ba32122a8c551171118de583870516d118d63b28b688c27304c67b844f0a3e4844305c843106e24e2304c76516bd180640c926725c517e619f92f48bd31b849a145cd82921ae413a833f0e7200d444e85f3264508ce2e682330bbf147c33045cd90ae210c41b8cfd0b99174e67e8b8a8b9b34f461992e31af516b668f8c93177a305467c86bb103209cc227851f0dda210c9758851106e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d9417b4009800e0cc40b98353068e0024133800d0fe21fbc43287db04ee2da45ac86e1023a22dc16281d50e120dbc12a8b3c801b49bc52f40098c6a2d9a003c17306620d541a38149000e002496e87f30eea004c010814917021abc5ae822b089e574c00640138292440c29980a9096e47140854009800e05cc022835506a61c9c19f83410e6e002437c91030a664acc3aa85f70026150411784ab096e12cc4b589f51366243c40f4013895612dc25989b3103e05641d082cd1b9a057c28794f5002500260228355005a05cc198800706b60d541a9833f0e6e1cc404780090c120dca047c6ed17ad00263cf89151995001e198817304ce001c1a095e70719001e13586510caa05cc0a48331008a0d6c1aa83530e4e1d141a392dd0fe21fbc3f992710f8a20dc3ba88a9000e579c004808f0a321d4488191e109de1ccc1d1876b10d61ea411e90b521923dd409c9524847b099c2eb86510e4e096c6e68a65166608f431788d10876025c2b284028747042c73d82f105ea24e4596862f157e09f420184bd02b22eca085d0b51eea042c0bc90cb0e3640da1c6c14914b6351452e8a6507b21bb422786af26e50dde19f834114a90dce3fb8b8086630ddc1988173008a0d541a3838d04ce579c1b98519160e2c145808a570292113c1ec821b068226121d0c3a920c50e361aa8331071a2c343b28b0e871b01141aa819d05c62c321bbc531066201141aa83732b6a58a21b9c0a70042150458680df0876110413389a90286235a1a5c69d26310cc6198835519be2c42198c35506624774588433186aa2c340b98b1123be4f7c755850d160e0cc46068c0b17fa5654604433195fe2c24581852324fd05ce1aa835315fa0d4c0b98227065f0b8c591430384ca0984363422782e601140cec26d04d61b1a095ce7b025605940b48023003a54e411383a082e701141ad835506a60674198826706962c840b995e706dd05ce11a86f72566440c3968531065e0c0c0b98aef05ea2c921b7c6f70ca21c9caaa859506de17041d3897f099d0d2e1a9819d06620d2c3a88355008a579c9c3832f164a0d6c58d8b17163a0474214851b0e121cdc83c434b866250340ce804506aa1c9c047c0090a824b6c0478335845e1cdc054433186a60cb40ce432f93ea14cc05382d2865b2c94193c76516450c3e2988dcd18690c36a7c84dd02d108d61038234833b0d540ce89f5061a1434288838913a90c361a98b2685a739ec0b4419d86a60d6c1698b2125661464881819c860709ac13682670ca64acc3938dbd0b464a042e295550b7619ac26785c1131610748fe84b10dad06765938b2523be2c7c0ce8267265e29649038aef036a0bd486a845d20bd06768ef8b1f164a2c8c2d293df1d56143458e8b19033a2c52169c3530af22c9c59291df163e166c66f85d5220608749ef8533163a2c6c2148b16811343747d3817920d101161a988f506b60d541a3804501120b4c8ee89710682232c4a2896905c712d401042d3811225b4171897123be2584181826705a65754465430380ba018461142e392da0d0446589450eca25a2044c2e306060cfc1a0892911d623140d58945120a0224491430380ba01844978929035624143668ecd268209ba171d1dd125e303c19f8341123a23ac46286eb128a248c0448021120a14d43ee8910808b303c1ad82e3060624bc1868277181e011c024891d01521bac28c8c0f123a151c25d853111fe24140228910861b24a460780470092247405485470a6614c448584f712210c0e030806323ba477c2ed8303061a1c24187430d94560c3451b430f808e0124178430d8b3624a2181c04b009245c484982bd22a90ba687f8fc702f2424a171c35511e10b4e997862d283a142449f89370356252a15fc13f08ed0a46148897306860cfc548429198c62b4c19e8bce80cb0194174428f8c96151c1ec87230c4e086c70187a70f06227426684d68467144459691dd04660a4436595d108be57241c487410bfe4cfc59986e50ec632ac5d28aa318760a3c10d833d2baa1f0c1a3887304b60d82148d1dd052108ce8ee823305230a447558c8e85231d8c66f89c2846708cc1488cdf18010a468ee82330ec6300a119ccdf165a477414882bf05a61acc28e871f23be32ac2a285112b9208cc5d242d399be2e0215fd1dd057e2e04ac78ca2857f0b0c66f8c3b134a28ec6504291965a477414887630c8a1124372871f1356328c51d9089187a32b41a582770a8a1af453b88b1111d0a463228b2d0892477438f851d0ec614443659503195a1dfc980428f991a190c65540f7825603dc33e428782d605a49c289f503c909f64e48924846b3adc4a8423384e601da118c34d2ba908ae28f8b5c83d307a41868b790b4a2dea112c761165105560aa86b683d32dcc2cf8b70831b09dc5764155988e421a085c181031900de0538037011b12cc25b89a8806f00dc053853f09660234a698e1306ca02ac217408d814e12ac1168037096607a429f8885267e13fc28784e9011a0d1c1b0408d8e5a023422a85050ebe2da42928588811b15cc046875f0ae61cb45b485250b1218e2046c35d0e72227441f91d1011a3154632822b188102361938b6c806f029c25b84b30a7e26a433d8885006e0d949d6821704f6561c03c808d252500de1948359006d029e01680a70a720682053c02d045a) (ReplayFast.packedGroup 6 0x174222850f0a621c9c00a805f00ba018403183610ea60d4c70082ef02d5056e02f80630a7a0f7204ec05d00c643b4a868444808b188417b4015808a248c00a8017126a1d84497401780be017400b8511251a143475583890811005602283c704a2303c00b801507ee28d404e85330a6228140ad8344813b094404e43f7804214cc29a8017002a011c024815b05990f1e1c78251002e005400c801b12f6273c4e98021095626e40d5805112b10e3e25a838e868b0e741a2409d80be0174023804900c2018c2a0809d05990f16026804710750e3e010892284a30944607838f06a61d640268049123a242c47f839d076b047484b438f91e20d5e37d835707890c06243802084a30d1c491817f8eb20082022c8ff07ee0114023804905120c040bf838f083e09441e383b51f150f1e0238049051205fc1c7841f04a205ec7af83b58e6e14e41f0438f809a011c0248f6502f63e420bfc04d009210840bf819120a90c060238049008a0a240268461060210840bc90968603011c02480450512013423080d124aa195402f805d003601840318fcb1ec20ed409892ff0f4a209421b8fbf07d21cdc18083e11dfe142c1f7838f1f91094602380490ac2230c448404580c2018c1288c0f008a0024337404584a20f1c25a934b008a19e42cb8c0f12162474214891084a30fdc1e3834707f624d420194d30c0e0942201c4b500ce01345a7864d11f2247448588c50a8e149c5e488b3115e219447e95e91082224c10c88f5242a165c48885d909fe2222128c63104a10fee1fb89290ebe24d21fbccdf125d094698b826704a2237430743c787f60d1c1fb83c713b201f44ca84bb0ca21e6c4e389b9269649fc4e043c7809a2d3c4e5801b00c620f445888af105a21041e389d700ce12d44ca89bd097626e41c7856f0bc2271a1e3d50721da0f1c4dc43fb87f6337c4eb43fb93a60184031840287ef0184031851907f6274c1fb89d708071d7c4ec8045181e19ba1fdc5192116276425a820887ef541c02f80630a22482c1eecc29098d0f1e28b8507132a215c4e043c58502111a1d4c69b0d3a017c02e806100c614dcadc815725520c040b543a7809a012420284572ade2924254898f03561bfc4b843a3840621d21d0c04d009212d4ab7845727da23d425489ab05861bfc4a9438d89e208ba025c04d0096193c7504345809a011c024834486e705acb10816e86df53dc0c0817d1ec5063613a818c86db31bc5f3833d15c50dae29884e0869726dc0b4433191c60e2a181ca6b06822e4217bc44b07ae4a82047c149089e09dc1a4808f0e621342169d1131fae05e485242ad82720a8606788f285131a046ef8db0841f083c6b740658d82112c373827300c909a6848817121f9095624b951a847b17bca1140c78c4a031a11ac5690546126c1e2836c838315041cd94dc824f03b409384a3038108ae0a182d513ea03b474d8ebd092e11ea0eac4750715070624b82a0837b0f3c10541a793ea03b416a82d9059e1a3c24b838a833b06740d3951f2a65069e287821f10d23b9410680af2a6604544e8847f08210676144814f10c105ce28189c4825713c497c411b888609a2085c857108620b4987829512ad02ce84586510a7a1e6a034c62508c61ce2033c06900ce10ec31784c5097602cc1b580ad037902ce03e84b50a6e585a03ec6ef119219440048a4280d3019c2e384bb0a1e0f72033d61f08761764287874f0c5e104c237950d0a8212d425d807d00c2006c00c952300ce09240e583150aee01a447a80b3125e0d0446240b38876143c03e846f0c5e19c4b0f85d90e9e018425d84130036548c03382490032072c2a083150aee17440ae84e50d8a1c6436c8909068e06c428c80970c82096ca86892f118a189c11c87c1235e1d345b689f912ba276203ec19d2c3d01a695485368013002425d800923ba02cc034934b05c62e0a034c009016601141aa83530dde01f499c85310c0a150426f84c50d2601a2059c173016605240228331001247740858b55168e35dc4249271055a0c0c533410b816600240b98331008a12d401084c5098626a45ae858516a102ce0228009096a008426284c313522d9a004c0b3001203c6299884c8167001c1a9835500122e1c016c4ab0ff100260048eab00e601b466f8c2280130024003817306620d5401684e90a16143c5c381ab0c2500b61aa92db2206001c1ad802d25663eec2a080b3170e1c2410e402d804200240038173066209dc022835506a60d1c28c8b83001a1b24376811d26ee123441a8b6b02922ac2009c11d0bd10026003804506b614c49ef8009170609b413596370026050c27f843e802714c44e4954c801b12f425c89a880131954b148020800f0024003800d0caa01141aa962900590036a7d80208013001c1aa800d00260d4c1aa81730662001c004800d02160d1c27489f5023609dc39385030ae6025499587d901e217a45c0865104ce56d4095410b867e0d04009850301e3207c133888b1701004e4fa94fb05a50036003800d220602a439b84ff045d0036298800680130d6c003910306aa00243a986530ca22e04006962901ed00367dd870901e20872004c35b008a001c88183552b3e069c00485311d920b34054869d0e6e0ac40af822e8013567c0048b9f0a625014016834b2c5d002611a81c11135001e003800916d2)) (q (ReplayFast.packedGroup 6 0x119a0dbd27f1779067e0cf8871036d08962758541085601120f2c44b043609d447b832b0fe21fcc4238775236a119426a41df83be06ba02dc29b1d56079402d876323ba2d4a02dc29b23ba14348ef8225251a2bdc02d8d41195a13ac0328c2506a2090a02dc22523ba09040f2805b16d1090e28891cc80b715148ef805b053619148ee822709d60dfc2928857261e21143ba8815120e22d410c887123b24cfc54242278a1a477459942258f6a07960f2829b2c8e143466f928d0bfe4cfc5868b67166213ac0328af483cb3aac66f8b5080cb1494032411b8d661ad43588bb481e3171c121407daa920792025d4f9078205a2003c0b300961c0c003832d251a2c9a003c07d000e2c7203ec0f1009602cc9978b270ebe2ca403e80a70591001e02580b3265e2c9c3af8b2923aa2bf40038b1500fa182c58d40f1809602cc9978b270ebe2ca458b80f116420044189839281e301f458d80b300964cbc593875f1652475457e811d000e2c5436f83d50a520e7432580f10856109c40d8837091d03c602580b3265e2c9c3af8b290ca2475457e807d163619c433b8597044e10a40788ed4800f02cc03e8b1b00961c0ca8a8b270ebe0cb4594843b23aa19442378afd1486165c113800724ea14c458b8b2108522c72078c531163902ce57780b301e214c4594804b0236012c3b1958f164503c658b807d163a14dc58d844f0a32012c07891ef108620dc1128b1909964b8c5908a1715f9089628c8b1d00fa2c6c227853701e247bc3ba88a700961c0c2858eab164e4bb452c832d0a361944add836916420a1c1878dbd250103c6025870301e22c9c27684ef16322c54196843b0c5e1944006867682371d7c59340f18a1a3aac58a84eb163102ce059807d163614a458b40b381662c9c02580f115de02cc5938225163a01f458d81a125662bf4590811d023613a41f1836b162e0ebc73d863282372bbc0d08afd04e6012c17a807d163602cc593811d044a2c7436f87651646194476a8347058a1f643b992ed14b2592c08d85af05de497421e42258e3a012c35a807d1636113c1128b1509de48443af8843165206849598afd26a62c82112c04b0e06089407880078ca23b540038a42844b0c9c02540f18ebe2ca2059c07d00961c0c288824119be3aacb16837300e611ac1b2407d80fa2c9c05980f1165102ce059807d164e144403e95d1164d02ce0258763164501f60258703065a012c3af95e71651012e59284bb163202cc59184b51636112403e8b290a56477459380a7162e237c2968afd0616012c590839d225a2f241a3805f06c502ce8ee8b27044a01f61e28b1d065e422c059807d0a322c7c58a84bb24fe2c621e2c531159a422c0108b22875311242a386e916810e9e35e922d08cd0e36aa2816a86d316bc1e794d284fb1b1435184c30d8612d41b485930632535c6cb40118022193c1c6806f04f90046327844100210e860a48275067e5104a11405f84da09ac026404b8b7e078402f804b0a810e4e1b2800906bd00560ad88b8801b00540064173802a05ca0cec015033900de00a80368677005419d408d802a023213ec01504f90e4600a854e814f0054053422d802a08b205ac0150169097600a825c871f005443b438d802a199a1c4c0152be90d5e00a842e80d7005403540d3802a034a1a2c015177d0bde00a896a855700541554107802a041a177c015113509be00a896684a700545094251802a2792104c0150ae106b600a89cc82b700544e4409d802a1f2a03cc0151389018e00a89be80c30054203405f802a26ea02ec0151365013600a86c68097005444c4049802a26a2023c015241100a600a80288077005403c401b802a261a00cc17d1f19005e3288390802b005c497803b00361d14023804900c614dc00a8347069a07140ab88f4802b23fc00a8061087623e41ea801b0c9a018c29d805f00ba00ec3a2842b009a00645e488b3103a109c1ce891d00962d3c1ef88f112520ea416188f480c70134030809d169e017c02e804d009223fc48e839d078a018c853409d92521d7c00d406180c2248a031c179223501863b0801a80bf00ec485405d80ba00ee030804900be006c3a28015008e018c25584b50a7e00ec4f98a4d143a290421d89af09d608ba031c06100be0054255853f00760e9c4f940618092017c00d8015008e1d7c2558061080a27bc29f838d07410186024805f00361d7c2558015008e12d429f89ef143213b4117405f8a7a005202ec209003500ee02e809d1d56056c01d401b926a005400d805f0a7a422a02fc38f0037303c00a805f00ba006c0308063035a10ec32895bb04a2099c2d7906f0bb60d9418e93f72a7e142c8e181d91c0109460d686512bce005421d8017181e10ac128826f0a624e1c27f81d9059223bc36c867307a6165c48e890b11fe14a4129426f922224bc60788f911fe2474277890b0a3624a2128c1ad2b76005421d801700be0174023804900c2002476a853b0a62235c1af831d022e24bc1f0825113ba13c44ce425189de13b44cc41ad981e005402e806100c61774222825104de0024287805f0036018403180af02d605bc1af81ad063a4bc41528117072611320d6c05f00c60d5c0d0853103590946031801500ba111402f825105de14d4280848285df017403092d100be011c02480631c020b32128c063002a) (ReplayFast.packedGroup 6 0x20615c854b0a8e01a473381db0f7e203401e8549090e12742508ebf1d5a0e7c1d28eb3084a36e49c283fd02c901a6718813f05be3a940348175268a3862034c49d0101015601e8dd7057235f42a5854708be38c402a847d08e6106c24f8e910b223a9404d8cf10526393404a81db00d2399c12f8ec4812b1ee43c993951c3252bc040c1831d7d0156718845f007a375c09f82b90a96151c2a28ea700aa0b5c7338095015d01567538099010238c422f803d1bae0ae42a585470a8a3a4404d80550da2029473380af83b61ee43c987ff272a0a9c70c8ead09425292052c2b9056e37bc72640559d4e026404d845f007a0ae46be854b0a8e121402a85490a8a1ee43ff85b10a7e3aca04dcd7d03ea080c0fd8e671d8a393416e82e50661026607c8254812b014c2a4854503de015c0f983851d021ffc17b87a125fe3aca040c45f007a375c15c80530a9615242a38545051a164416b8e67021a1e443cb87b71006076c02b838480d30ae46be854b0a8e11f4239841b1d22080c02ac1db1cce0b74172838a807b01a402a8e91027e35f40f781ff03ea080c0fd8e811cce3b1472682f705ba0b94040823507a2126c7598ea70076145424b80db1b7200f46c983951d5901a607682b91afa152c2a3854500d23a6c22f847f1d4e020473381db0f721ffc15393e31d59020616e82e501d501a66be8117045501566be81a680a735f42a5854700a638c409a81390262375c7488df900aa0ae416782d705b203ac733938d00d1015671881311bf204d46eb80ed02723a4402a812d1afa15242a385451cd2049ca1d848708be11fc75694a31d4d01a62a58545051a0a940dd8e4c80cf1fb493740358d8616f418a827c8017359c3658d7a800b0014287800b0aaa132455f80352c3e03f401540358a1e58540468536805710ec033877b1485002e015806923ba2e2c5348afb0686002c12d808115f629a40da80050aaa143c1b281d32285002e0408afb14d206d4311800b16ae155450a809506864bb445288a30f8a1f4c4398239043217cc04b8035000e051c9308b1304e60a740808164812b01a48ee8b8a810301a48ee8b5709da2e2a015c0050aaa132431e819d015e143c015838c80d302042e98b8480172bec0058b570896155450a85450e4209d40348ae51fde2914311833d043602046bc84ed0e7207f446c8963012a026c45288a306fa080c3c087c50fa61c1c15d823b016e0a72040c50d000901a600580050a1a001430b831f0aaa2d5c50a850500d2090c575406984ea0fa410d9323043606d430b827510aa1f043e78e6b17ba2e8c11d829d14a2169c2d481030299002e120831f16ae002c5ab8d790c3e13b405c400b84822e2c30b84ed070100165ab80810d7e2cdc275844b06fe06dc002800b08ce087c12084eb06fe18841eb844b0452165c35f85450e4220bc4148847102a42fc41f8bc7268e0fd42fb86312a5a06c40d9809700fe03340a3824f013221849f0878904e21a7414088010f02484c2c7813b00d216643758c2e80d318841eb84eb06fe0fd41de8d75293e16da005c00504822cdc1bf8621001631dc034882f108e20545e393470362025ca4f888118e101a659b8081089613ac0028241001631dc063952d028e0dfc35f855508da02944098815109e22940348bc6814b13ac05240c786fe1afc2aa884510861dd4423882d114e2f1c2368069852a01a2005c005036e020435f84c9018e155c005889d0216324c1208cc5194e0cfc39c410b801620a40db80c70ab2020435f819f16ad031e0058005010221540638bc716ad031e649809b0482331204dc275067e39aa005c081000a002c41f8adb16ad002e2648c930482331430f8ca70b9900160db80810d7e151439080c716ae112c00289b513622aa46208623036a09d419e821b03ca0a5c439823b047e08040a6810b0136040c3c4829d11ee1eec3ea87cf0296211c8e887810abe4f6c1bc800b03460b040ee4297867a09d40da86230896165c35f87c30f8a213c3e9840b114a157c14e82970db21194179870725da330c9028cc4829b086c19e8275036a188c22586bf0efa1e240a682a9047e1f0c3e087d30816474414b93db0e0e0aec05b41dd8af60772154c10b0135053610d833d04ea06d431186bf11ee2f640a6809a83cb112c2d583bb0b3a169c66183a7197232fc27682a91989042e19e807f07b60792002cb57089602042758a69036a0012063c30f0536020435f82ad15822bac063810b0a462ada063c4eb0c421ce406388a51146051c40a882d01490ab6187829b01020c9c68f834305590c9e0da84eb064224cc42e8147102e20c405242ad810206d418781b70aaa13bc45f8a5311b227dc1bd82ad045a34742d280371a310ab68a190fb240e074c8ad82ad22d90c3e0408c9315520a6c66284ed25da227441f9577190906de0db8b36848713b42e642378a3e0fe20dbc1b716ad07f63d892ec836f13ac22584a681032ea45de84eb0896129c5d48bbd010220bc2aa8a150485067e22584eb08cd02062cb8bbd0c4213ac1bf83d7108e20545e383f5268e07f406683bd036e02044389397033d06de5de837f0c4220549a383d709d60fd4066842b108e2f1c0db8555142a151448386590c82108c5f48435125620845f78a01048620a4416883f1146546439c823728f5090e22584eb06fe))) (q (q (ReplayFast.packedGroup 6 0x2e8ee958f1702191c5fa85fd0a0e1cfc34984e5028e1854a8195c900f60904286872d27be002c6618ae918ea01642a283d50ab900460088117019500461c880c9110a0c8c06584ab04f619e41588145019a059c285801108a214da008c27b05660ad40ac80e5090a00441378033276d032e06483bf019a09ec1c88885067219e40ac872b01960ac40a281c1056600ec93192928197050c0af84c707361502064c0cb022603c4065827b055e09b40ac80c90672490c00140f184da032c1c8827b071206141e882da819709ec0ac82b1056a061418980c984ba03fa060c313062200ea058cd51000a358a051c18f072d027e6729139052a45b2044d51f09020752031d2390a1a275401ec1412aa500768278f0b20a641745059046802f0f9c2184003811a0b5401c808d05aa09ac0a182f704da27b402483d10bb20b6c00683c90762099c02f86550a822afc28c8cdf003a35cc077955302b2570c001835f1cf2150c9c980630a62005c30a803d0ab601545888b01160e2574581403da4ea1d1428c80c105120f8439b80f10ed222ec4128437086a047c1ce803c80c739e410785a10ab60f8407a873707da10b2001c28d04ce09b46b980c10a82360c2ec805f0caa00241ad85370e52564426d80cb00c6027c1ac819b05c20ae437e800316422464051810701620e8c04481f703b627ec3dc813101920e645008f0d024653c2058c10f166a0d0455040a39232030417880b110fa1f940878cb4800703046c1810b0146000c08382f121fe21f43f240038182360c0018203242e1f94099810f08f2415c82a81ed1ead042e06080b1020e1c24001c0890afa45e479a917300063eda083c0c1020e348409c819910ea1e840fa8a011f56455c8ac94f31e59041e893810f0e6e2cd2058c2f110fa21d438490fe803b050c0248abf011a0b5413582f704da0f4416d800d0792099c0b580b1003e007408c81592b0e570c83588cd020e0d7c1c98358820f0d6c0e240178e4e005a01ac107006a08b4083834f082e4ccc5884107845a0b8c5c54035896a08b427f82e30516143c25d8645020e2cb467b80f1115600d43f541078c8a12d411684ff05c60a2c28784e909764ddc44788af1082484459a4103974a1c0c7558b2b00f62e542a98763175203f6b2385f718f503e62a28547195103d684a8fc902f24402078cd27165a33dc93f8d2a81db010c1db82f881d7029c2a040e781ce14942958ac281cf2b5428f8aca81cb0f0c99b870081bf1d7c57b40d987d614da069c7631a7d03463b18bb7157634141188c4e819f017c1858364819b017c46e40cb88b20dd2063c05f06ca02e618c831b02b6017c1b287170cf102de34a85ce808b13ac02240af82362552052c285004603d4175409f82b2034a03bc72100ed026e0788664813308241c74095a1d6413c15e90de8117053c1ac4081897e130401d407f9ad200146ab407bab5a016a034c07b0e5a01a41a1833f14fd01ee5438bf9067a2e42034c303171901861a6800680b32bdc63a833d15d1015e57d8b8b068629a202ac349000d014e26c8e2a8087050c110404186225924157403d807a2d342788d48807b13ac2778d108067009c0e6402f80aa38c40178df902fa3afc01985391d7100ce020803d1c6200bc6fc8ef71d0200cc753817d1d7e124c0218d931d66014c1f880571bae11fc077951f1be205640198ea708fe050c7598e3101a235f43d087a51402209404f81d71c9a3b14151849b0736071a02bce311b263acc1f880d100663a9c0178df900a64bfc3d087a514021e4c41280cb013e23940eb82291c9a0a3451c8ec4808700f4020808b27050106718802f00d237e201ece31005e01046fc40339c6200cc0218eb2806738c42a48545007a0ee41c183ef1b2600cc6eb85b108ca3ae40178df902c201060b88e18806700f401985490a8a015c76283bb070638c40308e9100fe00bc6fc804100a6151c2a280b51d020804067805910da19742d940619c6215242a2803d00ae3b141dd8383028600cc0178df90a8e080c04c8e8100f63acc1e680df05ee362c1068e671c9a1c2414f85b510da1efa02bc1430066015c0408eb300c23a0404a8e911c6202660178df90082014c150409581023acc2a48545007a015c1c18143055614fc06e8eb907e6364a040c5450a9200f402b807b070501fe759807b87de0fb46c981631d71015e1dc8eb300ab38c4021c02f1bf205c40bc8e1907fa36e201ec033005e37e440287fd0f7a38c401e83b100ae0ee41dd8eb31d8a01546eb804301b201a60bc8db880ab00bc6fc80410a961524072876d02f201ec9d48db8808700bc6fc854b0a8e050c083820b1d22283c733403d9c62201c019802f1bf20104029817102f205ec70c8db91d4a3bdc74080cf00b207fc0f9820103f23a447338ec51c9a06941689290805f38c401794970e3638640bb8ebe805f35f409f803d00aa00bc0218e6705ae3a442c8809b040607ec0ff869301f2125c7628e4d1d020f4415b81a50496131c2b188110829010e01780551afa07d40f881f700863a447268ec50dfe125c25082cf081e0f440f1404383ea07dc74894dd1d8900be04082b90a96151c0348e6703b61edc3dc8043007a375c0178549294a3864073876f00fe364ca528e311bae00bc029951b004a05a42068ea70a7e3acc06883b90ee1) (ReplayFast.packedGroup 6 0x2c5aa413b80162c4209ac00b168d04c60058d30825b002c5c14127801635e2091c00b19b104860058d56823f002c6a7411b80162fba08cc00b17c1044e0058b34821f002c533410780162b4a081c00b159103ee0058a9681f3002c56f40e580162dd2068c00b195d03160058d2a815f002c635409f8016346a04bc00b0dad020e041816b030e0594122850b0455020e9c2818a80f74e148818e1280e34c9c16a859080c712d4016405d813e031202dc16f06e6050c25c805c80b30bdc2a0404786a6498c05383e0800b00145ed4045a99a52f42fe94e6801f1c8404b400ba3ba00b4288824123be4a3475580af008e003c02c84c90016016c922964719be143436d868d0a8217dc06883730a32112c022806d01b601c424c83610b1a0d1c32488ab020630ec07c9288808b1434288824101f6235a007c0590992016c1208047008a003c92286cd23be1434ace806319be30ea031c511001e011403192450d9a4a3402c91df19be01ec6278b9d095e319a031ccdf152501168ee802c801f47740168063248a1b3494691df0016337c068850d19be002c16186db248a1b34356851108564a3402c91df008a09d419e802f10661fbc42193db068e1d240078857180101165d2804517a9018e8ee800b23be298492286cd0d5a10ac02c8083005a011466f80628107591c3b193fa80c71434551400f8a1a018c007816b10de50a404140d38a8e1b743414059848203948ef800b251a144402d804719be143403d80d30ec6317c5e68059159d03ee0a1808281e70f943088695019612dc0ad81e111aa072409081df00510396286824123ba13f4ae487251d56491444680e50d1a1a542978151011201b446b4063ab920d84031835e81cb1cfcb00874080b31c7c02c87472ba901662a28275043606d4389833d00b2450c65082570e122682058c0f30a5e039405840b38a620682016c02d060203ea016c10701f600b432a8b5f0c76502c02880b3065a2dec5878b690dd61f742558b5281e34b6c078410d8d824a22085c1490c19041e016810180162e1a07dc02d01f6002c3b08b8681ff011c5c540fd84e61ad439086e1023a113c2f487d9108208f4441402d805a1d8c07dc0470caa055207ac24908d500b63b180470eca03d40108051063e00b207ac17f06a6001a078cdad212d0396354828301f6094a047c51f0dda1c74047872f012d032e27f80f3292e2a942fe964709fe14bc128956f016612d4255954d29f6032c36a40cd8c4a1abc12c87388197110422191b10c0a18442fe852f07c6115c25b815b019a032c34e85672a1612a2066c6050c22032cb1981bd039d032e1a28d8b041a0dc434e81ae81672a9430285fd096a1954acf964702a902c637f82c6812f09dc1a4844f12ee08dc22795e080eb55241a5406185aa079c07b40479d56011a02cc21b0b4a09d419e861d0196256c42f814702021f1c0b680970fbd011e023829b16520334023829b251a477c5ab80b30016086c02c80751a862f6c13a833d00c1016628380cd04361c8c023928d23be2d5c05980b10c36002cb2392450bfa1a4c272814700b22f6c5d893a507aa191c42a85450eed016610d8275067a032c1958ce30fe20f543238058819b0904023829b251a477c5ab800b26ce02c40598a9914fa2984039872304ea15149d28855111a14bc56586df26b502c6946804701660a6c0058eab26ce337c63891df17d20904572833d043609d468c80b11ac63fbc283832110aa217c8e887c70fae0cac3ef9457053901d6002837f17a2319413a833d13420bccaea834706bd01ce530800515a9011e94680470a224fa2023c0b31d560fa41aa800923ba0904288884d06ca14cc03a95c111ae01cc02340b3853602cc066850d00163aac59591df187206ac07e8b08819b14344d380b38536033494680b2819b03940788cdf019903c60058eab0a1a2cac0d580f50a224fa407883550b4a2c3207ac00b0a1a3aac59581ab0482477499795d10fce504cadd855309d214641a38bff150209d419e81d081e3002c2868eab165606ac12093e92b920d1c1aa8103233a2a02072d3df2b1e0336120800b0a1a4a345548cbf0e762ea2065c2750c3a086c19e95cc80b30cf40178d08806715141bf83d70c42086c2258723064206d40e18855261e1d2c3bb400b80661c8c00591df1d5609048ee851119be4a34a818b8100f6089c02c8b4d1a0e2af41eb821b10c6032c12d83ab0cae12b2065c1b506c244cc1a3865d233901ee90381d306c9016601985112a0609d48ee800b23be090402c8a611a82086c431806182923c3a02cd2450d5a1444005824123ba016456882250a3249fa02cc37f00661444a8182750436218c4cb9611134100ce00591df1d5601ec120850d23ba31846288a95187a31a428883272a05002e03d91dd00163124005850717ea17f439f869309be14648ef91dd1d56572405795032b1e2e049ef852f19de333c66484f519c1002e5fa85fd154a002c8ee958f1702191c2838bf50bfa1cfc34984df0a32540c8ef8eab00f6090428682330066314454a8c690d120c8442a91af00c21d32019c50723be09040198545005e218c53040338a0e540c13a800b0a1a08cc1ea91dd2b1e2e043238bf50bfa1cfc34984e5028e137c28c91df1d5657240578615048200cc55e8ac70dca5122019c8631c05)) (q (ReplayFast.packedGroup 6 0x420201acb5f15ee04041a18a5715d22af407b85eb15a1005e0008267000a0d4400b8031810a061a00bc267001200041a8818b0ebe005c017c007067a043a00bc267001200040c5875f02c50006002800900022bdc0b1875f15f500060008031005e005a018c08d04da00241ad803709fe14e40d185e707a202ec024813f015100be1a88001001a0234133826b04da0d6c1b99385000610fc0b49615294a0bc401a8709048e144c95687b305da008c34b830d099e0ba2000c02f001a0234133826b04da0014016835b16be00c415c83510202029c1b99385000610fc0b483e92c2a18bca5282f11f8600d409782470a264ab43d982ed004636f434b830d09920004267864110fa0bec3f087e9109621ac279876b014a001a018c0050012005c01b8100802f00241ac81ad011a4b6c0068373270a14dc0544005896a00c400b8165294a00c400b81651dee05bc00285390151005e018800500ba00fc00b853902d500fe02e8031000a017c77b815f007e01fc106808904ca02041b9408981de2e7c07140878d86081201fc35b000a017477b82f103f600fc07780310e06002404580c30272066464b87a3010e1f8c0bc82fb1b760ae415e80891f51022e1ad800500ba3bdc17881fb02be3f0c05480ef00621c0c0048e351e363e2c827813301161e243f182fb05720254044c109040e02240f5408ba9e614f487c407fa1ae3e740bc906080bb46ac74d40358f0a0bc42c08293185a05e47ce4031800a00c406d800906b6013425d84c5096a08541038261016e00d41ac850f0dea05fc1764031a70a036c02f870306b60d4407a804d098a12d40f78215040e04a46c782f101d602a40ae853d025e00c417e87e10f2601748f988e5209d0176050824c806300c46a58deb1b2a03a2002c00504ca098402640058976017c02e8005034e58a427f803580be00241ad8359173e27f437a837301b601ac6c5869505da3a6c9a28168800b00d4002805d02c60d1c003810b067a12d407e405d800a017c096800502c600d41a881ad06b6001425d813b02e219140a0852523b222c413986e70e3e1b04225930315ae12d429681310d86031201ac0050012062c1a8800900be049c08d81ad024200d402e84bb02960dcc03f81b301ea11ac10a957e80bb0024143808b00be0d6c25d951f00ba0dca002c05f00120d6c39b818d17420d445cf8005045a0a1c25d83732aa6017607a805c800b0d4402f8009045a06b41438bd10976022c0a98373000a036c2358d730d8a085404c418d8e621cdc3b08af506860cfc5498351045a06b452b8287159e09cc0a384bb096a28949774085810a2bda0c3c18f15ed0226378808882ff4a74a9c40f5841a03d208cc4ef03f904362a288730f8e1a2a07ec103151e0cfc53940f99642046419e80f881ef14ac5af875f020503c692785cb002903b6171802c8077012401d40a18272028497f40eb986215d446040bf8ebe2b42052c4490dca14ac086407184f21bd4185937b00e20bb2042c343067a053202dc14f017e55aa02ac0090039011e28c80ea80530d04147401d86c205fc93a8759008e007470786511daa2324a65853100521b6428c805b00aa001c0428163020205c40b0814901f902160428b3b011e2cf2042c085031a1b640528af316b21e1c133833f051e2972052c08500aa04741ce80f0810b2d6c0478b6480b714640038b0516022c2c583813b15da2c3c28d844f07b20524a1187370be100a600e8ed50a621944a658e0f24ea1d640148b0516022c2c583813b161e146c21484ef0b2e234457f40298eb249d40bf8047003a194476a94cb0a7214c4881805501ee156c0e283e10e6e37340b08187075e0ed200ec17f220606dc5868193038a05fc0db8b0d03264f0429c85310a32532c2fb86fb008e440c93a87590e4e37346de80a505d600a434a8279010a0b9c109830b02de016c4fe87b329da44f40d881b901da39fc00e41b183621cdc1f041b9800e2d0c5b38b5d025a2bd41ec83a083274f0429c85310df6011c93a875903261d649e0853905aa05a20dbc17f008e1d6415c812d014e4b6c15c84d3025a440c1f087370ab5011e05f88c9008d064e16a80a529f1053e023802100c6011e31d92d316ba011cafb896f161a2d9c697814f0a3e04742278b4316f210a41ce8597092212ec41a81e9108248ac40c8b30808f57dc5b38b51029e13b41a9833725ce011a0a7c63b004204b205fc353066e1bbc016814f025a0d7c37786fb002202fc0dc414f86be1bbc37d86f70df21a6c34e92bf02a6053c0dc83330446029c05f8611005200443c689fd02de0eb40218374816357948f3963280f702c4065403b86ca09bc131801502b600ec03d8432823f00b4273811e81bb03741e6801a8033064c00c419187a2051401d401d92f200740c885f483130dbc1694017831209a4865400b8016005a01ac00b006906ce00589fe80ff002c03f40538016014a02bc00b00ad01a600580688363002c1b641a780160a420d2c00b0e85068e005828a8343002c216419f80160f2a0cec00b0d91055600581548337002c2444137801604da0c7c00b15cd062e0058504830f002c21c41858016589a0bdc00b26e905de005937682eb002c42d417180162daa0b6c00b16f9058e0058af882c3002c5b041518016312a0a6c00b18e5052e0058d1e8283) (q (ReplayFast.packedGroup 6 0x56429e805500ae027c03c80a5018202246b9405180ae0574077926d00aa005429e805301c200e40064015813e015c03c8727011a0264959805125b6029c0218143002a0574077815f071a49b42a0962f01260244200822f014202a419a81890102045c04580bb00ce00c407c83f3043a166c068401580a2029c0a1809f25b64acc0468079059a000c0598d330029029e04f92b30132023403c8003016600340a284c7002a142c037809d11ad015e00180a7013e015c05984c7028a0032050d5310ad605f40c08ef88033006406c4057814200743a885010dee1bbc37d869d0d1a114403c8003297a13e416484b917e607641f1805700be02c425e80cb011e4f5c10880ef035e094a044c0950186570400640518df6022200cc05100323d840c0905081b3158444f83fe819f27d40ae82cc80a300640c181971ead00260288008819703c400440038006002201dc03b001102c60588008808b0114004401180220022064c8950011031e0798008817302e400440c5819e0022061c0c70011030606c8008807b00f4004402b8056002200ac015001100de01b8008817b0cec004409b8136002205dd5bf001102de2d78008816b0e1c00440b3877e0022053d34b00110296521800881434e1c004409fabce002204ec26300110266b0b8008812b56ec004408f82b60022046d08b0011022e1d9800881133b2400440878b760022042c5c900110206334800880f3194400440778c9e002203ac62f0011019e315800880cb110c00440618882002202fc6770011015e339800880a719e4004405180060d8200bc6b50d5e058a009cb77036a2bea004c01700b6005c009812d00162c34004808f000d00265ae84ab001100660ca8018807b000cb0f4039842e064200bc017170900be185800c802f00245f1812c801300245a8401396ce01440b9802f00720ae40968053092a00f46238c71005e09dc08e805109f204b401c8b810d5e0ae400b8be900260cfc5dc87d90fda1f4496e959b0531005e017827700a213e401c8b810dc204b408b84b902de005c17980c1058a02ac3ec806715c900f601c8b81007a00bc62b82c31a6d014e01e80510a6213e41b5802f05724b6c93183350259014601c8b81005e0ae43fb80090072016c029403996ce06b40288b670dde002401c8b5080a300bc028811d0dda0ae424a84bb005e00246278d19198e09dc97e88b10fb6015a028c03d001212ec679403d801200f42558b4c807b00bc15c80ca805f00bc60d800b023e002425d8b4c807314c44769404805f2c34096802f188e02cc5c2402f801212ec5a8400d86be00041b24009807a0024096800d09da2d9a006c05f00a22c3401c802f001a002413f8b85025a17ac5e68315002d017e0178b8500a22c34032800916cd01460178051170900f6017803c801306b40178b85001201460968051188d00260178495000e2c340178b85001a00243ec88af25fa333413b86e7023a015e16282f3002d002658681ab1702002427f802f170a1b9c006812d0ee6017c03080571cf601c64fa816880c304b45e08b2d067e04aa02fcb0d09fe00bc5c286e7001a04b422d8b5d00af09dc35c871d0892047434388830e6e381a017c039005e1c9c006812d16ce0bbc2988a1f09fe009c00f92b3075e02f45bc8b43073a14a48d18fd909e22cc4b28869b22360afc0bc90a6807300345ae402f803a0034096814f005e315c1aa8039161a2f040d58009170100be096801d0d7200bcab38355161900be0a78006801b00bc096800d170a1d7c5c080518616005a01cc14904860cfc13a85e50bc60cac3fa9518805f00e409684ed161a003401795770eea22d497e8b84807b4c4c09640398196003425a811e802f0d9400b835e805f0034096836719d9003625a8b8100a2117c0a787f680170d5400e400991ba00044844003800609b4000835f0a1e2afc04e4003801200041af803d0e8a003402f826b005e0234b1880c9000600dc107818500150026004802f89fe000a004c26b000221bc0ad933506be00f4006826700be096c046805d00121e3c003805702c600bc08781610202050435a803880af15cc1bb8060807b0034133805f000200f400e80ff16da2cdc5ab835d064a13c4038933500ae1ce444e883f011a2d24ac68b6280e300041af801d001a017c2a88011001100f6046800d04ce017c000801d09fe06b41af89d50aa200f403a400384ce000c4ea403d85fe00f2030c75f16be2ccc43c8b6880bb1b6c3728b5e80b319fc0b8404998921d7c0a8404196661d7c089403f8ebe043a01cc4490e3e09d410d810d026a03941d4938f02d900d6360809e8013017c135826d2c62064405a82db267d0006000800906b600d40018016801706740cf800b0e1a0682001d103000500d62c8892706b1005e01c8001002e12d401a800906b60d6403088cd00e2021c1824039806a00041ad8351124e09ec5cf89fd13ea010428a8039002e00d45cf800104f6010425a800900b201e429b403584ca09840268016800b1504234837280030014000801780120552000c267000a00241ad8347011a0034000801706b24b6c0d68035026e00fc0b1875f00ad00fe01f834302c205ec0ba817702760bd41398013023a1f646fa8882807f295c07382f504e600fc081819b020e37d403b403f8ebe1cdc0538acb023a) (ReplayFast.packedGroup 6 0x68001000e000c004800b000a003c029806500c2006c06f400f8002001c00480030e2e037a004c00100d2001e002800b000d000e002800b0006001e00880828007058c000c00b000600340058001000e0c24183808f00a5001600580028003000425a80088003002c003800300a6019401e828d001e14fc0069631013a235c00084ab000a004a000c00b000e000c029800f0a7e003401e8065051a58c404e88d7008200040098d730222490c021401382d64de4067400f8016001c001853d00a5001e00681450016004c003803700ad001e0058013006e002c00c80130a1600ec14680350a1e010427f804f002a003400b8081042e0c74025800702e2050409a810104ea00cc007844b01a60394043816c80330a3401d800d021e005e0058003042e0c74059801e802b002c009850f00820a3401d800d042e0c7431286290c42043c00f808501c9004e0058003001a085c04780b5051a00ec18e804b07a200e400f8013002a021c04d86410032010400b801d0c4a18a4087401d810200ec00e804f02da151c37181010046225c010887f001e0542011c00d05e6165c35a870a8043225cab2800f000d007601d801d0ebe2dec00386e30d7609d4532802900b1007601d866c802f002c0068217011e000c05a80390032010400a808700260a3401d831d07a2007c02582f30b2e015c044801700b601bc03a84ef0dba033200cc00b015a006200bc00b007600341468217063a0f4400f8051001600ec006828d042e0c740258013002a021c02b808d000e09d402f807100f61b7401440158016004c146803b001a085c18e808f07a2007c02580030b2e00ac020801500ae022400e80251b52008400b84ab00f100862cb871300a10056005800d042e0a3401d831d07a2007c00a8a6500160a3401d800d042e0c741e8801f007e005601d8597002a1c4c072875f16e50056005800d042e000c1e8802b0082004c146803b063a012c2cb801518c231a408c814c802b002c146803b001a085c18e804b011e0f4400f80030192185417985970db61d7c010401380160a3401d800d042e0c7404783d1003e150428c8039000602d402587290046129400a806d009a032c0228451028e498c1b0808b068e1ab400980270092296c2cb8713167d009e01d805d001a0bcc2cb828d0c9a1d3445988b1108e21643858b5f126220e453240138016000c1b08347051a022403f801300fa06d40164013801a0bcc01d8597051a009c01887ef10b2004c3ce8054804f2d7c01395d5005d005600580770c0601b41e8854100d6114400a403b8e2e0032010c14d015e03ec0da890c803b002c02580c5051a0074005804b018a00ec00580c5008e00843af8d40808f1aec243804725e900ee35d828d00c61c4c01d887925ea01cc28c8166807702fc01d40638d76018c43c84ef03fa01f2031c68500cd00d609b803515ed00c603492c300a10076018875f0111002e031800a802b005400e4013802a004a02cc01500b101ce00a8072806f005401b408d802a0692045c0150595022600a818a810700541944081802a05d203ec015153101ee00a8b7e80f3005462e4075802a339a038c015171101be00a8cee80d7005429b4069802a2bea033c01518c9017e00a8b6c80b7005466d4057802a03fa02ac01515d1014600a8a688077005456a402f802a2b2a016c01518d9009e00a8d2c804b00545bb4021802a350a00bc01516ad003e10d810e801700b4004c4bb001a00060008145001202cc05c84c68013000c000c02d001e14fca6e87110e2a0c2c005872b027a00240008471062e05f429c81a88017003c29f94dd09fe143c1168539002e002c010800101ae00ea010c78f0351003e0168315001e005c0568372801f00b418a800f01ba0dca007c02f062a0c6418587150e22010401094dd1b6e005c2618055001e565caa78025004e547c02b85fb00a2160c1f881cb0156114a02bc0a306c204240b44055a9ba11c41f983ed08a603547428051027a05e418b40519dde1974744402f862a051401740178986006a007c1050cba196c8ae400b81fe018c0208017000e002c09d816102e2013c28f86ed023a003c2bf8236809f0f541eb81228083010400ac0ed0029007e062801f001901060208b36802f14c400b40418082044c3b080c28087045428584ab024a010c11780a107e60622026c05f00a6019ca01401980ea1062004c00900c601440ab801900b614da00cc05100960134a4b8018809b01340278050809b01440258539292e00241b0835f003200b406b821300990146028853901050146028954903890146038804ba6660d4401680088077020c00c806312c900be26184bb0e2a1c440358372804714bc00b401f861200ea00ec06f0006176c36882ca802f005c27f807b07c62a941288541095612d425b8097003a031c0df808e803b018c00bc01704a2007caa693a9059a00640ab801d00ae0194030835906ae003200ec251003e55349d48017059a055c00c802106b200bc016401784a2008ca8d401580b6005429c801d02d2030c04a8015013e0b5400e853902d601f4006938501d61cdc00b86d3022e537200bc0c3012a000c04f805700f2014c05b80bd034e01a401886e1000e005c0078160803b005429c805102de014400a801d0ea214e402b87270096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31598 : (runProg 6 (evenMask 217) (s31598,get4 s31598 0) p31598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [39] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h64 h78 h87 h94 h96 h103 h108 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31598 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R Z7076 u80 80),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),Z4600,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1957,Z5450,Z1957,Z1957⟩,⟨(R u117 Z2742 117),Z6206,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3833,Z7244,(R u1 Z181 1)⟩,⟨(R u121 Z1274 121),Z5090,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2178 108),(R Z5660 u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u57 Z2917 57),(R Z6453 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z440,(R (R Z4213 u23 23) u87 87),(R Z7453 u80 80),Z440⟩,⟨Z1422,(R (R (R Z5211 u23 23) u87 87) u103 103),Z1422,Z1422⟩,⟨Z2379,Z5767,Z2379,Z2379⟩,⟨Z3050,Z6725,Z3050,Z3050⟩⟩,⟨⟨(R u15 Z714 15),Z4398,(R Z7742 u94 94),(R u15 Z714 15)⟩,⟨Z1734,(R (R Z5307 u23 23) u87 87),Z1734,Z1734⟩,⟨Z2635,Z5931,Z2635,Z2635⟩,⟨Z3357,Z6929,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7145,(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),Z4648,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,Z5487,Z1984,Z1984⟩,⟨(R u53 Z2759 53),Z6270,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3875,Z7265,(R u78 Z256 78)⟩,⟨Z1317,Z5133,Z1317,Z1317⟩,⟨(R u108 Z2224 108),Z5683,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 Z2940 121),Z6524,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z535,(R (R Z4238 u23 23) u87 87),(R Z7476 u80 80),Z535⟩,⟨Z1450,(R (R Z5230 u23 23) u87 87),Z1450,Z1450⟩,⟨Z2415,Z5790,Z2415,Z2415⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6787 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4494,Z7821,(R u1 Z819 1)⟩,⟨Z1788,Z5339,Z1788,Z1788⟩,⟨Z2672,Z6022,Z2672,Z2672⟩,⟨Z3470,Z6955,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,Z7184,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1102,Z4716,Z1102,Z1102⟩,⟨(R u112 Z2073 112),Z5531,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2806,(R Z6334 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z335 4),Z3962,(R Z7304 u80 80),(R u4 Z335 4)⟩,⟨Z1359,Z5156,Z1359,Z1359⟩,⟨(R u108 Z2284 108),Z5705,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u57 Z2956 57),(R Z6558 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4280,(R Z7525 u94 94),(R u68 Z586 68)⟩,⟨Z1509,(R (R (R Z5263 u23 23) u87 87) u103 103),Z1509,Z1509⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z5825,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6865,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z895,(R Z4524 u103 103),Z895,Z895⟩,⟨(R u68 Z1851 68),Z5386,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2698,Z6078,Z2698,Z2698⟩,⟨Z3527,(R Z6995 u94 94),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R Z7205 u94 94),(R u68 Z162 68)⟩,⟨(R u96 Z1219 96),(R (R Z5067 u23 23) u87 87),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2141,Z5563,Z2141,Z2141⟩,⟨(R u64 Z2879 64),Z6394,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z384 u80 80),Z4180,(R Z7420 u80 80),(R Z384 u80 80)⟩,⟨Z1385,Z5186,Z1385,Z1385⟩,⟨Z2344,(R Z5740 u103 103),Z2344,Z2344⟩,⟨(R u57 Z3003 57),Z6630,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4348,Z7667,(R u78 Z687 78)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R Z5283 u23 23) u87 87),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2598,Z5858,Z2598,Z2598⟩,⟨(R u64 Z3266 64),Z6908,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z952,Z4566,Z952,Z952⟩,⟨(R u117 Z1907 117),Z5410,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z6142,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3582,Z7025,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z7087,(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z4620,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R Z5454 u103 103),Z1963,Z1963⟩,⟨(R u117 Z2747 117),Z6218,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3840,(R Z7249 u94 94),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),Z5101,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z5664,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z6472,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z464,(R (R Z4218 u23 23) u87 87),(R Z7458 u80 80),Z464⟩,⟨(R u96 Z1426 96),(R (R Z5216 u23 23) u87 87),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u112 Z2386 112),Z5777,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u64 Z3070 64),Z6741,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4409,(R Z7766 u94 94),(R u15 Z718 15)⟩,⟨Z1744,(R (R Z5311 u23 23) u87 87),Z1744,Z1744⟩,⟨Z2649,(R Z5970 u80 80),Z2649,Z2649⟩,⟨Z3375,(R Z6935 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z7156,(R u65 Z34 65)⟩,⟨Z1076,Z4681,Z1076,Z1076⟩,⟨Z2003,Z5501,Z2003,Z2003⟩,⟨(R u53 Z2763 53),(R Z6294 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z264,Z3879,Z7276,Z264⟩,⟨Z1330,Z5137,Z1330,Z1330⟩,⟨Z2241,Z5693,Z2241,Z2241⟩,⟨(R u121 Z2944 121),(R Z6538 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4244 u23 23) u87 87),(R Z7486 u80 80),(R Z544 u79 79)⟩,⟨Z1471,(R (R Z5234 u23 23) u87 87),Z1471,Z1471⟩,⟨(R u15 Z2419 15),Z5795,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6796 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4502,Z7840,(R u65 Z845 65)⟩,⟨(R Z1814 u103 103),Z5362,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2679,Z6038,Z2679,Z2679⟩,⟨Z3475,(R Z6961 u94 94),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,(R Z7189 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,Z4724,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5539 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2817 53),Z6350,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4128,(R Z7343 u94 94),(R u4 Z345 4)⟩,⟨Z1367,Z5163,Z1367,Z1367⟩,⟨Z2295,(R Z5714 u103 103),Z2295,Z2295⟩,⟨(R u121 Z2976 121),(R Z6564 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4301,Z7540,(R u15 Z615 15)⟩,⟨(R u15 Z1565 15),(R (R (R Z5267 u23 23) u87 87) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5830,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u64 Z3221 64),(R Z6886 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z908,(R Z4534 u103 103),Z908,Z908⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5391,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2704,Z6102,Z2704,Z2704⟩,⟨Z3546,Z7001,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3795,Z7216,(R u68 Z166 68)⟩,⟨Z1224,(R (R Z5072 u23 23) u87 87),Z1224,Z1224⟩,⟨(R Z2159 u44 44),Z5574,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2897,(R Z6410 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4190 u23 23) u87 87),(R Z7432 u80 80),(R u1 Z395 1)⟩,⟨Z1389,Z5191,Z1389,Z1389⟩,⟨Z2348,(R Z5747 u103 103),Z2348,Z2348⟩,⟨(R u57 Z3013 57),Z6658,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),Z4356,Z7685,(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5289 u23 23) u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z5862,Z2602,Z2602⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),Z6913,(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨Z967,Z4576,Z967,Z967⟩,⟨Z1924,Z5414,Z1924,Z1924⟩,⟨(R u53 Z2727 53),Z6162,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3587,Z7037,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z7112,(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),Z4634,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1970,Z5470,Z1970,Z1970⟩,⟨(R u117 Z2751 117),Z6226,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3859,(R Z7254 u94 94),(R u65 Z218 65)⟩,⟨Z1300,Z5107,Z1300,Z1300⟩,⟨Z2215,Z5670,Z2215,Z2215⟩,⟨(R u121 Z2932 121),(R Z6493 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4224 u23 23) u87 87),(R Z7464 u80 80),(R u78 Z473 78)⟩,⟨(R u96 Z1431 96),(R (R Z5220 u23 23) u87 87),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z5781,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨(R u108 Z3088 108),Z6758,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u15 Z722 15),Z4418,Z7797,(R u15 Z722 15)⟩,⟨Z1761,Z5325,Z1761,Z1761⟩,⟨Z2662,Z5986,Z2662,Z2662⟩,⟨Z3412,(R Z6939 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3713,(R Z7173 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,Z4690,Z1087,Z1087⟩,⟨Z2042,Z5507,Z2042,Z2042⟩,⟨(R u117 Z2783 117),(R (R Z6309 u80 80) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z277,Z3883,(R Z7295 u80 80),Z277⟩,⟨(R Z1337 u94 94),(R Z5144 u103 103),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2272 108),Z5697,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2948 57),(R Z6544 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4249 u23 23) u87 87),Z7499,(R u4 Z551 4)⟩,⟨Z1487,(R (R Z5254 u23 23) u87 87),Z1487,Z1487⟩,⟨(R u112 Z2430 112),Z5809,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u64 Z3171 64),Z6827,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z864,Z4509,Z864,Z864⟩,⟨Z1818,(R Z5372 u103 103),Z1818,Z1818⟩,⟨Z2684,Z6050,Z2684,Z2684⟩,⟨Z3491,Z6980,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R Z7193 u80 80),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),Z4731,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2115 121),Z5548,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u117 Z2834 117),(R Z6364 u94 94),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4142,Z7386,(R u4 Z352 4)⟩,⟨Z1372,Z5169,Z1372,Z1372⟩,⟨Z2318,(R Z5723 u103 103),Z2318,Z2318⟩,⟨(R u121 Z2980 121),Z6592,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4322,Z7553,(R u78 Z632 78)⟩,⟨(R u96 Z1580 96),(R (R Z5273 u23 23) u87 87),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5834,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3256,Z6895,Z3256,Z3256⟩⟩,⟨⟨Z915,(R Z4542 u103 103),Z915,Z915⟩,⟨(R u108 (R u68 Z1864 68) 108),Z5396,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨Z2709,Z6118,Z2709,Z2709⟩,⟨Z3564,Z7006,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3803,Z7229,(R u68 Z170 68)⟩,⟨Z1235,Z5078,Z1235,Z1235⟩,⟨(R u108 Z2163 108),Z5583,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2906 u128 128),Z6422,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4196 u23 23) u87 87),(R Z7442 u80 80),(R u65 Z421 65)⟩,⟨Z1393,(R (R Z5196 u23 23) u87 87),Z1393,Z1393⟩,⟨Z2365,(R Z5752 u103 103),Z2365,Z2365⟩,⟨(R u121 Z3027 121),Z6690,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4364,(R Z7695 u94 94),(R u15 Z706 15)⟩,⟨(R u65 Z1700 65),(R (R Z5299 u23 23) u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z5866,Z2608,Z2608⟩,⟨Z3321,Z6920,Z3321,Z3321⟩⟩,⟨⟨(R u4 Z973 4),Z4582,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1939,(R Z5420 u103 103),Z1939,Z1939⟩,⟨(R u53 Z2732 53),Z6184,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3594,Z7044,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3680,Z7126,(R u65 Z26 65)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨Z1974,Z5480,Z1974,Z1974⟩,⟨(R u53 Z2755 53),(R Z6253 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3866,Z7259,(R Z249 u14 14)⟩,⟨Z1311,Z5114,Z1311,Z1311⟩,⟨(R u108 Z2220 108),Z5676,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z2936 121),Z6506,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z490,(R (R Z4233 u23 23) u87 87),(R Z7470 u80 80),Z490⟩,⟨(R u96 Z1438 96),(R (R Z5225 u23 23) u87 87),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2401,Z5785,Z2401,Z2401⟩,⟨(R Z3100 u128 128),(R Z6780 u80 80),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4476,Z7806,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1765,Z5330,Z1765,Z1765⟩,⟨Z2667,Z6002,Z2667,Z2667⟩,⟨Z3418,(R Z6944 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3721,Z7179,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1097,Z4702,Z1097,Z1097⟩,⟨(R u112 Z2067 112),Z5526,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2787 117),(R Z6316 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3889,(R Z7299 u80 80),(R (R Z329 u79 79) u103 103)⟩,⟨Z1341,Z5148,Z1341,Z1341⟩,⟨(R u112 (R u108 Z2279 108) 112),Z5701,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨(R u57 Z2952 57),(R Z6553 u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4260,Z7518,(R u4 Z563 4)⟩,⟨(R Z1498 u94 94),(R (R (R Z5258 u23 23) u87 87) u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 (R u108 Z2481 108) 112),Z5814,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3183,Z6850,Z3183,Z3183⟩⟩,⟨⟨Z887,(R Z4516 u103 103),Z887,Z887⟩,⟨(R u4 Z1831 4),Z5379,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2692,(R Z6061 u94 94),Z2692,Z2692⟩,⟨Z3500,Z6986,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R Z7198 u80 80),(R u4 Z158 4)⟩,⟨(R Z1128 u94 94),(R (R Z5059 u23 23) u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z5556,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2865,Z6374,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z367 68),Z4168,(R Z7405 u80 80),(R u68 Z367 68)⟩,⟨Z1377,Z5182,Z1377,Z1377⟩,⟨Z2325,(R Z5730 u103 103),Z2325,Z2325⟩,⟨Z2999,Z6606,Z2999,Z2999⟩⟩,⟨⟨Z645,(R Z4328 u103 103),Z7628,Z645⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5277 u23 23) u87 87),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2576,Z5853,Z2576,Z2576⟩,⟨(R Z3260 u128 128),Z6904,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z940 u23 23),(R Z4552 u103 103),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 Z1885 53),Z5406,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2715,(R Z6130 u94 94),Z2715,Z2715⟩,⟨Z3574,Z7019,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,(R Z7238 u94 94),(R u68 Z174 68)⟩,⟨(R u121 Z1265 121),Z5084,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2173 108),(R Z5653 u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2910 u128 128),Z6436,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4208 u23 23) u87 87),(R (R Z7447 u80 80) u94 94),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),(R (R Z5206 u23 23) u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2375 112),Z5760,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u121 Z3037 121),Z6714,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4378 u103 103),Z7712,(R u15 Z710 15)⟩,⟨Z1720,(R (R Z5303 u23 23) u87 87),Z1720,Z1720⟩,⟨Z2613,Z5871,Z2613,Z2613⟩,⟨Z3351,Z6924,Z3351,Z3351⟩⟩,⟨⟨(R u4 Z982 4),Z4588,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1949,Z5429,Z1949,Z1949⟩,⟨(R u117 Z2738 117),(R Z6193 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3613,(R Z7053 u80 80),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7079 u80 80),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z4604,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1959,Z5451,Z1959,Z1959⟩,⟨(R u117 Z2743 117),Z6208,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3835,Z7245,(R u65 Z202 65)⟩,⟨(R u121 Z1276 121),(R Z5091 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2182,(R Z5661 u103 103),Z2182,Z2182⟩,⟨(R u57 Z2921 57),Z6462,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z456,(R (R Z4214 u23 23) u87 87),(R Z7454 u80 80),Z456⟩,⟨Z1423,(R (R Z5212 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u78 Z2381 78),Z5774,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3052,Z6727,Z3052,Z3052⟩⟩,⟨⟨(R u15 Z715 15),Z4400,(R Z7744 u94 94),(R u15 Z715 15)⟩,⟨Z1735,(R (R Z5308 u23 23) u87 87),Z1735,Z1735⟩,⟨Z2645,Z5954,Z2645,Z2645⟩,⟨Z3359,(R Z6932 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7146,(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z4676,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1985,Z5494,Z1985,Z1985⟩,⟨(R u53 Z2760 53),Z6282,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z258,Z3876,Z7266,Z258⟩,⟨Z1322,Z5134,Z1322,Z1322⟩,⟨(R u108 Z2225 108),Z5684,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 Z2941 121),Z6526,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4240 u23 23) u87 87),(R Z7477 u80 80),(R Z540 u79 79)⟩,⟨Z1455,(R (R Z5231 u23 23) u87 87),Z1455,Z1455⟩,⟨(R u15 Z2416 15),Z5792,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6789 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z833,Z4496,Z7827,Z833⟩,⟨Z1789,Z5355,Z1789,Z1789⟩,⟨Z2673,Z6030,Z2673,Z2673⟩,⟨Z3471,Z6956,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,Z7185,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,Z4718,Z1103,Z1103⟩,⟨(R u112 Z2076 112),(R Z5532 u103 103),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2807 53),(R Z6338 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4122 u23 23) u87 87),(R Z7305 u80 80),(R u4 Z339 4)⟩,⟨Z1363,Z5157,Z1363,Z1363⟩,⟨(R u112 (R u108 Z2285 108) 112),Z5706,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨(R u121 Z2973 121),(R Z6560 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),Z4290,(R Z7527 u94 94),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1518,(R (R (R Z5264 u23 23) u87 87) u103 103),Z1518,Z1518⟩,⟨Z2507,Z5827,Z2507,Z2507⟩,⟨(R Z3209 u94 94),Z6872,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z899,(R Z4529 u103 103),Z899,Z899⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5387,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2699,Z6090,Z2699,Z2699⟩,⟨Z3530,(R Z6997 u94 94),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,Z7206,(R u68 Z163 68)⟩,⟨Z1221,(R (R Z5069 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2153,Z5564,Z2153,Z2153⟩,⟨Z2882,Z6402,Z2882,Z2882⟩⟩,⟨⟨Z387,Z4182,(R Z7421 u80 80),Z387⟩,⟨Z1386,Z5188,Z1386,Z1386⟩,⟨Z2345,(R Z5742 u103 103),Z2345,Z2345⟩,⟨(R u57 Z3010 57),Z6638,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4350,Z7674,(R u78 Z696 78)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5284 u23 23) u87 87),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2599,Z5859,Z2599,Z2599⟩,⟨(R u64 Z3269 64),Z6909,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z958,Z4568,Z958,Z958⟩,⟨(R u117 Z1914 117),Z5411,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),Z6146,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3583,Z7031,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7089,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z4625,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R Z5458 u103 103),Z1966,Z1966⟩,⟨(R u117 Z2748 117),Z6221,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3841,(R Z7250 u94 94),(R u65 Z212 65)⟩,⟨Z1282,(R Z5104 u103 103),Z1282,Z1282⟩,⟨(R Z2210 u44 44),Z5667,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z2929 57),Z6478,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4220 u23 23) u87 87),(R Z7459 u80 80),(R Z465 u14 14)⟩,⟨(R u96 Z1427 96),(R (R Z5217 u23 23) u87 87),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z5778,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨(R Z3076 u44 44),(R Z6749 u80 80),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u15 Z719 15),Z4410,Z7770,(R u15 Z719 15)⟩,⟨Z1746,(R (R Z5312 u23 23) u87 87),Z1746,Z1746⟩,⟨Z2658,Z5974,Z2658,Z2658⟩,⟨Z3376,(R (R Z6936 u80 80) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z7161,Z35⟩,⟨Z1081,Z4684,Z1081,Z1081⟩,⟨Z2030,Z5502,Z2030,Z2030⟩,⟨(R u117 Z2780 117),(R Z6298 u80 80),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3880,Z7281,(R u78 Z268 78)⟩,⟨Z1334,(R Z5138 u103 103),Z1334,Z1334⟩,⟨(R u112 (R u108 Z2269 108) 112),Z5694,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u121 Z2945 121),(R Z6540 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4245 u23 23) u87 87),(R Z7491 u94 94),(R Z545 u79 79)⟩,⟨Z1472,(R (R Z5248 u23 23) u87 87),Z1472,Z1472⟩,⟨(R u15 Z2420 15),Z5805,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6798,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4504,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,(R Z5369 u103 103),Z1815,Z1815⟩,⟨Z2680,Z6040,Z2680,Z2680⟩,⟨Z3477,Z6969,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3743,(R Z7190 u80 80),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,Z4726,Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R Z5540 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2818 53),Z6358,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4132,(R Z7359 u94 94),(R u4 Z346 4)⟩,⟨Z1368,Z5164,Z1368,Z1368⟩,⟨Z2299,(R Z5715 u103 103),Z2299,Z2299⟩,⟨(R u121 Z2977 121),Z6570,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z618,Z4304,Z7542,Z618⟩,⟨Z1566,(R (R Z5268 u23 23) u87 87),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5831,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3228,Z6890,Z3228,Z3228⟩⟩,⟨⟨Z911,(R Z4536 u103 103),Z911,Z911⟩,⟨(R u68 Z1860 68),Z5392,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2705,Z6106,Z2705,Z2705⟩,⟨Z3548,Z7002,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3799,(R Z7217 u94 94),(R u68 Z167 68)⟩,⟨(R u96 Z1226 96),Z5073,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2160 u44 44),Z5575,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2898,(R Z6412 u94 94),Z2898,Z2898⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4192 u23 23) u87 87),(R (R Z7434 u80 80) u94 94),(R u1 Z396 1)⟩,⟨Z1390,Z5192,Z1390,Z1390⟩,⟨Z2353,(R Z5748 u103 103),Z2353,Z2353⟩,⟨(R u57 Z3014 57),Z6662,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),Z4358,(R Z7691 u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5290 u23 23) u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z5863,Z2605,Z2605⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z6914,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R Z968 u87 87),Z4577,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1929,Z5415,Z1929,Z1929⟩,⟨(R u53 Z2728 53),Z6170,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3589,(R Z7038 u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,Z7116,(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),Z4636,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1971,Z5471,Z1971,Z1971⟩,⟨(R u117 Z2752 117),(R Z6234 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3860,(R Z7255 u94 94),(R u65 Z219 65)⟩,⟨Z1302,Z5111,Z1302,Z1302⟩,⟨(R u108 Z2216 108),Z5671,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z2933 121),(R Z6494 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4229 u23 23) u87 87),(R Z7465 u80 80),(R u78 Z478 78)⟩,⟨(R u96 Z1432 96),(R (R Z5221 u23 23) u87 87),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2391,Z5782,Z2391,Z2391⟩,⟨(R u108 Z3092 108),Z6760,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4470 u103 103),Z7799,(R u15 Z723 15)⟩,⟨Z1762,Z5326,Z1762,Z1762⟩,⟨Z2663,(R Z5989 u94 94),Z2663,Z2663⟩,⟨Z3413,(R Z6940 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3716,Z7176,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z4692,Z1088,Z1088⟩,⟨(R Z2052 u48 48),Z5508,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2784 117),(R (R Z6310 u80 80) u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,Z3884,(R Z7296 u80 80),Z281⟩,⟨Z1338,(R Z5145 u103 103),Z1338,Z1338⟩,⟨(R u112 (R u108 Z2273 108) 112),Z5698,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨(R u57 Z2949 57),(R Z6545 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4250 u23 23) u87 87),(R Z7502 u94 94),(R u4 Z554 4)⟩,⟨(R Z1495 u94 94),(R (R Z5255 u23 23) u87 87),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u112 Z2433 112),Z5810,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u64 Z3172 64),Z6831,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z879,Z4510,Z879,Z879⟩,⟨(R u4 Z1822 4),Z5373,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2689,Z6052,Z2689,Z2689⟩,⟨Z3493,(R Z6982 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3763,(R Z7194 u80 80),(R u4 Z155 4)⟩,⟨Z1125,Z4732,Z1125,Z1125⟩,⟨(R u121 Z2117 121),Z5549,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2843 117),Z6366,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4146 u103 103),Z7395,(R u4 Z353 4)⟩,⟨Z1373,Z5170,Z1373,Z1373⟩,⟨Z2319,(R Z5724 u103 103),Z2319,Z2319⟩,⟨(R u121 Z2981 121),Z6594,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4324,Z7562,(R u78 Z633 78)⟩,⟨(R u96 Z1583 96),(R (R Z5274 u23 23) u87 87),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5835,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3257,Z6897,Z3257,Z3257⟩⟩,⟨⟨Z916,(R Z4544 u103 103),Z916,Z916⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨Z2710,Z6122,Z2710,Z2710⟩,⟨Z3566,Z7007,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,Z7232,(R u68 Z171 68)⟩,⟨(R u57 Z1239 57),Z5079,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2164 108),Z5584,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2907 u128 128),Z6424,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4198 u23 23) u87 87),(R (R Z7444 u80 80) u94 94),(R u65 Z422 65)⟩,⟨Z1394,(R (R Z5199 u23 23) u87 87),Z1394,Z1394⟩,⟨(R (R Z2370 u14 14) u48 48),Z5757,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R u121 Z3028 121),Z6694,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4366,Z7705,(R u15 Z707 15)⟩,⟨(R u65 Z1703 65),(R (R Z5300 u23 23) u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2609,Z5867,Z2609,Z2609⟩,⟨Z3331,Z6921,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z976 4),Z4584,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1942,Z5425,Z1942,Z1942⟩,⟨(R u53 Z2735 53),Z6186,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3595,Z7047,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R Z7131 u94 94),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),Z4642,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,Z5484,Z1975,Z1975⟩,⟨(R u53 Z2756 53),Z6260,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3868,Z7261,(R Z250 u14 14)⟩,⟨Z1312,(R Z5127 u103 103),Z1312,Z1312⟩,⟨(R u108 Z2221 108),Z5677,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z2937 121),Z6508,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z493,(R (R Z4234 u23 23) u87 87),(R Z7471 u80 80),Z493⟩,⟨(R u96 Z1439 96),(R (R Z5226 u23 23) u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2412,Z5786,Z2412,Z2412⟩,⟨Z3105,(R (R Z6783 u80 80) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z811,Z4482,Z7812,Z811⟩,⟨Z1773,Z5332,Z1773,Z1773⟩,⟨Z2668,Z6006,Z2668,Z2668⟩,⟨Z3420,Z6948,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3722,Z7180,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨(R u112 Z2070 112),Z5528,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2788 117),(R Z6318 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z3890,(R Z7300 u80 80),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1348,Z5153,Z1348,Z1348⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5702,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u57 Z2953 57),(R Z6554 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4269 u103 103),Z7520,(R u68 Z574 68)⟩,⟨Z1499,(R (R (R Z5259 u23 23) u87 87) u103 103),Z1499,Z1499⟩,⟨(R u112 Z2482 112),Z5815,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R Z3205 u128 128),Z6856,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z888,(R Z4518 u103 103),Z888,Z888⟩,⟨(R u4 Z1834 4),Z5380,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,(R Z6064 u94 94),Z2693,Z2693⟩,⟨Z3501,Z6989,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3780,(R Z7199 u80 80),(R u68 Z159 68)⟩,⟨Z1182,(R (R (R Z5062 u23 23) u87 87) u103 103),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5557,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2876 64),Z6378,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4172,(R Z7408 u80 80),(R u68 Z372 68)⟩,⟨Z1379,Z5183,Z1379,Z1379⟩,⟨Z2334,(R Z5731 u103 103),Z2334,Z2334⟩,⟨(R u57 Z3000 57),Z6614,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4330,(R Z7648 u94 94),(R Z651 u79 79)⟩,⟨(R u96 Z1637 96),(R (R Z5280 u23 23) u87 87),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2581,Z5854,Z2581,Z2581⟩,⟨(R Z3261 u128 128),Z6905,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z941,Z4558,Z941,Z941⟩,⟨(R u53 Z1891 53),Z5407,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2716,Z6134,Z2716,Z2716⟩,⟨Z3575,Z7020,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z175,Z3826,Z7239,Z175⟩,⟨(R u121 Z1268 121),Z5085,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2175 108),(R Z5655 u103 103),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2911 u128 128),Z6440,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4209 u23 23) u87 87) u103 103),(R (R Z7449 u80 80) u94 94),(R u65 Z430 65)⟩,⟨(R Z1419 u32 32),(R (R Z5207 u23 23) u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u112 Z2376 112),Z5764,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u121 Z3038 121),(R Z6716 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4380 u103 103),Z7719,(R u15 Z711 15)⟩,⟨Z1724,(R (R Z5304 u23 23) u87 87),Z1724,Z1724⟩,⟨Z2622,Z5872,Z2622,Z2622⟩,⟨Z3352,Z6925,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z984 4),Z4592,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1950,Z5430,Z1950,Z1950⟩,⟨(R u117 Z2739 117),(R Z6194 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3620,(R Z7068 u80 80),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7080 u80 80),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),Z4608,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1961,Z5452,Z1961,Z1961⟩,⟨(R u117 Z2744 117),Z6210,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3837,Z7246,(R u65 Z206 65)⟩,⟨(R u121 Z1277 121),Z5099,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R Z5662 u103 103),Z2187,Z2187⟩,⟨(R u57 Z2926 57),Z6466,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4216 u23 23) u87 87),(R Z7455 u80 80),(R Z461 u14 14)⟩,⟨Z1424,(R (R Z5213 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u78 Z2383 78),Z5775,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u64 Z3057 64),Z6728,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4404,(R Z7756 u94 94),(R u15 Z716 15)⟩,⟨Z1736,(R (R Z5309 u23 23) u87 87),Z1736,Z1736⟩,⟨Z2646,Z5958,Z2646,Z2646⟩,⟨Z3372,(R Z6933 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,Z7150,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),Z4677,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z5496,Z1995,Z1995⟩,⟨(R u53 Z2761 53),Z6284,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3877,Z7269,(R u78 Z262 78)⟩,⟨Z1328,Z5135,Z1328,Z1328⟩,⟨Z2228,Z5685,Z2228,Z2228⟩,⟨(R u121 Z2942 121),(R Z6533 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4241 u23 23) u87 87),(R Z7483 u80 80),(R Z541 u79 79)⟩,⟨Z1469,(R (R Z5232 u23 23) u87 87),Z1469,Z1469⟩,⟨(R u15 Z2417 15),Z5793,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6790 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4500,Z7828,(R u65 Z840 65)⟩,⟨Z1791,Z5359,Z1791,Z1791⟩,⟨Z2677,Z6034,Z2677,Z2677⟩,⟨Z3472,Z6957,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,Z7186,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,Z4719,Z1105,Z1105⟩,⟨(R Z2079 u103 103),(R Z5534 u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2808 53),(R Z6340 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4124 u23 23) u87 87),Z7337,(R u4 Z340 4)⟩,⟨Z1364,Z5160,Z1364,Z1364⟩,⟨(R u112 (R u108 Z2287 108) 112),Z5707,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u121 Z2974 121),(R Z6561 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z4292,(R Z7529 u94 94),(R u108 (R u68 Z592 68) 108)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5265 u23 23) u87 87) u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5828,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3211,Z6884,Z3211,Z3211⟩⟩,⟨⟨Z901,(R Z4530 u103 103),Z901,Z901⟩,⟨(R u68 Z1854 68),Z5388,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6092,Z2701,Z2701⟩,⟨Z3531,(R Z6998 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,Z7209,(R u68 Z164 68)⟩,⟨(R u96 Z1222 96),(R (R Z5070 u23 23) u87 87),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2154,Z5565,Z2154,Z2154⟩,⟨Z2892,Z6406,Z2892,Z2892⟩⟩,⟨⟨(R u1 Z389 1),Z4186,(R Z7428 u80 80),(R u1 Z389 1)⟩,⟨Z1387,Z5189,Z1387,Z1387⟩,⟨Z2346,(R Z5745 u103 103),Z2346,Z2346⟩,⟨(R u57 Z3011 57),Z6640,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),Z4352,Z7675,(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z5287 u23 23) u87 87),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2600,Z5860,Z2600,Z2600⟩,⟨(R u64 Z3275 64),Z6910,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z964 u87 87),Z4570,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1917 117),Z5412,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),Z6154,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3585,Z7032,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7091,(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z4626,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,(R Z5461 u103 103),Z1968,Z1968⟩,⟨(R u117 Z2749 117),Z6222,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3854,(R Z7251 u94 94),(R u65 Z213 65)⟩,⟨Z1288,Z5105,Z1288,Z1288⟩,⟨(R Z2212 u44 44),Z5668,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z2930 121),Z6482,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4221 u23 23) u87 87),(R Z7461 u80 80),(R Z466 u14 14)⟩,⟨Z1429,(R (R Z5218 u23 23) u87 87),Z1429,Z1429⟩,⟨(R u112 Z2388 112),Z5779,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u108 Z3086 108),Z6753,(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u15 Z720 15),Z4414,Z7783,(R u15 Z720 15)⟩,⟨Z1755,Z5313,Z1755,Z1755⟩,⟨Z2660,Z5978,Z2660,Z2660⟩,⟨Z3380,(R Z6937 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3710,Z7168,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,Z4686,Z1082,Z1082⟩,⟨Z2033,Z5504,Z2033,Z2033⟩,⟨(R u117 Z2781 117),(R Z6302 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3881,Z7287,(R u78 Z269 78)⟩,⟨(R Z1335 u94 94),(R Z5139 u103 103),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u108 Z2270 108),Z5695,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2946,(R Z6541 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z546,(R (R Z4246 u23 23) u87 87),Z7492,Z546⟩,⟨Z1473,(R (R Z5249 u23 23) u87 87),Z1473,Z1473⟩,⟨(R u15 Z2421 15),Z5806,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3158,Z6816,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z854 65),Z4506,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u103 103),(R Z5370 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2681,(R Z6042 u80 80),Z2681,Z2681⟩,⟨Z3488,Z6976,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3745,(R Z7191 u80 80),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1118,Z4728,Z1118,Z1118⟩,⟨(R u57 Z2093 57),(R Z5541 u103 103),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2820 53),(R Z6361 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4134,Z7367,(R u4 Z347 4)⟩,⟨Z1369,Z5166,Z1369,Z1369⟩,⟨Z2302,(R Z5721 u103 103),Z2302,Z2302⟩,⟨(R u121 Z2978 121),Z6576,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z619,Z4310,Z7544,Z619⟩,⟨(R u15 Z1569 15),(R (R Z5269 u23 23) u87 87),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5832,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3237,(R Z6891 u94 94),Z3237,Z3237⟩⟩,⟨⟨Z913,(R Z4538 u103 103),Z913,Z913⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5393,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2706,(R Z6110 u80 80),Z2706,Z2706⟩,⟨Z3550,Z7003,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3800,Z7221,(R u68 Z168 68)⟩,⟨(R u96 Z1228 96),Z5074,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2161,Z5576,Z2161,Z2161⟩,⟨Z2901,Z6416,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4193 u23 23) u87 87),(R Z7435 u80 80),(R u65 Z415 65)⟩,⟨Z1391,(R (R Z5193 u23 23) u87 87),Z1391,Z1391⟩,⟨Z2354,(R Z5749 u103 103),Z2354,Z2354⟩,⟨(R u57 Z3015 57),Z6666,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4360,(R Z7693 u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z5291 u23 23) u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2606,Z5864,Z2606,Z2606⟩,⟨Z3317,Z6915,Z3317,Z3317⟩⟩,⟨⟨(R Z969 u87 87),Z4578,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1935,Z5416,Z1935,Z1935⟩,⟨(R u53 Z2729 53),(R Z6174 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3591,Z7042,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,Z7122,(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),Z4637,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1972,Z5472,Z1972,Z1972⟩,⟨Z2753,(R Z6236 u80 80),Z2753,Z2753⟩⟩,⟨⟨Z225,Z3861,Z7257,Z225⟩,⟨Z1305,Z5112,Z1305,Z1305⟩,⟨(R u108 Z2217 108),Z5672,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z2934 121),(R Z6496 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4230 u23 23) u87 87),(R Z7466 u80 80),(R u78 Z479 78)⟩,⟨(R u96 Z1433 96),(R (R Z5223 u23 23) u87 87),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u78 Z2393 78),Z5783,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u108 Z3094 108),Z6761,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u15 Z724 15),(R Z4472 u103 103),Z7801,(R u15 Z724 15)⟩,⟨Z1763,Z5328,Z1763,Z1763⟩,⟨Z2665,Z5998,Z2665,Z2665⟩,⟨Z3415,(R Z6942 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3718,Z7177,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,Z4696,Z1090,Z1090⟩,⟨(R Z2055 u48 48),(R Z5521 u103 103),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2785 117),(R (R Z6312 u80 80) u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z304 u23 23),Z3885,(R (R Z7297 u80 80) u94 94),(R Z304 u23 23)⟩,⟨(R Z1339 u94 94),(R Z5146 u103 103),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5699,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u57 Z2950 57),(R Z6546 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4252 u23 23) u87 87),(R Z7512 u94 94),(R u4 Z557 4)⟩,⟨(R Z1496 u94 94),(R (R Z5256 u23 23) u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2439,Z5812,Z2439,Z2439⟩,⟨(R u64 Z3173 64),Z6832,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z882,Z4511,Z882,Z882⟩,⟨(R u4 Z1825 4),Z5376,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2690,Z6054,Z2690,Z2690⟩,⟨Z3495,Z6983,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,(R Z7195 u80 80),(R u4 Z156 4)⟩,⟨(R Z1126 u94 94),(R (R Z5057 u23 23) u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),Z5550,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2859,Z6370,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),Z4150,(R Z7400 u80 80),(R u68 Z361 68)⟩,⟨Z1374,Z5171,Z1374,Z1374⟩,⟨Z2320,(R Z5728 u103 103),Z2320,Z2320⟩,⟨(R u121 Z2982 121),Z6596,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4325 u103 103),(R Z7595 u94 94),(R u78 Z634 78)⟩,⟨(R u96 Z1586 96),(R (R Z5275 u23 23) u87 87),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2560,Z5836,Z2560,Z2560⟩,⟨(R Z3258 u128 128),Z6901,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z917,(R Z4546 u103 103),Z917,Z917⟩,⟨(R u53 Z1874 53),Z5404,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2713,Z6126,Z2713,Z2713⟩,⟨Z3568,Z7009,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3808,Z7235,(R u68 Z172 68)⟩,⟨(R u57 Z1242 57),Z5080,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2166 108),Z5585,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2908,Z6426,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4200 u23 23) u87 87),(R (R Z7445 u80 80) u94 94),(R u65 Z424 65)⟩,⟨Z1398,(R (R Z5204 u23 23) u87 87),Z1398,Z1398⟩,⟨(R (R Z2372 u14 14) u48 48),Z5758,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R u121 Z3029 121),Z6702,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4368,Z7706,(R u15 Z708 15)⟩,⟨Z1706,(R (R Z5301 u23 23) u87 87),Z1706,Z1706⟩,⟨Z2610,Z5868,Z2610,Z2610⟩,⟨Z3337,(R Z6922 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z978 4),Z4586,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1945,Z5426,Z1945,Z1945⟩,⟨(R u53 Z2736 53),Z6189,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3596,Z7050,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7133 u94 94),(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),Z4644,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,Z5485,Z1976,Z1976⟩,⟨(R u53 Z2757 53),Z6262,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z251,Z3873,Z7262,Z251⟩,⟨Z1313,Z5129,Z1313,Z1313⟩,⟨(R u108 Z2222 108),Z5678,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z2938 121),Z6510,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4236 u23 23) u87 87),(R Z7472 u80 80),(R u15 Z512 15)⟩,⟨Z1444,(R (R Z5227 u23 23) u87 87),Z1444,Z1444⟩,⟨Z2413,Z5787,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6785 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4484,Z7813,(R u1 Z814 1)⟩,⟨Z1782,Z5336,Z1782,Z1782⟩,⟨Z2669,Z6014,Z2669,Z2669⟩,⟨Z3422,(R Z6949 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z7181,Z88⟩,⟨Z1100,Z4706,Z1100,Z1100⟩,⟨(R u112 Z2071 112),Z5529,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2789 117),(R Z6322 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z3891,(R Z7301 u80 80),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1349,Z5154,Z1349,Z1349⟩,⟨(R u112 (R u108 Z2281 108) 112),Z5703,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u57 Z2954 57),(R Z6556 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4272 u103 103),(R Z7522 u94 94),(R u68 Z580 68)⟩,⟨Z1505,(R (R (R Z5260 u23 23) u87 87) u103 103),Z1505,Z1505⟩,⟨(R u112 (R u108 Z2485 108) 112),Z5816,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6861,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z890,(R Z4520 u103 103),Z890,Z890⟩,⟨(R u4 Z1837 4),Z5381,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2694,Z6070,Z2694,Z2694⟩,⟨Z3505,Z6990,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,(R Z7200 u80 80),(R u68 Z160 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5064 u23 23) u87 87),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2131,Z5558,Z2131,Z2131⟩,⟨(R u64 Z2877 64),Z6386,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4177,(R Z7412 u80 80),(R u68 Z373 68)⟩,⟨Z1381,Z5184,Z1381,Z1381⟩,⟨Z2336,(R Z5738 u103 103),Z2336,Z2336⟩,⟨(R u57 Z3001 57),Z6618,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4338,Z7661,(R u78 Z683 78)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5281 u23 23) u87 87),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2582,Z5855,Z2582,Z2582⟩,⟨Z3263,Z6906,Z3263,Z3263⟩⟩,⟨⟨(R Z942 u23 23),Z4560,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u117 Z1903 117),Z5408,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2717,Z6138,Z2717,Z2717⟩,⟨Z3578,Z7023,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3827,Z7240,(R u1 Z176 1)⟩,⟨(R u121 Z1270 121),Z5087,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2176 108),(R Z5658 u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u57 Z2914 57),Z6442,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4210 u23 23) u87 87) u103 103),(R (R Z7450 u80 80) u94 94),(R u65 Z431 65)⟩,⟨(R Z1420 u32 32),(R (R Z5208 u23 23) u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u112 Z2377 112),Z5765,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u121 Z3040 121),(R Z6721 u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 Z712 15),Z4382,(R Z7735 u94 94),(R u15 Z712 15)⟩,⟨Z1726,(R (R Z5305 u23 23) u87 87),Z1726,Z1726⟩,⟨Z2623,(R Z5914 u94 94),Z2623,Z2623⟩,⟨Z3353,Z6926,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z986 4),Z4597,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,(R Z5443 u103 103),Z1951,Z1951⟩,⟨(R u117 Z2740 117),(R Z6196 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3632,(R Z7071 u80 80),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z7085 u94 94),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z4616,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,Z5453,Z1962,Z1962⟩,⟨(R u117 Z2745 117),Z6217,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3839,(R Z7248 u94 94),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),Z5100,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5663,Z2189,Z2189⟩,⟨(R u57 Z2927 57),Z6470,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4217 u23 23) u87 87),(R Z7457 u80 80),(R Z462 u14 14)⟩,⟨(R u96 Z1425 96),(R (R Z5214 u23 23) u87 87),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u78 Z2384 78),Z5776,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3061,Z6740,Z3061,Z3061⟩⟩,⟨⟨(R u15 Z717 15),Z4406,(R Z7757 u94 94),(R u15 Z717 15)⟩,⟨Z1743,(R (R Z5310 u23 23) u87 87),Z1743,Z1743⟩,⟨Z2647,Z5962,Z2647,Z2647⟩,⟨Z3373,(R Z6934 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z7152,(R u65 Z33 65)⟩,⟨(R Z1070 u87 87),Z4680,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1998,Z5498,Z1998,Z1998⟩,⟨(R u53 Z2762 53),Z6286,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3878,Z7275,(R u78 Z263 78)⟩,⟨Z1329,Z5136,Z1329,Z1329⟩,⟨Z2233,Z5686,Z2233,Z2233⟩,⟨(R u121 Z2943 121),(R Z6537 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z543,(R (R Z4242 u23 23) u87 87),(R Z7484 u80 80),Z543⟩,⟨Z1470,(R (R Z5233 u23 23) u87 87),Z1470,Z1470⟩,⟨Z2418,Z5794,Z2418,Z2418⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6791 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4501,Z7838,(R u65 Z843 65)⟩,⟨(R Z1813 u103 103),Z5360,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2678,Z6036,Z2678,Z2678⟩,⟨Z3473,Z6960,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,(R Z7188 u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1108,Z4720,Z1108,Z1108⟩,⟨Z2083,(R Z5538 u103 103),Z2083,Z2083⟩,⟨(R u53 Z2809 53),(R Z6342 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4126,Z7341,(R u4 Z341 4)⟩,⟨Z1366,Z5162,Z1366,Z1366⟩,⟨(R u108 Z2292 108),(R Z5713 u103 103),(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨(R u121 Z2975 121),(R Z6562 u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z599,Z4296,Z7533,Z599⟩,⟨Z1553,(R (R (R Z5266 u23 23) u87 87) u103 103),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5829,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u64 Z3220 64),Z6885,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z905,(R Z4532 u103 103),Z905,Z905⟩,⟨(R u68 Z1857 68),Z5389,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2703,Z6094,Z2703,Z2703⟩,⟨Z3534,(R Z6999 u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3791,Z7212,(R u68 Z165 68)⟩,⟨(R u96 Z1223 96),(R (R Z5071 u23 23) u87 87),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2157 u44 44),Z5573,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2895,(R Z6409 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z392 1),Z4188,(R Z7431 u80 80),(R u1 Z392 1)⟩,⟨Z1388,Z5190,Z1388,Z1388⟩,⟨Z2347,(R Z5746 u103 103),Z2347,Z2347⟩,⟨(R u57 Z3012 57),Z6646,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4354,Z7683,(R (R u78 Z700 78) u80 80)⟩,⟨(R u1 Z1663 1),(R (R Z5288 u23 23) u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,Z5861,Z2601,Z2601⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),Z6911,(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨(R Z966 u87 87),Z4573,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1919 u103 103),Z5413,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2726 53),Z6158,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3586,Z7034,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,Z7105,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z4628,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1969,(R Z5462 u103 103),Z1969,Z1969⟩,⟨(R u117 Z2750 117),Z6224,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3858,(R Z7253 u94 94),(R u65 Z214 65)⟩,⟨Z1299,Z5106,Z1299,Z1299⟩,⟨(R Z2214 u44 44),Z5669,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z2931 121),Z6486,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4222 u23 23) u87 87),(R Z7462 u80 80),(R u78 Z472 78)⟩,⟨Z1430,(R (R Z5219 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5780,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3087,(R Z6754 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z721 15),Z4416,Z7785,(R u15 Z721 15)⟩,⟨Z1760,Z5315,Z1760,Z1760⟩,⟨Z2661,Z5982,Z2661,Z2661⟩,⟨Z3382,(R Z6938 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3712,Z7170,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1084,Z4688,Z1084,Z1084⟩,⟨Z2040,Z5505,Z2040,Z2040⟩,⟨(R u117 Z2782 117),(R Z6306 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3882,Z7290,(R u78 Z274 78)⟩,⟨(R Z1336 u94 94),(R Z5140 u103 103),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 Z2271 108),Z5696,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2947 57),(R Z6542 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4248 u23 23) u87 87),Z7495,(R u4 Z548 4)⟩,⟨Z1485,(R (R Z5250 u23 23) u87 87),Z1485,Z1485⟩,⟨(R u112 Z2428 112),Z5807,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u64 Z3170 64),Z6823,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z859,Z4508,Z859,Z859⟩,⟨(R Z1817 u103 103),(R Z5371 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2683,Z6046,Z2683,Z2683⟩,⟨Z3489,Z6979,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3749,(R (R Z7192 u80 80) u94 94),(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),Z4730,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),Z5547,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2833 117),(R Z6362 u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4136,Z7380,(R u4 Z351 4)⟩,⟨Z1370,Z5168,Z1370,Z1370⟩,⟨Z2316,(R Z5722 u103 103),Z2316,Z2316⟩,⟨(R u121 Z2979 121),Z6585,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4312,Z7546,(R u78 Z631 78)⟩,⟨(R u15 Z1572 15),(R (R Z5271 u23 23) u87 87),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5833,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3254,Z6892,Z3254,Z3254⟩⟩,⟨⟨Z914,(R Z4540 u103 103),Z914,Z914⟩,⟨(R u68 Z1863 68),Z5395,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2707,Z6114,Z2707,Z2707⟩,⟨Z3563,Z7005,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3801,(R Z7228 u94 94),(R u68 Z169 68)⟩,⟨(R Z1231 u87 87),(R Z5077 u103 103),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2162 u44 44),Z5582,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2904,Z6418,Z2904,Z2904⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4194 u23 23) u87 87),(R Z7441 u80 80),(R u65 Z418 65)⟩,⟨Z1392,(R (R Z5194 u23 23) u87 87),Z1392,Z1392⟩,⟨Z2356,(R Z5751 u103 103),Z2356,Z2356⟩,⟨(R u121 Z3026 121),Z6668,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),Z4362,(R Z7694 u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5298 u23 23) u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z5865,Z2607,Z2607⟩,⟨Z3319,(R Z6917 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z970,Z4580,Z970,Z970⟩,⟨Z1937,Z5417,Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z6178,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3593,(R Z7043 u94 94),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,Z7124,(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),Z4638,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1973,Z5479,Z1973,Z1973⟩,⟨(R u53 Z2754 53),Z6246,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z228,Z3862,Z7258,Z228⟩,⟨Z1310,Z5113,Z1310,Z1310⟩,⟨(R u108 Z2219 108),Z5675,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z2935 121),Z6502,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4232 u23 23) u87 87),(R Z7468 u80 80),(R u78 Z485 78)⟩,⟨Z1435,(R (R (R Z5224 u23 23) u87 87) u103 103),Z1435,Z1435⟩,⟨(R u78 Z2394 78),Z5784,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u108 Z3098 108),Z6762,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u15 Z725 15),Z4474,Z7804,(R u15 Z725 15)⟩,⟨Z1764,(R Z5329 u103 103),Z1764,Z1764⟩,⟨Z2666,Z6000,Z2666,Z2666⟩,⟨Z3417,(R Z6943 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,(R Z7178 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,Z4700,Z1093,Z1093⟩,⟨(R Z2056 u48 48),Z5524,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2786 117),(R Z6314 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3886,(R Z7298 u80 80),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1340 u94 94),(R Z5147 u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5700,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u57 Z2951 57),(R Z6548 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4256,Z7516,(R u4 Z560 4)⟩,⟨(R Z1497 u94 94),(R (R Z5257 u23 23) u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5813,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u64 Z3174 64),Z6833,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z885,(R Z4514 u103 103),Z885,Z885⟩,⟨(R u4 Z1828 4),Z5378,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2691,Z6058,Z2691,Z2691⟩,⟨Z3498,Z6985,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3776,(R Z7196 u80 80),(R u4 Z157 4)⟩,⟨(R Z1127 u94 94),(R (R Z5058 u23 23) u87 87),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2121 121),Z5555,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2864 64),Z6372,(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4166,(R (R Z7401 u80 80) u94 94),(R u68 Z366 68)⟩,⟨Z1375,Z5179,Z1375,Z1375⟩,⟨Z2321,(R Z5729 u103 103),Z2321,Z2321⟩,⟨Z2998,Z6602,Z2998,Z2998⟩⟩,⟨⟨(R u78 Z635 78),(R Z4326 u103 103),Z7621,(R u78 Z635 78)⟩,⟨Z1592,(R (R Z5276 u23 23) u87 87),Z1592,Z1592⟩,⟨Z2573,Z5837,Z2573,Z2573⟩,⟨(R Z3259 u128 128),(R Z6902 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z938 u23 23),(R Z4548 u103 103),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1879 53),Z5405,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2714,(R Z6129 u94 94),Z2714,Z2714⟩,⟨Z3570,Z7013,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3809,Z7236,(R u68 Z173 68)⟩,⟨(R u57 Z1248 57),Z5082,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z5586,Z2171,Z2171⟩,⟨(R Z2909 u128 128),Z6434,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4206 u23 23) u87 87),(R (R Z7446 u80 80) u94 94),(R u65 Z427 65)⟩,⟨Z1403,(R (R Z5205 u23 23) u87 87),Z1403,Z1403⟩,⟨(R (R Z2374 u14 14) u48 48),Z5759,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨(R u121 Z3036 121),Z6704,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z709 15),Z4374,Z7708,(R u15 Z709 15)⟩,⟨Z1712,(R (R Z5302 u23 23) u87 87),Z1712,Z1712⟩,⟨Z2611,Z5869,Z2611,Z2611⟩,⟨Z3341,Z6923,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z980 4),Z4587,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1948,Z5428,Z1948,Z1948⟩,⟨(R u117 Z2737 117),Z6190,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3599,Z7051,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3686,(R Z7135 u94 94),(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),Z4646,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1982,Z5486,Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z6266,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3874,Z7263,(R Z254 u14 14)⟩,⟨Z1316,Z5130,Z1316,Z1316⟩,⟨(R u108 Z2223 108),Z5681,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z2939 121),Z6518,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z517,(R (R Z4237 u23 23) u87 87),(R Z7475 u80 80),Z517⟩,⟨Z1447,(R (R Z5229 u23 23) u87 87),Z1447,Z1447⟩,⟨(R u15 Z2414 15),Z5788,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6786 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4492,Z7819,(R u1 Z817 1)⟩,⟨Z1787,Z5337,Z1787,Z1787⟩,⟨Z2671,Z6018,Z2671,Z2671⟩,⟨Z3424,Z6953,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,Z7182,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,Z4708,Z1101,Z1101⟩,⟨Z2072,Z5530,Z2072,Z2072⟩,⟨Z2805,(R Z6326 u80 80),Z2805,Z2805⟩⟩,⟨⟨Z334,Z3892,(R Z7303 u80 80),Z334⟩,⟨Z1358,Z5155,Z1358,Z1358⟩,⟨(R u108 Z2282 108),Z5704,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u57 Z2955 57),(R Z6557 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),Z4276,(R Z7523 u94 94),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1507,(R (R (R Z5262 u23 23) u87 87) u103 103),Z1507,Z1507⟩,⟨(R u112 (R u108 Z2491 108) 112),Z5824,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6863,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z894,(R Z4522 u103 103),Z894,Z894⟩,⟨(R u68 Z1848 68),Z5382,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2697,Z6074,Z2697,Z2697⟩,⟨Z3506,(R Z6992 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,Z7204,(R u68 Z161 68)⟩,⟨(R Z1208 u32 32),(R (R Z5065 u23 23) u87 87),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2136,Z5562,Z2136,Z2136⟩,⟨Z2878,Z6390,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),Z4178,(R (R Z7413 u80 80) u94 94),(R u68 Z379 68)⟩,⟨Z1384,Z5185,Z1384,Z1384⟩,⟨Z2342,(R Z5739 u103 103),Z2342,Z2342⟩,⟨(R u57 Z3002 57),Z6622,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4345,Z7665,(R u78 Z685 78)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R Z5282 u23 23) u87 87),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2585,Z5856,Z2585,Z2585⟩,⟨(R u64 Z3265 64),(R Z6907 u94 94),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z945,Z4565,Z945,Z945⟩,⟨(R u117 Z1905 117),Z5409,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2718,Z6140,Z2718,Z2718⟩,⟨Z3579,Z7024,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3830,Z7242,(R u1 Z180 1)⟩,⟨(R u121 Z1271 121),Z5088,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2177 108),(R Z5659 u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z2916 57),Z6450,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z436,(R (R (R Z4212 u23 23) u87 87) u103 103),(R (R Z7451 u80 80) u94 94),Z436⟩,⟨(R u96 Z1421 96),(R (R Z5210 u23 23) u87 87),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5766,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u121 Z3041 121),Z6722,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4397,(R Z7738 u94 94),(R u15 Z713 15)⟩,⟨Z1729,(R (R Z5306 u23 23) u87 87),Z1729,Z1729⟩,⟨Z2634,Z5923,Z2634,Z2634⟩,⟨Z3355,Z6928,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z987 4),Z4598,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,Z5446,Z1954,Z1954⟩,⟨(R u117 Z2741 117),Z6202,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3633,(R (R Z7072 u80 80) u94 94),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31598 ok31598)
