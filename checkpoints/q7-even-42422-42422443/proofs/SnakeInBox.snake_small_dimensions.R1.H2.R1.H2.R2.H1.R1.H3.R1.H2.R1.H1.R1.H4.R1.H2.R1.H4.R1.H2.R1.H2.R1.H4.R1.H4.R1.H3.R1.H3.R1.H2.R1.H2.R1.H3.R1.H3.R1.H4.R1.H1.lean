import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s31220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138549069316103) (lf 7305703374689027883040) (lf 90117)) (node (lf 7046766629) (lf 1026916379263418414) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082829) (lf 1144039658134306916) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 8191029986742780477454) (lf 2007269) (lf 2007269))) (node (node (lf 9597722763) (lf 102263641784378) (lf 8191291207615796346916) (lf 9597722763)) (node (lf 105015105872015) (lf 9298077846437966217268) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232641372183) (lf 1022407285433204758) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 8559964871516177481748) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 119855828107354) (lf 8560136028093227171896) (lf 14161240211)) (node (lf 1515700) (lf 125351842578486) (lf 1515700) (lf 1515700)) (node (lf 128108474179749) (lf 1022431476971077688) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408183) (lf 8560226080294565445652) (lf 3408183) (lf 3408183))) (node (node (lf 105014166282391) (lf 927843788423544890) (lf 1153049061915164752) (lf 105014166282391)) (node (lf 1441185969646010416) (lf 981896877006602316) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7584194637) (lf 7674539165976971395084) (lf 7584194637) (lf 7584194637)) (node (lf 3457383) (lf 1153030366324899862) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1138823) (lf 1026916381478387758) (lf 7231970441589584003104) (lf 1138823)) (node (lf 3959808043) (lf 8486430111093989425198) (lf 3959808043) (lf 3959808043)) (node (lf 52232104501263) (lf 1022399588180606988) (lf 52232104501263) (lf 52232104501263)) (node (lf 13872496543863466164280) (lf 8560027918612425900046) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13758505101) (lf 981896877879017548) (lf 846767995585265702) (lf 13758505101)) (node (lf 1466419) (lf 9298140896832749518900) (lf 1466419) (lf 1466419)) (node (lf 1126020317460381850) (lf 1022431474957811738) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244301) (lf 8560009907512451268628) (lf 3244301) (lf 3244301))) (node (node (lf 10134634630) (lf 1144039658738401380) (lf 999900278654992440) (lf 10134634630)) (node (lf 9224227824150620029098) (lf 8486421110491804434490) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8781695141208057757862) (lf 1022431477776384068) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3547567) (lf 6789122477532624715798) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 1135019266887614540) (lf 1318945) (lf 1318945)) (node (lf 11953940561512800755716) (lf 1135020364117229646) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449927727) (lf 7674584201973245181964) (lf 7449927727) (lf 7449927727)) (node (lf 3539315) (lf 8560009910810986151962) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1155205) (lf 918833285130780679) (lf 7674737335355692335136) (lf 1155205)) (node (lf 12685025445) (lf 1035923579323858990) (lf 12685025445) (lf 12685025445)) (node (lf 8781650092566125297862) (lf 1022399588314824718) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 14020088513050675216444) (lf 1153022669206519822) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1140973581) (lf 981897977390645326) (lf 7231952435987167510576) (lf 1140973581)) (node (lf 93091568025198314593337380) (lf 918836583665713206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14966972575) (lf 1022418281489170468) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 7305703368091958116372) (lf 3211543) (lf 3211543))) (node (node (lf 10671579275) (lf 1144052852743716988) (lf 140750105575484) (lf 10671579275)) (node (lf 16980091061) (lf 1144016568389910586) (lf 16980091061) (lf 16980091061)) (node (lf 128108541542568) (lf 17181728860) (lf 128108541542568) (lf 128108541542568)) (node (lf 3440975) (lf 8560027923010472411158) (lf 3440975) (lf 3440975))) (node (node (lf 10773348927598900822020) (lf 119857371611226) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035941177349128326) (lf 1144034160575987798) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577312604388730732592) (lf 8560136003903971360780) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3359103) (lf 7674692296060883664922) (lf 3359103) (lf 3359103)))) (node (node (node (lf 335889) (lf 1135006071204577332) (lf 7674638258362913259556) (lf 335889)) (node (lf 26941189349415) (lf 7527109350565335220276) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027448465) (lf 1022405086275698708) (lf 14027448465) (lf 14027448465)) (node (lf 141304358887647) (lf 8560226076996030562318) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14026940557) (lf 126452897726550) (lf 8191237171017337569328) (lf 14026940557)) (node (lf 34638307581975) (lf 113257214492726) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752388227232) (lf 936839988602601510) (lf 140752388227232) (lf 140752388227232)) (node (lf 3227941) (lf 7674692292762348781588) (lf 3227941) (lf 3227941))) (node (node (lf 10403094669) (lf 98966650404916) (lf 140750642446404) (lf 10403094669)) (node (lf 140200551768223) (lf 1144016568390123578) (lf 140200551768223) (lf 140200551768223)) (node (lf 1941731) (lf 6789068428839538032652) (lf 1941731) (lf 1941731)) (node (lf 3490139) (lf 7305739397988488773654) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120685952419553286) (lf 810743594062610478) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198019) (lf 8486529214475047567450) (lf 13893198019) (lf 13893198019)) (node (lf 2023635) (lf 6789068429939049660430) (lf 2023635) (lf 2023635)) (node (lf 102265185689658) (lf 738678305993293856) (lf 102265185689658) (lf 102265185689658))))) (node (node (node (node (lf 286727) (lf 810743599364210734) (lf 8560081971703559094304) (lf 286727)) (node (lf 11342766245) (lf 1135002771930923054) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323533) (lf 126451891175526) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523817079) (lf 6125039686479826386958) (lf 8523817079) (lf 8523817079))) (node (node (lf 13624270987) (lf 1035930177937129530) (lf 140748494962724) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 927840486801653812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52233044189211) (lf 1022425977131155478) (lf 52233044189211) (lf 52233044189211)) (node (lf 3482023) (lf 8559982885914686996500) (lf 3482023) (lf 3482023))) (node (node (lf 10182836929063844724740) (lf 1144034161180262490) (lf 1153025970560024632) (lf 10182836929063844724740)) (node (lf 1531963) (lf 126451354222646) (lf 1531963) (lf 1531963)) (node (lf 9003056068993060733092) (lf 140749837197368) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 8560289130689348747284) (lf 3359035) (lf 3359035))) (node (node (lf 122606218076311) (lf 1035930179480633402) (lf 122606218076311) (lf 122606218076311)) (node (lf 1441184869865881632) (lf 9298185946023162839116) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15906676941) (lf 6789122472035066576908) (lf 15906676941) (lf 15906676941)) (node (lf 3391851) (lf 999881586957320214) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1204363) (lf 95666438012974) (lf 8560136014899087638560) (lf 1204363)) (node (lf 1532075) (lf 981880382318886958) (lf 1532075) (lf 1532075)) (node (lf 100949364644899552838074382) (lf 1022408384273760268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1024123) (lf 1153012773601722382) (lf 1024123) (lf 1024123))) (node (node (lf 9961593089371192508422) (lf 112159112429644) (lf 8191210143922015158310) (lf 9961593089371192508422)) (node (lf 12550840499) (lf 1026919679140855860) (lf 12550840499) (lf 12550840499)) (node (lf 191323345494106) (lf 1022407286104293408) (lf 191323345494106) (lf 191323345494106)) (node (lf 3162383) (lf 7231862348601457147924) (lf 3162383) (lf 3162383))) (node (node (lf 2214797335) (lf 1135033558256893957) (lf 1153043562746331192) (lf 2214797335)) (node (lf 1548349) (lf 9371864826031473524794) (lf 1548349) (lf 1548349)) (node (lf 66527500755045) (lf 140752723673156) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293509) (lf 7305631311597431685142) (lf 3293509) (lf 3293509))) (node (node (lf 1335331) (lf 1035941174596911182) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 1026933972255146062) (lf 15369609413) (lf 15369609413)) (node (lf 17114718439) (lf 6789194529629104635916) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 8560036932408750424090) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 981883683873701940) (lf 1153030366995988512) (lf 1105927)) (node (lf 15906250893) (lf 1135002771931398190) (lf 15906250893) (lf 15906250893)) (node (lf 8781650092566125265038) (lf 1022408384407977998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153060609606975676) (lf 8560145012202737745934) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214731789) (lf 113258624057422) (lf 8560118009296671146032) (lf 2214731789)) (node (lf 103916265447589) (lf 1026922976333217846) (lf 103916265447589) (lf 103916265447589)) (node (lf 140202699612319) (lf 936838889090973732) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326231) (lf 8560081965106489327636) (lf 3326231) (lf 3326231))) (node (node (lf 14698111123) (lf 927837191353778222) (lf 8191246185913173721150) (lf 14698111123)) (node (lf 4228341807) (lf 9298140900131284402234) (lf 4228341807) (lf 4228341807)) (node (lf 909421) (lf 140753059471464) (lf 909421) (lf 909421)) (node (lf 3244369) (lf 7305658333195195957270) (lf 3244369) (lf 3244369))) (node (node (lf 12148056227) (lf 125354929684580) (lf 12148056227) (lf 12148056227)) (node (lf 5436416069) (lf 1135032458745249878) (lf 5436416069) (lf 5436416069)) (node (lf 958515) (lf 8560172032700990390284) (lf 958515) (lf 958515)) (node (lf 3473791) (lf 8560172040397571784730) (lf 3473791) (lf 3473791)))) (node (node (node (lf 598057) (lf 112159246352438) (lf 7674674287159932289060) (lf 598057)) (node (lf 34637770743823) (lf 8412553066105004310580) (lf 34637770743823) (lf 34637770743823)) (node (lf 6107619411) (lf 1022418280415428628) (lf 6107619411) (lf 6107619411)) (node (lf 140203773386943) (lf 8560289127390813863950) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1204243) (lf 9060679766) (lf 1153030368069730352) (lf 1204243)) (node (lf 1515577) (lf 119852807929910) (lf 1515577) (lf 1515577)) (node (lf 1892579) (lf 140752723427366) (lf 1892579) (lf 1892579)) (node (lf 3211559) (lf 7674701299961603538964) (lf 3211559) (lf 3211559))) (node (node (lf 12684894357) (lf 1135006072748081204) (lf 8191291226307494019142) (lf 12684894357)) (node (lf 1144019321196232862) (lf 8043708269816829296716) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1958115) (lf 8191020978444014092300) (lf 1958115) (lf 1958115)) (node (lf 3244381) (lf 8560117995003019984918) (lf 3244381) (lf 3244381))) (node (node (lf 783718705347707014) (lf 810743596210094126) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698504331) (lf 9371981937213971415130) (lf 14698504331) (lf 14698504331)) (node (lf 1728691) (lf 666610816350584846) (lf 1728691) (lf 1728691)) (node (lf 119857371365383) (lf 6494001599448057430048) (lf 119857371365383) (lf 119857371365383))))) (node (node (node (node (lf 548875) (lf 918829990421299246) (lf 7231952427191074488352) (lf 548875)) (node (lf 11879653541) (lf 8043618181331607306286) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697804) (lf 1144040757646000230) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523800679) (lf 7010483402019495477262) (lf 8523800679) (lf 8523800679))) (node (node (lf 1206973497100812292) (lf 1135009369605242938) (lf 8560081975002093977638) (lf 1206973497100812292)) (node (lf 1450033) (lf 98963563397172) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 1044959918186889238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 6789122476433113088020) (lf 3178761) (lf 3178761))) (node (node (lf 1220755) (lf 125351842578437) (lf 8560172056890246201400) (lf 1220755)) (node (lf 94905178124558541550665754) (lf 139646433361974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108203214782563847118798918) (lf 1022425979681292348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 6051225692985136201750) (lf 3506491) (lf 3506491))) (node (node (lf 122606218043535) (lf 1144016570537721914) (lf 122606218043535) (lf 122606218043535)) (node (lf 13624713411) (lf 112158240014412) (lf 13624713411) (lf 13624713411)) (node (lf 1941709) (lf 7305631306099873546252) (lf 1941709) (lf 1941709)) (node (lf 3408241) (lf 1153049058022850582) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597587) (lf 1135002771930857477) (lf 8560145022098342395936) (lf 1597587)) (node (lf 11745452171) (lf 1144009971320143918) (lf 11745452171) (lf 11745452171)) (node (lf 114912858267791) (lf 1022421578413490188) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072827) (lf 7674638246268285353998) (lf 2072827) (lf 2072827))) (node (node (lf 113811198697611) (lf 112158239719431) (lf 8191246172719034187814) (lf 113811198697611)) (node (lf 12550824083) (lf 1035926878395613236) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451415) (lf 1022424878290599968) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 7010510426915794632724) (lf 3326223) (lf 3326223))) (node (node (lf 3825475609) (lf 138547525812336) (lf 1153025970828460092) (lf 3825475609)) (node (lf 8389107765) (lf 927843785873408058) (lf 8389107765) (lf 8389107765)) (node (lf 66528037642341) (lf 1044959921408114758) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227975) (lf 8560009908611962896406) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 1144027565653999694) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 113257751642190) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718383) (lf 792710506405560332) (lf 17114718383) (lf 17114718383)) (node (lf 3219847) (lf 8560081968405024210970) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 98964972896308) (lf 1153035864554209312) (lf 581639)) (node (lf 15906349197) (lf 918833285130797108) (lf 15906349197) (lf 15906349197)) (node (lf 62127843434569) (lf 1022425976594284558) (lf 62127843434569) (lf 62127843434569)) (node (lf 14093884496544902529118) (lf 1153029266276384782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436088337) (lf 1135020364721520718) (lf 846773493143404592) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 1135009369000722486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2105567) (lf 1044959919126413348) (lf 2105567) (lf 2105567)) (node (lf 3277083) (lf 7231952420594004721684) (lf 3277083) (lf 3277083))) (node (node (lf 102815008776339) (lf 1035923582410866734) (lf 1153043563148984382) (lf 102815008776339)) (node (lf 8523341871) (lf 9298185936127558189114) (lf 8523341871) (lf 8523341871)) (node (lf 892971) (lf 6493893502061884063756) (lf 892971) (lf 892971)) (node (lf 3359063) (lf 6789194535126662774806) (lf 3359063) (lf 3359063))) (node (node (lf 15369314469) (lf 126454441312358) (lf 15369314469) (lf 15369314469)) (node (lf 5302231115) (lf 1135033558256894038) (lf 5302231115) (lf 5302231115)) (node (lf 811059) (lf 8191291194421656813580) (lf 811059) (lf 811059)) (node (lf 126452897726469) (lf 1153043560733065242) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 1187973) (lf 9060614198) (lf 846766896073637924) (lf 1187973)) (node (lf 91277957943850287122137102) (lf 9297996781644673400884) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569923) (lf 1022425976996937748) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099197104318) (lf 6051207677487115059220) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10134659219) (lf 139647037456470) (lf 1153035865627951152) (lf 10134659219)) (node (lf 3825655849) (lf 138546787303478) (lf 3825655849) (lf 3825655849)) (node (lf 64328477483045) (lf 1044959919931719728) (lf 64328477483045) (lf 64328477483045)) (node (lf 3408175) (lf 7674728321559367811092) (lf 3408175) (lf 3408175))) (node (node (lf 87971266199692) (lf 10603905078) (lf 8560289158177139441734) (lf 87971266199692)) (node (lf 4228358177) (lf 1026932871938097228) (lf 4228358177) (lf 4228358177)) (node (lf 1859787) (lf 6051207673089068548108) (lf 1859787) (lf 1859787)) (node (lf 3277151) (lf 8560136009401529499670) (lf 3277151) (lf 3277151))) (node (node (lf 1035923583015338118) (lf 810743597954924590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140421) (lf 1135026961187274842) (lf 51132727140421) (lf 51132727140421)) (node (lf 8121131109) (lf 5903633721598635327502) (lf 8121131109) (lf 8121131109)) (node (lf 126454441500774) (lf 7674593220167616217120) (lf 126454441500774) (lf 126454441500774))))) (node (node (node (node (lf 1138821) (lf 95666437799982) (lf 8191183119025716002848) (lf 1138821)) (node (lf 15637815465) (lf 9297996778346138517550) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784583) (lf 1144052852273938544) (lf 52232238784583) (lf 52232238784583)) (node (lf 7986798647) (lf 8560009904213916385294) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155211) (lf 1144016568994218042) (lf 7674674288259443916838) (lf 1155211)) (node (lf 11216124826914795094032) (lf 8412697181293080428596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610245001371) (lf 1022418280818081818) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 7305631310497920057364) (lf 3293449) (lf 3293449))) (node (node (lf 10256632912558071889926) (lf 125353252028516) (lf 936849883737489464) (lf 10256632912558071889926)) (node (lf 105016045559987) (lf 7600977394952135344186) (lf 105016045559987) (lf 105016045559987)) (node (lf 131407143297191) (lf 140754334220348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 8559982887014198624278) (lf 3408193) (lf 3408193))) (node (node (lf 8191075032088930599054) (lf 1026932875830526028) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 1144026463994839116) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 8560009903114404757516) (lf 7584211023) (lf 7584211023)) (node (lf 3359091) (lf 7231844337501482516506) (lf 3359091) (lf 3359091)))) (node (node (node (lf 106501) (lf 1144009971924451374) (lf 882793494069411872) (lf 106501)) (node (lf 11879669901) (lf 1026916380069101614) (lf 11879669901) (lf 11879669901)) (node (lf 113813078204559) (lf 1022439170599796748) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072701) (lf 7305739393590442262542) (lf 2072701) (lf 2072701))) (node (node (lf 7600842263877932630150) (lf 1144026464464650316) (lf 140748629180454) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 1144013269855240244) (lf 33538930286613) (lf 33538930286613)) (node (lf 14967070927) (lf 1022439171941974048) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 6789194534027151147028) (lf 3277077) (lf 3277077))) (node (node (lf 1270064574753816586) (lf 138547391594616) (lf 1153030368875036732) (lf 1270064574753816586)) (node (lf 16980091067) (lf 1035930175722405946) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642281) (lf 1044959922079203408) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375437) (lf 6936714444521079078934) (lf 3375437) (lf 3375437))) (node (node (lf 1351717) (lf 10604183638) (lf 1351717) (lf 1351717)) (node (lf 113263053914246) (lf 1144027563506466894) (lf 113263053914246) (lf 113263053914246)) (node (lf 13577312605488510992464) (lf 7674674273965792755724) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3441021) (lf 7674674281662374150170) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1630343) (lf 98965107179572) (lf 1153043561135718432) (lf 1630343)) (node (lf 1062952877965000844) (lf 98963563135028) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 12396576851988690042896) (lf 140752723230734) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 115457101795695841518534718) (lf 8560181040999756775438) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11879456911) (lf 119855693643862) (lf 8191210149419573297200) (lf 11879456911)) (node (lf 34638441930791) (lf 112158239719478) (lf 34638441930791) (lf 34638441930791)) (node (lf 2105553) (lf 1022420480646676518) (lf 2105553) (lf 2105553)) (node (lf 3277089) (lf 8191183112428646236180) (lf 3277089) (lf 3277089))) (node (node (lf 8043618172539877081226) (lf 98966650142772) (lf 8560181070686570725444) (lf 8043618172539877081226)) (node (lf 69823216672815) (lf 9298194943326812946490) (lf 69823216672815) (lf 69823216672815)) (node (lf 811051) (lf 1152999579327774732) (lf 811051) (lf 811051)) (node (lf 3359067) (lf 8560081966206000955414) (lf 3359067) (lf 3359067))) (node (node (lf 56628540203047) (lf 139648580960368) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 139646433362006) (lf 13893214411) (lf 13893214411)) (node (lf 2007267) (lf 1153043559793541132) (lf 2007267) (lf 2007267)) (node (lf 98966650806324) (lf 7010501426313609642016) (lf 98966650806324) (lf 98966650806324)))) (node (node (node (lf 1138699) (lf 139646903238710) (lf 7674728330355460833316) (lf 1138699)) (node (lf 97318524477583) (lf 8412634130898297126964) (lf 97318524477583) (lf 97318524477583)) (node (lf 2007237) (lf 1044959918052671508) (lf 2007237) (lf 2007237)) (node (lf 3162371) (lf 7010438369321756573716) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 119855693824090) (lf 1153043562209460272) (lf 10403111059)) (node (lf 3825639449) (lf 119854821228598) (lf 3825639449) (lf 3825639449)) (node (lf 107598678076773038304280612) (lf 140754334122032) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 8191246162823429537812) (lf 3375413) (lf 3375413))) (node (node (lf 103364831641740) (lf 10604183606) (lf 1044949469739319376) (lf 103364831641740)) (node (lf 4094107697) (lf 1135019264605601868) (lf 4094107697) (lf 4094107697)) (node (lf 9224444023323630321834) (lf 7674521151578461880332) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3457381) (lf 8560145016600784257046) (lf 3457381) (lf 3457381))) (node (node (lf 3825541159) (lf 837765192095285294) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 9298194966416557129828) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852564533) (lf 6789077437138304417806) (lf 7852564533) (lf 7852564533)) (node (lf 10604290168) (lf 6789194540624220913696) (lf 10604290168) (lf 10604290168)))))) (node (node (node (node (node (lf 155653) (lf 138549069406332) (lf 7674638256163890004000) (lf 155653)) (node (lf 3825606697) (lf 1035923578652377134) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 1135032458745413732) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443547829) (lf 1153003977508569102) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403029131) (lf 981886982408585274) (lf 8560226089090658467876) (lf 10403029131)) (node (lf 131404458745999) (lf 9371864822732938641460) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248672326) (lf 1022408384944848918) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326211) (lf 5903651739295679725588) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 1135026961791287386) (lf 1153024871048380472) (lf 7748434236364146507923)) (node (lf 12416614568) (lf 125352379449398) (lf 12416614568) (lf 12416614568)) (node (lf 130307497435301) (lf 124806918537272) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424567) (lf 1153035863748902932) (lf 3424567) (lf 3424567))) (node (node (lf 105014166282383) (lf 102265185288250) (lf 140752387293276) (lf 105014166282383)) (node (lf 1441185969646010400) (lf 8486529206778466173004) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8389501029) (lf 6051252709085342334988) (lf 8389501029) (lf 8389501029)) (node (lf 3539303) (lf 8191291199919214952470) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1204359) (lf 1035923578652311557) (lf 7674692299359418548256) (lf 1204359)) (node (lf 3959775267) (lf 927837188266770478) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644900102929465414) (lf 1022401787203895308) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1693419988264583224) (lf 1153011674090078222) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1679501) (lf 981896878013235276) (lf 8560136018197622521894) (lf 1679501)) (node (lf 3691421747) (lf 9371927873127721943092) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956382669815962) (lf 1022439171539320858) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260685) (lf 1153009475469443092) (lf 3260685) (lf 3260685))) (node (node (lf 10604437638) (lf 126451354222597) (lf 1044936275599786040) (lf 10604437638)) (node (lf 9224227824150619963546) (lf 918836586081779770) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870067985174806694) (lf 124807723843652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 6936696430122569564182) (lf 3195205) (lf 3195205))) (node (node (lf 158331889188880) (lf 113260301566030) (lf 158331889188880) (lf 158331889188880)) (node (lf 13758931139) (lf 8486484171881704013902) (lf 13758931139) (lf 13758931139)) (node (lf 8523735119) (lf 8560027917512914272268) (lf 8523735119) (lf 8523735119)) (node (lf 3252619) (lf 1153009475872096282) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1220741) (lf 918833289090400308) (lf 891800693324169248) (lf 1220741)) (node (lf 11879620749) (lf 1035923579860729902) (lf 11879620749) (lf 11879620749)) (node (lf 8191291231262545068174) (lf 1022401787338113038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 14020088513050138345532) (lf 7674692289463813898254) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2214731791) (lf 981897977524863054) (lf 7674674293757002055728) (lf 2214731791)) (node (lf 93091568025198314593337364) (lf 927843783054671926) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17114587295) (lf 1022420480512458788) (lf 17114587295) (lf 17114587295)) (node (lf 3227927) (lf 7674638249566820237332) (lf 3227927) (lf 3227927))) (node (node (lf 12550660251) (lf 1144052852877934716) (lf 1153043563014766652) (lf 12550660251)) (node (lf 2072765) (lf 8486484160886587736122) (lf 2072765) (lf 2072765)) (node (lf 128108541542568) (lf 1044959923018727518) (lf 128108541542568) (lf 128108541542568)) (node (lf 3457359) (lf 6494001593950499291158) (lf 3457359) (lf 3457359))) (node (node (lf 10773348927599102173188) (lf 1135026963469008986) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4899528773) (lf 1035953265466703958) (lf 4899528773) (lf 4899528773)) (node (lf 974965) (lf 1153024868095590412) (lf 974965) (lf 974965)) (node (lf 3383707) (lf 1153024869035114522) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598033) (lf 1144013270325116980) (lf 8560081973902582349860) (lf 598033)) (node (lf 26941189349391) (lf 7600896326860307644468) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432081) (lf 1022407285298987028) (lf 14027432081) (lf 14027432081)) (node (lf 141304358887615) (lf 1153035863346249742) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11879587985) (lf 8926396502) (lf 8560172052492199690288) (lf 11879587985)) (node (lf 93694038668630720082395158) (lf 113257751363638) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 827491) (lf 124805710577702) (lf 827491) (lf 827491)) (node (lf 3260709) (lf 8560136008302017871892) (lf 3260709) (lf 3260709))) (node (node (lf 12684845205) (lf 981883685417205812) (lf 1153043563551637572) (lf 12684845205)) (node (lf 105015844126878) (lf 1135009369001230394) (lf 105015844126878) (lf 105015844126878)) (node (lf 2056429) (lf 7010429357724455305228) (lf 2056429) (lf 2056429)) (node (lf 3539291) (lf 7674674279463350894614) (lf 3539291) (lf 3539291))) (node (node (lf 127004935774371) (lf 6862999539014284247086) (lf 127004935774371) (lf 127004935774371)) (node (lf 14698537163) (lf 1026940569324912730) (lf 14698537163) (lf 14698537163)) (node (lf 2023603) (lf 7010429358823966933006) (lf 2023603) (lf 2023603)) (node (lf 113260301967438) (lf 8191093047033168429088) (lf 113260301967438) (lf 113260301967438))))) (node (node (node (node (lf 548871) (lf 810743599498428462) (lf 1153018272367902752) (lf 548871)) (node (lf 11879653543) (lf 1144009971319881774) (lf 11879653543) (lf 11879653543)) (node (lf 130305886822541) (lf 1135033558256975974) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 6493974567954688507918) (lf 8121147495) (lf 8121147495))) (node (node (lf 11476885643) (lf 102263507779642) (lf 1153043561404153892) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 927840487338524724) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133398278171) (lf 1022431474689376278) (lf 51133398278171) (lf 51133398278171)) (node (lf 3514795) (lf 6051252713483388846100) (lf 3514795) (lf 3514795))) (node (node (lf 1243022085866012676) (lf 1035953265466703877) (lf 7674728341350577111096) (lf 1243022085866012676)) (node (lf 34638710399003) (lf 1135033558256894006) (lf 34638710399003) (lf 34638710399003)) (node (lf 9003074083391570215076) (lf 140752723574840) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 1153043560330412052) (lf 3391803) (lf 3391803))) (node (node (lf 105014032031887) (lf 102265185501242) (lf 105014032031887) (lf 105014032031887)) (node (lf 1597507) (lf 1035940071998275660) (lf 1597507) (lf 1597507)) (node (lf 1941733) (lf 6936696424625011425292) (lf 1941733) (lf 1941733)) (node (lf 3457387) (lf 1044917583902113814) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335435) (lf 95666572230702) (lf 1153024869437767712) (lf 1335435)) (node (lf 1400971) (lf 95665028513838) (lf 1400971) (lf 1400971)) (node (lf 114912858300615) (lf 1022413881831981068) (lf 114912858300615) (lf 114912858300615)) (node (lf 1040507) (lf 6789194530728616263694) (lf 1040507) (lf 1040507))) (node (node (lf 9961593105863934074886) (lf 112159246647372) (lf 8560145025396877279270) (lf 9961593105863934074886)) (node (lf 12148170915) (lf 9298185932829023305780) (lf 12148170915) (lf 12148170915)) (node (lf 191323345494092) (lf 1022408385615937568) (lf 191323345494092) (lf 191323345494092)) (node (lf 3211535) (lf 7674584206371291693076) (lf 3211535) (lf 3211535))) (node (node (lf 3825410071) (lf 1135033558995271782) (lf 1153049060304551992) (lf 3825410071)) (node (lf 4094124085) (lf 8043708259921224646714) (lf 4094124085) (lf 4094124085)) (node (lf 66528037642343) (lf 1022431477910601798) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 7674566193072293806102) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 113260301779022) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1035941171509903438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911055) (lf 7010555458514021908492) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 6789194537325686030362) (lf 3449251) (lf 3449251)))) (node (node (node (lf 122887) (lf 1026919680013271092) (lf 936836689597956128) (lf 122887)) (node (lf 12684927117) (lf 1135002771931463726) (lf 12684927117) (lf 12684927117)) (node (lf 8781650092016033906830) (lf 1022413881966198798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153060609606910140) (lf 7305793436785970806798) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3288473613) (lf 113258758275150) (lf 1153022671488221232) (lf 3288473613)) (node (lf 101716973625493) (lf 1035930175722176566) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699514015) (lf 936838890701586468) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162395) (lf 1153018271562596372) (lf 3162395) (lf 3162395))) (node (node (lf 12550627467) (lf 95668115521582) (lf 1153035866567475262) (lf 12550627467)) (node (lf 8523341883) (lf 9371927876426256826426) (lf 8523341883) (lf 8523341883)) (node (lf 893027) (lf 5460875833932270125068) (lf 893027) (lf 893027)) (node (lf 3260753) (lf 7674593214670058078230) (lf 3260753) (lf 3260753))) (node (node (lf 15369281699) (lf 125354929750116) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 1144039658134208598) (lf 7047028805) (lf 7047028805)) (node (lf 974947) (lf 1153029266142167052) (lf 974947) (lf 974947)) (node (lf 3506559) (lf 1153029267081691162) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996598) (lf 828752497564123172) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 8486340042399976734772) (lf 34637770711055) (lf 34637770711055)) (node (lf 1794259) (lf 1022420479438716948) (lf 1794259) (lf 1794259)) (node (lf 9445881521099734106334) (lf 1153043559927758862) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1543675923) (lf 138547391594582) (lf 936845485690978352) (lf 1543675923)) (node (lf 3825655861) (lf 126450683002934) (lf 3825655861) (lf 3825655861)) (node (lf 1859779) (lf 828759095103651888) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 8560145015501272629268) (lf 3227943) (lf 3227943))) (node (node (lf 12684894349) (lf 102265185058870) (lf 8560226107782356140102) (lf 12684894349)) (node (lf 139650795946142) (lf 927853680941187148) (lf 139650795946142) (lf 139650795946142)) (node (lf 2056431) (lf 8559955859918876213260) (lf 2056431) (lf 2056431)) (node (lf 3342685) (lf 1153022669743390742) (lf 3342685) (lf 3342685))) (node (node (lf 8486285992611741450374) (lf 8043591159733843034158) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8043708269824413548682) (lf 119854821408858) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224480056518695862450) (lf 8191020979543525720078) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 119857371734106) (lf 6789149504627947126816) (lf 119857371734106) (lf 119857371734106))))) (node (node (node (node (lf 286739) (lf 918829990555516974) (lf 7305739403486046912544) (lf 286739)) (node (lf 12416524453) (lf 8486340039101441851438) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 9372081023002843512934) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800663) (lf 7231844330904412749838) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797105876965343236) (lf 1135009369739460666) (lf 1153018272770555942) (lf 9887797105876965343236)) (node (lf 7583703087) (lf 98964100268084) (lf 7583703087) (lf 7583703087)) (node (lf 104576584825608357357895706) (lf 1022405086678351898) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 6936696429023057936404) (lf 3211529) (lf 3211529))) (node (node (lf 1482901) (lf 125353251962980) (lf 7674737348549831868472) (lf 1482901)) (node (lf 94905178124558541550600218) (lf 138546787582006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108203214782563847118798886) (lf 1022431477239513148) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 6493947550754970746902) (lf 3522875) (lf 3522875))) (node (node (lf 122608365592727) (lf 927853684028194892) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624729795) (lf 1135019264605814860) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999)) (node (lf 3441009) (lf 6493974574551758274586) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597603) (lf 1135002772535476270) (lf 1153025968949411872) (lf 1597603)) (node (lf 12550758563) (lf 9298140893534214635566) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 1022424876948422668) (lf 122609573945487) (lf 122609573945487)) (node (lf 2089211) (lf 8560081961807954444302) (lf 2089211) (lf 2089211))) (node (node (lf 113811198828687) (lf 1135019265209892940) (lf 8191291208715307974694) (lf 113811198828687)) (node (lf 837768498751226002) (lf 9298194940028278063156) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825364451407) (lf 1022425977802244128) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 7231871355800711905300) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 139646903238768) (lf 7674728343549600366652) (lf 1269787)) (node (lf 12685107381) (lf 9298086856935755857978) (lf 12685107381) (lf 12685107381)) (node (lf 62129454227529) (lf 140752723689542) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260743) (lf 1153009475603660822) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 119857371365462) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1135020364117442638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040714415) (lf 8560081960708442816524) (lf 16040714415) (lf 16040714415)) (node (lf 3375485) (lf 1153018271965249562) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1171591) (lf 98965107114036) (lf 1044923081460252704) (lf 1171591)) (node (lf 846773498378748044) (lf 98961818304564) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 62127843434513) (lf 936826794463068174) (lf 62127843434513) (lf 62127843434513)) (node (lf 14093884496544902529086) (lf 7674737325460087685134) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5436219409) (lf 1135020364855738446) (lf 1153024870511509552) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 1144016568389681206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826977) (lf 140752723410980) (lf 1826977) (lf 1826977)) (node (lf 3178785) (lf 7305739396888977145876) (lf 3178785) (lf 3178785))) (node (node (lf 120407194820755) (lf 95668115734574) (lf 1153049060707205182) (lf 120407194820755)) (node (lf 34638576148527) (lf 9371972912422530613306) (lf 34638576148527) (lf 34638576148527)) (node (lf 909411) (lf 7305550241306580729868) (lf 909411) (lf 909411)) (node (lf 3408215) (lf 7010555464011580047382) (lf 3408215) (lf 3408215))) (node (node (lf 15369412773) (lf 126454441377894) (lf 15369412773) (lf 15369412773)) (node (lf 6107537483) (lf 1144040757645852758) (lf 6107537483) (lf 6107537483)) (node (lf 679987) (lf 8560226075896518934540) (lf 679987) (lf 679987)) (node (lf 9060614149) (lf 1153049058291286042) (lf 9060614149) (lf 9060614149)))) (node (node (node (lf 1384581) (lf 8926462006) (lf 1153024869706203172) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 9371783757939645825076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698569875) (lf 1022431474555158548) (lf 14698569875) (lf 14698569875)) (node (lf 9408965512754617893054) (lf 6124994653782087483412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10403094675) (lf 1026940570734198874) (lf 999895880608481328) (lf 10403094675)) (node (lf 3825655833) (lf 139646433148982) (lf 3825655833) (lf 3825655833)) (node (lf 57731139018789) (lf 140749300326448) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457327) (lf 8191237155624174780436) (lf 3457327) (lf 3457327))) (node (node (lf 103364831690900) (lf 119857371365430) (lf 1153043563685855302) (lf 103364831690900)) (node (lf 4228325425) (lf 1035940071327055948) (lf 4228325425) (lf 4228325425)) (node (lf 1859755) (lf 6124994649384040972300) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 1153024868766679062) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 810743598491795502) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 1144034160576233562) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121131061) (lf 6051207674188580175886) (lf 8121131061) (lf 8121131061)) (node (lf 10604290160) (lf 747685505248051232) (lf 10604290160) (lf 10604290160))))) (node (node (node (node (lf 1204357) (lf 95666572017710) (lf 8560118000500578123808) (lf 1204357)) (node (lf 15637881001) (lf 9371783754641110941742) (lf 15637881001) (lf 15637881001)) (node (lf 44535523106831) (lf 1144052852273938552) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986667575) (lf 1153009475066789902) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758472331) (lf 927853682350473292) (lf 8560118003799113007142) (lf 13758472331)) (node (lf 11879702697) (lf 8486484157588052852788) (lf 11879702697) (lf 11879702697)) (node (lf 1126021967331868874) (lf 1022421579353014298) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326217) (lf 7674566191972782178324) (lf 3326217) (lf 3326217))) (node (node (lf 10256777027746147745798) (lf 1135032459349426276) (lf 8191291218610912624696) (lf 10256777027746147745798)) (node (lf 105016045559963) (lf 918836584336949306) (lf 105016045559963) (lf 105016045559963)) (node (lf 135805189808295) (lf 1022431477373730878) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440961) (lf 6051252714582900473878) (lf 3440961) (lf 3440961))) (node (node (lf 8191210140627843104918) (lf 1035940075085283404) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953832472922519257092) (lf 9372081008709192351820) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584210991) (lf 1153009474932572172) (lf 7584210991) (lf 7584210991)) (node (lf 3391859) (lf 7674566195271317061658) (lf 3391859) (lf 3391859)))) (node (node (node (lf 172037) (lf 98964972421172) (lf 8191237162221244547104) (lf 172037)) (node (lf 12684976293) (lf 1026916380605972526) (lf 12684976293) (lf 12684976293)) (node (lf 122609439694991) (lf 1044959917515800588) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727329235005) (lf 7674674275065304383502) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7600842271574581174406) (lf 1144026464598868044) (lf 1153049059096592422) (lf 7600842271574581174406)) (node (lf 31339638464533) (lf 1135006070466347060) (lf 31339638464533) (lf 31339638464533)) (node (lf 17114587355) (lf 1044959918857977888) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 6936768486617095995412) (lf 3293461) (lf 3293461))) (node (node (lf 1270064576834265106) (lf 138547525812344) (lf 8191291220809935880252) (lf 1270064576834265106)) (node (lf 16980091067) (lf 102262098280506) (lf 16980091067) (lf 16980091067)) (node (lf 108807751456828358694338600) (lf 140752723771472) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440973) (lf 7231862349700968775702) (lf 3440973) (lf 3440973))) (node (node (lf 10773132748219717271556) (lf 139648580960342) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035941177349128326) (lf 9372081009808703979598) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577312605488510992432) (lf 8560117989505461846028) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3473789) (lf 8560117997202043240474) (lf 3473789) (lf 3473789)))) (node (node (node (lf 139271) (lf 1135006070465789957) (lf 1153049058693939232) (lf 139271)) (node (lf 1062952877562298508) (lf 98964100005940) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 12396716465226540187664) (lf 140754333843470) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141304358953199) (lf 1153030365788028942) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14026940559) (lf 119855827861590) (lf 1153025970023153712) (lf 14026940559)) (node (lf 34638441930775) (lf 1135019264605519926) (lf 34638441930775) (lf 34638441930775)) (node (lf 1712289) (lf 1022421580158320678) (lf 1712289) (lf 1712289)) (node (lf 3326241) (lf 8560117993903508357140) (lf 3326241) (lf 3326241))) (node (node (lf 10805797013) (lf 837768497341087796) (lf 8191291225207982391364) (lf 10805797013)) (node (lf 105015911243935) (lf 9371981919621785370682) (lf 105015911243935) (lf 105015911243935)) (node (lf 614443) (lf 5903624713299868942348) (lf 614443) (lf 614443)) (node (lf 3391835) (lf 1153018271696814102) (lf 3391835) (lf 3391835))) (node (node (lf 88858040197222780681601030) (lf 138549069316216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980291) (lf 138546787582038) (lf 13758980291) (lf 13758980291)) (node (lf 2007251) (lf 1153049057351761932) (lf 2007251) (lf 2007251)) (node (lf 10604290102) (lf 7231862355198526914592) (lf 10604290102) (lf 10604290102)))) (node (node (node (lf 1006739467) (lf 139647037456438) (lf 8560172045895129923620) (lf 1006739467)) (node (lf 105015240155279) (lf 8486421107193269551156) (lf 105015240155279) (lf 105015240155279)) (node (lf 1613973) (lf 140752723279892) (lf 1613973) (lf 1613973)) (node (lf 3195139) (lf 7231799298206673846292) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 119855828041818) (lf 1153049059767681072) (lf 12013723795)) (node (lf 8120639541) (lf 1135026961187029046) (lf 8120639541) (lf 8120639541)) (node (lf 107598678076771388835266596) (lf 1022420481854636088) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391797) (lf 1153030366190682132) (lf 3391797) (lf 3391797))) (node (node (lf 88521357615255) (lf 138549069316150) (lf 140751447752784) (lf 88521357615255)) (node (lf 4094107681) (lf 1144026463994560588) (lf 4094107681) (lf 4094107681)) (node (lf 1941613) (lf 8559964867118130970636) (lf 1941613) (lf 1941613)) (node (lf 3359079) (lf 7674728322658879438870) (lf 3359079) (lf 3359079))) (node (node (lf 7046766631) (lf 918829986595913774) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 9371981942711529554020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980549861) (lf 7305586271203111387150) (lf 16980549861) (lf 16980549861)) (node (lf 10604306552) (lf 6936768493214165762080) (lf 10604306552) (lf 10604306552)))))) (node (node (node (node (node (lf 90119) (lf 139648581017726) (lf 792721501521838112) (lf 90119)) (node (lf 7046832169) (lf 95665028251694) (lf 7046832169) (lf 7046832169)) (node (lf 130306155323589) (lf 1144039658134372452) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007221) (lf 1153006176531857422) (lf 2007221) (lf 2007221))) (node (node (lf 10403045515) (lf 1026922978682372154) (lf 1153035864822644772) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 8043708256622689763380) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104422856248672278) (lf 1022420479572934678) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3416479) (lf 6493947549655459119124) (lf 3416479) (lf 3416479))) (node (node (lf 1220629) (lf 1135026961925505114) (lf 7674701319752812838968) (lf 1220629)) (node (lf 1515688) (lf 1135032458745249846) (lf 1515688) (lf 1515688)) (node (lf 9003074085041039229124) (lf 1022439173552586808) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473719) (lf 1044916484390486036) (lf 3473719) (lf 3473719))) (node (node (lf 122608365609119) (lf 981886983952089146) (lf 140753058463836) (lf 122608365609119)) (node (lf 1441185969645944864) (lf 1026932872743518284) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 8389501005) (lf 6125039685380314759180) (lf 8389501005) (lf 8389501005)) (node (lf 3309929) (lf 8560226081394077073430) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1335431) (lf 1035923580733145134) (lf 846764697050382368) (lf 1335431)) (node (lf 1433771) (lf 927837188803641390) (lf 1433771) (lf 1433771)) (node (lf 100949364581849158054887438) (lf 1022405085738827788) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1693419988264484920) (lf 7674593210272011567118) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1171471) (lf 1026932874152804428) (lf 1153024869840420902) (lf 1171471)) (node (lf 3959857203) (lf 8486529193584326639668) (lf 3959857203) (lf 3959857203)) (node (lf 68725718605901) (lf 1044959918455324698) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453))) (node (node (lf 86871553228934) (lf 126452897808486) (lf 140749837140024) (lf 86871553228934)) (node (lf 9224218816401005428890) (lf 918836586618650682) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1908841) (lf 1022439174357893188) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 7010483406417541988374) (lf 3227973) (lf 3227973))) (node (node (lf 1319071) (lf 981897979068366926) (lf 1319071) (lf 1319071)) (node (lf 125907840311491) (lf 981897975981359182) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523735087) (lf 7674593209172499939340) (lf 8523735087) (lf 8523735087)) (node (lf 3375481) (lf 7674584209669826576410) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1351813) (lf 927840488345157684) (lf 8191246169420499304480) (lf 1351813)) (node (lf 12685025421) (lf 9298194936729743179822) (lf 12685025421) (lf 12685025421)) (node (lf 8781587041621250719886) (lf 1022405085873045518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 114852565098911132447113276) (lf 8560136005003482988558) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3288473615) (lf 1026933973664432206) (lf 828759094633889840) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 102260353220662) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 140202699612367) (lf 1022421580024102948) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 792714904452071444) (lf 3277079) (lf 3277079))) (node (node (lf 14698143899) (lf 810743601041932334) (lf 1153049060572987452) (lf 14698143899)) (node (lf 1564735) (lf 981886980865081402) (lf 1564735) (lf 1564735)) (node (lf 15638249640) (lf 140752387334238) (lf 15638249640) (lf 15638249640)) (node (lf 3178833) (lf 6789149499130388987926) (lf 3178833) (lf 3178833))) (node (node (lf 11342749859) (lf 1144034162723766362) (lf 11342749859) (lf 11342749859)) (node (lf 5436416071) (lf 125351842578518) (lf 5436416071) (lf 5436416071)) (node (lf 958563) (lf 8560145011103226118156) (lf 958563) (lf 958563)) (node (lf 3408255) (lf 8560145018799807512602) (lf 3408255) (lf 3408255)))) (node (node (node (lf 335897) (lf 1144013270459334708) (lf 1153018272636338212) (lf 335897)) (node (lf 26941189316623) (lf 837768492509249588) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912791199888) (lf 1022408384810631188) (lf 114912791199888) (lf 114912791199888)) (node (lf 141304358756543) (lf 999877188910809102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14027202705) (lf 9060614230) (lf 1153029268558086192) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 1135020364117164086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843875) (lf 1022439172344627238) (lf 843875) (lf 843875)) (node (lf 3309861) (lf 1153024868632461332) (lf 3309861) (lf 3309861))) (node (node (lf 12684845197) (lf 98966650617908) (lf 1153049061109858372) (lf 12684845197)) (node (lf 139650796044462) (lf 1144016568390189114) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941707) (lf 7231790286609372577804) (lf 1941707) (lf 1941707)) (node (lf 3178845) (lf 828744800982728726) (lf 3178845) (lf 3178845))) (node (node (lf 127005338443943) (lf 7527082325669036064814) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197963) (lf 9298185953719744233562) (lf 13893197963) (lf 13893197963)) (node (lf 1859795) (lf 7231790287708884205582) (lf 1859795) (lf 1859795)) (node (lf 10604306518) (lf 8560027928508030550048) (lf 10604306518) (lf 10604306518))))) (node (node (node (node (lf 155659) (lf 95666437537838) (lf 6936804522011184791584) (lf 155659)) (node (lf 12416524455) (lf 7600896323561772761134) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697860) (lf 1144040757645934694) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147479) (lf 6789122473134578204686) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 102263641997370) (lf 1153049058962374692) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 9298086853637220974644) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51133398212635) (lf 124804636835862) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 6125039689778361270292) (lf 3547567) (lf 3547567))) (node (node (lf 1243022086067363844) (lf 1035953267547095140) (lf 882806688208945208) (lf 1243022086067363844)) (node (lf 33539064422427) (lf 8053981238) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892455) (lf 140754334187576) (lf 1892455) (lf 1892455)) (node (lf 3440955) (lf 1153049057888632852) (lf 3440955) (lf 3440955))) (node (node (lf 122606218076303) (lf 102265185566778) (lf 122606218076303) (lf 122606218076303)) (node (lf 4765294659) (lf 1035940072535146572) (lf 4765294659) (lf 4765294659)) (node (lf 16980484301) (lf 7010483400919983849484) (lf 16980484301) (lf 16980484301)) (node (lf 3285391) (lf 140747555438614) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 95666438078510) (lf 7305766425083811184672) (lf 1597579)) (node (lf 11745452195) (lf 95665565384750) (lf 11745452195) (lf 11745452195)) (node (lf 114912858300559) (lf 1022418279878557708) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007707) (lf 7010555459613533536270) (lf 1007707) (lf 1007707))) (node (node (lf 96217938911371) (lf 112158239719429) (lf 7674728331454972461094) (lf 96217938911371)) (node (lf 12148170899) (lf 9371972909123995729972) (lf 12148170899) (lf 12148170899)) (node (lf 1826911) (lf 1022413883174158368) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 8560027921910960783380) (lf 3244303) (lf 3244303))) (node (node (lf 2214797333) (lf 1144040757645852677) (lf 7674701321951836094524) (lf 2214797333)) (node (lf 8389107771) (lf 8486430117691059191866) (lf 8389107771) (lf 8389107771)) (node (lf 62129454243913) (lf 124807858061382) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162439) (lf 720658409925640214) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 113260301844558) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 9298194954321929224270) (lf 1630279) (lf 1630279)) (node (lf 16040911023) (lf 7231916387398939181068) (lf 16040911023) (lf 16040911023)) (node (lf 3473785) (lf 7231916395095520575514) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 1026919677798285319) (lf 8191291205416773091360) (lf 188423)) (node (lf 15906349221) (lf 9372080992216517935150) (lf 15906349221) (lf 15906349221)) (node (lf 1712209) (lf 1022418280012775438) (lf 1712209) (lf 1712209)) (node (lf 1139548161054703804) (lf 7674728318260832927758) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5435957261) (lf 113258624122958) (lf 7231970450385677025328) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 102262098051126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1144036915530023070) (lf 124805576359972) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195163) (lf 6936804515414115024916) (lf 3195163) (lf 3195163))) (node (node (lf 14698111115) (lf 981880386882322478) (lf 999903577189875774) (lf 14698111115)) (node (lf 4228309039) (lf 8486529196882861523002) (lf 4228309039) (lf 4228309039)) (node (lf 1007725) (lf 5534662810227242549260) (lf 1007725) (lf 1007725)) (node (lf 3293521) (lf 747680007689912342) (lf 3293521) (lf 3293521))) (node (node (lf 125906229436579) (lf 1135032461027147876) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 126451354222678) (lf 7047094345) (lf 7047094345)) (node (lf 974931) (lf 7674737324360576057356) (lf 974931) (lf 974931)) (node (lf 3539327) (lf 8560226083593100328986) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1187975) (lf 126450682740741) (lf 8560118002699601379364) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 837768494254080052) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728707) (lf 1022421578950361108) (lf 1728707) (lf 1728707)) (node (lf 9445881521099734106302) (lf 1153049057485979662) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1812111379) (lf 138547525812310) (lf 8191291214212866113584) (lf 1812111379)) (node (lf 31339772813353) (lf 7516897334) (lf 31339772813353) (lf 31339772813353)) (node (lf 1859747) (lf 936845486160740400) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 1153025968144105492) (lf 3260711) (lf 3260711))) (node (node (lf 12684796045) (lf 112160789856310) (lf 1153035867104346182) (lf 12684796045)) (node (lf 4228358201) (lf 927853681478058060) (lf 4228358201) (lf 4228358201)) (node (lf 1958091) (lf 1153002877862707212) (lf 1958091) (lf 1958091)) (node (lf 3162463) (lf 7231970436092025864214) (lf 3162463) (lf 3162463))) (node (node (lf 1035920284480454790) (lf 8412526041208705155118) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 1135026961187209306) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 8559955861018387841038) (lf 2007157) (lf 2007157)) (node (lf 125354929872996) (lf 7231871362397781671968) (lf 125354929872996) (lf 125354929872996))))) (node (node (node (node (lf 548883) (lf 927837189676056622) (lf 7674674284960909033504) (lf 548883)) (node (lf 15637749925) (lf 837765195719196718) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027648652) (lf 138546787582064) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523800631) (lf 7674566188674247294990) (lf 8523800631) (lf 8523800631))) (node (node (lf 1207006482449645572) (lf 1144016568860000314) (lf 6936804525309719674918) (lf 1207006482449645572)) (node (lf 7583703081) (lf 1135006070466068532) (lf 7583703081) (lf 7583703081)) (node (lf 104576584816600607743361050) (lf 1022407285701640218) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 7010483405318030360596) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 125353386180708) (lf 8191246182614638837816) (lf 1237015)) (node (lf 94905178115550791936065562) (lf 139646433427510) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214782563297027211302) (lf 1022439173821022268) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 6789095455934860443670) (lf 3350935) (lf 3350935))) (node (node (lf 122608365592719) (lf 112160789938252) (lf 122608365592719) (lf 122608365592719)) (node (lf 14161600707) (lf 1144026463994773580) (lf 14161600707) (lf 14161600707)) (node (lf 7584211047) (lf 720652912367501324) (lf 7584211047) (lf 7584211047)) (node (lf 3457393) (lf 6789122479731647971354) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7158066364012550996100) (lf 1135002772669693998) (lf 7305793446681575456800) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 9371927869829187059758) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 1022425976460066828) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056411) (lf 1153018271159943182) (lf 2056411) (lf 2056411))) (node (node (lf 6420178585566483398790) (lf 1135019264605519879) (lf 1153035864956862502) (lf 6420178585566483398790)) (node (lf 1482805) (lf 98964100481076) (lf 1482805) (lf 1482805)) (node (lf 69825364418639) (lf 1022431475360464928) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195157) (lf 7674593213570546450452) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707979) (lf 139647037456496) (lf 1153029269363392572) (lf 50031738707979)) (node (lf 12685107381) (lf 9371873833230728282170) (lf 12685107381) (lf 12685107381)) (node (lf 62129454227497) (lf 124808529150032) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293511) (lf 6493992586751244533782) (lf 3293511) (lf 3293511))) (node (node (lf 12013887651) (lf 125354929586262) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 1144027563506401358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722499121) (lf 1153018271025725452) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391869) (lf 6936804518712649908250) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1237127) (lf 98964099989509) (lf 140748226527264) (lf 1237127)) (node (lf 1062952877965000868) (lf 981883680853508148) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62127843418185) (lf 1022431474152505358) (lf 62127843418185) (lf 62127843418185)) (node (lf 14093884496544902398014) (lf 891790797719519246) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9731956877) (lf 1144027563976278094) (lf 7305766433879904206896) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 112155958018102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14966988961) (lf 1022413883576811558) (lf 14966988961) (lf 14966988961)) (node (lf 3211553) (lf 7674674278363839266836) (lf 3211553) (lf 3211553))) (node (node (lf 120407194820747) (lf 95668115800110) (lf 7674737355146901635140) (lf 120407194820747)) (node (lf 69823216705591) (lf 1035930176393625658) (lf 69823216705591) (lf 69823216705591)) (node (lf 909387) (lf 7674485122781442850828) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 7231916392896497319958) (lf 3424599) (lf 3424599))) (node (node (lf 8412526037914533249156) (lf 10604183664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5167996939) (lf 8053981270) (lf 5167996939) (lf 5167996939)) (node (lf 111830139851395718072385586) (lf 1153035863212032012) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 9060679685) (lf 6493992592248802672672) (lf 9060679685) (lf 9060679685)))) (node (node (node (lf 1384593) (lf 138547391594550) (lf 7231979450987862016036) (lf 1384593)) (node (lf 97318524510351) (lf 7600977391653600460852) (lf 97318524510351) (lf 97318524510351)) (node (lf 1728709) (lf 124804502618132) (lf 1728709) (lf 1728709)) (node (lf 17249067261) (lf 6493929535256949604372) (lf 17249067261) (lf 17249067261))) (node (node (lf 12013707411) (lf 1026940570868416602) (lf 1044931877553274928) (lf 12013707411)) (node (lf 8120639543) (lf 1035947767908483126) (lf 8120639543) (lf 8120639543)) (node (lf 64328745918533) (lf 140752723509296) (lf 64328745918533) (lf 64328745918533)) (node (lf 3522863) (lf 8560172037099036901396) (lf 3522863) (lf 3522863))) (node (node (lf 103364831690892) (lf 125354929586230) (lf 1153049061244076102) (lf 103364831690892)) (node (lf 4228325409) (lf 112157702930508) (lf 4228325409) (lf 4228325409)) (node (lf 2056395) (lf 6493929530858903093260) (lf 2056395) (lf 2056395)) (node (lf 3391845) (lf 7674701301061115166742) (lf 3391845) (lf 3391845))) (node (node (lf 2751782949) (lf 9297969756748374245422) (lf 2751782949) (lf 2751782949)) (node (lf 59929625501773) (lf 9372081016405773746266) (lf 59929625501773) (lf 59929625501773)) (node (lf 8389566565) (lf 6124994650483552600078) (lf 8389566565) (lf 8389566565)) (node (lf 10604306544) (lf 8560036935707285307424) (lf 10604306544) (lf 10604306544))))) (node (node (node (node (lf 1335429) (lf 981880385204600878) (lf 1153022670414479392) (lf 1335429)) (node (lf 8560118009301034123428) (lf 918829987267182638) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232238784527) (lf 1022395190134030348) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114783975) (lf 6493992582353198022670) (lf 17114783975) (lf 17114783975))) (node (node (lf 13758472331) (lf 927853682484691020) (lf 1153022670817132582) (lf 13758472331)) (node (lf 11879702673) (lf 981883682330198068) (lf 11879702673) (lf 11879702673)) (node (lf 1126021967331868826) (lf 1022424877887946778) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178765) (lf 720657310414012436) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546404981246148614) (lf 1135032459483644004) (lf 8560226100085774745656) (lf 84023517546404981246148614)) (node (lf 105015911276699) (lf 8043699252721969889338) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076870068535266394310) (lf 124807321190462) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473729) (lf 6125039690877872898070) (lf 3473729) (lf 3473729))) (node (node (lf 8191210140627843104910) (lf 112160790151244) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 1026933971449725006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523735143) (lf 6936714439023520940044) (lf 8523735143) (lf 8523735143)) (node (lf 3424627) (lf 720660608948895770) (lf 3424627) (lf 3424627)))) (node (node (node (lf 303109) (lf 98965106638900) (lf 8560172043696106668064) (lf 303109)) (node (lf 11476967565) (lf 9298185929530488422446) (lf 11476967565) (lf 11476967565)) (node (lf 122609439662223) (lf 140752723214348) (lf 122609439662223) (lf 122609439662223)) (node (lf 14020088513050675347548) (lf 8191183109130111352846) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7600842271574514024582) (lf 113258623844430) (lf 6936804530807277813808) (lf 7600842271574514024582)) (node (lf 33538661720085) (lf 1144013269855305780) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967070879) (lf 140752723378208) (lf 14967070879) (lf 14967070879)) (node (lf 3326229) (lf 7010555462912068419604) (lf 3326229) (lf 3326229))) (node (node (lf 1270064576834265098) (lf 139646903238776) (lf 1153035866433257532) (lf 1270064576834265098)) (node (lf 1548469) (lf 102262635151418) (lf 1548469) (lf 1548469)) (node (lf 128108608659625) (lf 124809468690524) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457357) (lf 7674584207470803320854) (lf 3457357) (lf 3457357))) (node (node (lf 10773348921001831055364) (lf 1026940572411920474) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 126457193447558) (lf 119854284357718) (lf 126457193447558) (lf 126457193447558)) (node (lf 13577312605488510795824) (lf 1153022669072302092) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3506557) (lf 1153022670011826202) (lf 3506557) (lf 3506557)))) (node (node (node (lf 204807) (lf 1135006071070359604) (lf 7674593222366639472676) (lf 204807)) (node (lf 1062952877964951692) (lf 1135006070465806388) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 12396716465226405969936) (lf 1022399588717477908) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141304358953183) (lf 936826793993306126) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805715085) (lf 125353251864662) (lf 7674728336952530599984) (lf 10805715085)) (node (lf 31339772698647) (lf 1144026463994478646) (lf 31339772698647) (lf 31339772698647)) (node (lf 2105505) (lf 1022424878693253158) (lf 2105505) (lf 2105505)) (node (lf 3178789) (lf 1153022669609173012) (lf 3178789) (lf 3178789))) (node (node (lf 10805797005) (lf 918833290633904180) (lf 8560226106682844512324) (lf 10805797005)) (node (lf 140200551866543) (lf 102262635364410) (lf 140200551866543) (lf 140200551866543)) (node (lf 109412288176133264657432618) (lf 6051198665889813790732) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440987) (lf 6936804516513626652694) (lf 3440987) (lf 3440987))) (node (node (lf 88859811084653856798556166) (lf 139648580960376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 139646433427542) (lf 14698520779) (lf 14698520779)) (node (lf 2007219) (lf 5903624714399380570126) (lf 2007219) (lf 2007219)) (node (lf 10604306486) (lf 7305649331493499338784) (lf 10604306486) (lf 10604306486)))) (node (node (node (lf 1812045835) (lf 918836587625283642) (lf 1153029267752779812) (lf 1812045835)) (node (lf 131403519221903) (lf 918833287546896436) (lf 131403519221903) (lf 131403519221903)) (node (lf 2007189) (lf 1022401787874983958) (lf 2007189) (lf 2007189)) (node (lf 3227907) (lf 7305586274501646270484) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 119854821228549) (lf 7010609525898806263864) (lf 14161207443)) (node (lf 8120639513) (lf 1144034160575987766) (lf 8120639513) (lf 8120639513)) (node (lf 130307766132933) (lf 1022421581366280248) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424565) (lf 936830092528189460) (lf 3424565) (lf 3424565))) (node (node (lf 88521357615247) (lf 139648580960310) (lf 8560289163674697580624) (lf 88521357615247)) (node (lf 4094042145) (lf 8412697194487219961932) (lf 4094042145) (lf 4094042145)) (node (lf 7584194661) (lf 1153003977374351372) (lf 7584194661) (lf 7584194661)) (node (lf 3408231) (lf 7674737329858134196246) (lf 3408231) (lf 3408231))) (node (node (lf 3288670245) (lf 95663283421230) (lf 3288670245) (lf 3288670245)) (node (lf 100344827885064449117683724) (lf 125352379547748) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2072821) (lf 7674521152677973508110) (lf 2072821) (lf 2072821)) (node (lf 138549069316101) (lf 7010555469509138186272) (lf 138549069316101) (lf 138549069316101)))))) (node (node (node (node (node (lf 155655) (lf 139648581034110) (lf 8191147090228696973344) (lf 155655)) (node (lf 7046897705) (lf 95665565122606) (lf 7046897705) (lf 7046897705)) (node (lf 114912724033677) (lf 9372081021903331885156) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 6051252710184853962766) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 1035930177802911802) (lf 1044925280483508260) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 8486430114392524308532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1794139) (lf 1022424877619511318) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 6789095454835348815892) (lf 3449251) (lf 3449251))) (node (node (lf 1243006692703223812) (lf 1144034161046044762) (lf 8560145035292481929272) (lf 1243006692703223812)) (node (lf 12416614568) (lf 1144039658134208566) (lf 12416614568) (lf 12416614568)) (node (lf 9003074085041039229092) (lf 1044959920468590648) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522871) (lf 140747421220884) (lf 3522871) (lf 3522871))) (node (node (lf 105014032031895) (lf 1026922980225876026) (lf 1153049062854688862) (lf 105014032031895)) (node (lf 1441185969377509408) (lf 1026932873280389196) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 16980484325) (lf 6493974566855176880140) (lf 16980484325) (lf 16980484325)) (node (lf 3359083) (lf 1153035863883120662) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597575) (lf 1035923580867362862) (lf 8191201133424225517600) (lf 1597575)) (node (lf 1400995) (lf 9298086850338686091310) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 1022407284762116108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1693419988130267192) (lf 8191102044336818536462) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 9961448974183116652550) (lf 1035940071326973957) (lf 7674701309857208188966) (lf 9961448974183116652550)) (node (lf 3959873587) (lf 1026919678603984948) (lf 3959873587) (lf 3959873587)) (node (lf 191321265094732) (lf 140752723329050) (lf 191321265094732) (lf 191321265094732)) (node (lf 3326221) (lf 6789140490831622602772) (lf 3326221) (lf 3326221))) (node (node (lf 1677910037) (lf 126452763656294) (lf 8560289150480558047288) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 9298077849736501100602) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243941) (lf 1044959921273897028) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260741) (lf 7231844335302459260950) (lf 3260741) (lf 3260741))) (node (node (lf 1319057) (lf 1026933975342153806) (lf 1319057) (lf 1319057)) (node (lf 15369543875) (lf 9298140911126400680014) (lf 15369543875) (lf 15369543875)) (node (lf 7449731119) (lf 8560036924712169029644) (lf 7449731119) (lf 7449731119)) (node (lf 3408249) (lf 7674593216869081333786) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1613957) (lf 981883683739484212) (lf 8560181050895361425440) (lf 1613957)) (node (lf 15906349233) (lf 95665565597742) (lf 15906349233) (lf 15906349233)) (node (lf 8781650092566125297806) (lf 1022407284896333838) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153060609606975724) (lf 1153024868229808142) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5435957263) (lf 1035941170838618117) (lf 8191183127821809025072) (lf 5435957263)) (node (lf 99517816152213) (lf 981886979388424246) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245034143) (lf 1022425978070679588) (lf 122610245034143) (lf 122610245034143)) (node (lf 3293463) (lf 8191147083631627206676) (lf 3293463) (lf 3293463))) (node (node (lf 12550627475) (lf 918829992099020846) (lf 891817185998585918) (lf 12550627475)) (node (lf 4228341815) (lf 981886981401952314) (lf 4228341815) (lf 4228341815)) (node (lf 15638233256) (lf 140752723886174) (lf 15638233256) (lf 15638233256)) (node (lf 3211601) (lf 7231871356900223533078) (lf 3211601) (lf 3211601))) (node (node (lf 125905424130211) (lf 1035953269224816740) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028807) (lf 125352379449430) (lf 7047028807) (lf 7047028807)) (node (lf 958547) (lf 7674728317161321299980) (lf 958547) (lf 958547)) (node (lf 3441023) (lf 7674728324857902694426) (lf 3441023) (lf 3441023)))) (node (node (node (lf 598041) (lf 112159112134710) (lf 7231952429390097743908) (lf 598041)) (node (lf 34637904994319) (lf 8043618184630142189620) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 1022413882368851988) (lf 1728595) (lf 1728595)) (node (lf 140204310257855) (lf 140747018567694) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7674638256168252850316) (lf 8926462038) (lf 7674737344151785357360) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 1144027563506122806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876195) (lf 1044959919260631078) (lf 1876195) (lf 1876195)) (node (lf 3162407) (lf 7305766418486741418004) (lf 3162407) (lf 3162407))) (node (node (lf 10805747853) (lf 98966650683444) (lf 936857580318883910) (lf 10805747853)) (node (lf 139650796044446) (lf 9372080998813587701818) (lf 139650796044446) (lf 139650796044446)) (node (lf 1941675) (lf 7674512144379207122956) (lf 1941675) (lf 1941675)) (node (lf 3195229) (lf 8191183113528157863958) (lf 3195229) (lf 3195229))) (node (node (lf 127005338427555) (lf 7600869301964008489006) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698504387) (lf 9298194960918998990938) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 7674512145478718750734) (lf 1859763) (lf 1859763)) (node (lf 119857371365381) (lf 1153011675298037792) (lf 119857371365381) (lf 119857371365381))))) (node (node (node (node (lf 286731) (lf 95666571755566) (lf 7010591498306157215776) (lf 286731)) (node (lf 15637749927) (lf 837765193974366254) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 1135033558257041510) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147447) (lf 6936696425724523053070) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 102263642062906) (lf 6789194543922755797030) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1035926877187522612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961290) (lf 1022439171270885398) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 6493974571253223391252) (lf 3383707) (lf 3383707))) (node (node (lf 12147925139) (lf 1035953267681312868) (lf 8191237175415384080440) (lf 12147925139)) (node (lf 94905178124558541550665770) (lf 138546787516470) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731273252903) (lf 1022424880169648188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 5903651740395191353366) (lf 3473723) (lf 3473723))) (node (node (lf 105014031999119) (lf 1135009371282964538) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 9298194953222417596492) (lf 13356277955) (lf 13356277955)) (node (lf 2072813) (lf 7231844329804901122060) (lf 2072813) (lf 2072813)) (node (lf 3375473) (lf 8560289131788860375062) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335443) (lf 95666572296238) (lf 7674701306558673305632) (lf 1335443)) (node (lf 12550791339) (lf 1135002771931185198) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967751) (lf 1022420478901846028) (lf 131405666967751) (lf 131405666967751)) (node (lf 1007675) (lf 7231916388498450808846) (lf 1007675) (lf 1007675))) (node (node (lf 113810124955787) (lf 112159112495180) (lf 7674737338654227218470) (lf 113810124955787)) (node (lf 12550824099) (lf 1035926877858742324) (lf 12550824099) (lf 12550824099)) (node (lf 52232909938767) (lf 1022420480244023328) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 6494001592850987663380) (lf 3260687) (lf 3260687))) (node (node (lf 3825410069) (lf 138547391594608) (lf 8560145037491505184828) (lf 3825410069)) (node (lf 68723570860085) (lf 927843785336537146) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243881) (lf 1022439174492110918) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211591) (lf 8191075027137100775446) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 1135020366399242318) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 9371981930616901648462) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718415) (lf 7674638245168773726220) (lf 17114718415) (lf 17114718415)) (node (lf 3187075) (lf 7674638252865355120666) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 1035926877187244037) (lf 8560226086891635212320) (lf 319495)) (node (lf 15906152589) (lf 837768490630168628) (lf 15906152589) (lf 15906152589)) (node (lf 62127843434573) (lf 1022424877082640398) (lf 62127843434573) (lf 62127843434573)) (node (lf 2089087) (lf 8191237152325639897102) (lf 2089087) (lf 2089087))) (node (node (lf 3288604689) (lf 113258758340686) (lf 7674692308155511570480) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 102262634922038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827025) (lf 1022439172210409508) (lf 1827025) (lf 1827025)) (node (lf 3244315) (lf 7010591491709087449108) (lf 3244315) (lf 3244315))) (node (node (lf 14698373275) (lf 1026916383156109358) (lf 140750239793214) (lf 14698373275)) (node (lf 8523341879) (lf 1026922977138868282) (lf 8523341879) (lf 8523341879)) (node (lf 893003) (lf 5903597691702104670220) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 8191102048734865047574) (lf 3342673) (lf 3342673))) (node (node (lf 12148088997) (lf 1144039660281905252) (lf 12148088997) (lf 12148088997)) (node (lf 1663051) (lf 126451891093590) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1153030365653811212) (lf 974899) (lf 974899)) (node (lf 9060139013) (lf 1153035864151556122) (lf 9060139013) (lf 9060139013)))) (node (node (node (lf 1384583) (lf 8926396470) (lf 7231970443788607258660) (lf 1384583)) (node (lf 91277957943850287122169870) (lf 837768494790950964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728659) (lf 1022424877485293588) (lf 1728659) (lf 1728659)) (node (lf 9445881521099733975230) (lf 5903633724897170210836) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1812127763) (lf 139646903238742) (lf 8560226095687728234544) (lf 1812127763)) (node (lf 66524279136309) (lf 8053768246) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 124806381666352) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 7305793440084505690132) (lf 3309863) (lf 3309863))) (node (node (lf 846764701211852940) (lf 113260301500470) (lf 999907975236386886) (lf 846764701211852940)) (node (lf 4228358193) (lf 9298086866831360507980) (lf 4228358193) (lf 4228358193)) (node (lf 1958059) (lf 5903633720499123699724) (lf 1958059) (lf 1958059)) (node (lf 3244383) (lf 7674692293861860409366) (lf 3244383) (lf 3244383))) (node (node (lf 1035923583082487942) (lf 8486313017503677579310) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132727140427) (lf 1144034160576168026) (lf 51132727140427) (lf 51132727140427)) (node (lf 8389599349) (lf 1153002877996924942) (lf 8389599349) (lf 8389599349)) (node (lf 126454441230341) (lf 7305658338692754096160) (lf 126454441230341) (lf 126454441230341))))) (node (node (node (node (lf 77978150488493595035746308) (lf 927837189810274350) (lf 828750298540867616) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 837765196256067630) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 139646433427568) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 8191075022739054264334) (lf 7986798679) (lf 7986798679))) (node (node (lf 1207006482650996740) (lf 1144016568389681159) (lf 7010591501604692099110) (lf 1207006482650996740)) (node (lf 7583703057) (lf 1144013269855027252) (lf 7583703057) (lf 7583703057)) (node (lf 104576584825607806998102042) (lf 1022408385213284378) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 7231844334202947633172) (lf 3260681) (lf 3260681))) (node (node (lf 47832447000599) (lf 125352379449349) (lf 8560181064089500958776) (lf 47832447000599)) (node (lf 94905178124557991190806554) (lf 1144052852273938486) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108608413863) (lf 1044959920737026108) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375425) (lf 7674539171474529533974) (lf 3375425) (lf 3375425))) (node (node (lf 7010483411371519295630) (lf 981896879556739148) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8338874188302428700867) (lf 1135019264605880396) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523751535) (lf 8191075021639542636556) (lf 8523751535) (lf 8523751535)) (node (lf 3482023) (lf 6936696432321592819738) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 1144009971790233646) (lf 7674728328156437577760) (lf 1089541)) (node (lf 12685025451) (lf 8486529190285791756334) (lf 12685025451) (lf 12685025451)) (node (lf 122609439695047) (lf 1022431474018287628) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056379) (lf 6936804512115580141582) (lf 2056379) (lf 2056379))) (node (node (lf 7600770206283894702214) (lf 1135019265344110668) (lf 999890383050342438) (lf 7600770206283894702214)) (node (lf 33538930286629) (lf 1135006070466281524) (lf 33538930286629) (lf 33538930286629)) (node (lf 1576329145188302926) (lf 124805307924512) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3227925) (lf 8560036929110215540756) (lf 3227925) (lf 3227925))) (node (node (lf 1270046982567772170) (lf 138546787581957) (lf 7674737350748855124028) (lf 1270046982567772170)) (node (lf 1548475) (lf 981886979388653626) (lf 1548475) (lf 1548475)) (node (lf 66528037642313) (lf 1022439175163199568) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 6789140491931134230550) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 10604118102) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 1135020364117508174) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454063665) (lf 7231952416195958210572) (lf 62129454063665) (lf 62129454063665)) (node (lf 3416479) (lf 7231952423892539605018) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 98964972961844) (lf 8560289137286418513952) (lf 1368199)) (node (lf 1062946280492531852) (lf 1026919677798301748) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62127843418129) (lf 1044959917650018318) (lf 62127843418129) (lf 62127843418129)) (node (lf 14093884496544365527102) (lf 8191246159524894654478) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805715087) (lf 1144027564110495822) (lf 7674701315354766327856) (lf 10805715087)) (node (lf 9002857885867424645268) (lf 112157702848566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17248805025) (lf 1022418281623388198) (lf 17248805025) (lf 17248805025)) (node (lf 3244321) (lf 828743701471100948) (lf 3244321) (lf 3244321))) (node (node (lf 120409073901723) (lf 1135002774213197870) (lf 8191246189211708604484) (lf 120409073901723)) (node (lf 69823216705583) (lf 1035930176930496570) (lf 69823216705583) (lf 69823216705583)) (node (lf 909355) (lf 8190993956846249820172) (lf 909355) (lf 909355)) (node (lf 3473751) (lf 7674638250666331865110) (lf 3473751) (lf 3473751))) (node (node (lf 1368103) (lf 138549069316208) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 138546787516502) (lf 6107553867) (lf 6107553867)) (node (lf 2023669) (lf 140746884349964) (lf 2023669) (lf 2023669)) (node (lf 95668115922990) (lf 6789140497428692369440) (lf 95668115922990) (lf 95668115922990)))) (node (node (node (lf 92368641507460) (lf 138547525812278) (lf 7674701308757696561188) (lf 92368641507460)) (node (lf 105015240155303) (lf 918833285802065972) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728661) (lf 1022439171136667668) (lf 1728661) (lf 1728661)) (node (lf 17249059068) (lf 6789077440436839301140) (lf 17249059068) (lf 17249059068))) (node (node (lf 14161191059) (lf 1035947767908483077) (lf 140749300269104) (lf 14161191059)) (node (lf 66524279136281) (lf 119854284357686) (lf 66524279136281) (lf 66524279136281)) (node (lf 107598678076773038304280644) (lf 140749300523056) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260721) (lf 7674737328758622568468) (lf 3260721) (lf 3260721))) (node (node (lf 103364428988556) (lf 10604118070) (lf 999913472794525776) (lf 103364428988556)) (node (lf 4228259873) (lf 112158239801420) (lf 4228259873) (lf 4228259873)) (node (lf 1663147) (lf 6789077436038792790028) (lf 1663147) (lf 1663147)) (node (lf 3424613) (lf 855766398747000854) (lf 3424613) (lf 3424613))) (node (node (lf 3288670247) (lf 9371756733043346669614) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140365) (lf 1035953266674679908) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389566517) (lf 6493929531958414721038) (lf 8389566517) (lf 8389566517)) (node (lf 10604183557) (lf 1153012774809681952) (lf 10604183557) (lf 10604183557))))) (node (node (node (node (lf 1597573) (lf 981880385338818606) (lf 7010609512704666730528) (lf 1597573)) (node (lf 1400875) (lf 9298077843139431333934) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 1022398488668962828) (lf 43435743043599) (lf 43435743043599)) (node (lf 1693419988264583272) (lf 7674584203072756809742) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187981) (lf 112159112216652) (lf 7231970444888118886438) (lf 1187981)) (node (lf 97318457376912) (lf 981883682867068980) (lf 97318457376912) (lf 97318457376912)) (node (lf 1126021967331803290) (lf 1022425977399590938) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195149) (lf 8191075026037589147668) (lf 3195149) (lf 3195149))) (node (node (lf 86871553228934) (lf 1144039658604183652) (lf 1153035866164822072) (lf 86871553228934)) (node (lf 105015911211163) (lf 8412634134196832010298) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870068535266394278) (lf 1022425980218163268) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522881) (lf 6493974572352735019030) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627843072142) (lf 112160790216780) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953940559313576148996) (lf 113257214558286) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927759) (lf 7231862344203410636812) (lf 7449927759) (lf 7449927759)) (node (lf 3473779) (lf 8191075029336124031002) (lf 3473779) (lf 3473779)))) (node (node (node (lf 565253) (lf 837768495797583924) (lf 1153029267484344352) (lf 565253)) (node (lf 12684976269) (lf 9371972905825460846638) (lf 12684976269) (lf 12684976269)) (node (lf 131405532684431) (lf 1022398488803180558) (lf 131405532684431) (lf 131405532684431)) (node (lf 14020088513050675347516) (lf 8560117990604973473806) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1187857) (lf 113258758062158) (lf 7010591507102250238000) (lf 1187857)) (node (lf 93089501971846011145191444) (lf 9372080995515052818484) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 17114587343) (lf 1022408385884373028) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 7231916391796985692180) (lf 3162391) (lf 3162391))) (node (node (lf 10671579283) (lf 139647037456504) (lf 999902477678247996) (lf 10671579283)) (node (lf 16980091061) (lf 1135009369000951866) (lf 16980091061) (lf 16980091061)) (node (lf 15638249700) (lf 127558583386204) (lf 15638249700) (lf 15638249700)) (node (lf 3408207) (lf 738672808435154966) (lf 3408207) (lf 3408207))) (node (node (lf 88255274414891845003001860) (lf 119857371545690) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126457663250566) (lf 1135026961187029078) (lf 126457663250566) (lf 126457663250566)) (node (lf 13577312605488242360368) (lf 7674692288364302270476) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3539325) (lf 7231970438291049119770) (lf 3539325) (lf 3539325)))) (node (node (node (lf 204817) (lf 1135006070465789959) (lf 6789194542823244169252) (lf 204817)) (node (lf 1433647) (lf 1144013269854765108) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 1022401787740766228) (lf 14027448525) (lf 14027448525)) (node (lf 141304358953151) (lf 8191291195521168441358) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11879456909) (lf 125353386082390) (lf 882802290162434096) (lf 11879456909)) (node (lf 34638307680279) (lf 981897974504865846) (lf 34638307680279) (lf 34638307680279)) (node (lf 17248690337) (lf 1022425978204897318) (lf 17248690337) (lf 17248690337)) (node (lf 3195173) (lf 7231970434992514236436) (lf 3195173) (lf 3195173))) (node (node (lf 12684894363) (lf 927840489888661556) (lf 1153035866970128452) (lf 12684894363)) (node (lf 140200551866527) (lf 1135009369001164858) (lf 140200551866527) (lf 140200551866527)) (node (lf 1958125) (lf 6493920523659648335884) (lf 1958125) (lf 1958125)) (node (lf 3473755) (lf 7231952421693516349462) (lf 3473755) (lf 3473755))) (node (node (lf 88859811120682653817520134) (lf 1144052854421438588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 1144052852273938518) (lf 13758980235) (lf 13758980235)) (node (lf 2023651) (lf 6493920524759159963662) (lf 2023651) (lf 2023651)) (node (lf 102265185673274) (lf 7674584212968361459744) (lf 102265185673274) (lf 102265185673274)))) (node (node (node (lf 1812062219) (lf 927843786880041018) (lf 7674737337554715590692) (lf 1812062219)) (node (lf 105015105904783) (lf 918833288083767348) (lf 105015105904783) (lf 105015105904783)) (node (lf 134154513055892) (lf 1022405086409916438) (lf 134154513055892) (lf 134154513055892)) (node (lf 3260675) (lf 7674521155976508391444) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 119855693889626) (lf 7674692312553558081592) (lf 12013756563)) (node (lf 12416614568) (lf 1035953265466703926) (lf 12416614568) (lf 12416614568)) (node (lf 134705812644037) (lf 1022425979412856888) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522869) (lf 8191291198819703324692) (lf 3522869) (lf 3522869))) (node (node (lf 88521357582479) (lf 918836589168787514) (lf 1153043564356943952) (lf 88521357582479)) (node (lf 3825606689) (lf 981896876469731404) (lf 3825606689) (lf 3825606689)) (node (lf 8389533805) (lf 5903651734897633214476) (lf 8389533805) (lf 8389533805)) (node (lf 3424615) (lf 8191246163922941165590) (lf 3424615) (lf 3424615))) (node (node (lf 3825541157) (lf 981880382318624814) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 1135032458745348196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980549813) (lf 675618015605342222) (lf 16980549813) (lf 16980549813)) (node (lf 138549069389948) (lf 7231916398394055458848) (lf 138549069389948) (lf 138549069389948)))))))
set_option maxRecDepth 524288 in
private def p31220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2904c63706be19ca8e1c2292386484c55e84ad0c6e259c1af86730bc648228e1ca9324262af425686370ada16bc54584af153e259c0ab835f23860c9a139c63d0bea09cc554524f8f1e16f2926c5a50c5618541ac8652a4970f941f08034a433486454f52498286259a923c661248b18ac308859d0ca514562728514a427484c5458155153e12c4549524386ba19b2920c20f0412141a91fc4e909da07aa3c3c68f0f0e15723b0c55d0f661f0c3c3468b8d161d8291ec5852477129491cc4b30c5648dc31e87b30d1e1d643e091b4a46f12cc1eb85a30c56170c2e38651238a123a91ac7b70eb548c61f49230a4670d6c4b3523187ce00d2326c58b0c6e0ce42fd864c87b70f7c1ed8034a38b47143ad522f8d0e1f1a916c5cd0ca148ae27584ed006948a690e8650a44f184c25a8650a44b1eec39ec7970e79488e3da87b70f2148868c8878ea3df16448f550d98f8a1a143ad87c10d1e1ecc252863d0b8e123a86ac5971c5b18ac329470b829e29fc2528a9e883f139c2fd85870a0d09ce273858b23d5079e1398abd2402157c0f3820923de2aec105856f083e161453f86f58146095a330d2050f81107e2af856903ce083c10491ef157619841398abd243a18a410585930ade194c3e0868f0f66107c31f46618bda17d42838aa884e747bc55d81e70412082c03a85930ade157c0eb88590b5e16c42d48a8b156a27cc558857f14b607c4015803301720eec1a6827314de1984344c35f12cd198655a85b113e616bc54582931c5a435421090db0cc24362139c6190c5208841538273061e107e194825484e71394385870f0d0a1a24378877d0f1609cc28a841f0ab91a3634686f4a3df157c2b781e7068647ba908c5b3151548061a78a5a8de70de417246878f561dfa2b5c22104d9079e0eb9201035a15ac54f86f313e6079c2d985b115162af42598ab51562184427285930ca21f1c343877f0a26149c5548601242146668cc855ca4170ebc28a46f384be1bcc55e88590b5207ba3c4c7810f2e1d5a379c56b153e18b40eb921d0f1212b42598a8b0b562ac455a829306a213942c9856d0ca61f043e387c90d1e1a1c344878f0efe1bcc28a826d04e20eb42a880a5088611342de4789a40248742b58a9f0c5a06b42c981d7156a48843c4855b06a2482a910c25f0ade157c12a825b243f037c14f521d8c2a296a3c4c3290ad62a7c3169201035a164c2b7855f03ae0cdc537822106ae19643e287c90d0a1a2438587890de60c3c13685d1052215741a182571576028c2c28a7ea41b028c12d456ba40206cc9068ab10b5a16ac2d489f315162af42b5921b897a259a90ac2a7061d15ae2b59213896a2a4a2b5ca5b0c2a18ac90a85930cb21f14342870b08d6296c2b6856b094604cc9098a6f2433055c4b3521384420a9c18b520da41a186452d52118ad2157c908520d8a1a48345548545242548369068abb156a139490081ad0b26075c29385f50a261dec347878f0f6615fc31485930ade157c31f85bb06520a4412a5213a40206b42b4855f0c02141a906c4e5240206cc0d6859303ae484c2898525241a2aa490bc527156948362b4855f241948562b7856b2429484e3bf86870f8e484a90ac34506ae259c5378157064d484e2c9856d0ad615a42af846b0bfa17ac24d86470cba12b455e86518c561942908c5450a0d480642c9200a41f17f4323520d8bf6141a905c6590f921a24379829304d948260a18326a40f1d64902c7c30f65480e3cb86f2a40307a42d681eca3ff015c0f485ad23a547f63c68696a3f70e3c1dd42d7808a08240d681d4859b0b342ee82d6a3f3015c105827703d104f635a813b8f621b5207bc13d001a04ea07ac0f701ea17aa8fbc2a9064110be2178464a3eb47d47fc8207201147d610182052035478e28b91e28a3313a428c8578a3e7181416851f180b20e4c1ec83b8a3df082c1048254a3db47b481e83c9209d40d681a83c5078640da81ad041079240d221bc43707260ee28f6c3cd079640da8f5c637045215e28f0c22523c147a600880010735478e02b91e2a3cf015c1068076a3cb0d8c2d883669d2705840b28e92a3c707b401983bca3c316b414451df80b201da8eed05b0b6e41428edd0570cca416a8ecc4e90c6618742f551d78b22095236fc7b10dbd474e10491d2a3ab003c00081baa3a7015c0d681eca3a309dc8e7c057041607ba396c7af0e5947368d8864523971ecc34787090f320c3c2ac85d4a363152c2a885d5061e1e743d5870c82ab11ac31a84b92361054e0a98155006947263e18708a38f18ac1538615062e46a432951c58d0a1f128e1c5e9094547061758382a37f0aa416a51bd8c6219328ddc63106861932282c4e70a0946e6235849ca36f044c0b951b58c56168c1eb86510b9a123a38fc68d0e3d46ce2c7864ca3630f8c24d51af83a646b627383a90a1546ae31591aaa34b18ac8d2868f0f66468438586850f8a46ae32a86570b86152431f51a1862217248d051a98f8a469e3db870aa34b18ac38487c10622173c32a51a3854a0c3a8d0c3130aa218fa8cfc62b0eb21d6c34786850f661f1431e85490ca146761148322a33715743e291998f6e1e228cbc5ef0b0a18fa8cac5f305f6188a8c9c71723231f0c3e0518f8bfa19328c6c4a10bd20c928c5c46b09414626250847108e600d21e0c3930781) (ReplayFast.packedGroup 6 0x12c425a8ba6a4e70d2c1a78ad08f13185c24187890a2149c61a48a4ca4d71d1c92ec7b10d3d495e0718076a4870cc41968a68973b12c42598b9ca4671b7c34946978d2e041c3c686b8a46304b40d146e18f461b82490c91f124201da90ec0db00ed464e8c98380a43712cc5d0518f8c62463a389c3130e26125a32bc635093e12742b68656a42b050c8cec3372339484615882af07b5483e31985b124851c4e38987210ec54806319861d0b5219b2344c62f06aa4942329c635241d158e11181ba84e718c490741e783ce194c19b8a6e83cf194c53781e7157a09cc2b385630abe1a248e1d26b0cd91d563d58754a31711ac24d46538ca6163c55d47c1a2c613cc845470b8e421c4a329c6530e162af426189668e17194c256858b155217d455a862f0af6165c90e86510f821f0c3d9832d0c7d194e2c88a7f0c5e470c55e918b0e161ecc3e187c1156a165c90e92010ca5462e252918b08d62a7a8e1c32d2385473638287818f2e1e028e1c59114fe09cc2b1855f0cd617848c58a5b054e2a4c3038671068a162c55485f50c5e15ec2b28645239a1ecc23487c3153e1c248e184a2a31715942b184a509362a7a342c62f06aa4852139cab50d0a48443e087c30f6609cc55e918b153e079c537858f15761294385521184e62af490085970c564874329520b8f821c248fec62b0ca6173c187518b88d615942b1921b093509ce1398a9f097609cc54f846b2315470e0998310a31715942b1849a9fa347243d94a8b85220a1a32bc5e10ce509ce1398a6f0cae19d455d870b0f721ecc3d587c30f3a1c24196896709862a2c52d8f898c5e0d1c90a4a8b8ab208844f9858b06c22aa42fa862f0ac6157c339860714b62a4c15384690ba91c2e317857b0c7a17d42c58aa88caf19d43858aba84e7195c9088abb153e09cc385c4a50d0b164453f42738aca195c55d862924222a7c8e1857b0abe1a1454583d7152611a41399207091d1a1625f8f888caf079c55e867524b9124e272920a83cf079c3ad86850f8a18ac8e1920124ad079e8fe8abb0c56079c8e1923114fe124c32b85550b462a2c3858fd1153e48cc2474fd18926195c2d18a8b03ce131c4b3470b894a12e454f4493a46229fc2498fd10aca47f455d91c30c6e43648c58a9e892747f455d91c302661c2c249526f8c221674328470ba3fa2aec38592318b223f4290cc0d9016d484690d81e6a4130ebc2884fd1866e3f42249d2192412124a7e8d23102663f444f9822f0c56470c31b885910ae051c0a7814b153e48ac9088497246711a45495231a3fa2aec7e889f3045e193c31581e7238618dc42c885706460c941a2835b0bce0abc1588a5b24a21a3c54f90d914fe0f6c2bc85b3099948461e783d7242215e28fec33b249247f2914c5270b7547f67e889f3045e18dc9198322a367085c1834fd19fa2259a8c6c3d9081946261ee918a8d1f18dc3478325231a0abc15892309fa3470c1a885a50c56296c30a86590f8a1a143ad8fd103ce470c26084bd15162a7c54983d708d2123a7e8d1c306a216943158a5b0c2a19643e286850eb6079c31b84c1097a2a2c54f8a9307ae11a424b8133066e08a41918325030a17740ba80a314fe12948d98aba9f3f1b4c365c7af0d951e2e8fe806a8d1f18dc2bb8233046a462232bc62b0cad079e347856f24921e2c55e81e712cd1e2e8e1868f0b2648a47cf8a9f23863e248c192491fa2122c6a2868f0ade1e2c55d862d0c6e1f14342879b066e450c192863b054248742ea50a9842a1512347c68f2466470c7c4926f21522af2347d26f157a27cc3478f8923860d448a8468fa4de2af44f985a50f162aec7cf8a9f0c5a3e248e1834524e20c0452d912924a21f04347878f034a138482c844d06fe2ad42bf85bca4e349bc1b5448588d21212937cf890c6e1a24338526d8c6e0d74338526b8bc60c8292dc5970ca11e2e19d925a8abb1e2c2ae525b9f12496a7cfc14f1f3d49a631486130ca946e631b91b90939499e31b814f093e12742bb91b98bd20c9a7c4cf89153e053c7c48f9f153d1ed634287b4a243113c2de4f9f8c6e46e27c4cf891f3e04cc31b8229066e0c942ee91b30ced436631683d30b0a4362879c68f0f6618fa85bc22f0af13e267cf813310b2215c33a8abb1f12129453f863704520cdc2c88323064a198c2f382af05620f6c2bc4f89956a3e7c099926713e60a4c8e1863710b208a40f3833706460c9415782b114b60c0487991f9224242dc16e8f88a4cf18dc117835d0b6219cc2f183269f3f0cdc7cf52658166111a89fc3a908193e7e31b8f9f1576163c8c74f9f9f3e44fc31c8676a27f06848e1867524c62aec9328229227e129453f80a3241a09640bc8211053e118c23d8414a27f44fc1bd8301224149968e1867515760c042c88a7f094a44fc1bd9120a4c718dc117835d0b620c842f18672a45b16449164f9fa386259c0a181a51f3d49861148337245b028c12c47598f861d62249c62d092612442aa922c8caf470c9008656a4bf18ac32b525d8676496e31b92598bfa192292bd25114b549562d18656a4a71ed43db87189f13047c7c452518c2a1952904c6290f821f1434786850f661d6c24984910a9e171c31e412581f20492854ca5b069e45420f3d1c30c6e0d7c19385e32412296c0f385b10b5227cc55881d9069a42a2909c46d08de)) (q (ReplayFast.packedGroup 6 0x4b9e3da87a6a5cb084c18252e38be214a431052e184520c9296fc21b0a894b761178320a5b7021405e52d98ada126a96bd2070c894b5608e86bf0d054b4e3008504a27f117c1ec8589227d4b4604280b6a59f117c1ec8440a59b083c14352cb8b6219c2962c5850c79470e2c491c28b1b163413952938b0e09ca948c5ef250f1614252920d240e18f2928c58d0c8d483623484a507a6123a904c5af097e19aa8e3c3d7091d470e30083a90a0946d610c8544a36316bc33551a38eaa120a8d0c0d90175110e2b68442a05b0e3c1de4e9380724a42389c62f0e251f0e02992c48f6f0084816478989ca1e222a6c54d23611ec631491a08f5f185c90447ab8c66470a3d4c21706091e8e25991b48f430d548e3479f8c6e4a4a3ccc62f23451a7e026869e8f2f015c94344918c5612422b1c03d0ac51e562c8920c8f1b18ac928477b82ba3a4a189c62f062513de27184f68a23139428841c1807a07020dec03d037906fe01e81be837700f40dd439d807e0e721cdc03f07350e7e01f839e812b00e404a409180720242049c0390125025e01c8096823b013408e411b809a046a08cc04d0231042601d8108814f012c05340a9809602a2055c04b0155077602781dc83bf013c0ef41db809e076a086c03b02190e8601f83a0838700f40e141e1809e0782085c03b0215041e01d8106876701441d943b580a20ed21d8c0510761195631586548a27139428947758f6e1dd234cc7c30d311d463e1877a8e971f0c3a8467f8f1a19fa393c78d0e4d1bb63c686ec8dc71e3437146a38f1a1a8a37bc78d0ded1abe3c686ae8e671e343a547318f1a1cca33ec7a30cf91c963d187248dd71e8c37546c38f461b0a35bc7a30d6d1c863d187308e0f1c8438346ff8e421bfa2aec7970ab91e163cb87948eef1eac3d446fd8f561bf23b5c7ab0eed1c5638a876a8e571c54395474f8e2a1d3a39bc7150e6d1dce3b987848ddf1dcc37746e58ee61b9233dc7b10cf51d9e3d887668e471ec439146cd8f621b3233cc7af0cf11db63d7876c8dcf1ebc37345d58f42175234dc79f0ba91a663cc85d480d71a6c03546938d3201aa348c69300d51a0e348806a802f1a0c00b467f8cfe005a340c681002d19f633e80168cf719ec00b52b7837213ea3adc7c50f6e1d6c24b52558c564952187c62f061d0c5e3178316862318bc18843158c5e0c5231ec6290c79191631486448c8718a432151978c52465a32cc62b0cb1125e3168496891f18b424744958c5a125227cc4e309f113ee27184faa4db014c95b521980a64862930c59124c1467631b919ca42b18dc90a52598b6249b28ffc20923fd18c63189258a483139c92051fb80b247ea092c0550249489e2d19226a3ef18dc8fb443780b210da8f1c20f23c507a602b81e883d7015c0f541ed80ae07b20f8c05703e10ef602c83bc877701641dd43b980b20ee21dfc059077d0f0602c83c08cdf18cc337466d8c6619b2338c6330ce119ae319866a8ce718cc33941ef80ae07ba24fc635093d127631a849c864f18dc19344a38c6a128a24dc6350935128631a84a0a31718d48c546498c6219220dbc4ed036d0e5e27583968173014c05c40bd80a602f2291c4e90a45048602a81208247015409140bb80a602ea05ac053016902de02980b6823f015408f450789ce141a284c4e70a11148627485208a3f13a428f451d89d214720eac04503a90eae02383aa864318dc19043238c6e0c8a192c6370649142e273850a8c9718c432546478c62191a95cc05325714ace31492b2a31318d48c4523f80ae48fa33cc679002d4b2606780d320294b1e1bf905aa58b02d404392c3811215e285dd0bb0b6e42d2960c52b05ea44aa95fca4b0526305295ec3bd09d60e542f5408f8ae615c4047922aa57740ac881837f21a54ae606d842d256f022405b52b580a6015c14452b38c5a18ac5fa52b1a2520dfc82c52818c22184c5e84fe1a07213cc7f0502d805a0f949404fe384520cdc0ae8258815f0f94057808e9df33f8c74f82bb2031378e6f18ee908363b9a6f5ceff1bd6106c77c4e11a05a384420d902e8e1318a438452af89ca168430c92aea55b08841ab92aca55f076428952ad8b4a48163149204a55717d42c1863f8c5218fa954d0731dca0aec88152a784423e22320c6290c81468e11091a2a54b0c6c0b8520b846e15e2248c46909621242902c63f240a482a3a1c7970e854a8e2588650a1e7010c02081788e1343cc38452a18f7e1c7c1c052478c52491c31f529f82b205c294ec2a505814a6e15985eaa12f0bac84b529985460bac1725297a4061c3a94ac1f519cd4a0e941806aa52709d413d8326a52301ac9418096a51f472438b477f88d611fa3a0c77f0f561d023bcc7970ef11aa602587af0d5202a21b4c6330c6e09ec1b446958f461a5403546db8e9e068c38a86daa46701ac91981baa51b1ddc3d587b8a51701ec02580a925131aa43d786d303454a1e13b81ea8d7f1ebc35f52858f021d7a3cdc7b70f36175234bc69700d5486e0d1921b0d851ad63d886b4a5074974349469f81d6046a09dc13b0d3d4a061de844aa4e349c45b38351143149c61a59270a4ff0a941538a5ca4fb0b9c3e387038f561c0a93dc5f90f3b1eac3ce85d48df71edc37d5279809601fc0d180a724ef1b4c93ac7af0d51486e3d186d6977f49d490d8bbea4eb) (ReplayFast.packedGroup 6 0x316462d804f1c52014472d94810a3651f4a12547f83660acaa3ec0511cb6013c71494810a2e39b428d947d18b631642ee8601281e0b5c7208e2327c211f4728947f1bdd521616b94838b161412a40c0511cb60ef40188120a8fb18140278e2900a2396c62d8c5928f951fe15d84f3109951f6090803101fa146c1de547b9c6a0dfc72054798bee17d44f64321855e08cc19052fb8a464bec28e54778a16085428243a58b120e9428554758b22096a27bc5f109ed51ce1ee849ea8e304cca37c469092d4cfe1a7878d05ea4cfc3e3546d8c2a38b2a35c6af0da11f2e24b868b0f96489a96bd20d094a4b5aa34d3070ca11ebe27287aea8cf481c24a54658c7a4b9c30f54638546186c34c5461805e07a2978c59909ca14ac978545f8f761e142dc52a38c264a8aa2ec7b50c7d516e2c58258a8b314c430f53b5844e08ac9da54578e161f3471651ad8c0246b2a2ac34f1c5950bea17861ea8a7187c977851081eb0ab407a82d4a8a31bec3d3544f9c5a155c187544d8c42512e3bb8792a53b0bec94e469b8aba1a6aa24d3851c59511e25d866aa88b0a8c34c5149875e4522a21c3af244e12d43e48743084551069478380a87f14948e1543d8cea09caa1dc1ad03d150e610d8304846b17a4a0f82350649463622f918ca35f16448d7543787ba0f9c1d554358bc60b3aa15d42b0f9150ce0e9858b04a91dd63ba8790a72f4e5c3e344f78a6213daa18c5ef0bee27caa17c7750f4d50b6156810f05a150ae3c285baa65b08a499654298bee0cbc31f5427a442194295bc399256d4d162c59344a6f30aec0dd51f1877a0ee48f89378a84b048407ec0fd01f617aaa11c3d90b664d62a10c015001a106c05483b10e6e1ac2341d40d0d0510560758108881f10542b2840e8db7034436d8458a83f0abc1198324a7eb0f0c1c6810727ea0e6aa0ec6e50e51506e28781dca83300cc1d58601282f072ca0ac58b0a0d504e06886d7034550460028092a81f0834181540d8d7e0462a05c0c9007201340758696a813159c2bb84108d931cdc3644449871a0e6a221c4430891501e2d48672a80b0d441a4834d15a5500e1cd94018e561a9a9d8c07b2762029a9ffd11f06f644f2009c1190026076a9fec217053d4fee235814509394fe62d883610ce14fde2af856d08214d662c89358a75f12249d753f58e561af29f9d0db21a60db486553f1a3924fbe38b8382a7db01fc35453eb8422096a929c3c70d2947068e0925327d315fc2fb83310c7d4f9e2b2857704a917fe2c785ff23794f9620084090af14f8e0ff803d009a04ac3c553e188ea11e42f553df886202e29eec48912e51ab635b86aca7b703fc2f553d981d6041a9e4c0eb27914f5e1d5802727394f560d881d48d7714042a346a580ce018c03481bb0dca1aec35293d38212003404853cf80ce018c0078013279d4f463508090a79f02449b78106a79b03b408353cb8d5e1dc29e4c69f278f1b0435a8106a78b003404953c380ce01a40df93bd02194f060ef93bf8dce1b729dec6e50d754eee16e81ab03bd4ece03d93b2a773497435553b78b1615e411e8506a6f704249bd811aa76b0ab401a53b381524ec69d886aa8d9f03bc09c811b0d861b3a9d8d25d01254ebe03e8091275b04e4365869ca757020406a80b6a3fb46448e491fca753172c2e893a79c5a4e968d4830ea74708440ea53a1a4964de29cfc2a305d60b029cec04700ed4e6e1ec930ea7330d940598366a72f1ddc310519f8962467a9cac6990f494e4e2e7830ea72303140619002a71f01fc054538d81a2031c705538b807600fc01e8ea886d3036413d83690f854e260818034a70f088413753858eee1f1a9c1c1ab0375152e2a5879c8cc31984321538185220a229bfc0d701754df6084937b8d6a1b029bcc5ab0af14dde37e82c2a6eb159c1925373857636228fbc22f23ed4dc6100878aa6df1a8c35c536d854a0cac18847ab86ba1eaa9b5c5850c854da617582a305cd4d9e114833706414d962b78326a6c718249a5536185461e729afc55b062d4d761978798a6b7089412c5359844a15e29abc0c9012d4d562d8835d0ce54d4e0e982d4a3ef0cd48fb51f3822647ca8e0c33123814d46108829ea69f0f5c2d38428a69b0bd4311534b8c7a198432a5349810200d29a3c6150c1e305a99cc2a726714b5e2c292d6a68b074c28353438c32076495791cda39a0b929a0c5250a3d46be30091aea67f1ddc311533d8d321eca99dc29124c14ce61518a6ca66f15dc12c5335854e0c42999c20d03dd1eae2d8822f0f554cc62a98650a65f044c0bc532d83a61e52995c2a905a14b8619b92e0a65309342bc53278d6a1a42992c1d32647162c285468f829e1a3a990c3dd261d4c7e3bb870ca63b08a4190531b855217aa8cfc6090bde467a98cc5830bea18f298bc08701794c5611491f6846b08d4909531387ba462a329d18b0aca194a988c61d0b5219aa987c591014610428cfd19f091e153c2aa863d0cc21942390c7210e914c362a48650a617464424785550ca14c2629283ad0a394c1e330863ea60b16b428e5303871e0ee2980c63f1fa20c4297fc5a90c3a148c28e820f0a8d4bf682890490836386a97dc20f03d14be639283a0a5ef48d424752f587361cac03552f38be213da978c7af0c3e4bbe3a887a4a5db1e6c3e252eb810a02d2974c0f1023d))) (q (q (ReplayFast.packedGroup 6 0x510e09481a2a843031ca10540b8252502a9d4c5a32885154e2a993a8ab6316a4ad8546d8b2e51b2ac1c12f2b05536609794d8a9d3031ca7454ed818e53b2a73c3cb29cd52e60fa94b8ab2704b408353b381824ecaa0dc1fb28354de60ff9378a65b0cd49964501842a140235dc2150d7510fe1f1843ea70707d49c144f78afa13daa56c561295910f60c6843c8f5f167c3d75391818e4e429c6c0d327191a7e093869e8f2f082c3cb543b81aa564aa03c2092875146e025851a99e3035467853258c3a501a8ffc603264906b60d691fea8af0d54a2b8684ab63187497d519b89ca466c92255af820202340ac55ad86560a4cad352a186620a4c95093e88a070ab4281521187b648440a38324ab574c1ca3655a985ea188294ec5f32539569e1a4944129b556968e4830e874b180c0e98795074a08ac1138035055a043c16a55a3a38a1962ad0c5490aa24e9aacfcb0f16be0d4c524559d842e01daacdc5ad0a41566610c8546ab2f1e6c38082e4ab2b1804284474d87720ef420b850d08b2077c377874ca80303341f983a12802025aac9c081275616cc05a559183f613cc0dec1ab0379533e06c80b9299e4b0aac7c0db086656360c692d0ab1716cc22245018a020752ac4c03f0e4a1a54005839aab0f036497555858ade15dc22540038002000c09c46a5a79e1a92ac1c2bb021956061fc93b2aaff0994a64557da5fe14faabdc27f0af155e62af856f04a91b8603380630dc155de02380e1080e01dc01383aaaaeb036c05c5573811a022c2bc5571834a05e2281c2ab00691016202850307554c6e31b931aa5c70cc417d92ab25ce4b8aab7d2e123d6052c0a3922a87f70f441fd556da44616f2ab5c2930b7526ee4dd89b1095e2712146d2750d7e02a40068118850b0a342b78284829b161c0a655698f9a497aab3c7c5234e4cd2ab2c1cb036d558e3dd877909f5558606b92d0aabf15fca1447a184421e82aaec55f0ce5556e1d785290f1152ee07594baaab3049c9ec554f849e553aaabd25d2a5d4f6e1dc94f10779040608093daaaab0fdcaa8c07b2aa1554e29f91ad8b1246b2aa8c0c10125553e11e8578aa9b06ac0ed554b807e0f243c55497a92e024aa74c07f29d1551e01c80d10252551aa46c1912919552621883b8aa8f0134aa2c78b2a871b640d1540387961a5212ec3f3280654da129c2530ace0972aa0c12d01d25332a9fc6d5034554f636483b4aa77520c0ea553981d6049c35b8106a797031c20e848901524f2c25b5537819a0fcc049553582f6047aa99c3f7012554c61fb952f80fa024aa96c12d2a35486e094921b023554ae10d8076aa5311ac25054bb824e4f1e9e394baaa4f1594225552581820fcca91c41d276554860bd8124aa3f01eca8ec0c10151546e07594ccaa330fc41cd5517871a12041d8551581e2063c08f5513842a477aa83d25d0e46541aa88c0f10241543e1e490cc900f11ac24e4805900e201403b550d8b5e19c2a85c4812791542610d8306aa0f0fe41cd8011012554160289252aa07006c0118076aa0306c415954ff8032008403b54fd878a106422c4015802a00341fc9403012553ee1fc8092a9f30e441d554f78f361df428a54f580a20e3497a46e180d24f3c0de86e10dc61a8435c8091001a041aa79c21b0a8553c62d5851ea9df234c4689256a79b04b49e654ed883a02a2a75c0d1018e3832a74c41b01511a5e01d8696a9cf0e3428783b2a9cb062c97554e38082037403b54e1885a10d42bc54df87860e341d8839b0e461cbaa6ec5af0ce552d622183d908824fdc2d994b4a9b70cac1a48798a9030d840f451938bde18fa2ffc615069e0bac8c98e2c867f0cfc2ff44c78b5e5204338443f898e126a21cc439087e15e213ec27504fa15e20c4c1890249536607682bb0211535e02783c70a1e1a4c37781dea9ab04a4077921b023110ee21d926ca9a707d40d581bea9a3086c1098506887b10f496853c9824e4f22a67c08704ea02e2a66c1a3027a041aa65c43d2605532603f80a6a98b021491554ad8ae6531267dc05300da0a3c14f4cc1a95a330467d82bd18d1531e0618c54a98b096c90b8258a98716dc65a51bb8b1e17648dd54c18a1e2a1aa5fc2b9025e0422a5ec127297703ac08c4b8d8a4e2e32a55c4e709d22a94554852b154d52a61bd8c689a4f52a469383c91a714a56a55929519a152e615e9382a96f0354a5ac081016952ce022804104b552c606494af80fa024290bc4e709da4e8a558d217156152b6a568c6b056e318aa56c2b90576330aa55c20103f632faa54c3cd07963482a53c03d04020f340279233835648caa50d4a10d21529606480d1186d4f4e34a86910d421ad49e954a18d6a0432a43c5690ae21104a508c7685970b2ca434cf1810202e266accd519e207dc6734cd5840a07ec66a54a38d8a046aa50c4e918f231cc6338c650b6e31c420c850f1755527e03a8306a93b16dc677549b89123232a4cc0c900fa0244a4bc13b0345521e27384ed290d1be68e486f89933326464a82bb18bd52562798cb0a92704a408d549180a20134644548f89ce13b410a81d4a91b10cc9d5548b89d213ac1de547d808651f2a44c06b0e560e82683cd0706fe33c2a43c21303a952060c5844aa8fb03cc041922a829b17ec8de4149829a052401a53458b2e18247164c5b8c064d1228dc04d1c06) (ReplayFast.packedGroup 6 0x168c2598658ad4f168c25a8658ad0b0a9c1aa96848f4316943d0409b81360f7c208545b8452516aa17c399285d5a96ad09306ad3f5a7c3235341a6820b92ad5c5972b5558362d4861d2c195a8e2bf863cad43011c0208412a6ef4ddc3dc569f8bb6126a18bc355054e126c25084ad02660c5c32a569d83b21c3438182e4a6130f442dc930908455a6e1108786a85f14c4a1784f6abbb0cecaee4317a3520c5ab4cc52b0a215a5e304925aa38b471495156958b2e4a8ab49c4e90a7e352237cc6f905894e9e1ab85a504424e9a3c3c5a707a21e1ab22c3d72c89468e8d187c68a2b167428a533d854a4cf4a14569182e605e40418158aaff0314abf568f836217aa8d2c34b23495a363049688ad17011402182d4ad130d44b4156878f7a4b122eac62b0ba95a16ad095b4ad071694716544f8b2e15fc98345598e1a15622eac5530baa1e7438585598f8e513a2a9c5590aa55a060cf819b010a02e2b3fd055224a0dfc87b50b78c6616c485b567d85f64a82325c33b0c95102e264835f02ae102aab7c2252459072619e82a9045255bc3ca81c9242159ee973934cacf3065c3328198ac7303ac0939638ace759cc9a65677ac22104ab3ac2250f2959cea2287a4a5bb0d7496e54458c1e51129cac62f054e183c9ca934cace316a428e55e9852657a2b37c4cb264959a61499668acdb1ddc9a6566b85f656b2b34c59b0b79599e02380450a1505be0d0816eaccb0d7c90a56638b620d84339534d8c1e4d321eec3dd0821598637f87be86d74b849b3814306d5597e06782052a8959761968629068e0a9c30d854d239618fab2dd1c90ba159662b885eaaca716440519652acaf0cf4ae55265898249922e8c5590ba20c3ab2ad39f070206e4b29c29104ad59463918746ac9f0f34aa2564d879a1a52282c52507321412932c45f24c90c8e1ad8322ac970aa4ae8564986b65752138c04f009609c2b23c3d10ab959162d3855c85870bac161564380ae016429148218aee095a376d5951041076e0ed86ed0d8957de2ca95f6ac831b3409b563f829e56fab1ec133092949ae9358458ac770cdc347549780fa0324a4b5639a6fa0462b1bcb4d18b629aa09ec13d034558d6295860b0c4158ce2cc85baa4071394901563187c612e424f529b806200cc94d43fb889e0feab17c34904420c4a99ac347266958b60a284bd093958ae24a855b062558a62cc9624a53b0cac94e562786f20dfc8145625889e16e2b11c7750b71588625e814528e5587e2a3851ea407185c3ce4a8b83ae2a2c1c04473826611ca136d2030f0a09b42dd934183ae4d02b0ec36f2061195e0a28656ac2b028cb0a544184420a4ca20830e8d031b9434055c38556570aaf9c5a90c3a147a3b1c5af2be51d76317875d0ec61e743858559062d586e34a9412ac3302640ba56178c3a584ab0ac5910ade4fdca3a94b3039e56f2b09c4bf29b9570e11395c2ac2315942bb825a8caf12ec32b55f387b257ca9f8d3f12669583e022804104a558360eb851eac1716042be8b88ac13117cb03c3d9082158164c7834912ad580e0188158a6a704040ac46038c064d4a8fbc35b23ed4d863079360ac030f441ff55ff82c2096a1c8c39107d557f64eb829312ad57ee0518178a62b0ccc98a51218b324482289c2f503b2144aafcc075060957de29585baabb7576c55d82eb1625576e17a95daabeb3eac8638489218957ce22f8446abe30d741178322abdf30545ff8529181557b62988c0e88170c9c2b785770ce6178425144038806102c2bc559789ca18640ec9596a1fb43f485f837d201d57ae2be853109ee1dd42dd526587b24992af4c59b0b75579e035874f08b1578eaf18abd05d62c52af2c56d09451d463a8878e97f714ac5fd55e385f60bd452f55e180aa014c0cf51b982ae12f45f4d1b90aee127a5e9c4af17b12ebe5f48bd3095e2ebaaefd4770a8a1412aeec1430645144e30585950a56144c9778620abb70bec52e55d98b1609048da8506abaf0c1416955d5898202cc0ce52658b664992ae9c34f28d95746117835b064d4bde951846909624bdc3e2470585ca09b49018704a86b175ca1a55cf8bea5734a25956aab9b14c423855cb814657260d28174ab8f18548c891c91c5a155c7c445cfa5561ecc8e491910bea160c98083130b9e155c716556b8a6256a2179c7cd0e3e1f1c38182f3070604a41734473822a0662238c59b2ad505261f3814907d3127424f847307d200d21f3c47107ce126aad4c60f2b5156c601a80592b61571601983952b61570e0e481b6ab83050cadfc2a925c156f62318076a85750ac30483792b7156ee1148254ab7314c49cbd397268956de10d8546a857165c2be93450a6250aa957c1d9239a14a495755b5865a18fc3d991c9069618547c48557260d56963d985572b4948a61499228a737117c9cd53a38b42149cab542598b2251d49d18258a89b51342dd5307a60e38b29aed4291fa24d72ad9c527255d56be177860f0c4153de27294f6a74313a49d0519b8c56466a2bac5752b5d56ae2bf95aaa9eb0f0ca7a54d783f6535a67dc06f19f54cfe304933ea99b04b4a6652f18c2e4bc29dbc4e7276d4af602c92bca8af1854a2b55a78656569a1d2c33d074950061e49400ab030304ac055238192548aab5c57f2ad5486e077921aa79701fc9e555078192541a263c4cb098d)) (q (ReplayFast.packedGroup 6 0x4bee1db92faad0b1854b4256e3865a465ab70c32d2c5e3f448c941c98b220722b0fc2150a8d5856a0381cf2c3d0726b0a81c88a2b01440278514ab470de42dd54658c1615fc2959464892312c4ad1849094270f5c509563d86be130c33756378f761e14238543d8a56149c60153538b5e1102943c3bd08812d6e149831696b30f8c262849a96af55cc9a94b55a6de55625a1d2232cd12ce60428158965b106c7c349898c020ea420794772b79221e4c496c9110d2c862c7943c94d70bec2f986209427168c97b4887910e2d6221fc46b087d221e0d28b3916aa2d5c2bf860d0bde221c5908a1323264fa41948a6b1597044cafd4a138f721ddcb704887910e2d6c5aa8b571686130c5658a130b6219cc2f096e31596284c4438b5b16aa2d5c5a185ef167211a41e984a511124b1459687b32baa1d64b1e4acb96ae2d542bf8aca968715fc1b08a1315972b2c2cd9636911312bc943488791122c8444396211685221e44396ed1659221e59c861308d2221c5a685f50962222459085830b460f5c91394690f8a0ca491a84970266572ab76c88927362c82444c889110e2d342fa8b392dd712c494348879672221c5968155168612c489f8b2125222d5a443c887164248f4444c9571685221e30083a90b1251dc44388892b7a5ba6051840eadcf182432856e58c02141aa2ac61528a95b8eb168b42ac6f0d34b1b56e1a8b21a045a652518cea4942b1bd5cf0526183c2f782f5289a4a842929636adbf0bac95056dd87c20ef2919d38525451b0e0fa923280271b0c3758012adb701ec05356d9808e014c06c959cadaf06aca6b56d58186510c93b94c88c4b0cdc191433986721892b69c37722110c8e1178143064548462c88229066e1e5405183a90396484420956d18c0a0b52995c3350226181499556878d165a1a8e3c469095e471a9dac10508fd4b5e25792d6a3ff0cf408991ff2d9a180c1d393b48533119c14c55f981d61a5a9fec33d06010a6617a834706120a641b281dd2d92293433b8c1922120a4cafc93fd21b55b3e29295aea85f0cb4b67429988ce0a629cac4692cb9119e19696d085330774a1782f506020c24b64867717be2afc684834705320d9c9ca84672da54e562f99394ada717cc68481dd2d9218bcb3984692c5a2fd2a17c60503ba0a9c317860f044a5b2460c894112865b3460384e30be255ac3d3879b08ce50bab68c5ef269a1e9cb67d1a70f6a3e242a8863ead27139cb495421878a5082b53c6132d4d14563088514ac1715fcb05569f8cea5a7a341c04f0d055b362c5833d022647fc0e9825b0c060e9c04c8502ad972e6cb64c3430c4950be089942f08fd5b1e2948c00ad8b5a0406c819ead3b0a9cb4e92a6ad3f12ecb6286472d3e175c2b69446ad8b12ec2af8565288e178424d56c389864fe2b60c58f04e559c630e9670acdb19ac8f2866ea9a314ac2948aa68b0f161cb33537b80e60114021830505992e4e5c98531171145462ca85b8a24304140b94be5828a06625e4c0eb26f51a26110830e862f160489041dd83ba0c5a312c58f231d12a6aac8ee4862f189425483550c1e38b49a283170d122fb218bc5a30aae0c5c5d9468586560b02254c4a903bb163c0ee918e895312a4312c32d0d0912a625487c50f8e07741aa864f054e0c243128bc908d212c45f28133236e06941b384dd09a645425e4c6050226077447688eb2cda17c45e481d30b160b34afc94d100ed4d7e1c783aa97cb469c91a935e8c4b12a43e38be508d212c43bb82a70c1e0d5438182f52a720b943aa864f061218940eb860f0a4a120c1d6850f1566566c33b836505315afe300948297cb2a543e389c38eee54e2254c7c70eee1c0c0ee83550c1e0a9c2548903120a0bd417289c303ae0694a9c8aa102261814ae191b7027e0504909803508fe0e9c5f285f1269954e62f9934c89531f1c38183550c1e0a9c17a84a905cd453e03783049ddb0cac4b444a988d60d5432783092c5a0d9c33b914f053212a408987692a723bb2b5ec5970b711a068e185250c3d141601e868129a50ff62dc850507f94d7e9af8496ac8f1614b2356bb873213eab5cd4d106055ade08082b2ad6b0eac23f56b38ada104aad7c5f32b5d51662f89458ad5f1ddc2ac5381826606624abc1452d5d1c5e19e89f485e716ccb59429986020bd488441dd86520d54153860f0ab21c0c34293a703ba193c184829905e60d9c4ab82f52b8e16cc11282e50e2e2a2a179c33d05e51a261aa93450d1212c45eb42f385320ca41aa82a70c1e1564381868505e64e9c0ee89f505ea571c2d980b3044a0b9438b81d727020e0214cc33d05315ac671692450b462eb2b56c70b0f9a1c44345846909621964b55c555092d1bde2bb82888d0b183c2f7968485e717ccb5641dd86820772111c52b0f5d0776b5885f306520d54153860f0ab21ddc38193a705320bd4ae382e705ca1c5c1c083830252033c179822303b90bce34294570e16165c3e696b50d110a66b5885f306520d54153860f0ab21ddc38193a72d561f143e691a70e3e1a1411182f505e60e041c182e5019e07760d181f70da61b6437386f703ba0a642958624ad6b0c5c54e84b115215ace0598288862f11ac1f18316ad630d5415383290c1e59b42ac56af897a201ab56c3290c1e0d5415385590eee0bbc31156aba68a38b42d18a88ad53) (ReplayFast.packedGroup 6 0x2222a32d4651965303620b91fa96bb2d7427384e904665b1c60654659956143c65d5377a6ee352298cc5830bea558c98c53899a3e13cc663537799d2143c699534787f23a4a669cd491a5213cc6694c17982e32ea978c2190a854b8e61983f71a414a661958b66a50b0cc41968a72a407139c27494f2a33f182c9715177841e07aa8b7c5e50ae6179c2b084ed09d6095c0b6809902ca4e22732c407075533d62f285d908fd337665f84f319b9305ea4a8ca8982b064408f4c11a93a34fa604ccd31a160aec63d4bfb89d213ac1dd4b5d89d22d74298852718212d7627384e917f63012509c5b719e922160b682568ca732eca618cac8c8f0034ac9462181f253122cfd3770c891486196864287c711a48cf43418b0a17bc295945f258905361f1862100b2014c2fe814d10fe110c26c86470abe549a0a6c3e311021884036805900a6105c0a6858d0ca6119444184af17a905361f1888d1102223c5098675113212d491393850f8e22143bb814d232a0d0441f43e38a42014c02c862107c62d7443f88931102302444184af111e167c8bb8e65083645ba604c62126260f8a290c05300b218841f18b5d10fe14843f08881095e5884441452189b2014c02c862107c62d7443f91830fc25884290888296bb117c22143e39126188402c805310fa0f8c44c8b5d10fe110c26c8c09230612943f0843f1105302643f8155110612c44404b5d911a21f4310806d082e113c2328b5d181245fa5aed23d11061884029805509ba2d721f1c893111a2ec444383e310fe223c2f792f11101302602c805317fb398c210916c87c72ec4443888d10fa188402c805307c6220c252888f17d717bca324bd5a2fe45cc20d8e6a96bb2f943f043e387c62ff2509c6090c1622645d888868f13168cb7346218c42220c25e87e08cfb149c44346218c4221fc50984d1095a1486447805900ae01bc44084690b3e224c9498273110a151c2af867d0a42221a2cfc469094a21f45ae88991762221c1d7859f0cfa1e24a1f8884976316a430e964296bb17bc30685a325461f1c3bb861f0a4a470c44693851109284e509862110fd284e3f084c3097a22644408a131105188626087e087d317bc2bf85970c120fa4310836d06de5132310c3e90bde15fc2cb8609268a4e5cad187c887d315fc2f786212325054e1f3815307d12c36b3082c4956b0114a894783824200c41dc47078c2a0d3c94c46f39196232401a440b88be103a0abc1570816178c2f495e48d1b0fdc20e93b2885f0df41bb9130885710bc232842b0af115ae2d382a7068e186c0ec84930efa1e0c8d3868d0e0e4a9c379856a93ab15dc2b396a0830f061c09245d5a50a124a19cc2a308d2480a119c9d504662d742ea8b0d068e305c19c8b2118290ce6586823316ba30245f5832d06722ad42fb939517a90ce61198b5d161a0a9c0d2833d06722ec43d991c9062204cc8db52058b4a48125c8c6132d591756b648c150c9e08cc5ae832d0696575c5c88ab50bee0a942ea934716192e4632796c90cee30541198b5d065a0cf48a08339867a06946048beb094a2b2c5c842338466596419c8c148467305c1af8a47046559660a18b0d0c9e18e433b83372b7e2ad418083312e1556d625292c4a12f0cd48db4c0988d658b44ea4bb18c862ec43204149897605225fec5af08952ec62fb8ab50bea2ff42c291af1721291e2f193668467305c1198b5d2cb618bc60b9613176219bc99286730cea30242af85930b6230542728a47065a08841a496590f761eccb2391c917221a2498990970b922fac5fe85832b6959661108c0909ca18bc9558bfd212e2e442c296470c7e1c3c2e48688a12f18041d495de8467305c119814313a908ce1199659148e596c9928673181215bc58681f103b20c9c1a682a9156a0c0484b565b89862752b2cd70313a9124e30b8492894718d4b2c84a2ac8b1864b4e55b58c5e18fc3dd87b32cb659123b0c4e30b061d8495547098e120c522a1c4e909ce150a9d2c5f52b694816902971b0b924e92b8dce2d0b864812b8cc35528d95c5e2bf863eae2b148c1c983b884670abc1198326a31f159c8c75713841a0c12b88c60505aa4b94168570f874e11fab55d1910eb211a425896ab2545124e2cf8492ae1b184ca34570b85d6440ab84c34d25415a960dc81050589575e2e985cd0b8e0cb4ad2c34b2b425a94ad2863eaab7181403980450086575a28fd61f0a3d19f62cf955a80bb1adc33e805d0211475e114833323ad5c1617a9704ae0f182c3078b0aae0b15f42989704a78306ac9e093828d87013c36155e5abca19cab3bc5912ced1bd62c886f48ebb11a43ae56f1a6225bc2b82c2930b365132b81c4c32cc5514e30683af0b3e514ab12c5992c495a6e317969aaac305f4ab057019692077457d54538a52514a310c5970c121eec3dc87b30f0a1ddc8c885bb0c420dcc9a256258a625892ad1c7852b455bfeb7f84d909b64162b7fd17f09ba4132b7ec1a503394c2e3ac930aadf72c3c0ee8b5eadeb182419692ab0f664644b7a53858c125a5c9c29458adf30cb444356f78b5a2922b7ac34b0ca91e361a7878ca7270d2c2abd25f0caa155c9c95645844259123aec75d092d4df6075812726f95bce259925493a7149c4e945cf8696173ab78c53f230d5bbe2cb925e96872d0c96256ed81ca11928a8c52722a1)))) (q (q (q (ReplayFast.packedGroup 6 0x32401c856116d215c420892f118f203941f680472db2567461f805500920164aa88c5d18e21a84094925285a3023c23d874525e203c42f385d9156203240618c3b183a5b6416882d3185a309c15d8aae95632ac435086b701e204b408682b5242e1584047847b16d215c43a2841109b246cc6044c0d811e15845b485710e8a343c2084ab18ac2023c5b485710e8a10442748c6118b22ac46588c349563318462c8c4301e204b4047856116d215c43a2841125e20fb40238c0d2aa2024c03c8005001a1a5ca968ab100aa522c91580f9193d2ac62748ab1189e3102630c08f16d21d1497883ed01e2011c61d8c0d2aa2329462b80530c4254b46484c5980a203c4096803b0ac2023c5b485710e8a104407283ed008e0f1c6218c870d221a5c35a800d021a024c15a8c21242e0154613959d2b0630b2621c561011e2da42b8874508220394023820703f6310c61691e71851310e0478b6907da4d5c0784c0d81924f349b7952e8e8b31ac0b2808f0b3a11ec5b483ed01e2011c2f285e70e8a03447328d3518e632840298081279a48ac35e81030e2a129c2448d370322048a3a2cc6b02ca023c2ce847b16d20fb40788c4318e6317c62c8c3f181a1ac493a874f0da6068c03384590e8a106c6384c0d811e11ec27494e9271e30346384c598486023c23d8c4318c616746398c5901e25c74b6c8c6518d2013c0fa8131291631c41e2961a9887023c07880471886014c04095412455310e635816501be090c047859d01e2011c630959d18863154121808f08f6037c023959d18d6059464c859d1942179c2ec82d30ad215c4274948b00ee111410c820b192e327c652841b2981315607694cc988703c40968c4d1886315462381ff2916314402883c527d93186078812d00aa0164a8e952d011e2da41f680f1191231041e28c6098d7037c121808f0b3a11ec07880470ad215c42f385d905aa31ac66096d92b3a399402a8059088a5474aab8c8918823204642841b057a2112aabd52d01e154760788e652a5a322aa54c3c50f1534961e3878a9983023c63580f1025a090c23d8cc1021a1adc2ce8d251a020dec6894d25a82603c2635c08f08f6037c078804718d6349402a959d29513496078808f08f631ac62e94a901e204a4047847b0b3a31cc06f8b6907da011cb6c959d00b231c41e28d24a52b33541219294a98f0364b5654c5aaae1a42a55c0d92b19191e3238092a7db03b434b523f80aa5c828fdc0cf019230aa8cdc1f3247e4a52732c0d1298d349661f8c7118e6318620d86da98b300ec01e8c62986715a42b88cf1016a06542204ab199220f1c6444aaf89d252ac55895630a622aba078c08f01e21364619417d8696221a078c0f1197a023c26d817c989f10c48fd417d88f62da402385690ae2158427484ed09d61044269902d088231640298081275600d42f285e702fe05f40814ab189d22ac4a5543ef89ce13a429f40f1811e313c630808f09b613a420b91fb01e2134c1f74d239a72106c6984d2186aa2d725e4c12717913186274841723f632cc20d8421196a32e427384eb07560fb42ce8c252aa21a8435b847b18c205c4aac818918fd347e27384eb0756343e2748cb188be47ea637cc33011d313e0478c4f18de136c6464c9d8302048a646c4dd1a75321e09395f88d9f122424086ce98df139c2758cb50b3a0eac61283ed276530ce2b88c32989f15c4226808f18674c3c5b44ba384021a5a5b4c4e709d60eaa3a2c0c709d247ec20b845927da1d12509cd49142634ea2cec4e709d6399226fcd3d1a5a120464643f586ae2d721f7cd37083634ba078c41d084234aa047d69d18de023c64e80f102b632c2078cc871a4a023c64e80f1189e5a7463780c302c230cc03d951d061b4ee4048408f990e564c69184df01e2313c6928489011e17942b88133094201fcb4e8c6f0ad215842748d21081a111ca76841d27961aac4d28b6917461674366819d02da0fd41f780f7068a343c186919a811f348c61980f10266023c627807f1a3e3494244951d25c751ac09c4d1f986603c46278d23099e522c69092e31a3e34a620d93b281e303c46928c8789a234a2078d5931a4203c4068972481e303c4643965900a65a7463794c5193a486cb92c4df196103c6ac98d2100a65a746378d23008603c460a922b1a4a01e40408c3325c6033404986a70e9e53f4a458d1eab27136469444df9a465a7463785710bca15cc2f3856102ce056c0b481a50942104c64e8d0f2b260c9426f92e3134234a426b8d2509120cb458e534980a64d22b91c04b0f155c86078922a982b03c460a571f80a65312b8ec20b04f248fab8dc07d01960242b85c28906c55b9e1029504ad8f01ec04856ad84f65392b50c3f7012d5a760828cf4ab4703b4ad1566186aa221ab2dc0d10345596627484eb09020ef468f56218226485aaf2c00f01210b462f385d904820b4490b44df89be34a2ad1c12d0211547603d84e909d6547420b84210776347a047c0e9193a03b40778c6f190e010c02a808e93f30d3c4fc48858ae6158444255938ac217648de4c4b8186033c62555638a52149c119552780a6015c14752238b76488cb8b549d868e26425aed49d09ce13a429f8b5caa2713a4276820b03d9531602184ed09d602140798034a987320c648850f19112d765ae8d48a93b46ec33b54958bea) (ReplayFast.packedGroup 6 0x30a4a5292f11876042461a850f011e139c2748241184e13cc056818f138d02b62ef85690ae6179c27384e918620c9c44389c7032202b433983f5146d005e064800f184602840618c1d2e3a30a4a5292f11876042461a850f017e023c2ef85690ae6179c27384e902de090461384f3002e191c6188327110e271c0c886731a422bfa00bc00f019202840618c1d2e3a30a461381ab011e52949788c3b09e6307c0768109186a143c1c6805b00c600fc27384e900f2005c33f89c70e6e1b440c894e7076a04e42578c38801f034400780a11cca091468980bf02360dc468d411b810213a4275827b077a30ca007c0c3001e522c628808f01424bc462b84e70486311c2798041017e13a408d8c412a263124287890f2b3a313416e8afe8237023c061800f291631441c680a125e2315c1218c4709e6010403180bf00aa567403b8c4d04163124287811b0e520e7a08dc1ab00c6018437786e50ee6077ca6982ef0a7503c602f806301e104262188bfa801f003c2ec808f0732014ca3e85e508fd003e0298041010248ac050971d25e2090c02d80bf0bbe179c274811b03b6486405c825f04f61e7c0f08bfb021252340079663197e331c6628b5d0a1e05f2084c0e9011e15c42f284e918fa32046418c89298606ac1c6941b110e128409a86e8801f023c0f084f3010202fc0ed80b901424864020971d0bbe17942f384e709d2176491f948d0946598ca458b5d001e31dc632810918e1003e04092190bbe02fc05c966316ba179c2ec85e50946023c2798053008248ac074971d09ce13a400782bd048a345466c8d1102132e742878be0801f017c03084e702121acc35c86cb0dc6534c0df8c9719ca003c5ce813883c30284040811b00a6010491580e92e3a4bc4121805f1922339c668923f18f2078408486b90dc64e0a0edc11b00a60104040922b01d20284b8e92f10486016c02f8061011e00fc21881db1a6232446738cd1071a48fc0d58c7903c2042435986b90cf21b8c8ea41e198f2090c66882bd048a345a0edc0a10486020408d8417086610c405f81db2e3a023c2ef85690ae6179c2748c97192a31f464f94e70356191c28787350ce60c9c64d88870dde2d741ab941a83b7028412192f10102014c020922b01d2046c20b84330862076c2f385d90bbe1794251971d00c202fc04783990ad215cc274859d0c8e19cc19382d116ba02d412f867b19ba13cc9c494e7198a143c39a88870dde0d540f0467b89ce26f425889b48c8f063c13d80b48b3b023c27384e91902530c279949b17c10b4605980a1048602040298041245603a420b84330862179c2ec85df0bca128cb8e81a100be15a42b9867303360c9c5ae923f05a231c466f8cc70b3a1b8c35c8109057a0914688459dab22023a168c0530082020491580e901425c74121805b05a2136467442d1811e0e34274850f29ce221c3978135198a0d5c1aa8a02826b023c01f84e709d206ac279867b026a2f820edc5e70bb2177c2f284a301425c7402d808f007e15cc27384e919ca333c6518c8f1a5e350c0d5838d09e6143ca7389c717c21cbc0c7867b064e04d45a6411b814202040298041245617942f38115020605b412180e903b65c7402f8063017e023c16880b9082e10cc218859d19ca337c1c6848101e303c408d459d81d2028402f80bf0b3a524c08c82dd2a06085c682848119fd1676050806300c21b1c36086c50dca1b34398859d0c8e34bc6638d11091206ac07b832b0375191e047838d0762539c24092f11a8516760478ca32a2e327a168c0a10102014c020922b0bca179c08a810304f60b4407480a12e3a014c02f80bf0232167417082dd19fa085c90e459d99b60b6c66b82172a050b46050827b04be05b4029971d0486018436382d10b3a336c1b88cd88b3b010405f82e105ba567467e42d18dde0b441b88cc52a9a336a168ccd92a9a330a0edc0a12e3a017c03080bf199a338c0d582d10172097c13d8d1d05c2076c08c42d1822a017c031808f082e10cc21884df1a5a046c1c680f18d8a1cc41d840a1a3f6312c0298041010248ac04783990bca1764088847e811f03c4050812d00760b440478b6907da31bc2ce91fb0c8e1bac3a286d50dae104461596e718691d16078808f18de167416891fb24620282375cc6f1a3e023a323c4e709d214fc32380f105a2341a323cc6f240613646a44411a4ba1ad432340a1811e13a4816808f08f62da41f680f118ea31c43758c7305a2319c06783c50e8a11743a38767095618e42b085710822011c1bf837718d231b463d92030cee028433291e7290d1d16168808f08f6319c27384e90b6e14fc63c46eb81e20b44047847b18ce1bac63c920306fe31a2375c08f08f62da43a28c6908c61baa3a2c2d1011e11ec633837f01e11bae1e382d1011e11ec63382050b3a307c0788051019e2da41f681a1008e1bac61f80531d2605c4094862118b91bae047847b008e479c632850f183e0b446338b6907da15a42b984e9014a554413282890d42209c37580772836084c0d58c6285a3023c23d8b69008e15c42b087450822039497882d118f230346388aaf040e07ec63491e718c92abe07882d1011e11ec5578c6902621d1460f80c9007215845b4857108224bc463c80e507da541435083752aa254bc6368c3f2d5a317a557c0f10e8a023c23d82d1183e)) (q (ReplayFast.packedGroup 6 0xb7e3d991910f721ddc363864f00e201cc304969728b20b7a375c77f0c021b1c2cb83f50c72239c37588dc8eff1ecc8c886c70b2e006c33f872f07ea2064b4688e68e5f1ecc8c8801b103a5a3447f46c791c6006c41485a50d8e184c1fa88f902aa1cbc46446c78d8e01144548851235a164448985830f3e1dfc30482328f3f006c1a888288eff17dc00d88290b4a4d74983888b065208a4a594773867a4dea3a5c22124091b1e00d807100e622a414f8045235a244c2fa86050d8e006c414804104a6475c19492ad11151d162f785f710ad1cde19893068e6b0cdcb0746c9854619e2310c42127651286267840e864b165c2dd4303809a321a16fc4a111b904262cb857f28d1006e192862105be0c0c32780730036042433b85470d921cd425283e30e6d1b2602080470c4f45946ed83f92309042602280470211006e022804700360426300932280370c9431082df0606193c00d8019003a007c03986770a8e1b243138155118a1bcc08488d08c4f189c47c83e912051b2630483ed00e2105c23286c90c4e1cd4397873791ba14c44714735923614c4497472f896a19fc2f6846b0b460104022858528d20ca4b08849b09a643ca394c4bd09351bae2f88609270a516425887a70f6a56d4475462185be0c0c021804711ce188448c83270c0224e423f823308d6165c1fa88fe8c43188419289388c4313bc473862105be0c0c00f80730466151c2cb83f511fe055446683b907a2113c9d49305124d0fd61e984a525ed0b7e1818041008a011c03982df115e46b41fa891885bf0c0c022804705be1b9445283272b2a18044598525115217bc2cb86e98c12010c023847f113e11ac30f923311411b9632780710086010401b801f008a011c03991ad081e113426c84cf08be151c48988dd077212846ec96ff230e3c2c8b19173025a032429c94f485bf0c0c0208045008e01cc27782df07eb103c26c84cf08be151c98983b50f82461a1dac64f076a0fd216fc5f109c60c0c30482df0f4a516445442df913e0c0c31591910e96489c44d81551142141423484850caa1a6416f88668da30bbc15182c08d9301040238ddb22ca0fcc8c0462791f214c44794303808a01cc313893d12661b9418188b9235a151c2a0c041008e103c26c84cf08be4c4c48383b5230d0c0e313893300e61b241938547127a1b942a082b5127a0104023807310f20c0c17791111b760fe489145418c4e150443146c98c4e010c02386c910c61814368877f120d1b463138933127a25042f786e52b6a1ee43bb861f0c1e21e2364c627126624f44a085ef0dca1b2448395b50f721ddc36846e580e2011402380730a4a14c4aca89208da3189c372893c8d93189c499893d128217bc02280470d925a8c3dc87770da2565429286e5ab5e21e2368c93d128217bc49986c92d461eec3c28581123e58940aa88d48d9311ac1f68933127a01c40218041008e01cc23f860102aa247c2a388d508ca14c4227915d07f2374a33cc4e324f5189e36487f90c4e1f7c31086790da25a7c3ff84670fb51b4602180410036006494f46c98c425c0a363c57b0b0615fcb3389128cff010c023877e8cf715fc321467989a61374b3646478c8e215c17588728c8f0bd417d883a8c4f188490784d126a9188602180470bf7175c2f0847e8bcf08042cec3cb2815163e7ef904f09e640da2c3cfe120a515ce17d9124861b01ec060830d2db5150649e88792ab60a6415488948a77237425888f28a0b227c25888a089474b9c31344a1924212d446243f591b212d446043b5876a12c425788d4876b23bc25988bc864f17ec2c34325868608942c794b2851f015c02985770ada0a3a185c7e5096a1f8a168d551083649aa0efc0db03bd078610785170a8105460a882b12ba1077e218846483770adc0dd41dba6f24ef4a6c417d82e209440b9416f818e552a08dc47708fa17aa087c2bb1dc5042629883e8814302848ad841b22ad0286210841d22a9016e007808f073217942ec80a100b631fc0b3847e80b70284007801702ce016c65a80c702dd016e00780a1002e059c0be82431952058464980ef0bce15cc0b68325195e15842ec91bd00b6023c1cc84e925e2305c0848c4500fe522c659838d021e544c65594650356221c1978504821f139c27484ed139a2fe40cb879728c904262738243011e0e640b392f1182e179c0b0857302da0c9465785610bb246f4274971d02360424a32810f110e2a941978bf882fb028400b800f02ce32b4062816f988a04d6088811b808213b427593488143028406580c1001e023c1cc85710ac213a408d84db2916133c63f8c45195a32cc65b8cb925e25c7424083f928ca104c5b9411b819a003c6468cb4815b15c42b084128143003c61284dd1879005e047839919e9003e031808f0192030c050800f294a3074978971d187630a40848c35071a143c00b8c21015a308c077811b076a1b24a49411b821230d424084cf187102b60478109186a0e34b8f958f183e30e4240953d0d3d005e064800f014252949788c3b01863074b8e8c29021230d428780ad00a6188400b40ad811e139c27480450236243200bc00f019202840618c1d2e3a30a4a5292f11876042461a850f0ae6179c2748c23002e02b46178325110e0c2ca8a8c30823713cc61340ad802e010c91f800f019202840618c1d2e3a) (ReplayFast.packedGroup 6 0x10e1c983bc808300fc1f983c925e9007e2af856f04b500763d387b52b69006e7e8919680331dcc00e852500320114023801b0816006400d88a9003a14c4457401d8032007400d88a8803b007c00c86e9064e00dc459801b803601c4039829f0082011400e4037ac6e4fa200fc01b00e201cc14f801900820114408801d8b22275412b40198c8e006c00c88151192166c19388d10b0a1ba4022804727d20a4c3dd87850b76149446695cd2b2a231200cc01b03d220a42278599064e20cc2c283d100e2191c1f68465006e1ba400e804500e60064256804304c21eec3a18785084616e41d68525003e59c40f588250a1e4172021c6e90086011402390791de20aec212910a8033006c0f48829089e01c432383ed08ca1ba40218045008e01cc00c90791de20aec17f910a803300dc00c801b03d220a42278599064e20cc2c280710c8e0fb423286e9003a01cc13087bb0f0a16e429286c684c316142fb863f0c7a0fe4131401f80360114023852509e61bb200cc01b03d220a42278599064e20cc2c286e90bee01c432383ed08ca006405c80430082007400f8045008e01cc0f583bb104a028413282610842374477f908121660fe41334261803607a4414844f0b320c9c41985850dd217dc038864707da119400c80b90086011470f8de704c23894133c2bd0c8a143ca2f4265864e006c41980411b9a0fe41a0882c83d300dc374832703d224bc2fb826504ce0d14134872f0976238c44488f88e5f01c432383ed08ca00dc00c801b0172010400f8047264a0eec05083f31aae10646a94269868a00dc323801b003a007c039841d083609ac3f984c3264a07ac1dd90b084cf07a4193892f0b0a1ba49ae888b00e2006c039829f0e6909960f486e900e2191c1f684650032006c05c804300e609941338de705760bfc71d426783d20c9c49785850dd217dc31480710c8e0fb423287f30e5e0d1413382690e8a1e1c3d994292b6a222c8dc88f88e8b006c0388073053e33b2397c327125e161401b86e926ba59944454265864e24bc2c286e90bee18a42d380710c8e0fb423280370032006c05c8041008a011c66490791c3e36841fc87f3258a1eec3d996472d3609a4445835f20ed07a6038864707da119401b8019003602e4193801d008a01cc22781e90e5e33246658e1f0ffe1d1483b948120ba0a7c13290608e8b16041338269062e1e1c3c7472f8e5e006c038804300e60a7c1498ec28e5f1ba400d807100e60aec212829f0526430a212c073060d07a6227858100e2191c1f684650dd2010c02280470c5217dc0f4863f0c7a098c1fc9079057a3bc2131c043008201146b382bd1b41098602080471c9a0fe46aa41e9889e16042d383d100e2191c1f68465006e006400d80b9003a01cc3dd87b30e861e142de85b90a4a07a42128c53075a1e1cb38826103d638920f4c44f0b02006c00e807304c609943c381e919c1191e3238037806e24cc00d86e900e201cc14f8037003620dc193894127d21ecc8e494db0e6a2252323c7450e5e191c00d829310591d1637485f30e5e191c193801b003a01cc14982fb10664fa43dc87772c6a20940f4880d2d9e57ca397c64705220104022874504a61cbc3748327125e006c4148041008a4d742bd858504ae27544544745803620a41a6886e8e5f0cdc44546478dd20c9c00d807100e60a7c3238833125e1cbc17f887505d60d3485f835f2b5a2242397c3270c8e1ffa38dc2bb1fa9191e37483310bee18a400d807100e60a7c1838647046620a417d8ceb02aa21bc47c834d0702238c38d846926c1191e37483310bee006c9f487b90f7e1ddc38f8647105a0becb1a8381104a0d14b0b46478dd24fa43df871f0f761e142bf8073060e0cc400d8071053e105c0218041008e11c4b3483cd0c8e3ae48608da907120fcc09686da8dd30c9c00d8045008e217440488510afe166c149883b10ae1d14323860f2b9e513442585252b291b1e0f495f28a8311a424a410f821e440415e8eda8a77076424940a18142393472784191c950c9e1938037003601c402080732d8219d441b891f127a24cc14f85470b360a4c29895eb0a8243d46d983f9117100de00d807100e60a7c29d80368cff0ae47564037806e24bc33f82930dd21cbc01b893900e6583c36388910666217418382fb21951cbe00d807100e60a7a375c3f721b91ba632786768dcb18148df46c78c120ca433f8037274e0a9419e885c8cff006c01b96c9106514ee1a1960e821f0adc0874505865a0ed61ab874a85bf1ed4b8b40378086010401b801f008a011c03986eb05be19fc1da8505235a103c2a3844d08be136426796ff0772461c8458dd91e16458c096917304020324a7a4505808e1bac16f867f076a1b1c2cb8045115e17bc37493850a4a102eaca88a485bf0b7c30085ed0dd61b1c02080450a765c5c19483b5081622bc4ea9474881718049c286e511490ed602080470a0a102c1da453b8d8e1ee43d9877723221cbc30494590a765a5a397c6c70b2e239c95188fe85bf180436381550efe1ecc16f91910f3d1bae36386eb0e5e1dfe2f697170652006c0388073053e583a397c6eb0d8e165c02180470cfe1cbc1fa877f2e2e0ca423f85e92d164fa4423477f8bde23fa397c67f11b256d42f788e68dd71ecc8c8877f0c021bac397815505be1e7e47392271199))) (q (q (ReplayFast.packedGroup 6 0x13249fd430f854a0cac187486daace5c6242ad195263e4db2427c60d0eee187a411c34f0c2a0cb415385218ffe56843d98520903b0a9433c47f7869638b48d4936c80bb089cab2400b842e084c129400980160024003800500ba4f423f7c03901961e2a162c32f05891f5607781388fa3107405547af81824a2441d479983364e640cc45d38ba60c42355d6410d551cee1e995b5094a519a301cb3f17b628bcb358a9484db0884196859b052615fc136870f0f761a24115c5c92e2d02be1158099028202ba199c385251e1e62154c3332b7e08a415486030b16074caff47398146584498746f9894a4daa37bc0e108c9191610982fe8b8f48943224495869251021ffc3ff11fa255c3fb43ff8b8e0ffc456859101461f542e381c9007200ec45e89170a7e558c4368d6b0662044c42a43ff8faa00e401f8585094a0f4c1ff873b0e7a1dac3dd8495122e22cc42a85f7066219122e3d6c9126d171601c803d007e41f41218dca898b0d3cb5343b58f5e48bc91343a58dee562a0e4c1c92d9224a20e4c3a5110e07241988875109d07260e488a710da242c1d288870fa222e20e4c7d103920e94443886d1216171442785f7076a231c2c2863f0f761cf426284a50fdd17161148039007a0ccc62d81d32866367410c921e874b0ed446381c91046169c1968221069221b448585c7109e0e942e285c9061e1c3c8d7881d114d0e96196886d1216072441185c7109e0d2411083b5118e169c3e887390ba21be43dd881d07491be6436890b0fa21be239cc32d10da242c2e3884f0fa21c2c3df86f98c7e16141d2c3a5114d171e196803d007617dca6d82a50df1072601e803b0392221c1968739109e17dc1528b0d0b8d1ce60e48887065a21b448582250e7121b62c192ab251a125239cc7d1115d07263e88739109e0ccc15492dd125a07243f7c8a911ed07261da88c706661f4491e81c9114d1ce601e85f70662171c3dc86fd273e21b22e3c3310bee5c5c49144fb89764c4a262c039007e580224ac03d007e17d427d43b592460ed4453849502aa23da1dac5c7110e1fbc1da832f11aa213a1dac03f011e171c44387ef11ee18d42bf942310460ed449684c52625171e01f808f0c6e171ca1188228b8f171c3e483d9007e023c8f785af125a493443645c78e7217d42e3890a8e731e143bc83d90afe00fc047803d09f6242c2c491eb0b5e24b499d857f287e0c922e3c5f7265a213a24ac7ef110e15fc01c803f094a0f4c1ff87390e7a1d643dd95b50b8e17dc24a884f026656fa3f7c9230afe23643f7870b0f7e237246cc7d1007a00fc197884f2736229c25293191166242a3f7c8d90fde208a46ed2ab0c86242c252913f114d1fbe491857f007200fc3f788a7094a0f4c321922507fd1fbe93287ee91b34a9c43648d591ee58fcb7c48d186620cb453048cd85ba58e2464d4b9057a1b8c35c84148033006490e48c5803245ba0a4c0190291230600c91de82a700640a948bd803226220e4c019039122e600c9210916700648ff48af80325b32454c0192c75229600c95bc91430064ad8468f80321a3a1d2c0190749140e00c8502913f0064ace4235803208d244dc0192741225600c92569123006492543db80320f6a445c019242521e600c922a903300648f34035803200d203bc01900ed1bae40c86eb21d60fcc86f46eb87f21baa40ccdb11b5e0fc46d6408d811a0faa3d2d5af10321e922fcc4e30bf20a8c3cd48758666044c99592e50dc9017601d805c90e716145a147db80a21f6a208c0c9082121be06494428ec318a43b046c3807a1b0a433c57d2c49218e2f894528923184c24848298afa20a2388c0510e2105be025816e90bb160c9d24857869e5272428c56d2e2907d60fa93c086a70d4cb22480d8be2203220ac1270829144606d851084c70aa4131484b83ea5532423c0c32991055e1af815690770304b6d48378c0a4c6a419c60528590b3e30282ce905b17ccb3948298b2a48a2412c619255d1a161528684903b18a4b2348198be6511240ac5f1285520463049396901b1824adc48098be255aa3ffc34f2b8d15d62b885748ff300fca7a47f380ae33ea07ac60501e90fee2c083fa8fbf4a24a76404187e656243508093000a004402047db81a252a23e0c12701d612041d894a288df40ac1ba9102858b1ed48d382a528521544187409d8b1618041d491ad0372072c16293b500320ea4237921307b60274209479f8c2656923c3c1130fb11dfe449893b03ba21da3b9c12727e91d2e7bf841b1f051d1602c8053209a385c20d904483b706ac0ed42d38c0a0b4a3a0c0192a551cd614f825f27611cc6240921a8e5f036497580b707b209f2388c3c703d11bb601c94c48dd3030c62a46af818649e21d8c6af0e6202a400883b08d8f0e341e1839e8c8f0f2401f80d102621a4231ec38d2a31144621880b6884b01d42a244238c1a16641d7852b0a221d04211440b896a26ca1a0cee71d62378c775850f13510c9e064952e85ab0f241e69158855b00ec01c8d5a84d316643c28743089e4c22133c7770e06183c17795af05ca1494b064265810a1eda131c60506660b3a130c26120660dcc80e426186fe5b4a12dc129026237e20f5c0db27bd07a601e937080e7181415682d480e31c44385868b0f7e12542a78642808f05840b38f96808b4054706841b2025) (ReplayFast.packedGroup 6 0x22c6068113056a307c09e8c290275140e6bd96a11f1504ee0678f051d0235ac1fb8097027621ba09ecf012a5a3e12045c013181a04f404585b702ca1344b7f8c451e56044c74d82b5179212042818c2e988b30342db9023030e0dbc817408b82ca3114798816509a2415c0898ea1056a2f242409047060a022c628c2132da1311681481872c3904f660682b5027a16dc622816502263162388c7111ded04f60678165022604f46294c3f98a230fc7504c5f9f9a52c46e94c2b985631762db837d227931661be8ee09673063459c4c5386fa3b8a628c0cf01a6413a627cd7d1872373a626c5331245312e0258dfa989336640658c3e988f03140658d4e988b033c6144c4381d60472620c5330dc130fe7f28f311b3207f43528302981b0cf46064c39878e0c0a1cad30307720e5423f4c35acc602e2619c07b136930c66f6807b1ad5303626d8c0c985f4b94b684c0d80261364089817901c220640b98c1f181a30ac1028297185e40ac7fb8f3311920c0c7f383c7042623048244c2f86fa30b6a968f729857416c1be9144981b044c26c8ea306fa3b9203cc0511a49004e03c80130b6e303488f84dd002616dc03c90152592044c76a813d825a0ad409e4c0d89b63032614c12d027b04f40864c0d867a30260898c0d02f124a62db82911baa5c6c471407980f2302409782b5021a1ae435180130b6e0a4426d8c2909ba3754065892902be52bc47149298b6e24a2614c01300f2136c2db816b09ba24a2612cd6f1b1e308e1e58302984314cc0e1407986fe004c03c833d0b6e30761bc902280f3302415a801306fe044c60e8171025e043435c86a3040a13646cd80cb04c2024403c800500f61fbc70d83c7031614448244c1f81f2048260ec33d181b044c30291f3059a17a423f81cf18b655da604c37f002616dc089851c973b17a419e91f28a3b147426d84dd1e05147674d84d91d45140e045904082f735b426c8d6680270cf4009817b2036135e1be910082f7004cb13408b80b2044c0bc81730bd2044c302808308fe0e3c281401382260ad4009808b1db605ec0b5815f1b763eec0d6c0cb173905ee0898edb00ae47cc16685e3035a08248e9817b29c614747b48dbb019626d403c807b00fa140c71f8fbb076e5582045cc090226022c0b5815f09ae556435c86a3181a5c6c26e8fd2981b05ac26e8dda89af35ac7448f0501963c3441984d71e1120ce07793ae811730240098057022647cc41982cd0bc617a415581ad0412474ca03851d29c6022c1408c0d2ab21ae4351829706f23704b638e44981b0de4771408b8522044c0458c1d2ab21ae43518373181930761b98eea8117044c302808b08fe0e3c01a4c0d9b8a5c6c7e24c0982260ad46048c0d025e043435c86a3183a05ac0af8c9d1af65c6c78c4c1d82f60de47b84c0d993a3a02604c2b5181204bc08686b324ea0a4c14b837306f23de48978c1d02be3924a648fc49813044c740833d02f720cc090401380261374895401382f60ad4009829706f22334851816b02be369c7d4807d1369004e0bd812b05222c340898eb705ba0a4c14b83791dc605ac0af8d6b1d1201f404880130d4105ee089817b1db63a041b98c9d1dd505ee15a817b181230320bdc297056a0dcc0978379021a1acc35c92750d4605ec7b8816b02be35eca578f1882f732740bd4c1d82fe048a0bdd0ab024605fc0bd8e492afe3f12606d107193a3da2604c36f052e44040b5815f1b763eec5ced4af01da1a8435b810a96e73a841818f3096d329843504b5d807e4bd25aacb4b068e2bf25a6c04f009638225a1c051009e3fba586cb0d168608140fb909a96872c3484781fb21912c360fc82070406424257fc1fb040e3faa558cff503f2406a557cd8503f23622530c2072c99288615d82431c3d280e240838d01e11e96272852b0f49128e2f7833105f6128c8c947c188421f024eac27f262d26f609481271d1d26d65aa8090936704bc34b49899daa3b841bc8ec28c9305a432441c1884207024a0c9411312375c1f88dca93130fcc1fb91609283457c6ea83f922f5061633581850cd924f671a841b21d124e65ea841d0832396a49bcd590836373a499c3f71a5124be1e48040925b0f24181492986f244f218ac0c31c85006e00d8314872f0e5c01a4927897e54323b4c2250ecb139c2c585788ec30f5c2cc87608033014c00c41c181821f02030c4150d721a8c37181c303820184af24445894e1da43b287250d960e6c0088138851715c42b4844481170214045828a924700ec9e9427984f2533a193c0c9292e0c9c033926a924303441fb886f0da61b5435f925d278a524a48fc0eb2925246e314933c8f3f0a9419585f70f3d0cce1a4832b066524669d485b7076923de01588f6922f06cc0f64913a57a231c1de490d825e04c4737490b9eae3df47bd8e7f019e01441e193ec920f0a941538a5e92071854308861315d523fe06c807691fb23f46b380d11ab523f606680c91d3523e61cc83ab011e4a6a47bc029056523ce02b820f00ed23be2cd85990b2a2882475c46100ed239e2b2855f00a6016422548e39f663f3c2db8fd28acf159c2af952691bb00fc01e80391b3d236630a82e491ab403c7ec82bb1d29231e0188033056522e656982a314e522be13f92b90af1152e2a5863e915b17dc1979684862708841ab8312914f)) (q (ReplayFast.packedGroup 6 0x24403d8e611c9a37f4103859c9957374c6e38c231af1328e1bd8ede91ff014c47f4c93817e3224029807699230fcc8f4953691d73b0c7648d5f1d7223ac75f4c8d80ae01da622d0ef07964372611c207184530261bd8dbe91d704c410383cb0081083674d91ed1d2239bc6ad8ea11d2e04ac64941cf886e59c2039cd6106ea358a004c20d09b608340048113034a069c26e84d311d601cc5ce88c1192101ce19e8113039e01cc166811f10323232475c20d034e06942e08c5b067a044c10b88eb112a540ca7f8177004e1ea419e81130c0a4cac8f981590bd24c84b5a48eb867a044c0518243194508362e08c5b067a002408982b502f205cc051809f041a13642328c09183e206464688eb1946090c6224c8d867a002408981cf042e41948698f5b21262324765420d82260cf40b981792d92083443a8c71039e314410b80732af2178c1558c8d09c2063459c81552755323602981730cee13440a4867303165a42106c33d022605e404f80a302e6170462d80090c0a083403b80272d6a17a44dec30523e5083615a81f3039e085c1668c6b041a307c6468e751d863b247578ea5137a529a654d00b194b434c1bd90ca99471814b6885e9193f4f5c23f4c9d819a3ebc03e805f019a43ac7ab90e70d9e43b264dd1e52af60d8a64ccc9923020f1c8b64c99879a0f148ba4c97818203347184c95879a081c1814c93840e010210bc211042e0b32627cdd51ab2376c0638c4e992301546204c8f991e03240688dae991f361c0669002991b30a48048f1f1fd23f5418181ab0a664f0a632cc651c1603046c34c899912323406680c71a9d32366c980c11c29322606480d1018635525d1cba31d71321e861837521ad32168028f93200e320e24484a68cbb19dc32f865d0335320661480d10186389471d88cd1bf931f663e8e9a98ff115c229899298fb377474e8e9f27963a0a63dd00320123c7c1e6830296d3012c01d8d6f1e623cb47909555025e2da263cd555079a01340958207250530c67a883751ea52e8e1ba8ebc92433b247628ec31abe3a3c7638e75079a24841fb89bd09021b6c760841707291f467628ec31abe3a3c6ef8ec707ee548a3d7c0eb079a2e8a356c1290f5d05ee12f84d1060a307c0bd8c290d5a00ec7068e151be23864097804d082a081c1e693268d5b1ab434684150d6649d441d87d11b2d1a366b78f2d0d1a3cba356cd931e5620ec356841482f7029c28e8d5b1bba3a743468e9e814f31dc0d186d30daa1b5c93a925d014e00140008c3102f637845308de682f701ec055817b083a35a2053c0a71a96379ca998de898ef04c40948e7698cf3b147618e751d8e3afc7608c6718eb0fc4639c48129bd31c602980d500ed31be7428ec51d86377c9e58ec698db030c7314c6ba7224e347184c699a9a37f4a998dfe98a3044c62891f298cf3b1c6ef84211d81319606480c31aa1318e7c98e851f5e3c4c9c6952c8dd340247648e330dd23ec2630cecb1eb636d44da807b1c692e760d380768b830cf4a1c8b9c8b7f17042a485be98bb36ac75e8ffd1ea6435c066952c98b358146298955069a0d245674c538afe17bc9114c4da196402c1ba90da988b014c71a900b1d96030c6144c41a1d23b2c7ad950b21f130fe71a900b1d961ba47d94b9d82260b2630291f3059a17a416446e19b363a8c4da8f3280130024a1c8b9d067a1b82615d2010cda14fc2af95de981b3b546dc8e3b18663d8a494cedd1ed636f46198e40908f0a4442349238b5a590a370c00902261b841664847a5760df41bc901c8dc3044c30282c98d7611fa118d11f06fe41420fbc4dd02f106b611892c30511042e0628e14811715145d8807680273d8c1bf8f2a80130a4408982b5181a0b2404588e30012004c2db8f0301da042c35c86a31251004e15a8ddb035a3c32004cc0d05920a4404588e30026002408982b502d603740fb85b7040a3c0c01d80ed02161ae437188471f0e049c491821311821b848b64923a27a3c0c615908483ef002406e816b181a0b24148808b11c6004c08982b51e1a03b408586b90dc6211c8c080d31f2230fc10988c122ea0f1418181f7124530fe8a28f0d211a30aea5c8923903242ea423c113001205ac0098055108e084ca71484780e60482370c29700f11a9601481208593004c0048c0d0226057404582c90b6e08147818dd5019654847c38303136a0f1c299807b22da1b847318059210a035c109807685930ad46ed8f0d019646048c283f7012e1a8435b841502163e44074953481171374004cc0d01160a4400488e323ba033c0098113056a1a942db82051e06568c35986b924ea1b8c49182c9210a211c7c38c210605211e1498377108e452c731818f0245248e606808b23ba044c62e86a5a3ba033c15a8c291e190026606808b23ba033c0098113056a248c35285b7040a3c0c6ea812d021a1ae4371932f059242140e1800918991a968ee82b518560b243524923981a022c0b28c2a8d4b033c6ed8f0d025a0a5400489230d4a4232615cc2b23b9022e0458c2f82260cf40b94bc98c66048432f80fc8117303400981130116307c5e482b502f20b2461f85b7040a364c74d8f2b1fbe032c62083029793004c606808b183e044c5e480cf056a05e41648c29040a16dc0678d671cfe3aac01c804d025221bc36a86d70dbe308434a4bc9819e) (q (ReplayFast.packedGroup 6 0x11ec0048c8509b2367c7478f1f200631ecaac83030d76542435c83c51faa3fe4371900105764d7c81684ef0a2e534c7f44d9f81be090c1228cd7236636446cf8da38432022a6cfc0df049208e40b9808319ae0e6404786332be6141c81694f9193e2dcc2bc829b079a16bc05c8cb91e4233661818e9099731dec7378cc3121a32e23bdc12b06063a2c3bd86c31d19321623d8009017e017c642808b11e6542410c8fe91ff23a3c78f82dd01d64f1a642c4d908f211d423d800909a2336474790051e3e31ac801955908ae1af438a8c85095605947fd88d12cca498ca5b4cd9817e0e6404786330012090c12291b319ae05cc04182390492141ca7c8c9f0af20a6c2d780b91b22031c22b845314ea3364a754d919b223caa6cec0c708ae336453f4d919d36408c7ef88c91fe1361679883a1073613cc1c5838d1e363ca416b93da9aab56246aa93469b0700fc026812b0ff24bd4ac4869107160044350872301260e846cc8d9109e64f6c16b8d829a9f08140fe82031a9e41b26c0cdc90b6e371a6bac5b71b7535c62db91109ad33bc42db8ef499eb36b486f8fad106643821f9cc45009a00146ba8f571eb20fcc7aa4c459a9a3112376c1310dd61bb401f958925ea1b5c350801119ea024c6d746ed9b5a1bb47d64d639b0e3ffc78f91ed0a72400a6aac6a1282123ae2268d4d11d60c0c6aa8d749aaf353c6a54d55860601047aa4d1d9a2e16dc68e8d1e96e72dcc1e2904680c3352c76190ef1eae36bc03090608f5f1ebc68f4d53889a033463d4aaf879600fc06883f103461b5436b8723155e1a526a8c4ed0bd5353ea428b0c9a9b0f241e690e299ff034467f90d09a9707fc10390629a5f0dec8664d2986fa3d72692d10b1ec644741e582050605348674785b71d41346e2268b730b6e31ea3d7c0d12a5a3d4226bcd1f15fe345c0688d1b02ca1ebc2db84d68f5f3d4482f90c9009a1eba68fceb90b6e3b6a68dcd1701a22bfc68d85b71a3b54b47b44d1b81a23d4482f90c91f56013410083cd27d9345e7fc85b7203534561bd837f219d344e1bf8ec29843400c8fa8f2b1d36413c7ef82bb2b061ae414b86e318424f8a688cf63223a442c8348db92232013409483cb040203249a3472d9ec6447488590691b7244647dc804d02520f2c10080c907f21bb22f3cf631daa447488590690bce36e236ecd010472092414d959119e21b7420b84390e5a539c8894d0f848611ec12081788ee704c43b948f791ee0562683c1311b8e36046d2959101de0b74a0686dc99db037c14d95f119da01da649c37b226523f601e84f3079652223b9cf3d1d56368483c9083009a03ac06483cb040e1a5a2cec1ff026201343b9820b11fe324c2ce8d671dfa3bc41fc8e9307963c022cec2bb0b391dce9ed88fd22f23c046e9915d22d603ac1fc877291fb341c47e8eb51dee0b74b6b4d0783fe0aecac186b90dc6070c9c184f32159231e46383aa8e130dec7b74563a3da0c0c79544f1a6be0e3c8f840618576556403086b90afa13c429386e31566221c2b1870899cf01440278f48984b013c0258df4841b11348f68b73041a2bfc612830319cd34161e480d119ff0fc4ac4941299fb41ac100912280cb01a403280d103fe081c843907b1b4633eea83953e99eb04c4b2d4ced804a0aca675c37b20dd3376068909f1f7e0b74a6a42f982560be466e4ce99ade339e0208f2699cb360c7ed80cd0081338e02083f11b0a0e846cc8527277533066c795311f3106fe22691ed1e5a3cc466081be99bf07fc1038fe499b7485c108968f2a7532fe0268cbe998f11348f690171b12406c6638fd720220fdc35084f325f1331646e844d191247b403586950e561a846628ce119be336c0208d8299c33654020903899b7336c66fcd8f2aaa384a66ec44d081e3cb46b78f311e363c9c1fb84f314f1336e27983f10741336670382b71c1d335e02b820b00ed06fe78d8f1d1e4e06ac27983f1037e50741d04cd186ea39e2661ccc31e6e0af47ae4ccf809e3d32666d3731b05332e02595449993332476d82011d4d33260ff82071d5931e622a83cd08a237b49d98d6a855b325474e82ad1bba39bc6ad8e9118f23a823bdc77b1d220adc7454c95818e03446ee42ed85da0f342288c95057636ec9458e3e992b368c9458e2085db3254176951b1ed2080479b42ed83fe081c17694bb1e81325601d8303192a0aec7b28df91aee55540259282992b0c0c01d8d711be63cfc1fb804b08221a425b4c44d19122da4aac86b90d46331464a8cc7a02e3624aaa8e0c998b414c70c95551b312da62268c8916d237c2661c2b905763ce2660cf1b1e420adc7914c8d818e53ac06882b91c1d2ac60f98c8d15610fce1f9953700821a8429a92f899730c0c65c8cbf809637c2060c0cd0182398a65cc03b29413246042818b02b12abe29a83a0919b35946f28ef300f653b2393caff021a1ae465c87271fe23cac46690148e4f1c9c35183c92a9632445574cb99e4e40444668fec98db03446364cb3a3da2d34558869095ff04bc09681271e412ac657f8ab0996337dc7198e2b1c3a38bc1e593e298473b0c87790dd2186308c7ab453982560102297c5390a6a14bc5fb4caf89e65002656cea31fce3fdc81588c91e651b8670d8d9b00f61b82619cf271b1e30cc7094cab9d720dec75d459d8262043435c86a31956) (ReplayFast.packedGroup 6 0x32fc0858a2115622fec2d7844708860e7c2b2857700b24c940d9817318fa092c57f87f1183a23cc1e48c7f9fe240547cd81db1fbd2fee04f96790cea136404c80430c9e00245fd817308fa028463d82930b6e31fc2da88f301160854991853f23c22516afe89450946255263fc5b72c4e345a5fdc6330c9e05b4128823f18fa2bfc63f8bfb077e0ee42d483930af106ce2d7863308fa11dc08891d911360abc0d9970a991b345464690fe992b3f242db8fc6991b0df48614c81836600d2363c9a7089e26621d0c3a10d8e0fc48214c7f98fa042c65f90351b5e307414a8c7b9f26382c80293cb200d307634b830301da3c3a3f8d1ed23ea13be68d85628143400c60e90148133010c00480df0486136404c9325033e46d4aca96c9048a335c1cf83bf18d613bc0b0938b014200249929595073e0112277c3bf033e318c022c19f00890e7e2d784472dba110a022c3bf134e0114708899906da113c811409981be136402186630cbe5b2404c824519ae0e7c6d187f109de055422383e107d513be06f8cd71b4657cc1df8c6b02c223e4121938b2b2a00240508361243e07cc18a87ed018613bc6408de68fdb4e2c6358315034604f436a86d72a0a1b7c8aa90af2b2241fa18ac0d103461b5c36c86950fb60b52050c3bf11f21fb403b89a703e602844cc844f062a068c09e94030dad1fc606f800900865b246d1839f048a026432f866302e6201c23e81110492090c285967901be335c11c824509b218ccaf987f1243e01bc43c857907d60e4c1f08c6298d701346734c63934e2664227831513520dec88d8e3b14f7108488949a99f8244dc7b7873122750c56061831506f638ea4ccc99f133626644318994934f26bc4d489ad12be467c4d347f181be335caf982490a160a6c03b88c108861fb21cfc0df0012010c66b82450cbe13641218ab1073e05846c887f1243e0864af991ed037e25440638457192a53ac6468d9d1c3214ac53d495182c232e466c47f18536598c03b88c10116248c22195950fdb1fc43f287fb0fc6218c3f6439f8012010c06f8ab119ae092411c82450132197c33184d9048618cc327967902e6201c23e84770222254490f806f043221e42bc83eb07160e4c1f08a21073e318c795812b2029318e0df812b182f405c80c8f95279638321cfccbf073e3cac8258e152dfe41047cd807f0d9d0e7e01f91ed18fe32cc97a872307e2161c1cf4a21a076384c81c903727963e621f5d3db08860faa4a8c2490a16091406f8633053633b42a380770bd6305c3f647118e223aaa4a7c0cf18d50c56068831489df03440618de7144238ea1a0cd211d35010e0518042836b2bfc34b410b821631aa021c4ef09a206d423d847508f2010c26c809f00120d044a783011b55253e9928399011e18cc12191b319ae08e412491b50a0e53e464f8579053616bc678894f19a239da4a7ccc319010d0627784d1036a11ec23a84790086136404f800906820c040948dcb019e31ea1a0d325205a0e640478633048646cc66b8239049246d428394f9193e15e414d85af2d024eac4a7834106ea0dc4766494f81d652ec64094cd05d603440618e3a89df13440da932508f611e402184d9013e19d40048165033609441258245205a18cc32784ef1b4e141c2d8943b18c60a4cafe894512aa25448cf894e89df23cc04595090a7e07cc0dec4ef037906d623d847508f2010c26c84d1013e0e6404786330012198c32f85eb1b8205cc080831d1b8a0acc01981b1283206d4b5a84fd04a9372e6e5935f205a23042c581d10a7a490410e4dcb9b6232aa6e2c2430492231c6d185069b83027c1cc808f0c6609140b2824b04a208fc6d3857911e6022ca8494f903e614f4277902d037b23e46e08dc5019e068c36a86b50dbe371c73981bd1ce1371e9e68c291e2a0aec7884dc59e263d4473a8f3503b63d0a6e0cdb3019e068c36a86b51b7f55641bf8e871db21cc47694db39b623a147638ec11d8603443984db1aab203ac35994cd0d7e034434f90e7090243b26d5cc3106fe0ddc87e4c7b83461b5435a9559195631de1bf83771d9d318e63581c298ab330c086490d86fe3b5247cc12d18ed070e6378c5518c5010e23d800918f60a4426c84d1013e02646d586bb2a12022c4798ab100864c9429f902d09de13f447c890d02ca55e49f38d9104aa110406982250172070c7488e99078a32e2486cdaf01a636c247ccf2106e63c92021c09f11e60a441cc808f08f211d423d86330cc6197c2f5804302e64f9c18e810111f20acc0da87648087134426c8399011e18cc0b28251047e0cdc463857909de14f40218daf01a636c47908e6f1e363ca478e890d05760f143614db19686070c7488e991d163a3474f8e8302560f14240803d05ba03bc96a41c3860655641e286b920263f7437182bb038536be7958e9b2dfe542c8204dab80120c0423d847508f231ec26c84d1013e2ac46d59325205a36bc5b980d3183a4b226d7c399011e18cc004824b04a20cdc6d385070cb64a6c1d54dab88f611d423c94190732023c31980090cc6197c2f58da702e60c74b5b4da78732023c1258251047e141ca7c8578987318cc32f83190bd52dce5b990411e563a6c61c904e9b3f196c9f04b738b6e2dca085c0d3021531ee0048c7b03e60c1c04f8ab183e6022c5584c85813e01da63dc47908ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f609481a30da61db468a8fb922360fac88c41e39f4e4eec7d241bb80a605b41258251047e231447c843903461b5435a81bb12163c5a0ddcdbf1b6506a6327809909b25b24023806b082e018c0e18c7103e6010c31983a102e611f4b64806b0b5e18cc63881f30c9e105c0e183a100a602040b9811110f208f49f38441264600242c381e3043a14fc1db8035035206ec6948f50837704c40d186d50db21b7c0dd8d05199e552a0ddcf3b03763db20f1c06b0b5e18cc029808110f208f49f3844103c60a046d5458780d616bc319805318e2020443c823d27ce1104991841703e60354327804d0252068c36986d50db21db436f954b0b0e23cc29f83b7006a06a4341910f1f6e0fac886468399ba06ec6754587825201340f981a30db2552c319805300d616bc0408879047a08740f185870cbb35c486041e380d6020431994b72cca197448983b703c622822c3c129009a068c36c954b0dae0a042c3803d20de0dc483a45878d2a2984b138c448743014c0b6824b04a208fc4628439271623e40d186d50db21ad43ed83a1009a5564aa58eee874323e40d186d50d6a371c73e41c3819e03447d78f5721d6430c8768489096e1dbc35b95591d8605b468a406381325b240358417008e31c40f980d509b2010c31980090486368c66b824505365654af98173296e11f4b32865d1226018c1d089a906f6070a279c3c322d50e8663583a10b0e0c540988f451e6e3da47af8f611eca143c27983f11705161e01f803d1e750e860948315007e00f4675906680c70914121863301a2070c0318708838741a488590990dba4472031c0d119260dec89b8fc1038644ea023c09918e207cc06a84d900860024023806302c205941d081bd11e608546c8872b0b0e1dec1e490211d2e3f6c4648fec8b0f40444968e908743028406984571ff63fe474782b914fe0bd45284063808e0264b6484d90086002403583a108fa11dc088816d00c602842d7863300a631c40408879047a4f9c220932303e60354395841700a6193c2c388f30a7e0edc8ec8035055e1a0a395cf1f1e420de479146838d06404480b90191f2a0f241f881b28d071a0c1e4845520422344aed46838256082481c8f9d1fe600fc07782dd0d05161e8f68d17088e0824222423d849e08f40e288910af1111678f85b71e610826026812b04121dc4222803f07e2579a223d0050b6e414a031c0a100c6034c22b8fff200a3c7c80381b31f250e8620b8c7100a618cc0b9817d049608fc46284391b5e0e840de957d0c0251da1d0c0d308ae3ffc78f900718e64002035c0d501024eac05c865d2e05011e04c8c7101aa010c14d8cf1008e0584a7285fb29b9011e04c96c918e20a6c67885af082e52dcb3280d51b46335caf9804309b247b4122824303e6020402986330c9e00240b9819b0cba11f423b8111068a244c43c84410bd6224415081a9008e01ac81b8f2b202a413c8208ff1007e04ac16e94d680d72d0c0df806b2022405c80c8c75202501ae09582090ee2111401f806b0e9e1cac22c83a107e2161a222d03b20723e641f5c489096d0826095954b27c63f6a023c17323da011c81b8f2b2dfe3e6c82081c381de280a023d595001206fc22b804711a22e5c5c78b8915b6287caed8824808f40848128047204e06ce077848908890266021809909b206cc0e1816111f2253c04181650012068c36a86d90d6a08240aa85af088e110c1f0839f0c3a25441f548519d7e3ae475781f92a950fae47c83eb0f5e2ad466489891a3e328c60e816f19611ebeb5f82d68413058447c894f0346059410487af013e23ca3d7c6d50d6a1b4c37386d90f5e022c0f98215129a2ad4300853f0a1a0794428954b1d6a3aac73f93bb1da921467688e7b1d664eec75447af80ea10942a3861d0b52148c3008394841305840b287af129e027c5fd805700ee08244284c1d8b6e05bc6f64bfb91f2068c36a86b50dae57cc58683bf18d62fec09e8c1d1ad23bdc01f9504983b30a4aac8d2505723dba5fdc1a30db2552c18a803b1ad11ebe47c894f03461b5435a86d900121ebc04f808b03e6085455a8ebf1bbe05bc7614ab5aab231523d7c8f903461b646228c230f5e2ad45fd824f25a60b5a5fdd38b1962352cb914ab591f257cc58683bf18d6319c01d83148387010c04c84d9038606ca4a8c09f156a4f9a0e1c161021606f40b2809f156223cc04582151b22070c5fd816520223c841e4895097f705940b08cb906f20f24810494d872a1fc6991957c838705940b08fff1ff20f2465c41bd8fe20d020d9c67509b2026402180092cf2201c04f8bfb037a05cc23e81b3038507960268c24836716bc2238443073e15942bb805903664c920e1c1c3011607cc0f2837d06fe0a4c7ae8e372daa3ed20f2c1e521864314afa90c107e2265a0f2c37b1a2a543c60e41c3a906070c1df88c12be607cc0f28aaf2bfa0a4ca3c8949128e252c444894c955f311460e90c31ea2432486290c1009a04a45574c1d826234bc1bd8cff1a29070eb388c62837b136404c8bfb129e027cb3c80430c9e05b4125823f066e070c0de85af073e4c9442888f32e1521461bf84d6837b08fc128824b02da253c04f86330c9e070c1bf829509ae23cc045806f118a06f41df861d0b5221442bc41bd837a55f226bc4d71a4a3b525fdc09f2cf2136404c80430c9e) (ReplayFast.packedGroup 6 0x14cc2978065222238fc6dd9525224d096e094813104b63d7c6bb95251ecd14ce18a91d103c9140eacc88dd0cbe18cc00485030e5a026428e80d919ae244c6358533019252640d18fcd0ee21b5a299cd791b42341c6e9451dacf20e7c11e83bf1cc245f48b58421134d140e207850303e623fc0bd450381a25664207865f0c6605ec06c8cd712260b546358315025204c47af8d771ece3d9478a8015802a4eba278c633066e05d4a5686dc817b018423d801b2b3213648f6811108ee11f40098009044e06a405e94c719120bb48258d93202a3cac81b812b07830fe46aa42ed997e331c17c8cc4817b0024030847d08ee006cacc8111044e004c26c847b081e19d440380bd2dfe3e6c8258d93206e163c24483f916f902f60d4959923da103c46e865f017a05ec06c8cd703ea0be40d9804f009a3c720fad01120363f5c6578d8883673384348925d0e4633041f880411b0a360c6c4417bacf204361cf86c6817b115c0668d8f1ade36546cb81b31afd018632f867509b2006c00981f7002e05c418d817b03ea0e4c03085472afa078403a81f3017a0434176818b25a2055464880e9299a14ca176c39311f230340d186d50d6a0bb436f8ec285db5564ac18f3c821b23e4086818b25a2105c0aa8c9101d20bb41e0837f1da224bc6b043c19d7e24bc6af42ed820e1ae435182ed06fe0f041e48455012e36da1e0c6970606013c7a242ed8d461ccc375809708b20f246d6410d91f207940d186d30daa1b6493a86b52a962334aac810d1ebe0aec79d40bd863618cc23a8479006e0f040808c9080c30e4c47c817106360184102813b03e601a45868cc900ae01dc073818b010a0a0405e841702aa324407481070d721ccc22c82950dd50816611837f0bcd04ee47c88eb06fe3472030c17102660c6c19480170c66002423a8479006e4f8408082a1044e40b4648813b072623e409e8c0d00c208140d1413b91f20bb43e885b702750bb61c982ed18510e4e0678c8e83eb05c400483930316021413685470a7e55f40f0807503e614349688155273605649af80e907d613c428e90151fbe3cac7f882bb05ba07d2278c4f11d2e39bc6ad8e91079214e2278caff020e1ae435184f10792115404b8d8e89e30c0c34b804f1e390fae64780d30196364a136c26d0e2216dc61090148727039c55883932afa07841e083eb09e23a6c74b8d5b1d3e54946ee44f1997e322461987272ab20c0c66686b907924f3c371901526f23f7a1e0d3030ec64d7a1c9cc89002e18cc136856316e611d423c902d0202089a0bdc01303ee05c401e80170cbe198c26c801b0c66531c1238237191215e4acc876f09e205ec97f839303d323e4644803d03461b5436b86d924ba1ad402583c103d2140caac8cc918f2332c6f643c1807a179c3b995830b3a39fa0f4c8f9079a298434a81e9199254b479b404b809a012c0028c6882f75664a638c89073e0f040bd813d11f2068c36a925d0d6a474428187ed2ab233220bdc8f919121c72053c8f909b2322412f829b02f60bb4053471d8a5e47443f644f191f25664a63831b0cbe18cc00493e109e2231cb3883ed0346474436a86d703ca497404b87710e3a35aa3b8c52f07421a523b7c76f0ac732243958b69209e40541038562841b322429f81a90e5608342b1476f9912005c31984f12afa59c40d483eb0e560c0c5b483a1209d1cae1568e9a8e3b1ad420895591af500f601d803d00723572388cfe52036402475082bb18911c2601696028dbf0dfc60646dd863a17aa346d1f5191e358c7fc4227abe651fc8ec4037a86e126a00dc601044e00dc300801b0a1617ecaae401b802607dc26c8037264a40b419b801a8b0f0a742c382970d070a541bb8b728b0f09b44908db118610a7614e8c5c803705c409983290cea4c948d686010012162caec850704ae1494212821f0ade15dc112867308825a04303858706520a4c29b89550d06215415296050036251a341c71708ce27822c3cc5d08e323bc62c42058db208142db87110daa1ad436b803b2ab254147be429d853a033c15985b71dd254b47ba42b39dd654b47bc429da06216dc817426da3ea0d048018d531b0d00de3008037044f11ec99140378cea197c33183450c02139c009863303ee05c4099831b02024c8c9f086010012162c283852505420ca48d682b3044e095c14895d91b460a7423883812bb6161c2cd826d006e314c53745878afe14dca18930088e31c7438c8785234e0c4429b95e908e2160459345379432285c4f1857f094514ce6898ed487d73cac3468df0847b08f44e5852b138d0b561e282d4874314cc29b852d17ed07fe67e81ff040e421a16cc2d9220a3dd416e90a685b30e847b182d91e950e8616d82e1213108f629889d283c7090c99141c383c63c5a0ddd5010bd6523c32941a98a7e337c297901a813304a40988f6280d713ac94d401389a2002418080a30025011eb7f904b202a3e6c244896305f62702021c0d1009a04a4aa595428027010c04c808101aa136463881f3008e004c0b081650bf6018c0aa94dd298e062ca72828124c60564074806b1a2a430c76a80cf299901ae06888f90346533436c806b009e0134739406b81a2552c428837f1da1018e06a8081186a4eaa009c0470132136402180630352193cb64806b082e070c63881f30c6606ec11e80131ead)) (q (ReplayFast.packedGroup 6 0x1cc23e8477022203640ba94ad021a17aa050c09b0d1a028409ecd17088e11142db812b1b324d1c81e40d98012001432f807308fa11dc00980a70222136406c82d702c6090419b8633037654042f5948f1a4e3354020820904b6340206cc65f0c66139c2f580d902ea043618e950081b318cc32f84e70bd630e4a8040738cc6029c00280130c6613640fb801702e20934ab980d92c3e04340048171049a005c319957301b20b5c120809b037a2c34af988f900e6062c0d181e5073e1b5c1df80990d29043601d803f00723592039c0090482026c0de82d7161a04ec03940d98c02577c0e5847f1762222a05dd53b27aa3542053c47b0026001435d81790482029c992902d08f213642c340a7802611ec0b881790732023c23c8475000a18cc004865f18724f84080950081370e4c1f5400589a2001204cc3a105aa02468b583c322b902261ba837b225901a631980bf191201a45ac958c80d302fc02d8c890bd60404029818d010a10f459c82af08760e5a027c0511895011e57f8e6f02563a42021c04107260fcc62286ed009e430a002c0090602001201bc3eb23da13bc1a040158b6e0dfc01b40058026001400a8252806f19744978dba803705640aa86c6802b00dc002801b002a4c9429f84d90026011c1c98041008608140b1819b047a3f34a4c8dd28087004c26c8005003600549928037008e0e4c29f804302c617ec09d867303e62c342d881ee8087004c00d84d9002a4c9400280370012011c29f8171064e11f4021804104b5013e020839303fe158a023c53f001209b41f581a90d1a47b40b181b300d216dc68b84471b320be41e04037800a006c00a93250a7e1364009847b08f240b42c34005802a4c9433a84d90036004c0048037081e01940028143028e052c0259587073e0cdc1149367077e0c8400f96110fe617a41cb40058012004c00d84d90cea005401b840f00ca011c46e93250a7e026c02780991a22324c60480c903461b5436b925d0122025c00283f90ee245e2027d61111ba4c9429f808901b223fc0308cd703e60a6cb629353077a0e2c0278129026235dc79b8f5f195e3da2027c0d10a7e068c36a86d724ba013c1d083c908aa025c6e4404f8d2a013c02680051ae609747a3409ba64a14fc0b185fb0ce653742b685b123165b148d0870903d102262079325033e0432032d3250a7e066c030839f0d8e1472025d26326aa058c2fd4047806e006c00a93250a7e13648f681a90026103c004804b008e058c032806ba05e40541b6902280cb237417681f5010a036447f82f919ae0a6c67281bf0172013420b806519c21a5434886930e921c8c377845919c60fdc6c74065819a36341b68d8a808f4c9433a84d90012066c403806102f6011a030c0d911fe0a6c05a80bb005a02241de9352809700dc00a932509b2006c0098171041a17ec04280d911fe537414d80b8806f004c23d81f7066e11ec032801b08ea004c0fb8037065205c41cc808f002a4c94816853f0cea13643198009048e08dc02583ed27ee0e8c04d96090ce61fcc2f1806101d204fc3978c8900d601ce11e813c80d7136464488f9052214fc05391cf18d606d4035852f00e506d629f83a100e711c4159406b8d2e3a4c0394065802611ec0fb8337002a4c9400d81a908ea004c23d81f7006e05c41cc808f0a7e13643198009048e08dc02593f70746026cb0486730fe6178c03080e9027e486465f806519121cac82783a1036901965b482ac80c300d40ac81b704f2067a025c399011e18cca7c88c71b3e15e200ac4d90036004c030847d08ee11ec025806500d60052021cd4f0a5e14cc864404185ee026200ac3930cea103cb058111001205d427985250a8e14fcabe81e103e6143400a809903461b4c37380411b7252647dc4041838652646bc8da12776369200ac3930082019c09481311aee3d9c7b28f15002a1672020c39300820f24281837f1f6e3d7c887910d106636da020c3930a72167402080431aed16767af95471b6d158e86080411b5114e61c9840f06fe1bac37688b51162128c420450399ea3d52279c39309e61cb404c81a30daa4974299850306be30e4274823d1a71140e1138503041114ce6a78d568a070e8462f44f38726197c31982f709e60d7461c831909d2023c6938c1123364af402083f1292230ec47e8c2689e70bdc32f8633044e22142f5832704b607cc48b8b0c864f31141e4845108aa02f41938c9485ef04a40988f510b6e3da212dc393041219740208d751b5108261bf81ff87260fcc37640bd9b0236b2032c04b00260184032806b82c6094a032c01b09b2012c035806108f611dc23e80130012201c0ba8c3900c901ae274853f0ca5019626c83eb081e197c327806900ca151c29f957d03c207cc0358417076e06cc1e480bd03fe405c6c49019002a3e520ffc12b1ade3cb47978f0f1e3a3c6c1fb848903561d3417b8b80817b0f2402080bd1b1106ce7cc8d8f20763c9c4199038817b33841048ce880d718cc03583b880cb0fac8f6806480d35bfc7cd904b1b2620cc7954065a3ea237468b844505f201340d9404b80261364030847b11ba044423b847d0cbe19d400d80092b3213c411380bd0a06058ca638c89073e0efc03280991a22324c0d186d5009601a40ff852f2a0e374a025c6d50dae4974025877109e61a52032c8dd04b6) (ReplayFast.packedGroup 6 0xb6414e8075042a02dc01683b90fe10a7626184bf0c6615142a392010b520a744ea84370ec90b6600284d3099e005426182d508ee11f423d83ef0c66039c479808b042a170416c86670bd60c64991853f23c225044cf895d128e59ac4bf42d9a4024c8c29f42d5802a133c26184d3000a238c974847b022605b418082ad04b601044a09496855b36d46ed85b71ba90a76900861d23b2148c18c828128c251fa015c02b1d95005600a84d300c9005600280150bfa4a4c26984cf000a12fc261839502464bfcabe8171275608c611e829d1e1a03ac7c840678462308a00ac4cf002900ae78685b71e05005626984bf0986002400280150cd2048c0b893ab00ce14940158c3f00d701ac2bf95fc805705c4015823f11e60a22033c1712756238c12d894f187e019caf9967126061ebc1bf940f09ad019e9d5806704be0c041258047021a1abc11e8e6c80cf092c086960b047a019a00ac4bf0986134c00480052402048c00a429d8a7e096c4a7823d299a3c3200ac3bf02e24eac61f801525be098200ac04f11c6096c64c894f04c20c1c0f982ad002a0a72164d17b21ee16dc8c242b39f3e04e2156cf871e063264181429d8b6e3c3213ccf871e0626d46ea426d9d460dfc76e425d84ba3182132c3031f210976370837f1251096e8ee900a84af04840cc424d8b52187430283952ce2148cb8982c8848b1044a9f423b8ac215c4206420d86e63fea104c23904921462102c277053d013e026804e80c70c540319544817b00fc01c80bc83ff0f9c38441f7848e482a0fac5331a9e417c10090c883df04c43fc41e98b16577a0f0ccab06fe0df476641d5a05a17ea035c293128900de01b806a838711ac1f393132d6906fe11c82490af106f62b29336827b222c09e41bb8a6214ac5c1404791f2011a0dac23b265106ce15d86c2835f089498b41a9847e100c6d3417b811229fa0acc85712d60d2c4be40fd986254b407e40a1811a0e44050400589ba001209ec6012e1e00d2087d50329fe0562086c601282903ee2d8828880e701cc2db9117224638fc4998dba81f311dc088822681b3159441040a188da11fa044d4d10a622a92039d0c71f5638ac9e590c4800b0024180800480cf0a4c4aa807309460362002c4d10009018e1e583c722a900de044910506e243fa015c09f02e1006ea9d860103a90016050801b000a307c0b8824b02e5006e0029511005600dc03180050c9e136400b8121179200c407480f90c0256642a3957d03c207cc1dc84170246063c00d894f299a31bc486810d00ce4e3c07d40678d6249d43a786d30346019c09884591da20fc476b410d86fe3a1a07dc37f1bc1006e63e801b1442042c5a683c91366305a01bc02b2b2a018c002864f00121364090802f01d2044407c817102e6091407d81232be6063ca4081f3021a00dc4a794cd121a31ba01bc34123da00dc80a858f021621344d9410d8c9e4e3408685b7021e53347828e891e124f2c6f6410f8c9e476c8298fa127963862086d38d18de533463d40fb824200bc02a812306c207c410e8c8480c700ac002932500c614fc300850b0abe19cc09081110bf5018e03180a18222048400240739496289c51e8a2f10c62912031c02b0bf619cc2b6855f2b2a001426c8675081a01cca6e93250ce616c42c9856f0abe0024abc825706520594031819d014208f4374829301b325544f689e713de218c4f440a1833a08f437486c7009657f2039cc1f00cb05c41228172800f04b4a668007062900ae33a800508f601940399665005500de01b8e9a805700140159325014213642a2820f236a14940328399011e11ec319865701b24f8432d8c1f024205c4074823f021a0a1c07d410d8036321c067810c81f7002407d800902f60a4c087813c82f7278429b871708ce27ca09ecf931d1e3fe47ea81db1fd103ee07d810f81a20436a6680fd98ee2e8a07dc8d51df203ec14983730a6e3e5480b8347091227fa07dce8f0e363fe206cc0fb02410286002847908f601cc05080a3183e05c205dc04524860cb433e40a7814e043c33f906c814f0cc402240438086029c3dd87b30f0a4724b178887274629a2053d2ab23262aa2050c399011e18cc0908c1f01fa05c432d8da680e7307c0b9406582460012025c57f28be004a022d43d2bda2fe2021c9ed0a6227ca01bd01505763f7a015c399011e11e45e4401b98fe3a6a00ac12d27d9004e2fb9716800b0024002864509a200140098009014e01cc99290a90f5e00dc23e847702221364a41801b161a010c0b1802b191a00243d78b0d0056010404d801500121ebc586802b0082026c20786751a9a1bac2b195db008a050c0d188d10dae56248664045881e19d400487af264a011436381550b5e0e7c132815900964baa022c63300ea039ca9d80bb010a06bc190865b050e05645ac92da8057026c34691ed014200ac0268f2a8087136404d8b0d081e19d4992819b100e0114021806505b208f44b9897b12da12948bc406580820052022c19b01362c3434691ed00565bfc16c904b27ba3e6a015c445009a04f200dc0090cea520c2078111264a0844032953b27aa23fc0b1802b26ce067c1cf8045047a006c044911c806f0024053800500e64c9485487af002613640fb85fb29ba0efc1208b0d053a026c01b88f90d0623ac6114073800a004c31980090cbe))) (q (q (ReplayFast.packedGroup 6 0x149888633031214942a284250a7e083c091806b236216bc1cf85e30bc217ec081902d09fa11043e181ad0aee04f2035c10b000a001c9888633077e01ac05b937f24da021c2d8876480d701ac0d9c22501f501ae0358c40835f0d8c338418982be136c0858005000e4c440c491b10b5e0e7c2eb85e30bc217ec0298123020640b45ce84410aca53e444881c70a0d0626004801709b6042c0028007262218cc1df81af259616c40918301044a4ad45ce81a703120a0493681b5043906c60658c96835f042c9bf8005000e4c441df84db0012048c0c4c2c9055a3104050893907ee16dc2da8b6f14ea128c5b64073855a31040658c990056238c076851b014201cc10189b2811b0024046410b821655c207fd3f92a1a03fa053c0a72551042e0028007021646c498885fb205a062426381af236a42a406c41af800e001408591b10bae4c442fd902d0312131c2b294f92a1a062c60f81830a0e0904034c009060201a412e4189800a001c08593112a1a05c40c1c4db03060e7a07fc189183e5a0407f819e83130674270813b81b61192085c009034a00140858c1f060204bc23296ed01b602fc12e412f800a001c270410b834a05c207fc0db09c103f607e845708aa44948448f07217204bc0d940fd94ea15cc5b640bd86be58f433885e326c9028664c8f871baa3c0c8b6917f0382398a048c57f2ada5c5a034c37318c9019e26d93f68083038c14f815f27d500f609681311db9006e2108e5c802b4a5c9c34007802a001c0b0801b000e11ec250401b802a001c0b084bf002a001c07980050036063496d84bb1672058c3d5401b8976001c23d84cf000a006c27684e909ce15a42ef948b2afa19b45098797007a5884509401b800e11f423d801b0c3a07a400d861d077e001c23d84cf000a130c26996bf00cd006e003847708fa11ec00a80050c6617ac261801b008230aa00dc015000e11dc319847d0bd6058c00d806880cf25040334069802a130c002801f0cda010618e80fe80370054003847d08ee11ec26781890c6617ac2698069000a0b1c3d781b119b6006c0f295f304b602f40f98213077e0104048403d9282334c9bb8b82800f0054003803d031a12fc9d5403d802e001400a803d0986001c31980a1236a08e4acc92010b5218743b28601093215d40f1831d27c1028601e84d3002a001c0028165013e022c10d829c807b00f48e18005099e134c2618015000e062405080df19ae57cc07340a18216096c015952d063100f60028015000e059426984bf0c6600f40e796712be60934104808d86020a7201ec0050a3618cc00a8007097612fc01e86690142005c2618165099e134c0418189077e027c0048231048608e41248cd7236615e46568047011a0e4463680270b8a01dc0f980908143020c30080a1276d00f6002920109a6130c00a8007031200f4073c23d1cda416c7c88f0d0137030ca96403d821a316c125824303a20c1c17b4007802a0014003803d01ce0e8c90083a32b1e0634207809b08ea532c18e92ff09fe4762073c015007a563c00383ed0312001426984bf2b1a52ac03a80bf00120c1c156804704b60914015403d800e005400284c3007a0e8c269920102f20c6c267809b874618742d484e90c66103c04d957d097e4c0a04dc40f0b1213fc1ee8b56807b133c002800707da130c01e84d3081e12fc981967100cf322464c823d2302376c73682d122e900f68e1800789a6001c1a18178800f12fc2618015074212ec38483b9099e001407e86690cce12fc25d84c30e1202342698179031218cc004801703ee06d404d83c12afa0eac12d80072b1a4b6c140949f161a04ec03340078e12039c00381f3021d001e01e810d0756096c04d802b000e09e207ec0052402130c25f84bb0742005407e958d29564b6c59c81af00ea16c4143802f03d903f61d084d302f200240029201097e130c00a84bb099e062464483e72a1246d407e86e087cf48041f38c890d8e09e21f3c601021a57640e880e7021d0f06300858b16ad0e86269833702f103f613080fc827b1514abe90a900de083c0db813c862b030c0648d5881ff03fc00488f684f3398c6ea807b04f1024618a954500c6024200ac3a1099e0f0400a43d99cda3f4c82d96d51f210f0623d96e88747151410a95528743005405184d302e10e5e093812f1ed50e4e1ec958a86070c0c87d4373819e311a1a0d12b21f646048ba91651f2204ac06987f8864f04a40988f6a86333e447ad85b71f0d0c0e849850f21d10be6051817083eb157cb59410b929e042a01bc2432b29005600a84d3098612fc267817302ea0024002863105f20c0401b829d01f3037c6d14037800a18c4004817502e611ec974803708fa03e4af987ab283e501c8fc81f504b6211c55742f988f611f417c81e983d214fa17cc00508f60c0417c93ff20a10be642382f9194a096a01bc005240200dc8da92df05ef211c9f94037806e46cc18382132b2a1b1c17b4037908e00dc9f982f98486565436342f7a27a452c1b790f085b309ec8d0429d908e32a200ac29d002a11ec23e82d92b32090499142ed933e14ac4cd42d9802a044c0b684d308ee11f400282d92402187427880f885b30054089816d097e130c23e847b099e0014b649483134e25044cc42d5847a461214ec4c3097e005400282d508f611f423b816d0b82) (ReplayFast.packedGroup 6 0x11ec98883bf0a121ebc1808b0d018a45941fc8340818b25041764087884a021a046c08d0b22001401581130602069403381a5000e00aca88812f02760662046c02b02260c04062815b0119034e2098577036e0f6a046c005011a0a72062d5c9011b00ac002800727f211ec0b4811102c6095c097806981b604ec05c83df0825006e00d916680cf058c14e404196660cac546402b808201a40158005000e02340c3806700c90236965950d0246307c67896fc80d300ac002800700d2010404684070bf619bc0c384db05f10236015805500820014003931100d2136c07086f700ee46c4a8685d7024217ec0c38123006200bc07483ab27f2063c0f8817d00120744b5c8c3f052e09b4a668fa31fee40740ed8fe680d3001400384e100cf00ac027c1a5024500ae020806701be01a40028007262200ac02780c5236100ae02080670056001400393110c6603ec8d885af0bae17842ef91b5049208e412194150af20f84b5a4067805601a40208005000e4c44033804f23620234062c0c5080e17ea062c1d529690236020802b009e04bc00280c502ca0232062c007000a46c42ef85af2a1a0104015806700d218cc062817d0369031600380052362178c2f08103005605cc2ef85d70b5e5434020806700d24c4431987b702fa4b8411f824b06c610ac09e8507014f097c030c23d07b1013e02080a3000a001c020802b00ce1194097802b8082028c02787a900820014003816b009e00ac8d885e32e220c02015c005008201a40039311009e4b7c26d802b077e4eac0628c990012310418385b701a607cc132404f80d2136c0028007009e029c9888060814f001400380690082013c98883bf035a05ac0ae824309b64c44318880701f2028408682cd05aa029c5468a75094a2a12050c93917fa2f52027c005000e4c4402791b103aa01a4020816b000e001402791b10bc6178406e815d0206175c26d9311073e5434016828104fe16bc95a844111224f9c0e2805d193d013e034804102d603740ae84db01424eac00280072622013c85488f3036655e40d7404f808201a49d58005000e4c441df802b018a238c0768c41009e16dc101912a8143010403493ab000a001c98883bf24b2507c0f880a10a8a42a429f806f0c0208d423f84fd2b750286471802b161a03b4027c03b009e32641cb80c50142115c34b40698082028c03440c59932398c8b68f8722fe43c406287c0814324e4af38083818e034c71a406b9cda02ec7234069834a001400393f900824c4431980ff002e01a46788081031646c42d7817302fa175c2f185e10bf608fc21c8103027a06a2034c005000e01040d28067262206640418165001204fc18084e108ca46c42d785e30bf640b42259585027a15941f081cf0539019e07084e0808301040918041000a001c60f806b02e206040338670808708f482d8e6d1bb6030c39a4041800a001c03593110746010c02084e108be470c231817125a2039a020c043000a001c988806b0746136c033866b0ce2103ca0485d70bc6177c1a2902d24a24b3c03481c7001201040508939053606845ce94ef10d64704422404186c64b842c8804080d301ac002800726220e8c26d8043081e019c81692cf0cd6177c1f686330592069c034937f24da4d62034c02b055a06c464c80a1127211643a487470d6e4974aac95551c05010e0d28005000e4fe4988806b07460fb403482910b2216348e1960909c20efc47796c5089a0d7c0b88179067a04cca63832927f24c4407e80450afe010c2fb809081fb39b4b788ddb0c4245d2034c007034a00149fc806b09c2118c22f8171028202e4034402d8b5e136c1cf80d7016a00b41f29286810f1194270406b810e01ac0858005000e4c4407e91b12a1a16bc2f185df236a071c0bc8171063607fc1de844b0aca073e2f085d70bf65ad46878506838f531c13d836906c6091c9ba406180c20e7a0d6c2d92596468207ec08700d603ee0028007017f5bb4270408780d6042c04380fd00d6042c0028007017e06b407d41c1a2564b1c87d41ad8c6654342d791b10bbe11840da93110bf606b427e853e836b22bc3e141ada36217ec21685df0bc2175ca86863302f205c418d81ff19365ad4202810c81f702fc2d78005000e4c443db91b10bc2178ca86806b021617ec816844b2b0a53e40d68545041e04f407d8103028e0d8a0d6c5af08961594ac291b10bae5434988850723a603ec1b192a502f102fe07e806b000a119403a80bf01b60024183825c81fb0014003806b09c1021e092817080e7032c64e406b89b60014003931100d605dc04380732a1a531c1cf4073821600240438005000e4c440358177024a136c1df81772ac246cc0d38cd7262246d409980a1127201cc92c92cb2cda0d1430380fd05362e7207ec14d119e21544224073814224e414f81f3042203f40398c4f1ad9021e035800509b6001c9888087236216bc2fd902d037a11020c4c0cb019a43c2043c005000e4c441df806b09b6042c0bb81252ac2021c0afd0a904a5021e15682c900e7028449c83f7132501ae1a1806b021600140039311236a002426d824100c204341cf83bf02464c4436380a080d7001c0af800909b6042c00293110c9e01ac94982730a7e157c2b281230cd617ec180902d0756110401681a7016e01ca035c00702be002400b84db0216)) (q (ReplayFast.packedGroup 6 0x139c2748cd3030d0f7e25a84b111850e962d983a487bb01bc2a14237846e256417a896687b70f6c307861513b90f6e4bc860912f90ece1e283b30e42116a0fbc1f717350f66119897713b207744c543c18c12512431142518a2e45da11fc23f04a215e200dc01b0832107472a413f848604fc0db43b7869e185493e945485ab0d2c16a43a38a5614c451b43a194a60bd4549439785d60bec577436d8c3216841b64357868e0bac9f841af86ae06bc34443198a4a0c6219ccb4706722b3a04cc57d013107c623481f087230e4425984b1173d0e465d284b517790976234825c86e714ac17a834d0a2617249a142ed85da295417a8a9e85a3184c168436f86a20d3c4ff436d83b20d3415182eb0e090da630d86c886872f04514924d15d10d06292810c8633470c0cf42ed85f60bb2168c61505a10bde2f78abd0bee306a176ca9f05d62be216dd2ef2c690b6609f82192be5067e02295ee833b067c60f819c85ab0d444fc42d18c122bba13dc45f09c101c6aeb834b00e21ec4903827a859f09ac9a742c994ba077455d42c784ce1c32156c1d90ba90a6e5bb81dd15a90a1e2928c5b17fd09a6134875e85030a9c17a849484cf0a8c133427b8ba658aa13cc61b03b20d348e6849284db0bacb84424d869e0932134c58104d109962fb970c84c317dc48d425d87ae1d6a12dc2eb05460d34acb42578c360a9c3ce424d8bee56aa123c68b0f7a19ea122c7ff05d64fba11ec5692916112a11bc2fb05d625e211ad35f00ce2302106c32d131507a60f4832d0662256a0f2c1e5203e08348064231885e434c1b890da843b02fca35938e842749dc9c7420988d20f5c3e542058b661da20ffc97706aa262a0fbcb27172e077456d41f58bde4d8a0e7c1cf13b507c62cb91c5092d07b6317881c83d33bb44c741e583ca0dbc1b68ff883cb43f41bc8ffc83c703bc35541db87ae1d6cb5441d5869e2b1a0d9c1b326d9073e4c781dd12f5071e57e8299169507161198b6105322c420e0c08f07f20fc461b41bb8c120d2c15296af232906d65f8970117e906ce38686fd253906c660d8b6705322c5a0d7c70b2ad106b60298059088506a61a48688834f48dc32087b30eb246443d14187a6ee243a0c1c41b1c790606aa893b9107505f6362949282f715fcab6867a82d70334497415f81a21f7a0abc0cd2d41010e9998042817b130c05e413f8416081209ec907117104be259840a82230f0c31e410b865a173a081c127188503fe264815681fb16041fe40fb8186068a079c1d32c29039e2fb859e81b3436c7ad82db2195035e1308c4c81a7164406c8412818b3dfc7c7850f1e9d02fe03f87d48177386c9d98d9a81630344a6640a7ac6249b424f4099ac4613e204ac059006a222c1c7847e80e706ec039406ba1aa48841924069a6be14f4816406783a20432030c0d10186397a021d40703e20aac1674037863a0d9a016c05929e20edc640402ba84e16f2003c005000e010c01595112a1a16bc8d885e30bbe00b403481130602019c0b6816108f64c44970836304be0a748da81c7006e0182033c02b0226001c0028301005a4c44035816300ce46d414e4067800a001c021802b00d246c423d85df0bc616bca8684172622019c0e396bf047a46146ed91652b0239b2033c02d0056044c002830100ce01ae0158007000a010c8d8847b0bae4c440f4802d005601a423d8007000a010c8d885df0bc616bca869511262201ac0e396bf25c2029c1b1406b805a00ac0898007000a0c04034847b01cd01a60168043005611ec00380052362177ca869511262218cc03491b509c25afc5908113013201ac0b0824904720252035c35f082e05d40c5806b016202ec8c28ddb2b024592058cdc3226a56048a0409982c6091c11b8095a9c20662034c005000e010c015847b2362175c98881e9000a5b04034408d80fa1b3a034c08d00860014003802b08be54348d88113060200b430395112622021c089830108f602540c596bf00d2011404c967f01620c9c05f949907f23f2a05fcdb506fe36f2058cd9b07f240fa04cc17b00e64fa49739194812b044c180806703310236016812e810f05b414e4073971a2e1a034d05b1bb6189c7e98327292d00b6021802b08f6001c00291b10bae543498884db03060e7c016805301ae02c4140925904f6056c0b38113022205a4324807702be0c04471821d055a071401a838b00fa103c4a0809513421a844688725226a45141e5839a8087010c0518005000e01cc05f8087008700ac23d8005000e4c4403991b52a22023408880bf09c201a48e180e5035a335c98881f50cd6178c1f6804300de08442c880d280d311ec05f81f50cd6178c27080e519ae4fe414f859100de084403480d301e60662046c02b08f60014003931100e60efc26d81a5035a103c4a080a1132501ce03980a3000a01cc003808d0dee1382046c073010f059c01540738056023423d8005000e4c4403983a32386103c26d811306020312039c005000e4c440158073010e044c046847b01321194a4f80e7a6225afc062c23d03810266002800709c201ce0158005000e4c440b4815f011a00ac0ad800509b64ba423d800726220efc16482ad11c601cc0738099018a01f48b283f929f61a8435387250e2a0e6c253838d091245c2073c0050056136c15682c9000e023423e811325d2) (ReplayFast.packedGroup 6 0x1ccc36a876701a206340d580f1275636d41fb845d000e133424384a681e306ac09490f72cb61b6439980d1082e11641fb8db501b30584a968eca8007402c09490f721e2596c36c873309c212b40688cf90266102ca6a80031b6a123424580f11c6a03540d580d928764eac21d800f082e05cc22c847b07e24392078c0d12436535430d80ef0252596c36a87230da61b2c93a8cf719e653a403f86af271e43a424181370b4e088420b930307721d5c3a982a721ca0e2c2ae879b07e20f2427a839c81b3138408a819521b6036417097132125000e805812921ee0044878965b0da61b2c7d980d129aa102c6da86d909c2013408a80bf000603dc71a81ab0f1607cc07884c1097212fc4e081dd138903c69d58195060a0362008cfb301de402c87b84cf21f212240088db510de01f41594011a1ee3ecc26790f90912045467c801128e6117c07889bf000e04ba078c19b033233c413f828303e1004687b900b1f66133c87c84890dee105c0088731043a43a42188e34802303bc09480c31c6a077c87484810d9e00440784189831201f4049c3f7275a024a0d5c3c5079243a4a6590e4810f086410d90cb042a41941079093034210e487283f91b6a06ac37186b9010e10f20d5c1ab08824de4765443988f610e2220c16d21a60adc9c144398432086c865821520ca083c84981ab1d964de410c821b2196085421c9064887b560c76544398dc61ae4ac1847b1d9504467338e510222398a21bcf031bde3c1c4998efa885f10bc71e911b08364452217c42f1c72106471d442f883a29ea215c74b1c01084619b82290f2a49841088b9d066e08a43ca92610422028cafd88a508f6103a212c2b1028e4b8220fc0090465104e40b88351072207c91e881288230344b27440d8b6219b2205c3f7292d101e7c1911b05ba42ca202ce2905ba380a00ac349002a06a2167c617059d100e29283e887fb47248c8832d09664e4a1f9c5812c510b9606180d1084d05c6a88817085030a045bd82e505362de41f9833f14ed0fce14d8b7916ee2dd41408b7b268a1f1c3bb86fd0c1217cc17d8a6b101a14945b8841f0c9a06e43428b1a85030a044ca43ef8bde1824a27433b85d60cc42fb85ff07021524a2e8718853726541408b7b06760a6c58d433bab8229dc3129215143a0d1456a96df16e90b961a78ad48457469c3da822b03510a065bb82e50502599458d42e586760b9458d433b86be577419d918e85cb5b24140cb79050228742d8836115aa0d1c172428196f20cb456a828116e90b9619685ef05ea183c153942f0e021c641128a8b05c90b3e1d784e50c5e11a41eb879b29ee1a6c39f82cf0a9909866a28260877750141dd43eb8c264a8c258846923450f9e2f982fb07810e8e1d19563148214c452143a394760e8c51c43bb85aa0eea1d8c0c708360ec21f0c3b9227108fe2588960825f26ec11f89bb025e12c44d143dd866229421dec1432c910eee5058347143507561a581d4876704b4aa243a1865a0cc453642f185e207ec46c4397810a55d21bfc887038226321abca3305262fb211fc12f1349003e007823e837f003c0df42db801e509216cc00f2a9d046e007811a8597003c85b428b801e20da13ec00f29c108f6007827c8203003c08040f5801e03d211dc00f27c107c600793e483df303c1d78bda838f071c5f941af85b606ba0e0c5ef2d461ee4295884e835f182c0d741bb8f0a58a20d7c5952d31061e1cb83a0826b01d416c40ad896207c2047c32b06ad01ce2d281ae80e30cb40384063865a469202dc32b037500b625290d924b6170c1e985cd2d0e123a00dc5891179005e2f1802c801f003c047805b0036005a02dc00f011e0e6426d823a8037137426d83e103dd005e00784dd1a81003e0478399026a015c02c83dd0036136400b805b07da02b465e9295001e0b2c0c3405b803604d42b4806d00b215c402984cf0896119200dc135011e0e6411d805500b60f7402c8057009200fc00d823d00e607041f89295196a322c0948062847b014c02c828b011e0e6411d83dd1a72315c1f88d231139006e09a805300b20a2c02a83e71a7a137c00d88be826b46ec1bf84d9197a0fbc1d9837f011e0e642b084e909d604d48c683bb026a118c0478399015a0fb426c84cf0ae2179424d84e709d2005ca3e88a503e6003c16588191a8e4ddc6538cd307e504d626c84cf0ae2179404784e709d61764b5a81ef07f230f437b8135047907be0399692801f003c0478d3303de342a1d9c37f09b235021bfc4e909d60ef41f7837f011e0e6411d83b3197632d41f8807389d2139c0398b852ac62e2a1d9c3ef06fe023c1cc823b0bca139c27585d907d65ad4007808f076607041f8947d1a6e34ac65087312a22322a1d9c5710ad211042f2849b011e0e64693823b09ce13a41d98d391a6e01cc5ba8b6b095e2dfa1d9c08f09ce13a41d980731a62350c1c694fd2ca20e6a1f9c48917c10fae00783ef06fe023c26883e1011e0e64693823b09ce13a46a48d3b00e60ece04784e709d20fc41f28b8517161d24ab18725089234c21bfc4e909d632dc007837f07ce13841de8d3d0ae215a469684411a6a106469f83b3000e19da1d9c08f071a139c11983b30a522ea21f3c4d11a810dfe27384e925e233bca79837f1a050f961f8845c81cb039444f43e187e234ea0c3c08f0732)))) (q (q (q (ReplayFast.packedGroup 6 0x2d7cacf8b0f04660bd400b82f5054e036455b81a906a61c341338c0a802f001c119966516be2c3c15389312b3e29242d78633024e302c30e80f3034a044c19e88b302e60b3407a96d1028256dc00b92fe824f209414393428223229cb32800702222b345a2939b1646047625282330bde59ec9624111800e04440838233034a04742c2858315ae44fc580411d86924d74b708a59026630ba088c007140a041e2338232820712945f54101865a12541c085c905be1c6207dc135053d03c62f985f100122aaa075d5b30ea220a206ec629167a01e4b1693e90bee0ce43dc40db8976127c24e856d0bc2511a047c4bb017a05544039313231604cc2b283cf01b62edc5cb8b630466113c2c0859900f20a9458995db068e4cd404795ad0e1e1c34525873d0f0a1bf438183172c520a5429280dd033e303c30096e50c3214b407e81b926d2502c15f40dd8c3a5c0c4ed40db89764c4c403815508d618d406e8a7116be2ccc5938ad10c1e036c29285310a562d4444386010c3a040411340dd8976462c2b6880702664c4c0aa80bd24fe576c075861d264a0d14188870f0e1a1e1438180f101ba06cc5728adb161e06e443385812c520d0458240f1956e2a345408a5d0b0258a4307934081d703ac55b8a8d150229745598581266a14ac0dd870e81d75c1c0758ae515b62c3c585852b01b503ae1a3885481bb0a949928345058e0c4206dc58114d6512cb1440d986562ada06bc59907a2113c21340bd92ae07a205bd285253102ae9428abe814f2184196883e811b0884167407980f2020c55d81e704e5020e0468083153d02360468abd000e08ca046c08d14de296c42c885d10462aa42528a7f0146006a046c3372492079c03c864b157621644b381a502ea0c0414e80df048602342f685f51552141c2858219273902360f380790c962aec0468abd10b2492452d832313e61694a2a87c50f6a1a3c54f95b52b9629fa046c07912ce021e0a180bc810b1c3c3e485568107255c4b34079ad9219dc002823280d3080c10385ba80730f4c05640298052453c720402980ae0154701840500d200e403c80291bdd01e6089803900ae0154202883c8073020c71180390496090c7238379000500e615a80250106388c034805700aa101471481f91c0604ac02c8e5b0a36356401c80851bde040c15c86c51c8e090400180cb0fde01e41e18e6d0a023942042cd5900d2015c02a84051c0604ac02c8e5b1cce021470d815b1c0a02340778e6b023a1b0492e815709aa398a042c08506f6391a042c0831c460ba4120947a810701a402a8e0305760adc6f78e4702d205b40b18e1b062a486c702406980aa380c02c8e5b090239ac26780690d72015470180832ab237ba041ce6300aa380c02c8e5b00ae38a40fc812b0a3611ec72881110e4605ac3238d5902ce386a034c0591cb6398c02b8055080a1f3c70184811cd638a40fc812b0fb6134c70d402f853e000a014d37d020500663d080aa801f014401f83c32a89000e00780692016000c7ad812d2a223b2a007c0031eb6003c60f8fb2801f01a480580031eb643dc04184cf21f2122404280a91c6a00640c790db0052003c0d186d30d961db407b834b096d00a600c806920160214054802f1c69003e80580c91b6a000c7ad818f19f210b421a800f046100660018f5b010601a480584cf21f202140548e35003207cc06d90f7091204cc67c92b90052029c22f8431086a1f9c3f4899721d2021c87d83c72a8a03246da800f25d205ca054c0c3042603ea042d0f70106133c87c848900d2402c0018f5b082e02140148e3500fe03ec36986cb023e03a409c402981b602dc014811e810b105c042802f80063d6c0348083099e43e487b84890f06063c86d80db00aa0484017802902a655d4b61815101ae1d0440c83032b362bd4b308bae810b105c04184cf21f2000c7ad8e3508421e0c874408380d2402c87b80031eb643c427080d10816596c6da86d30daa1b6493a87230e66020c20b80850326064486d8e35127a53241dc930304be09ac019838b21ca424c1f8816f07920e74128845d0a6a43ea042c417023e4eac01883b91279020e034900b21ee43c4b2d86d324ea102c6da80d109c204cc0018f5b19f24e3c71a819101aa10ec60a943b010901a626990f909b643c40018f5b21ee54847d9848900d23b2c076812302fe38d4041807f083a4b8c054406980063d6c0d292e88023063c1184003800601a476590f700223ecc07784db21e2134c87c84890312059c6da4069a1ee049c0088fb301de041c35e871509b643c426990f909124f24641818909020fb41f88db521d2439406e88c100d208d2008c15b1d9603ac09384db02ba36d487890f7020e1ae43518156800700442678002810b003c0b94011a01643dc87c84e10022036471a80f121ca021476581611b6a21bc1fc86d524ba4d5a042c085025203aca6693d901921acc6da86bf02ca1a7c240823121d2062c28840f181b238d409b847b01e23b2c35986bf123d04de24090e9071e5522078c47b2ab23b2a06cc12921ee030c07d86d30daa49d492e80d91b6a01eca8f94fb082e1084872930321d1036606180d88007402c09490f721e21384b2d86d524ba1ad40018fb301e238d4aaa8db502c2059476590d301d61054a5f82b5057a432c322906481e304a487b965b0db2) (ReplayFast.packedGroup 6 0x29e440806311d9022e267804880330124267801880c3055446d40198092136c017801900c20d3c3ee4061803200bc32780610fd6053c1b3805900aa45347bb914709021f92030c01902661f9401784910b2e1fd200cc143029a051409995e1068a0064b64870b0f7e00bc030890511f60cb433d40619722022a00cd5e1068a0064017805726da212419f833d120a0cb408588230626428447a815103a641c200cc061005e014c02a802920aa460c7c680c3096604a40d186d324ea0064146408b80e223b2017c02f00c31364024402f80c2022c017833500da01bc053829f00924984adf8465097e239c1828fe3053900be04580a72d822ec403782ff00da0a7c02b80c1005e2494438885310560cc417581d9066e4252017c06f05fe00bc19b880b101e0cc405d40c180ae24c443b886105d620d40b78293211d029e1ae81888117022c194833d1762001c4928871111a214c175835310565b0c3fa408b814e5b0404580091261029e04580a72d8600243fa40a79762015c053892510e220ac44681d9065a4292053cbb1005e062c407407b814e01ec195889281175b0403782ff0116200c03782ff01165b0403d806f05fe1f7405dc05700aa3dcc050d0a505ba440a045c06d00de0694b61829f053901ee19880a680c30124267816d01760124036805300aa01bc4788805127e054c0cc81430bde18344848133113211a439d88bb08be24d446b857f001212bc1308864809301240b5807b01820184036806f022222ec0458909094a45ec22788d7035a1304402408b80da0164029806f0256235c04580a0822301240b5806100f60304088800910864fa43d991912ba621a2088c04902d601ec08880c100c204dc0d6812b031a12b41a2802d2dde1f143da93e9026904de024816b00f6044403080c1026e15fc0b287eb24761f8a0b2c1a50c4a13840a684ad06960cb401683ef120104de4ab87e312ae00242cb857f00b2014c05084ad0fb21f941988264822301840608639005e204c088841312ae1f5a088c1ad025612b4016881e8183018401780530052016402b80bb2d8220d445b858101820a448f083a5050a24ac4698345248a113c3e4916d0f0a0594b1440c18b2e030446983170f1e4644a2a8876818304440d6407b809205ac030807b07da00bc02980292d824e6c05188d30302064205dd6c1128501ee024816b00c200bc029802900b2009405d883907265ba446b8183014608940c880090752030403d89b50d5a096421b816925f902ee024816b00c24c841f6802f00a600a402c80550302064c9cd80a311861f8c6ea8dcf1afa04dc0d283c5076250840be80ba8327028c0c8c05900a624dc6ea412b897206b2030c0612d8224c2030c12b119601840d6412b80a624d402c85a30142060c25682330f121f1491a88e50fea069425e92fd11f604ac636812907ae0fd4a3780a3081e525ca96847b126e359a0c6c05900a60a3cac5416b8092001c0b584c30fe905ae0c6816b004600840128027000e1bca0c6c05900a602820c5c82700de151441783052581062614785670595060e029802900b201545968f8082df24ac41a81d910ed05ae25f81ac82cb106c28790b482a3534c9df884a826b0024424412b915623ec94888e4824f470c48e41118982200a062d3e900122112045c4bd10090126268804880c313043fa404980c22ec402480051249012602980590886018409a806d00de022c0888127025645a41e68e57018e015c85881fb018a012426e8007208a1f4c0949544822301b403780610116014c02c8443026a054420e811102d605920a8c06100a60164221813502a205ae25780070fea054c47d415180a601642218061026a01b4037808b02a2106472c816591ca14ac474415180b2015c02981111c4a143c72940c580b2015c0298055018a054421084191bf9054602c805300aa3df420e8dfa826b00144654061ad9205440b2813500c223c4259923d053605ac3a288e90bde18243c487c70f8a1ddc3da86230c3e14948e188df06f64aaa0b5c1a50fc90186b648151026a0f5c257816b244e1f1c3e28777246a51bc26e805300b2015421580ef02661d140cc8061299a53546f587fb2a721e1a0b5d6c9026a05440298055095e015c037893f0c1a05b40b5887b060a0bd40c1840682d712bc23483d700da014c02a806f09061d4c402923502d505b6036806f034a20120b5d4710331059609a894309660f5c029805511da489c23487c5100648d40d29381092d0546b64815112862414403814f0efd0546b64813502a2242446d84b50fd6014c02a81a5033204cc0a1806311050546b64813500da01bc0a981510f66464440292270fc90546403814f029a4c4c0a888bb2dc624fa0a8c80702a601640298443061605420a9c05300aa06945f241518266053c031814c826b014c02c844311ae234c09a88c312ae201c1858133029e018c43f41378b2e0094b4a83f50f8a227400487b5108a557c009887f0652028c114840f0752096209ac05300b2110c46b88cf117e12c42f7933f10d504ae02b80530a1e389c20d90b2824f016402991711cd2106c8be411180b2014c8b584211cc100be036806f04be0a4c01740f585ea0bac03c40f3ad92005a06cc60d058a1e9c8ca40178996005c9fc8361016659bc26c839e802f001cb3281111492)) (q (ReplayFast.packedGroup 6 0x43c898403f80623dcc00884a8805700c47b980112a5a3b92008c011007e11ec89a801102ce370c03e9141010200c47b980ef009a44f4015869d0d96013a015c0311ee653ec02f80cb0232434c026913d002200c47b9805700560282040c6c10d9a00c47b980ef009a44f400881671b8601f48a0804f8272122426a9142809b0044269914100623dcc0268fc301de00448a1848902ce024c6e1404d82b6004201fc15b1f85004600880311ee640ac094800f228200fc6e1847b099e44d489e83c919f500fe815800f00623dcc094804d228200fc89e847b226a0f241f886db009e105c1c5838d07c1013e1e4839b16ba1c8c0f98747004a117406f8295000500fe2678011a056003c0188f730252068c36986d50d7e497400894d5009e0462008c081228600c47b98481227200448158129001e068c36a804d015255140f988c108f644d48a084e12a0e03846e14011807e0042054c0311ee611ec0899135079645148f19509014102060188f73205604a400781a30daa497436986bf2436524c027cfc3001a05848a08dc329f60042018c031009e40ac0919511183e04847728fc301d204b405494cd1c8e0344067818f227a434c898805708dd003e068913d019e0324061800f21a6370c723845f018100c660f804f2056544477284171f8603b401895111dca3f0c076804f205602c489e4031a99a003e68c80cf0192030c8698dc31c8e003c6788401081208f2008c47b2269003e04080d5006202d405c81eb086644e48a1800f02ce05fc772950b1ee5003e060800301aa020401880b9086a346421682d920e607f40f59139016a40ac06780c5226a003c09480111ee5031606a8081006202e4b6480b5002e11ec0b994e502860eec89840318182000c062858b027602cc06683ab0062136c81580cf08f6047c6168ee4819b44d406684db20550336062813b0182000c127907303fa02cc0ef91390006033c0078129025a3dcc9748ee4818b089468c827d0275030606a8d190472092413e84648057082c01540bba55629f401c8b84816f165c2cc8bba81571654a26409380fa033404940a7816e02aa04ec53118a5023e1a382eb2ca901be0048a6280b35b24047805901060274b8180170bc2187444380a700de08cc00480dc80df01bc252888903822cba053c0a7167902764c18059010602744c2861d0175020e2fb85ef083e020a04ec98d130a56d404e80bb131625ac3dc961300120d14133895a817712941bf898a814f2cdc0818b3a80df2d140378b2a813b22244c0408f96c62cfc0478b3316be01645a484af07a6113c21188870c3a5c0c4c7408f81e6263a02cc0592d3e0274047405980b2027608986050976012c04e918b045a0aac0e68565036e0b4c920830480b3229c4c6895b0976201c02c896a8117022c50a409d8226181425d81c28117002450a808b000e286a045c09d1422285c4f18a0f0c1a055450684b501161e2204eca0f142e278c3068a152d2a022e3e38777232902262d592fa80ff022403c407b84ee095203bc32d045501be2bf85ef04460ebc3be8687035e1ed43c9971706f257da036c5f70b0a1cda030c3a7004d016631c82b5029e07a48cb89c30f71006600c821080af0064072405580322e72029c0190139012e00c81488037006400d4049803222a201cc019116500d600c868e805f006444d402b80322252014c0191121009e00c8034804b006403b40238b2e00aa010c57d22a1006601096c9005e008c498801910a61e7c4724019ad92008c498802f0032012403688e5046617bc01288ab08ca5bacb1888fa804b008c01096c9126208cc00c802f0092117c8c483912dea46bc48a4023805e5b24010834b0612002403d802507de008c03c4025805e0d2c01280270e161f349a2893a804f0024430802f0b2e0d2c024844d00da016402b805329b60c3c41a821f0aa25af42de85250522566c144892b0b66149c0938464804b1e3c3ff8876804715fc01785970092113402c80570bee0cc404893070096491c14986130a4a2384acd881a804300bc32796c90cee0064036806f00460c1c01092e1233a178c1a2802500060a7c312892312061fd40178049089a165c86a87c90f0a16f42df857f0b020c6445b4025866e012426d8846804301bc183802f0c9e19dc00c8049089a224c41f888f111a01ec2fb82fb0b2e00840484023ab7e0024446402180a600a402b80551f7a3dac84e807f03c655fa00cd6c9011600640108023026600bc01288bf0966029c0a187e4804b008c099802f11b6054c0a7830b014d008e024845f11da0184252829a80430064099802f009202ec0a781430042117c0118905126200e445b40238fd600bc25296ab11561ecc9f480091085008605d8143029e04cc017864f004600840128027025e200c06088c32d561ecc06286f2818300bc91387c90f8a1e1491a87b5018251bc3f540c1805e168c024844d0a9e0f5c1e888a311f64fa4b3485bd1092207c1488335045e48b205dc08b0176054c060810b1005043e32783668217022c0a9802f061604cc03187e08183022c0aa80bb805e184c099804900da01bc08781a52bc20d1405d845f018212c423486550f8a48d424b83d3116e018c43e40c1805e220c48288fb0f3e04d205dc3df01820d2c03189050176234a060c883041221fa05dc25d2d4d) (ReplayFast.packedGroup 6 0x6b6b64885a83575b2442f40cbad92032a0d4d6c91061067eb648c0683335b245684195ad922bea0c9d6c915e10646b648a32831f5b244fa418dad9228ba0c5d6c916650626b648ba0830b5b244d74183ad922a320c0d6c912f505feb648c0282fb5b245cb4171ad922eda0b7d6c917b505b6b648b3e82d75b245384169ad922fc20b3d6c916910596b648be682c75b2455b4161ad9228220aed6c915c9056eb648b1682af5b245894153ad92292a0a8d6c91835053eb648bac829b5b244eb4149ad9229320a3d6c917a10506b648bde827f5b245b34139ad92304a09bd6c917ad04d6b648b0e825f5b245ff412dad922eca095d6c91491049eb648bba824b5b2460c4123ad922d7a090d6c9174d047eb648bf482375b245f64119ad92302a088d6c914b9043eb648abe82175b244b44103ad922a52080d6c9154103feb648ab281f75b244d040f9ad922b6a07bd6c9150103d6b648b2681df5b244e640edad9228f2074d6c91555039eb648bf881c70ac401340db87fe0724294852b122102fe002800e80a700140a780da803f5b242f7825f05d215fc2cd82930196000c02991b52bd20fa46298c5b22a61e4c194837b017e1dac82d84f901c606e41319435059a2b4c1b18167003e0612072c14b25c10386b6489de81bf07545aa40dd8c56464499886988157182c05540d5a2523ef4244912480eb01d423240ab8a5602aa068c399089a13dc3ba85be819f16f409880690821033617a834f1019032e0028676818b5b244ed401f8b624d4400f40bd8c02009c1d394770049026eb7d8c1880ff0d3c17a83c0802f14fc30e851e80170a942f9879c800b19d400280070466002c4bb846713ad002e11984c3002e0694453807f0bde119c5708af715da12bc444809b15ae0d1405e8b09075e0efc82283750016445204dc8a715ee01fc196823301b2296404d87b3255600e4060409b802e2b8411985ef11122b5c25783d70eb251bc0999656812b0cb42f7862f0a9a472c8c9407f914e069400b8233161e2ecc5f682a7068e183c1eb807f06520cac55b8039236e2ffc5eb81330be212bc3ae407f868e229c5f6801717660694261823317ae12bc03f8a4906c202f460583bf229101fe23484af07ae0bd41a382a704424a9c13c87130e1a302c0998267185e2ada029c5250a62316c0604005800a19d403f8017000e08cc5af8b2f034a229c5a280530072044c19e8b4f167657eca4a8b2280a717bc566860f074229b499c967b0bde4aacada8b4f1646014ca28868080ff00144c6800512d6001403f898a8017028c180833d001501fe00480050cea01fc2f785f314e101fe002867500fe263c4ad897f04da0164045407f800a19d44c781e912b65c5c15187b90dfa1ddc0298809130d01360a09618808f00e44e4400d954228cc5f8966b169100160028143013500160028047046d001626e809b0286011c268809b009a0414006867524ce058c98e801905420012026c00d00fe031404d8143028e052c00684d1264a013403f80470cea46d49b383372bf617742f182af02f2090ca0a9613134e5bb404a842e809b13440268047001a032c5f480cd264a001c119897712a626fc4e88965136e17cc316846904b5033600680cb009a19d400b819b19e205c2065c07f009a00340a1958701890136006822f0b62032c99280cd0136011c931832926aa181c2eb800d264a19d40038163046617ec06880d5232a1e9c37d804d0372033c5e68bd7233e04345e240cf819e050c4e840d5828625da068cab70bde188c3d387b5232e4aac53e83a9154d033e27295390f4e1ed437d804d0372033c31684691059033e06789d701fe2fb2067c5f3233e18fc2bd96e503862f8a066d1b5259a1512065c07f013612fca55800d018b0cdc0f290fd06e20ddc85e409b801a467203fc0470601015e08986e4808f4c54006c04709ba00341af86752b7e012400c833725c205cc1508105000b00144df89d712ca26742c28331094a039a023c2e926560d7c11b400d89ba051c18e831b063e0d7c1ae8875001900462f8860f2e09003632f86650c660c0426c8125023605e402394b7046e026ca7580111cee37e47908f67299a00340af40118c66197c08d8179296e53ac04f80111d22405caac86b904760014399805720210046a5b86330cbe046c3318665068a19d40d186d50d6a55640f08ed91bc206fc12480f9002203ec20e823b25a63b6c014807e813740547b18ed5013638ea060cb01017f02fc0038b06817f5b2400480bf1592295c58280c12abd02fe05f87c50f6a295c9f496c9160902fe4ba80bf068a4852060c7b3232225d405f834b15920d443128a00817f4d1458140bd89864c9205cc331001d02d60a1817481630cc433b800e8017002c18240a981ea0f74aed407f8746067c03f823315122ea48cf8baa80ff4a8403f40a186aa0a9c30a85208127184c234930b0f66190c2a4854f25ed02261dc8522810318bc12b407d8526040202fc34f05e1015e1e483e4809f0d54436404d8be61b4201fc639017900ce1a7833a806300cc044402b834a0ef2008c0df027d003e008902b001e00aa008d14109a6136c89e80311ee60044772803f0d661ae435f86cb0eda1a8ca5e81a5009a05740ab8dc2809b45048a1801100623dcc7e18177091202fc07b8e4706124eac20b8347096e))) (q (q (ReplayFast.packedGroup 6 0x43c0ef816a8023001400840abaa220c9a00fc01f01c1027e4ee895717e605440198469162a59742fa81e700723012012c1d1013e0092054c01d001d02260a6801d029a26fc04681a713b101fe186858b01f9006e051801a80f7007495540678afe171c1fd4055815626ac044896f1356061413693e912921ecc07591912ba626c2025c5ef2699010e08281f2806f1efc3e691aa80534da49e481f280230044904401d806e0cc43148019003a00a40218079060217bc3048055094a2944054834f00964b8415080cb14fa34247de90d509164bb202ac01d0662010c03c802907c60c0406581872249012e198804300f200a400e80370032050c025811312b900fe29280278b1610940134029803a00fc198804300f229542f78029150a168c03f4027a5a6019c1d38055004e052cb0c4029803a00fc198804300f2193c01b8329028a295421282290c6e162c02e8029005e081454e8a9b06e627aa02ec58b04520abc19081cb00ba01ec1b54145803a00fc198804314aa0d3c03c8a99102a2a72089c585094a08fc0fa401d806e006401f8331022607dc43a80791506079c00e8a5e8227014c01b404b869e2562021c875006d00fe01b8329006900de1968329007e010c0a2846b0072044c302847f286e1ca4a9481c30012055426884d3099e0e540bc95fb013e4eac64f8c51042e00dc0258b2f046238420a2c03f065a05140048b44828b051401f8039022600241968329169e2cec2fa8613096211a4b7580f501464e6cafd8177165e069409981ff03b5051601f800900860cb45b0404b868a056425e81a50289010e0ce803f065a0ca400281c901ea01640b784c32622010cae1804b04662b345a285ef003b00749a6416f865a072407a805902dd072601f83290392067410641c9834a2b2a0cec009007f0cc4196803f0742067407a84a503fa022c0e492850406066c439420381ea113c53180f302dd07261d0832d03fa022c2cd8331007e067407a84a507a607220fec32d066200fc0ce80f5094a0f4c1d08059014e165c0e4d2f714c906761d0819d000e4a120cec32d0662067419481c92cea06e4ab782910742165c051857f065a0cc401f939b14c612cc92a92390f9218ec3bc8785064a16f4292844d2386103cb5d92428393028c1d0857f065a0cc401f832901160b54149939b14c612cc92a92390f9218ec3bc8785064a59a4292844d23861ce420792b7248506761a78a4e833717bc03c416f86c6011a05cc2c50f8a0cbc2ab8fd1235501b600480790196072419b80b8806701b45ee8033167a05bc0cd8079115a2bba0cdc19b067a032c007419b80662cf4196816e80db00140198b3d02de0cb4007833d00662cf40b7832d00da12b49888bcf13724fe45168aef030e0d4a036c9b909860c040c39128806726e40d28143212e01e40cd8bdd02de067451683510b4a2bbc168803300da0a449308280833b18944dc419b808e0d7c4dc40eb86ba011a055c9ad030a25bc2338980811300244af4047800a011c2068a472d86001c02bc23312ee0534233898a808f001402384c304060694270819d072e55d4352819a808f011c0038057137d011e0298007000a4804101814d12a627444d589b71316169c27284af011208844b280470efa14ec4bb404787ae169c31691990b06011a046c9bf094a2672044c32f0bee0a940464057800a12ec33786710bc24b62029c0ab002200149079209010e014c07585a903fa26fc103833505165714044940700ad081e4db89ab12ca0cc42fb92d7003226720fec005010e004407585a9262212b4055920900a6002400c8337001e0cc44b0895d12be258c134920c81d7001c002808713a200440029209010e26ac02989bf136e12bc9078953015600644ce920d055a25da055c005010e007e003814c8023178c0088a4706be001c029814d046617bc4df846925c20064099873b13390046008835d148d004630e81fd068a0d7c10380eb061200440c98aeb15da17bc2bf967d052602ac00f8a52802326dc17a83730022051c5e192a105522a3a103c007145503ae0b78aef046603ac136807883fb59940fe8005262a0c040c391088407001449341fd92960d344b840eb979e28b411982a901d62f1a01fc03f14cd07ee1e984a5048e15020fcc6090f721f1c986919281eb03d456040bd813e02f207ac281164a07f458f81f9165203d42fa81fb02aa2c74258933e83fb2c940fe80f503f22ca462d852507d22c8a0fec1f9165203d42f78615164615fc2cb81fd11a24c1a0fec1f9069e2ca20fdc1f916522c642d180f5164a17bc03f41f992fe07e44538b1c83f3130c140800501e64c4458c8887095e0ebc1df9172828b18d4b1681450bb6178416d819a838f071c0fbc1f710ea2a8a0fbc1c717de07dc51a8625138907de08f826d15f907ce15182c2821b14940868b5283df016459141ebad92180a006d6c90019026eb64809a81635b2405840a9ad9202a205bd6c9016d03c6b6480f0814f5b2405341e9ad920d5a0f3d6c905ed0796b6496b083c75b240f741e1ad9207da0d8d6c9036106d6b6481b483bf5b2416441d9ad9249c20e7d6c9039d0106b648040808b5b2402241d5ad925bda0e9d6c917250736b6495da83935b2495f41c1ad924a020dfd6c9256506eeb649272836f5b245df41b3ad9220020d7d6c90ff9) (ReplayFast.packedGroup 6 0x5b2a00bc01b003201e400b80e914d200d40038aac802f006c03c804b003214c42be80210082005c0dc84f90ed61e4c02380790196003c05382d51029011e00c80a30b224d6c0658291001e0c9405340218afa01e4298801b0096028c194804725e613e41cc81b9081e034c22682910b7e1e4c3c887770f6a0082023c3290afa14c43b587790f721eb4010c63f2b52044200bc57d00f214c400d804b0146164402081b905ae13e43b58793002e1134987840f2c0e06f435d82912be657dcb198a86802f01e4298857d037213e43b5879305ae026401085bf0b26166c14880172ade57cc4f740418a62028c12996770e720a4406840258b2e56841c28381019e01aa00fc005003e0074065800f066e007c03e802512b64fa43df871f0f6646443dc86fd0bee00744b5826d273e574c175808b0372264402c804701ea0d141129653070100d600e834b07dd009603d801f004a00d400e96850532277201ac035003e2564020897d0f3e25c2020c971006a256400f8047068a03644bc4035807200d400f801d067a02fa01ac0250612007c00e8159006a010414c83db12fa513c0024041803e007495587b313ba007c00e87ff12f100d600f801d01825a144e74025803e00d400f85ef0bea00e44e5401f800a00940778181003e03340624025800a02340208181011e0aa400c80fb003e18541a790d50f9a1c7c08582a305d6165c1db858b036606bc02f83870522516c01295ba80bf160430a834f21aa1f1c38187c90f0a165c1be81290b7a01ac1e6845700be5512047c01f030218541a790d50f9a1c7c3e386fd00820aa408582a305d6165c1db808d0b1617fc1c18291052e56ec0dc952d057d023619b804081132b1c52a879f15d1021e026807b800e0012026c2372bc6255c17681cd006a061c03d82d10962042400240358bee066a009d215000a002419b8143283e0014009862b068a00d40438161031e0644a3687c7084a0634234836901da162c0d28175009a02f2043c019003a165c04389ff13f60fd44fe4087ab5651b42fb87c513d627943da86f88027014c1a280050292282c00e814300fa27dc2fb801323820cdc3dc81a10dfa44840f94081855e038a03ec009000901ee00e81cc80230cac0084063803a0242025c5ef01e1010e1a4807c8083073c00f4037803a0102014c32b011d00461a78244800b012c04d80370022010c014800515c213040d2802b140a169457683f500aa2b5a002c029000a2c42014c0050096026c0148063023a2e52031c011006e00140148bb500af13040d28055819609ea014c043005200640088043006e1854025848701362dac2c284a500aa288c8fb8a890bee0d3c1c8934a80ab026c02584a50b0a493400e86608053004402181a50286425c008804300561854025809b003a00a44f896890b4a1f1454887b507ea4aac0754029869e026c00e8615009617dc151805500ae1f1c37e87030051015eb418a2a80ab00743148469096249a406e87c70f66152a021c055000a07140658011034a010c260827b000a08cc14c8aed0196026c11985ef009612c4b75809680ab0014065809b046617bc00881a5006e012c5b08b2f16765bac260827b1645010e00881a5000a00dc025848701362ed40528b9f00c61e7c0998c2f15110016008803701360014079808715c2041c5974011806e0154021801100ad010e4db809b003a276401b80550096121c2588093011a44fc4e492ab016a1eca01bc04b090e026c0658037003a010c4ec8089001e12cc00c833d131607fc05c4043806e014c02b40378086130c04d807b003a00dc0408b6080f700dc03d40978466026c5ca8609003a07e40078777067a465453e40438196069420b84e10466010c05d84170096121c0528053012d010e0d280cb013608cc00c8097008502eeb76807500060c1495840978096026c2578b3b08ce2bb2021c0a307da41646ec80c9012e497436a81a3003a0bf400793fd225100de04d801d006e044c3dc86fd0286069443a833716222ae40b985f7008500de04d804b096648f404d801d0286069400c9215066e570456b834502e629f401b81050bee1bfc0f9407b8096026c91e85a309660f5c05d87c50f6a01ea05dc5a300964a8cb79834b167501ee05d801b013603f403d8bc481fb012c04d92a30f8a48d4a3781332cae572c19492ab169e1e7c55340bb81360a0407a801d0f3e02ea040c1130f661d643dc84170096121c04d8bd9014a11a490680fd09c617d404041138096026c95586f901fb2e5400d8c0081030204588404b8232026c11985ef01fa007408987b90eee012a08cc04912ae0f6411980fd0136011c27d836308ce07ba07ec0fd15ed044e04d92ab0c7e2f8c2c2801b16fd03f64ab897681d729f400d8aa6817302e44b240b5a3221e344bb40a587222f4c5da409b826a026c0a680a52cca0492052c13701d6046c258809b029a186c0d28143016a097c015835b2c96574409681630542178c2d184c507ae0bac1a787c90f8e1d0c381870705ce075c08a8197014a10a41d683af0232075429140b582560d6409b80eb023612c430d85a50cb21f1c04d814d02860694234862b066e507c21295bf25c2058c1508679025e02d4026858b017903ae024809b81d6026c11940eb829a03cc0968123026e130c00293f9262204ac2b5811881c3)) (q (ReplayFast.packedGroup 6 0x12c423480510046007414981a8805b000401c8009001d005621f8009002a15542ad800124ca00841e981010c4a001c00081c702ce0caca2b8194802b15542a7855b000e10fc004800100ae00841e983d503d2064408081c706a200b40b3832b054a569c19991fd00e60054098815f249d00b60578007087e00040c881e906d606542f1808106da00c40b24013836e049c0a084af038d000e00985ad001200040d2802f07da032c0e68301203a449425587670daa000c055803c80070c0400081cd1a1a068cb2d82970186032401680031c8236f413a81f0805f032c0108007003200240178075060e01340d2901d02765bb437b947b061a36f2017c001016e0024016844f030605740938171069e0f9a016c1cd005d004e0008007003200240a4818f002607640c680410656154c152862b0c2615644ab819108d2002c0a94029869207040f287c5234e536c01481828033001c00c834d04be0024065804d06024424007836480330024000819302ba0444003815b244e1f243e28785234e2d6ca6d802100320662014c34904421f243e28785234e2d6c187802c80230d2c19580850e861854008936905ca486a00ec597254612c42c087c70eaa1f243c2861320b213842268483090a008c2dc83c70252597a000c009003a020cb8b87bb00021ecc8c880292ba61e140199227006a0ff45624035803a020cb8b87bb00021ecc8c880292ba6255c3c2808900670064312802116b6004a014c033006a007400380832e2e1ee437e87bf0e3e00042cc857f0f761e142dd806308a2114c18b80210032028c2c8844d281200a400d803e805307cc175939f005200ec1c48201112e0eca01fcad30182027404f403592ae001c0e38035094a008400d801905260a440198001003a020c0d2803f044a1bd40dc8033003a020cb8b87b90dfa001c09e804d058100fe1eb97170f661d643dc86fd011628c451f82a5095e51bc3b08133043e0be4b5286f4806b0a4c01980010106255c00381c7003a5c5c3df871f0f661d643dc86fd238e00d40108019014616445188b41044a00a4579403592ae001c0e38001003a020cb8b87b30eb2471c3dd878500ce0fcc1cc85252d7e007404197170f761e14000800714622f2c3128867013e2d02019c0010106255c00381c7002e00844448a96805b005c010400192ae001c00081c7003a00b401997170f664644ae98ade806717dc0048a84805b255c0038001038e00b4041801d2e2e1ecc8c895d306de27fcb418613068500b6004802b12ae001c0e3801d01be022404195aa800300040168033003a001c2bf92650042129432187b323921ee438184c10056069401a81fb026657543cc8345022a0024021803f0b9617449b48ad28087001c539800714be0a6404f403f803a11a42bf84a50c861ecc3dc8629056a17dc09e94630f3a2b4c306809e806b130401581a5003a2bcc5a082a7266a3e241a38133043e1e6408a951102e6019419e82f3152e075c17582e2806700b400380010c4a2cd45738467177100b60168597000200742bf803524ca008425283f50c861ecc8c895d3006604cc0388ac48067069400e95d5068a0fbc0194035808604cc01f8035104622b425280212cae005a01ac03515c5010e00e803f006a013c571403f803a2b0c126806e805b1894000c03f005a00040038041001227dc51885f7272a282a000c02d000e00742cd82930002032c5b280a900060274629824102190006149859b003a15fc11080770692010c37887190f2201a4138826f070a16f42dd80c702620f340d195450da60004354402d8196007416a83ef005a000c1498041144a4e6c01084a50142281a016c01d05aa0fbc0d2857f05220124282802d00424e6c512402d803a165c252802d02f612b40234049852200741f78597034a2cc49cd84c1004212940bd8047889a1382020c013011500e600381b0805f0c0488f4021805e008407a402f80f600bc5cc829915b900be010803901ea00bc02088ad03ba01e2020c03901ea2944017879f050100e60178039067a03d4aeb834b15b2182404a82a118a226f201cc0f5005e077442e8039170d00be327802103c1009e08183af01fd008643a800f800a0cdc029800f01620084024800f005e05a40ab8041004e12c401940278a4a185402481690b2e014c0df86510f8e009c0bf86c908d200ca020c02f02ae008430a801902fa160400f92150c4a0d14036806a805f021c010800f0be6165c00f9215068a0f02010c053009206fc007811f02a2008409c815b0f4a11a40a0402180a6003c0a8805300325b2c024811f037e109419b82290c6e056c30780212b5e1eb43d3878507e6049c0a084690bf2067c2c5805d005d008602985250a62009c0cf400f807e01e40078020807f0cdc06580a88043008400f40278c020cdca0b80268043014c0878337242a050c1a28087283e2034020803f01d1003e0108053066e17242f785f3035a06ac08785970222007c0d280cb010e0c0480e800f00be0eda010c019004217bc2f980f68043008400c804b008e0bec1f480f68097008402080478a6214940298019066e011c0e980b114f1011e2128601008e5afca0b80e500c1011e0108019066e0abc02380f701f20bbc01f8040808f0abc01083370806009a020c811068a485400f402180a6006419b8a830162) (q (ReplayFast.packedGroup 4 0x1f148d380130f921e143a1873d089e01fc06b401180020024006800b005a003c4ab80070696130c05b84ad24be1f148d380130f921e140088021008a0fca009c55b07ae0c3c08040118002002c01681c1001a130c05b84ad001e0d2c92f87c7000e255c00480170022039c0a381ed08d20592008c34b24be1f148d3936d06560a943e481c10f9a1c7c3e387030f0a1e0428a80130022064a009c34b076a246406d8024800f00340008007002a062a003c957001a000400381208017000400689570016004c090400b801e0064003c001001a001c2348188800f001c000800d024e0d2c1848009006e060c1528003029e18442ac85530c5e002c0b84019801a004e00180cb001e001c1848957001a00240008013077e45cc01381e300b606c2007c00f002b189400680190081003e4ab800d001200040b3816b0032001c001813f110e062c259926f0f9a1c7c3e387030f921d0c30883d70b3206ec0cc82eb26d205b41d780ad1232045c21486af070d00360048001087e00540d284c1001a02cc01580390b2e003c0b3816b02da066417580ad054611cc1db400f801a1304000802b0072165c003843f0012032c0da830101c2073416887f702660352006c1a50982015401685970042160421f80090002032c270844d001e00340f583eb0c26) (ReplayFast.packedGroup 1 0xa007c00680030022000400d802080030044300800100120034005802d001e00a44ab80070696130c05b84ad24be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31220 : (runProg 6 (evenMask 217) (s31220,get4 s31220 0) p31220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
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
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h86 h91 h96 h106 h108 h112 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4115 u15 15),Z7427,(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R Z5216 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1954,(R Z5859 u120 120),Z1954,Z1954⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6914,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4388 u107 107),Z7554,(R u65 Z202 65)⟩,⟨Z1172,Z5361,Z1172,Z1172⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨Z3325,Z7051,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z431 65),(R Z4640 u124 124),Z7695,(R u65 Z431 65)⟩,⟨(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),(R (R Z5495 u91 91) u120 120),(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124)⟩,⟨Z2602,Z6510,Z2602,Z2602⟩,⟨Z3574,Z7161,Z3574,Z3574⟩⟩,⟨⟨Z737,(R Z4968 u15 15),(R Z7842 u64 64),Z737⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5684 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2756 53),Z6773,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3789,(R Z7277 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4230,Z7445,(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z5263,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1995,Z5962,Z1995,Z1995⟩,⟨(R Z3074 u64 64),Z6957,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z269 78),Z4482,(R Z7593 u110 110),(R u78 Z269 78)⟩,⟨Z1235,Z5395,Z1235,Z1235⟩,⟨(R Z2346 u110 110),Z6270,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3375,Z7080,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4692,(R Z7727 u110 110),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1495,Z5527,Z1495,Z1495⟩,⟨Z2662,Z6606,Z2662,Z2662⟩,⟨Z3620,Z7191,Z3620,Z3620⟩⟩,⟨⟨Z758,(R Z5000 u15 15),Z758,Z758⟩,⟨(R Z1738 u42 42),(R Z5723 u107 107),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2819 53),Z6800,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3841,Z7305,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4267,Z7468,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1113 86),(R Z5303 u120 120),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2024,Z6034,Z2024,Z2024⟩,⟨(R Z3181 u64 64),(R Z6991 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4522,Z7635,(R u4 Z335 4)⟩,⟨Z1310,(R Z5419 u91 91),Z1310,Z1310⟩,⟨(R u112 Z2436 112),Z6358,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,Z7111,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z627 78),Z4730,(R (R Z7765 u64 64) u110 110),(R u78 Z627 78)⟩,⟨(R u78 Z1545 78),(R Z5558 u107 107),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2715 u100 100) u120 120),(R (R Z6698 u64 64) u110 110),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z3683,Z7213,Z3683,Z3683⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z5033 u15 15) u124 124),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1817 u107 107),(R Z5795 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2885 u64 64),Z6846,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3880,Z7356,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4308,Z7506,(R u4 Z153 4)⟩,⟨Z1130,Z5328,Z1130,Z1130⟩,⟨(R u112 Z2065 112),Z6110,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3245,Z7025,Z3245,Z3245⟩⟩,⟨⟨(R u68 Z373 68),(R Z4604 u107 107),Z7664,(R u68 Z373 68)⟩,⟨Z1358,(R (R Z5460 u91 91) u120 120),Z1358,Z1358⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6425,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3491,Z7131,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4943 u15 15) u107 107),(R (R Z7814 u64 64) u110 110),(R u78 Z683 78)⟩,⟨Z1599,(R Z5583 u120 120),Z1599,Z1599⟩,⟨(R u117 Z2738 117),Z6737,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3739,Z7241,Z3739,Z3739⟩⟩,⟨⟨Z942,(R Z5193 u91 91),Z942,Z942⟩,⟨(R u117 Z1909 117),Z5823,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2937 121),Z6890,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4068 u15 15),(R Z7407 u110 110),(R Z4068 u15 15),(R Z4068 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4190,Z7432,(R u1 Z10 1)⟩,⟨(R u68 Z999 68),(R Z5220 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1966,(R (R Z5863 u120 120) u124 124),Z1966,Z1966⟩,⟨(R u57 Z3000 57),Z6933,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4404,(R (R Z7563 u64 64) u110 110),(R u65 Z214 65)⟩,⟨Z1178,(R Z5369 u120 120),Z1178,Z1178⟩,⟨Z2299,Z6206,Z2299,Z2299⟩,⟨Z3335,Z7066,Z3335,Z3335⟩⟩,⟨⟨(R Z464 u42 42),Z4648,(R Z7704 u64 64),(R Z464 u42 42)⟩,⟨Z1447,(R (R Z5499 u91 91) u120 120),Z1447,Z1447⟩,⟨Z2610,(R Z6529 u64 64),Z2610,Z2610⟩,⟨Z3589,Z7170,Z3589,Z3589⟩⟩,⟨⟨Z744,(R Z4974 u15 15),Z744,Z744⟩,⟨(R (R u32 Z1632 32) u64 64),Z5696,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u117 Z2785 117),Z6782,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3803,(R Z7287 u110 110),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4238 u120 120),Z7451,(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5277 u107 107),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2003,Z5978,Z2003,Z2003⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4498 u120 120),Z7602,(R Z303 u15 15)⟩,⟨(R u121 Z1268 121),(R Z5405 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6294,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3382,Z7087,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z551 4),Z4701,(R Z7731 u64 64),(R u4 Z551 4)⟩,⟨Z1500,Z5531,Z1500,Z1500⟩,⟨Z2668,(R Z6626 u64 64),Z2668,Z2668⟩,⟨Z3639,Z7195,Z3639,Z3639⟩⟩,⟨⟨Z811,(R Z5007 u15 15),Z811,Z811⟩,⟨(R u106 Z1755 106),(R Z5739 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2843 117),Z6818,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3860,Z7330,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,Z4284,(R Z7473 u64 64),Z88⟩,⟨(R u86 Z1118 86),(R Z5308 u120 120),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2028,Z6050,Z2028,Z2028⟩,⟨(R Z3207 u110 110),Z7007,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4538 u120 120),Z7641,(R u4 Z345 4)⟩,⟨Z1325,(R Z5425 u91 91),Z1325,Z1325⟩,⟨Z2443,Z6377,Z2443,Z2443⟩,⟨Z3430,Z7116,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z632 78),(R Z4926 u15 15),Z7779,(R u78 Z632 78)⟩,⟨(R u32 Z1555 32),Z5564,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2721 53),(R Z6710 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3691,Z7220,Z3691,Z3691⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z5043 u15 15) u120 120),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1831 4),(R Z5805 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2918 57),Z6861,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3884,Z7375,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4324 u91 91),Z7516,(R u4 Z157 4)⟩,⟨Z1143,Z5334,Z1143,Z1143⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3257,Z7034,Z3257,Z3257⟩⟩,⟨⟨Z387,(R (R Z4612 u107 107) u124 124),(R Z7672 u64 64),Z387⟩,⟨Z1394,(R (R Z5473 u91 91) u107 107),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z690 78),(R Z4950 u15 15),Z7820,(R u78 Z690 78)⟩,⟨(R Z1603 u96 96),Z5655,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2742 117),Z6745,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3745,Z7246,Z3745,Z3745⟩⟩,⟨⟨(R Z964 u91 91),(R Z5199 u107 107),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1917 117),Z5831,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2944 121),(R Z6897 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4091 u15 15),Z7411,(R Z4091 u15 15),(R Z4091 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4206,Z7436,(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),Z5227,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u110 110),(R Z5867 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3010 57),Z6937,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4414,Z7576,(R (R Z249 u14 14) u22 22)⟩,⟨Z1182,(R (R Z5386 u107 107) u120 120),Z1182,Z1182⟩,⟨Z2318,Z6226,Z2318,Z2318⟩,⟨Z3351,Z7071,Z3351,Z3351⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4677 u120 120),Z7710,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1470,(R (R Z5505 u91 91) u120 120),Z1470,Z1470⟩,⟨Z2634,Z6542,Z2634,Z2634⟩,⟨Z3595,Z7174,Z3595,Z3595⟩⟩,⟨⟨Z749,(R Z4978 u15 15),Z749,Z749⟩,⟨(R u65 Z1692 65),(R (R Z5702 u120 120) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6786,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3827,(R Z7292 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4245,Z7459,(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z5284 u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2010,Z5994,Z2010,Z2010⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6976,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z323,(R Z4503 u124 124),Z7615,Z323⟩,⟨(R u121 Z1280 121),(R Z5409 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2413,Z6318,Z2413,Z2413⟩,⟨Z3390,Z7098,Z3390,Z3390⟩⟩,⟨⟨(R u4 Z563 4),(R Z4716 u120 120),(R Z7740 u64 64),(R u4 Z563 4)⟩,⟨(R u32 Z1513 32),(R Z5539 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2677,Z6646,Z2677,Z2677⟩,⟨Z3645,Z7200,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z5011 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,(R (R Z5747 u120 120) u124 124),Z1787,Z1787⟩,⟨(R u117 Z2847 117),(R Z6825 u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3868,Z7341,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4298 u120 120),(R Z7478 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1122 86),(R Z5315 u91 91),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2036,Z6074,Z2036,Z2036⟩,⟨(R Z3232 u64 64),(R Z7015 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4546,(R Z7648 u110 110),(R u4 Z352 4)⟩,⟨Z1337,(R Z5429 u91 91),Z1337,Z1337⟩,⟨(R u112 (R u108 Z2486 108) 112),Z6394,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3446,Z7120,Z3446,Z3446⟩⟩,⟨⟨Z637,(R Z4932 u15 15),(R Z7795 u64 64),Z637⟩,⟨(R u32 Z1562 32),Z5575,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2725 53),Z6719,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3716,Z7227,Z3716,Z3716⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z5047 u15 15) u120 120),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u53 Z1874 53),(R Z5809 u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2927 57),Z6871,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3954,(R Z7396 u64 64),Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4356 u91 91) u120 120),(R Z7527 u110 110),(R u68 Z164 68)⟩,⟨Z1154,Z5338,Z1154,Z1154⟩,⟨(R u121 Z2126 121),Z6142,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3261,Z7039,Z3261,Z3261⟩⟩,⟨⟨(R u65 Z415 65),(R Z4620 u107 107),(R Z7677 u64 64),(R u65 Z415 65)⟩,⟨(R u32 Z1399 32),(R (R Z5479 u91 91) u107 107),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2575,Z6486,Z2575,Z2575⟩,⟨Z3538,Z7146,Z3538,Z3538⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R (R Z4957 u15 15) u91 91) u107 107),Z7830,(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1609 32),(R Z5674 u107 107),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 Z2747 117),Z6750,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3754,Z7255,Z3754,Z3754⟩⟩,⟨⟨(R Z969 u91 91),(R Z5204 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1935,(R Z5835 u124 124),Z1935,Z1935⟩,⟨(R u57 Z2948 57),Z6902,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4104 u15 15),Z7417,(R Z4104 u15 15),(R Z4104 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4218 u107 107),Z7441,(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z5233,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1982,(R Z5871 u120 120),Z1982,Z1982⟩,⟨(R u57 Z3014 57),Z6944,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4420,Z7582,(R u86 (R u78 Z262 78) 86)⟩,⟨(R Z1205 u22 22),Z5391,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2336,Z6250,Z2336,Z2336⟩,⟨Z3357,Z7075,Z3357,Z3357⟩⟩,⟨⟨(R Z514 u15 15),(R Z4682 u124 124),(R Z7719 u110 110),(R Z514 u15 15)⟩,⟨Z1474,Z5521,Z1474,Z1474⟩,⟨Z2658,(R Z6568 u64 64),Z2658,Z2658⟩,⟨Z3615,Z7186,Z3615,Z3615⟩⟩,⟨⟨Z753,(R Z4996 u15 15),Z753,Z753⟩,⟨Z1712,(R Z5706 u124 124),Z1712,Z1712⟩,⟨(R u53 Z2809 53),Z6791,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3833,Z7299,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4252,(R Z7464 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1105 86),(R Z5299 u120 120),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2016,Z6018,Z2016,Z2016⟩,⟨Z3158,Z6985,Z3158,Z3158⟩⟩,⟨⟨Z330,Z4510,(R (R Z7629 u64 64) u110 110),Z330⟩,⟨Z1300,(R Z5414 u120 120),Z1300,Z1300⟩,⟨(R u112 Z2429 112),Z6338,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3417,Z7107,Z3417,Z3417⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4722 u124 124),(R Z7753 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨(R u86 Z1535 86),(R Z5554 u107 107),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2684,Z6666,Z2684,Z2684⟩,⟨Z3671,Z7205,Z3671,Z3671⟩⟩,⟨⟨Z864,(R (R (R Z5026 u15 15) u107 107) u124 124),Z864,Z864⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5751 u124 124),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2880 u64 64),Z6833,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3876,Z7347,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4304 u124 124),(R Z7487 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1126 86),(R (R Z5323 u91 91) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R Z2052 u48 48),(R Z6098 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3237,Z7020,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z366 68),(R Z4590 u107 107),Z7657,(R u68 Z366 68)⟩,⟨Z1346,(R (R Z5451 u91 91) u124 124),Z1346,Z1346⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6410,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3472,Z7125,Z3472,Z3472⟩⟩,⟨⟨Z651,(R (R Z4937 u15 15) u91 91),Z7801,Z651⟩,⟨Z1571,Z5579,Z1571,Z1571⟩,⟨(R u53 Z2732 53),(R Z6730 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3733,Z7236,Z3733,Z3733⟩⟩,⟨⟨Z935,(R (R Z5053 u15 15) u120 120),Z935,Z935⟩,⟨(R u117 Z1900 117),(R (R Z5813 u107 107) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2932 121),(R Z6882 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4060 u15 15),Z7402,(R Z4060 u15 15),(R Z4060 u15 15)⟩⟩⟩,⟨⟨⟨Z175,(R Z4366 u91 91),Z7540,Z175⟩,⟨Z1161,Z5357,Z1161,Z1161⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6162,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3317,Z7044,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4634 u120 120),(R Z7686 u64 64),(R u65 Z424 65)⟩,⟨(R u32 Z1406 32),(R (R Z5485 u91 91) u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2582,(R Z6492 u64 64),Z2582,Z2582⟩,⟨Z3563,Z7155,Z3563,Z3563⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z4963 u15 15) u91 91) u124 124),(R Z7838 u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1617 32),(R Z5678 u107 107),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2752 117),Z6758,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3780,Z7263,Z3780,Z3780⟩⟩,⟨⟨(R u4 Z978 4),(R Z5208 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,Z5855,Z1942,Z1942⟩,⟨(R u57 Z2955 57),Z6906,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R (R Z4110 u15 15) u124 124),Z7423,(R (R Z4110 u15 15) u124 124),(R (R Z4110 u15 15) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4116 u15 15),Z7428,(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z5217 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,(R Z5860 u124 124),Z1957,Z1957⟩,⟨(R u121 Z2981 121),(R Z6916 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4392,Z7555,(R u65 Z206 65)⟩,⟨Z1175,Z5362,Z1175,Z1175⟩,⟨(R Z2210 u44 44),Z6182,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3327,Z7053,Z3327,Z3327⟩⟩,⟨⟨Z436,Z4642,(R Z7696 u64 64),Z436⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R Z5496 u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124),(R (R (R Z1444 u76 76) u91 91) u124 124)⟩,⟨Z2605,(R Z6518 u110 110),Z2605,Z2605⟩,⟨Z3575,(R Z7162 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z739,(R (R Z4970 u15 15) u107 107),(R (R Z7850 u64 64) u110 110),Z739⟩,⟨(R (R u32 Z1629 32) u64 64),Z5693,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2758 53),Z6779,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3792,Z7280,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4233,Z7447,(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),(R Z5264 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1998,Z5966,Z1998,Z1998⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6958 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4484,Z7595,(R u86 (R u78 Z274 78) 86)⟩,⟨(R u57 Z1239 57),Z5396,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2347,Z6282,Z2347,Z2347⟩,⟨Z3376,(R Z7081 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4693 u120 120),(R Z7728 u110 110),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1497,(R Z5528 u120 120),Z1497,Z1497⟩,⟨Z2665,(R Z6614 u110 110),Z2665,Z2665⟩,⟨Z3633,Z7192,Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5003 u15 15) u107 107),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u106 Z1743 106),Z5727,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2820 53),Z6804,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3854,(R Z7306 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4268,(R Z7470 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1114 86),(R Z5304 u124 124),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2025,Z6038,Z2025,Z2025⟩,⟨(R Z3182 u64 64),Z6995,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4524,Z7637,(R u4 Z339 4)⟩,⟨Z1311,(R Z5420 u91 91),Z1311,Z1311⟩,⟨(R u112 Z2437 112),Z6362,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3425,Z7112,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z628 78),Z4732,(R Z7767 u64 64),(R u78 Z628 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5561,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R (R Z2716 u100 100) u124 124),Z6702,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,⟨Z3684,Z7215,Z3684,Z3684⟩⟩,⟨⟨(R Z890 u22 22),(R Z5034 u15 15),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1822 4),(R Z5802 u107 107),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2914 57),(R Z6847 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3881,(R Z7361 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4310,Z7510,(R u4 Z154 4)⟩,⟨Z1132,Z5329,Z1132,Z1132⟩,⟨(R u112 Z2071 112),Z6114,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3246,(R Z7026 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4606 u107 107) u120 120),Z7665,(R u68 Z377 68)⟩,⟨Z1362,(R (R Z5461 u91 91) u124 124),Z1362,Z1362⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6434 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3493,Z7135,Z3493,Z3493⟩⟩,⟨⟨(R u78 Z684 78),(R Z4944 u15 15),(R Z7816 u64 64),(R u78 Z684 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5584 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2739 117),Z6739,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3741,Z7242,Z3741,Z3741⟩⟩,⟨⟨Z947,Z5194,Z947,Z947⟩,⟨(R u117 Z1911 117),(R Z5824 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2938 121),Z6892,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4080 u15 15),Z7408,(R Z4080 u15 15),(R Z4080 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4192,(R Z7433 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z5221 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1969,(R Z5864 u120 120),Z1969,Z1969⟩,⟨(R u57 Z3001 57),Z6934,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4406 u120 120),(R Z7565 u64 64),(R u65 Z218 65)⟩,⟨Z1179,(R Z5370 u124 124),Z1179,Z1179⟩,⟨Z2302,Z6210,Z2302,Z2302⟩,⟨Z3337,Z7068,Z3337,Z3337⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4673,Z7706,(R (R Z465 u14 14) u42 42)⟩,⟨Z1450,(R Z5501 u91 91),Z1450,Z1450⟩,⟨Z2611,(R Z6530 u64 64),Z2611,Z2611⟩,⟨Z3591,(R Z7171 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z745,(R (R Z4975 u15 15) u120 120),Z745,Z745⟩,⟨Z1659,(R Z5698 u120 120),Z1659,Z1659⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6783,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3806,(R Z7288 u110 110),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4240 u120 120),(R Z7452 u64 64),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5281 u107 107) u120 120),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2004,Z5982,Z2004,Z2004⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6971,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4500 u120 120),Z7603,(R Z306 u15 15)⟩,⟨(R u121 Z1270 121),Z5406,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6298,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3384,Z7089,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z554 4),Z4704,(R Z7732 u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1501 32),Z5534,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2671,Z6630,Z2671,Z2671⟩,⟨Z3641,Z7196,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5008 u15 15) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),(R Z5743 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2844 117),Z6820,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3861,Z7332,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4290,(R Z7475 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1119 86),(R Z5310 u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2029,Z6054,Z2029,Z2029⟩,⟨(R Z3208 u110 110),Z7009,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4540 u120 120),(R Z7642 u64 64),(R u4 Z346 4)⟩,⟨Z1328,(R Z5426 u91 91),Z1328,Z1328⟩,⟨Z2447,Z6379,Z2447,Z2447⟩,⟨Z3441,(R Z7117 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4928 u15 15) u107 107),(R Z7786 u64 64),(R u78 Z633 78)⟩,⟨(R u32 Z1557 32),Z5565,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2722 53),Z6713,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3692,Z7221,Z3692,Z3692⟩⟩,⟨⟨(R u86 Z897 86),(R (R Z5044 u15 15) u124 124),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),(R Z5806 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2920 57),(R Z6862 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3885,(R Z7376 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4328 u91 91),(R Z7518 u110 110),(R u4 Z158 4)⟩,⟨Z1146,Z5335,Z1146,Z1146⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6130,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3258,(R Z7035 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z389 1),(R Z4614 u107 107),(R Z7674 u110 110),(R u1 Z389 1)⟩,⟨(R u32 Z1395 32),(R (R Z5476 u91 91) u107 107),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6449,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,Z7143,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4952 u15 15) u91 91),Z7821,(R u78 Z692 78)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5659 u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2743 117),Z6746,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3749,(R Z7247 u64 64),Z3749,Z3749⟩⟩,⟨⟨Z966,Z5200,Z966,Z966⟩,⟨Z1919,(R (R Z5832 u120 120) u124 124),Z1919,Z1919⟩,⟨(R u121 Z2945 121),Z6898,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4092 u15 15),Z7412,(R Z4092 u15 15),(R Z4092 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4208,Z7437,(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),Z5230,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u110 110),Z5868,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3011 57),Z6938,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4416,(R Z7577 u64 64),(R Z250 u14 14)⟩,⟨(R u32 Z1191 32),(R (R Z5387 u107 107) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2319,Z6234,Z2319,Z2319⟩,⟨Z3352,Z7072,Z3352,Z3352⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4678 u120 120),Z7712,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1471,(R (R Z5506 u91 91) u124 124),Z1471,Z1471⟩,⟨Z2635,Z6546,Z2635,Z2635⟩,⟨Z3596,Z7176,Z3596,Z3596⟩⟩,⟨⟨Z750,(R Z4991 u15 15),Z750,Z750⟩,⟨(R u65 Z1698 65),(R Z5703 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2806,Z6787,Z2806,Z2806⟩,⟨Z3828,Z7295,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4246,(R Z7460 u64 64),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z5290,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,Z5998,Z2012,Z2012⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6980,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z327,Z4506,Z7620,Z327⟩,⟨(R Z1282 u91 91),Z5410,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2415,Z6322,Z2415,Z2415⟩,⟨Z3412,Z7099,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4718 u120 120),Z7742,Z599⟩,⟨(R u86 Z1531 86),Z5540,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2678,(R Z6650 u64 64),Z2678,Z2678⟩,⟨Z3647,(R Z7201 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5021 u15 15) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5748 u120 120),Z1788,Z1788⟩,⟨(R u117 Z2848 117),Z6827,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3873,(R Z7342 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4300 u120 120),(R Z7484 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1123 86),(R (R Z5318 u91 91) u107 107),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2040,Z6077,Z2040,Z2040⟩,⟨(R Z3233 u64 64),Z7016,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4548,(R Z7651 u64 64),(R u4 Z353 4)⟩,⟨Z1338,(R Z5430 u91 91),Z1338,Z1338⟩,⟨(R u112 (R u108 Z2487 108) 112),(R Z6398 u64 64),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3469,Z7121,Z3469,Z3469⟩⟩,⟨⟨Z638,(R (R Z4933 u15 15) u120 120),(R Z7796 u64 64),Z638⟩,⟨Z1564,Z5576,Z1564,Z1564⟩,⟨(R u53 Z2726 53),Z6724,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3718,Z7229,Z3718,Z3718⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z5048 u15 15) u124 124),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1879 53),(R Z5810 u107 107),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2928 57),Z6872,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z3958 u120 120),(R Z7397 u64 64),(R Z3958 u120 120),(R Z3958 u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4358 u91 91) u124 124),(R Z7530 u64 64),(R u68 Z166 68)⟩,⟨Z1155,Z5339,Z1155,Z1155⟩,⟨(R u121 Z2128 121),Z6146,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3263,Z7040,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z418 65),Z4626,(R Z7682 u110 110),(R u65 Z418 65)⟩,⟨(R u32 Z1400 32),(R (R Z5480 u91 91) u107 107),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2576,(R Z6489 u64 64),Z2576,Z2576⟩,⟨Z3540,Z7149,Z3540,Z3540⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4958 u15 15) u91 91),(R Z7831 u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1611 32),(R Z5675 u107 107),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2748 117),Z6751,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,(R Z7256 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z970,(R Z5205 u124 124),Z970,Z970⟩,⟨Z1937,(R Z5836 u124 124),Z1937,Z1937⟩,⟨(R u57 Z2950 57),Z6903,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R (R Z4106 u15 15) u120 120),(R Z7419 u110 110),(R (R Z4106 u15 15) u120 120),(R (R Z4106 u15 15) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4220 u107 107),Z7442,(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z5234,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1984,(R Z5872 u124 124),Z1984,Z1984⟩,⟨(R u57 Z3015 57),(R Z6945 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4470,Z7586,(R u78 Z263 78)⟩,⟨(R u86 Z1209 86),Z5392,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R Z2342 u110 110),Z6258,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3359,Z7076,Z3359,Z3359⟩⟩,⟨⟨(R Z515 u15 15),Z4686,Z7720,(R Z515 u15 15)⟩,⟨Z1476,(R Z5523 u107 107),Z1476,Z1476⟩,⟨Z2659,Z6578,Z2659,Z2659⟩,⟨Z3616,Z7188,Z3616,Z3616⟩⟩,⟨⟨Z754,(R Z4997 u15 15),Z754,Z754⟩,⟨(R Z1734 u42 42),Z5707,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2810 53),(R Z6792 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3835,Z7301,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4254 u91 91),Z7465,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1107 86),(R Z5300 u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2018,Z6022,Z2018,Z2018⟩,⟨Z3177,Z6986,Z3177,Z3177⟩⟩,⟨⟨Z332,Z4512,(R Z7632 u64 64),Z332⟩,⟨Z1302,(R Z5415 u124 124),Z1302,Z1302⟩,⟨(R u112 Z2430 112),Z6342,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3418,Z7108,Z3418,Z3418⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4724 u124 124),Z7756,(R (R Z622 u14 14) u15 15)⟩,⟨(R u78 Z1536 78),(R (R Z5555 u107 107) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2690,(R Z6670 u64 64),Z2690,Z2690⟩,⟨Z3674,Z7207,Z3674,Z3674⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5028 u15 15) u107 107),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1814 u100 100),Z5752,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2881 u64 64),Z6837,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3877,Z7351,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4305,(R Z7488 u64 64),(R u4 Z144 4)⟩,⟨(R u86 Z1127 86),(R (R Z5324 u91 91) u124 124),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z2055 u48 48),(R Z6100 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3242,(R Z7021 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u68 Z367 68),(R Z4592 u107 107),(R Z7659 u64 64),(R u68 Z367 68)⟩,⟨Z1347,(R Z5452 u91 91),Z1347,Z1347⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6414,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3475,Z7126,Z3475,Z3475⟩⟩,⟨⟨(R u78 Z679 78),(R Z4938 u15 15),Z7805,(R u78 Z679 78)⟩,⟨Z1593,Z5580,Z1593,Z1593⟩,⟨(R u53 Z2735 53),Z6733,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3735,(R Z7237 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z938,(R (R Z5054 u15 15) u124 124),Z938,Z938⟩,⟨(R u117 Z1903 117),(R (R Z5814 u107 107) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2933 121),(R Z6883 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R (R Z4062 u15 15) u91 91),Z7403,(R (R Z4062 u15 15) u91 91),(R (R Z4062 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4368 u91 91),Z7544,(R u1 Z176 1)⟩,⟨Z1163,Z5358,Z1163,Z1163⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6166 u64 64),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3319,Z7045,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R Z4636 u120 120),(R Z7687 u64 64),(R u65 Z427 65)⟩,⟨(R u32 Z1407 32),(R Z5486 u91 91),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2585,Z6494,Z2585,Z2585⟩,⟨Z3564,(R Z7157 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z732,(R (R Z4964 u15 15) u91 91),(R (R Z7839 u64 64) u110 110),Z732⟩,⟨(R u32 Z1618 32),(R Z5679 u107 107),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2753,Z6762,Z2753,Z2753⟩,⟨Z3784,Z7266,Z3784,Z3784⟩⟩,⟨⟨(R u4 Z980 4),(R Z5210 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1945,Z5856,Z1945,Z1945⟩,⟨(R u121 Z2977 121),Z6910,(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R (R Z4112 u15 15) u124 124),Z7424,(R (R Z4112 u15 15) u124 124),(R (R Z4112 u15 15) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4118 u15 15),(R Z7430 u110 110),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R (R Z5218 u91 91) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1962,(R Z5861 u124 124),Z1962,Z1962⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6931 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4400,(R Z7556 u64 64),(R u65 Z212 65)⟩,⟨Z1176,Z5365,Z1176,Z1176⟩,⟨(R Z2212 u44 44),Z6194,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3331,Z7056,Z3331,Z3331⟩⟩,⟨⟨Z440,Z4644,Z7699,Z440⟩,⟨(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R Z5497 u91 91),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124)⟩,⟨Z2607,Z6522,Z2607,Z2607⟩,⟨Z3577,(R Z7168 u110 110),Z3577,Z3577⟩⟩,⟨⟨Z741,(R Z4971 u15 15),(R (R Z7851 u64 64) u110 110),Z741⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5694 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2761 53),Z6780,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3799,Z7281,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4234,(R Z7449 u110 110),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5265 u124 124),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2000,Z5970,Z2000,Z2000⟩,⟨(R (R Z3077 u44 44) u64 64),Z6965,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z281,Z4490,(R Z7596 u64 64),Z281⟩,⟨(R u57 Z1242 57),Z5403,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2356,Z6286,Z2356,Z2356⟩,⟨Z3378,Z7083,Z3378,Z3378⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4696 u120 120),(R (R Z7729 u64 64) u110 110),(R (R Z545 u91 91) u107 107)⟩,⟨Z1498,(R Z5529 u124 124),Z1498,Z1498⟩,⟨Z2666,Z6618,Z2666,Z2666⟩,⟨Z3635,Z7193,Z3635,Z3635⟩⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z5004 u15 15),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1744,(R Z5728 u120 120),Z1744,Z1744⟩,⟨(R u53 Z2821 53),Z6812,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3858,Z7314,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4272,Z7471,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1116 86),Z5305,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2026,Z6042,Z2026,Z2026⟩,⟨Z3183,Z6999,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z340 4),Z4530,(R Z7639 u110 110),(R u4 Z340 4)⟩,⟨Z1313,(R (R Z5422 u91 91) u107 107),Z1313,Z1313⟩,⟨Z2441,Z6366,Z2441,Z2441⟩,⟨Z3427,(R Z7114 u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z629 78),(R Z4921 u15 15),(R Z7768 u64 64),(R u78 Z629 78)⟩,⟨Z1553,(R Z5562 u120 120),Z1553,Z1553⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z6705 u64 64),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨Z3689,Z7216,Z3689,Z3689⟩⟩,⟨⟨(R u86 Z891 86),(R Z5035 u15 15),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u4 Z1825 4),(R (R Z5803 u107 107) u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2916 57),Z6854,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3882,Z7368,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4312,(R Z7511 u64 64),(R u4 Z155 4)⟩,⟨Z1135,(R Z5331 u107 107),Z1135,Z1135⟩,⟨(R (R Z2079 u100 100) u120 120),Z6118,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3247,(R Z7031 u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4608 u107 107) u120 120),(R Z7666 u64 64),(R u68 Z379 68)⟩,⟨Z1363,(R Z5462 u91 91),Z1363,Z1363⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6438,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3495,(R Z7136 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4948 u15 15) u120 120),(R Z7817 u64 64),(R u78 Z686 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5585 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2740 117),Z6740,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3742,(R Z7244 u110 110),Z3742,Z3742⟩⟩,⟨⟨Z950,Z5196,Z950,Z950⟩,⟨(R u117 Z1913 117),Z5826,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2942 121),Z6893,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4088 u15 15) u107 107),Z7409,(R (R Z4088 u15 15) u107 107),(R (R Z4088 u15 15) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4194 u91 91),Z7434,(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z5224,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u110 110),(R Z5865 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3002 57),Z6935,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4408 u120 120),(R Z7566 u64 64),(R u65 Z219 65)⟩,⟨Z1180,Z5371,Z1180,Z1180⟩,⟨Z2304,(R Z6218 u110 110),Z2304,Z2304⟩,⟨Z3339,Z7069,Z3339,Z3339⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4674,(R Z7708 u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨Z1455,(R (R (R Z5503 u91 91) u120 120) u124 124),Z1455,Z1455⟩,⟨Z2613,(R Z6532 u64 64),Z2613,Z2613⟩,⟨Z3593,(R Z7172 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z746,(R (R Z4976 u15 15) u124 124),Z746,Z746⟩,⟨(R u1 Z1663 1),(R Z5699 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2787 117),Z6784,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3823,(R (R Z7289 u64 64) u110 110),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4242 u124 124),Z7454,(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R Z5282 u107 107) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2007,Z5986,Z2007,Z2007⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6973,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z321,(R Z4501 u124 124),Z7606,Z321⟩,⟨(R u121 Z1271 121),Z5407,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2401,Z6302,Z2401,Z2401⟩,⟨Z3385,Z7093,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z557 4),Z4705,Z7735,(R u4 Z557 4)⟩,⟨(R u32 Z1504 32),Z5537,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2672,(R Z6638 u110 110),Z2672,Z2672⟩,⟨Z3642,(R Z7198 u110 110),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5009 u15 15) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R u117 Z2845 117),Z6821,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3862,Z7335,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4291,Z7476,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1120 86),Z5312,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2030,Z6058,Z2030,Z2030⟩,⟨(R Z3209 u110 110),Z7010,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4542 u124 124),Z7644,(R u4 Z347 4)⟩,⟨Z1335,(R (R Z5427 u91 91) u120 120),Z1335,Z1335⟩,⟨(R Z2453 u107 107),(R Z6386 u110 110),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3443,Z7118,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z634 78),(R Z4929 u15 15),(R Z7791 u110 110),(R u78 Z634 78)⟩,⟨(R u32 Z1558 32),Z5572,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u53 Z2723 53),Z6714,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3694,(R Z7223 u110 110),Z3694,Z3694⟩⟩,⟨⟨Z899,(R Z5045 u15 15),Z899,Z899⟩,⟨(R u4 Z1837 4),(R (R Z5807 u107 107) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2921 57),Z6863,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3886,Z7386,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4349 u91 91),Z7520,(R u68 Z160 68)⟩,⟨Z1151,(R Z5336 u120 120),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6134,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3259,(R Z7036 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z392 1),(R Z4616 u107 107),Z7675,(R u1 Z392 1)⟩,⟨Z1396,(R (R (R Z5477 u91 91) u107 107) u120 120),Z1396,Z1396⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6469,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,(R Z7144 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4954 u15 15) u91 91),(R Z7822 u64 64),(R u78 Z695 78)⟩,⟨(R u32 Z1607 32),(R Z5660 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u117 Z2744 117),(R Z6747 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3750,Z7249,Z3750,Z3750⟩⟩,⟨⟨(R Z967 u91 91),Z5202,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1924,(R Z5833 u120 120),Z1924,Z1924⟩,⟨Z2946,Z6899,Z2946,Z2946⟩,⟨(R Z4100 u15 15),Z7415,(R Z4100 u15 15),(R Z4100 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4210,Z7438,(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),(R Z5231 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u110 110),(R (R Z5869 u120 120) u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3012 57),Z6940,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4418,Z7578,(R (R Z253 u14 14) u22 22)⟩,⟨(R u32 Z1200 32),(R Z5388 u107 107),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2320,Z6238,Z2320,Z2320⟩,⟨Z3353,Z7073,Z3353,Z3353⟩⟩,⟨⟨Z493,(R Z4680 u120 120),Z7715,Z493⟩,⟨Z1472,(R (R Z5507 u91 91) u124 124),Z1472,Z1472⟩,⟨Z2639,Z6558,Z2639,Z2639⟩,⟨Z3613,Z7177,Z3613,Z3613⟩⟩,⟨⟨Z751,(R (R Z4993 u15 15) u107 107),Z751,Z751⟩,⟨(R u65 Z1700 65),(R Z5704 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2807 53),(R Z6789 u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3829,Z7296,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,Z7461,(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z5291,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,Z6002,Z2013,Z2013⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z328,Z4507,(R Z7622 u64 64),Z328⟩,⟨Z1288,(R (R Z5412 u120 120) u124 124),Z1288,Z1288⟩,⟨Z2418,Z6326,Z2418,Z2418⟩,⟨Z3413,Z7101,Z3413,Z3413⟩⟩,⟨⟨Z619,(R Z4720 u120 120),(R Z7747 u64 64),Z619⟩,⟨(R u78 Z1532 78),Z5541,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2679,(R Z6658 u110 110),Z2679,Z2679⟩,⟨Z3649,Z7203,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5023 u15 15) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,(R Z5749 u120 120),Z1789,Z1789⟩,⟨Z2875,(R Z6828 u64 64),Z2875,Z2875⟩,⟨Z3874,Z7343,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4301 u124 124),(R (R Z7485 u64 64) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1124 86),(R Z5319 u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2042,Z6078,Z2042,Z2042⟩,⟨(R Z3234 u64 64),(R Z7018 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4550,Z7653,(R u68 Z361 68)⟩,⟨Z1339,(R (R Z5445 u91 91) u107 107),Z1339,Z1339⟩,⟨(R u112 Z2489 112),Z6402,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3470,Z7122,Z3470,Z3470⟩⟩,⟨⟨Z640,(R (R Z4934 u15 15) u124 124),Z7797,Z640⟩,⟨Z1566,(R Z5577 u120 120),Z1566,Z1566⟩,⟨(R u53 Z2728 53),Z6725,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,Z7230,Z3719,Z3719⟩⟩,⟨⟨Z914,(R (R (R Z5051 u15 15) u120 120) u124 124),Z914,Z914⟩,⟨(R u53 Z1881 53),(R (R (R Z5811 u107 107) u120 120) u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u57 Z2929 57),(R Z6873 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z3962 u124 124),Z7399,(R Z3962 u124 124),(R Z3962 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4362 u91 91),Z7531,(R u68 Z169 68)⟩,⟨Z1158,Z5352,Z1158,Z1158⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6154 u110 110),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u112 Z3293 112),Z7041,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u65 Z421 65),Z4628,(R Z7683 u110 110),(R u65 Z421 65)⟩,⟨(R u32 Z1401 32),(R Z5483 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2577,(R Z6490 u64 64),Z2577,Z2577⟩,⟨Z3543,Z7150,Z3543,Z3543⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4960 u15 15) u91 91),(R Z7832 u64 64),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1612 32),(R (R Z5676 u107 107) u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2749 117),Z6752,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3776,Z7259,Z3776,Z3776⟩⟩,⟨⟨(R u4 Z973 4),Z5206,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1938,Z5837,Z1938,Z1938⟩,⟨(R u57 Z2951 57),Z6904,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R (R Z4108 u15 15) u120 120),Z7421,(R (R Z4108 u15 15) u120 120),(R (R Z4108 u15 15) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4222,(R Z7443 u64 64),(R u65 Z22 65)⟩,⟨Z1018,(R Z5249 u107 107),Z1018,Z1018⟩,⟨Z1986,Z5954,Z1986,Z1986⟩,⟨(R u121 Z3036 121),Z6947,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u86 Z264 86),Z4472,(R Z7587 u64 64),(R u86 Z264 86)⟩,⟨(R u86 Z1211 86),(R Z5393 u120 120),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2344 u110 110),Z6262,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3372,(R Z7078 u110 110),Z3372,Z3372⟩⟩,⟨⟨Z517,Z4688,Z7721,Z517⟩,⟨Z1485,Z5524,Z1485,Z1485⟩,⟨Z2660,(R Z6586 u110 110),Z2660,Z2660⟩,⟨Z3617,Z7189,Z3617,Z3617⟩⟩,⟨⟨Z755,(R (R Z4998 u15 15) u120 120),Z755,Z755⟩,⟨Z1735,(R Z5719 u107 107),Z1735,Z1735⟩,⟨(R u53 Z2817 53),Z6796,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3837,(R Z7303 u110 110),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4256 u91 91),Z7466,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1108 86),Z5301,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2021,(R Z6026 u64 64),Z2021,Z2021⟩,⟨(R Z3179 u64 64),Z6989,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z333,(R Z4518 u107 107),Z7633,Z333⟩,⟨Z1305,(R Z5416 u124 124),Z1305,Z1305⟩,⟨(R u112 Z2431 112),(R Z6346 u64 64),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3420,Z7109,Z3420,Z3420⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4726 u124 124),(R Z7758 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z5556 u107 107) u124 124),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2696,(R Z6690 u110 110),Z2696,Z2696⟩,⟨Z3675,Z7209,Z3675,Z3675⟩⟩,⟨⟨(R Z887 u22 22),(R Z5030 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5792 u107 107) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2883 u64 64),(R Z6838 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3878,(R Z7352 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4306,Z7495,(R u4 Z145 4)⟩,⟨(R u86 Z1128 86),(R Z5325 u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z2056 u48 48),Z6102,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3243,(R Z7023 u110 110),Z3243,Z3243⟩⟩,⟨⟨(R u68 Z371 68),(R Z4598 u107 107),Z7661,(R u68 Z371 68)⟩,⟨Z1349,(R Z5453 u91 91),Z1349,Z1349⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6418,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3488,(R Z7127 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z680 78),(R Z4940 u15 15),Z7806,(R u78 Z680 78)⟩,⟨Z1594,(R (R Z5581 u120 120) u124 124),Z1594,Z1594⟩,⟨(R u53 Z2736 53),Z6734,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3737,Z7238,Z3737,Z3737⟩⟩,⟨⟨Z940,(R (R Z5055 u15 15) u124 124),Z940,Z940⟩,⟨(R u117 Z1905 117),(R (R Z5815 u107 107) u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2934 121),Z6886,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z4064 u15 15) u91 91),Z7404,(R (R Z4064 u15 15) u91 91),(R (R Z4064 u15 15) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4376,(R Z7545 u64 64),(R u1 Z180 1)⟩,⟨Z1165,(R Z5359 u120 120),Z1165,Z1165⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6170,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3321,Z7046,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),(R Z4637 u124 124),Z7688,(R u65 Z428 65)⟩,⟨(R u32 Z1413 32),(R Z5487 u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2598,Z6498,Z2598,Z2598⟩,⟨Z3566,(R Z7159 u110 110),Z3566,Z3566⟩⟩,⟨⟨Z733,(R (R Z4965 u15 15) u91 91),Z7840,Z733⟩,⟨(R u32 Z1620 32),Z5681,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2754 53),(R Z6763 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3786,Z7272,Z3786,Z3786⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5213 u91 91) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1947,(R (R Z5857 u120 120) u124 124),Z1947,Z1947⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6911,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R Z4113 u15 15),Z7425,(R Z4113 u15 15),(R Z4113 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4120 u15 15),Z7431,(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R (R Z5219 u91 91) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1963,Z5862,Z1963,Z1963⟩,⟨Z2999,Z6932,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z213 65),Z4402,(R Z7562 u110 110),(R u65 Z213 65)⟩,⟨Z1177,Z5368,Z1177,Z1177⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,⟨Z3333,Z7057,Z3333,Z3333⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4646,Z7703,(R (R Z462 u14 14) u42 42)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5498 u91 91),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨Z2608,Z6526,Z2608,Z2608⟩,⟨Z3579,(R (R Z7169 u64 64) u110 110),Z3579,Z3579⟩⟩,⟨⟨Z743,(R Z4973 u15 15),(R Z7852 u64 64),Z743⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5695 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u117 Z2784 117),Z6781,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3801,(R Z7282 u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4236,Z7450,(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5266,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2001,Z5974,Z2001,Z2001⟩,⟨(R (R Z3078 u44 44) u64 64),Z6968,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R Z302 u15 15),Z4493,Z7599,(R Z302 u15 15)⟩,⟨(R u57 Z1248 57),(R Z5404 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6290 u64 64),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3380,Z7084,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z548 4),(R Z4698 u124 124),Z7730,(R u4 Z548 4)⟩,⟨Z1499,Z5530,Z1499,Z1499⟩,⟨Z2667,Z6622,Z2667,Z2667⟩,⟨Z3637,Z7194,Z3637,Z3637⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5006 u15 15),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u106 Z1746 106),Z5730,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2822 53),Z6816,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3859,Z7326,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4282,Z7472,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1117 86),(R (R Z5307 u120 120) u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2027,Z6046,Z2027,Z2027⟩,⟨(R Z3205 u110 110),(R Z7000 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u4 Z341 4),Z4533,Z7640,(R u4 Z341 4)⟩,⟨Z1322,(R Z5423 u91 91),Z1322,Z1322⟩,⟨Z2442,Z6374,Z2442,Z2442⟩,⟨Z3428,Z7115,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z631 78),(R Z4925 u15 15),(R Z7778 u110 110),(R u78 Z631 78)⟩,⟨(R u32 Z1554 32),(R Z5563 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z6706 u64 64),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨Z3690,Z7219,Z3690,Z3690⟩⟩,⟨⟨Z894,(R Z5042 u15 15),Z894,Z894⟩,⟨(R u4 Z1828 4),(R (R Z5804 u107 107) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2917 57),Z6857,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3883,Z7371,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4322 u91 91),Z7514,(R u4 Z156 4)⟩,⟨Z1137,Z5332,Z1137,Z1137⟩,⟨Z2083,Z6122,Z2083,Z2083⟩,⟨Z3256,(R (R Z7033 u64 64) u110 110),Z3256,Z3256⟩⟩,⟨⟨Z384,(R (R Z4610 u107 107) u124 124),Z7667,Z384⟩,⟨Z1364,(R Z5463 u91 91),Z1364,Z1364⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6442,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3498,Z7138,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4949 u15 15) u124 124),(R Z7819 u110 110),(R u78 Z689 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5586,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2741 117),Z6742,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3743,Z7245,Z3743,Z3743⟩⟩,⟨⟨Z956,Z5197,Z956,Z956⟩,⟨(R u117 Z1914 117),Z5830,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2943 121),Z6895,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4089 u15 15),(R Z7410 u64 64),(R Z4089 u15 15),(R Z4089 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4196 u91 91),Z7435,(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R Z5226 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u110 110),(R Z5866 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3003 57),Z6936,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z225,(R Z4412 u124 124),Z7567,Z225⟩,⟨Z1181,(R Z5385 u107 107),Z1181,Z1181⟩,⟨Z2316,Z6222,Z2316,Z2316⟩,⟨Z3341,Z7070,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z472 78),Z4676,Z7709,(R u78 Z472 78)⟩,⟨Z1469,(R (R Z5504 u91 91) u120 120),Z1469,Z1469⟩,⟨Z2623,Z6538,Z2623,Z2623⟩,⟨Z3594,Z7173,Z3594,Z3594⟩⟩,⟨⟨Z748,(R Z4977 u15 15),Z748,Z748⟩,⟨(R u65 Z1689 65),Z5700,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6785,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3826,Z7290,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4244 u124 124),Z7455,(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z5283 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2009,Z5990,Z2009,Z2009⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6974,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z322,(R Z4502 u124 124),Z7612,Z322⟩,⟨(R u121 Z1279 121),(R Z5408 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2412,Z6310,Z2412,Z2412⟩,⟨Z3386,Z7095,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z560 4),(R Z4714 u120 120),Z7739,(R u4 Z560 4)⟩,⟨Z1507,(R Z5538 u120 120),Z1507,Z1507⟩,⟨Z2673,Z6642,Z2673,Z2673⟩,⟨Z3644,Z7199,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z5010 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z5746,Z1782,Z1782⟩,⟨(R u117 Z2846 117),Z6823,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3866,Z7337,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4293,Z7477,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1121 86),(R Z5313 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2033,Z6070,Z2033,Z2033⟩,⟨Z3211,Z7013,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z351 4),(R Z4544 u124 124),Z7646,(R u4 Z351 4)⟩,⟨Z1336,(R (R Z5428 u91 91) u124 124),Z1336,Z1336⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6390,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3445,Z7119,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z635 78),(R Z4931 u15 15),(R (R Z7793 u64 64) u110 110),(R u78 Z635 78)⟩,⟨(R u32 Z1560 32),(R Z5573 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u53 Z2724 53),Z6716,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,Z7224,Z3696,Z3696⟩⟩,⟨⟨(R u86 Z901 86),(R Z5046 u15 15),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1871,(R (R Z5808 u107 107) u124 124),Z1871,Z1871⟩,⟨(R u57 Z2922 57),(R Z6868 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R Z3914 u91 91),(R Z7387 u64 64),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4354 u91 91) u120 120),Z7523,(R u68 Z162 68)⟩,⟨Z1153,(R Z5337 u124 124),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6138,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3260,Z7038,Z3260,Z3260⟩⟩,⟨⟨(R u1 Z398 1),(R Z4618 u107 107),Z7676,(R u1 Z398 1)⟩,⟨Z1398,(R (R (R Z5478 u91 91) u107 107) u124 124),Z1398,Z1398⟩,⟨Z2560,(R Z6478 u110 110),Z2560,Z2560⟩,⟨Z3505,Z7145,Z3505,Z3505⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4955 u15 15) u91 91),(R Z7827 u110 110),(R u78 Z699 78)⟩,⟨(R u32 Z1608 32),Z5661,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u117 Z2745 117),Z6749,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3753,Z7251,Z3753,Z3753⟩⟩,⟨⟨(R Z968 u91 91),Z5203,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1926,(R Z5834 u120 120),Z1926,Z1926⟩,⟨(R u57 Z2947 57),(R Z6900 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4101 u15 15),Z7416,(R Z4101 u15 15),(R Z4101 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4212,(R Z7440 u110 110),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z5232 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,(R (R Z5870 u120 120) u124 124),Z1977,Z1977⟩,⟨(R u57 Z3013 57),Z6943,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4419,Z7579,(R (R Z254 u14 14) u22 22)⟩,⟨(R u32 Z1202 32),(R Z5389 u107 107),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2321,Z6242,Z2321,Z2321⟩,⟨Z3355,Z7074,Z3355,Z3355⟩⟩,⟨⟨Z503,(R Z4681 u124 124),Z7716,Z503⟩,⟨Z1473,(R Z5508 u91 91),Z1473,Z1473⟩,⟨Z2649,Z6562,Z2649,Z2649⟩,⟨Z3614,Z7182,Z3614,Z3614⟩⟩,⟨⟨Z752,(R Z4994 u15 15),Z752,Z752⟩,⟨Z1706,(R Z5705 u124 124),Z1706,Z1706⟩,⟨(R u53 Z2808 53),Z6790,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3830,Z7297,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z35,Z4250,Z7462,Z35⟩,⟨(R u86 Z1104 86),Z5298,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2014,Z6006,Z2014,Z2014⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6982,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z329,Z4508,(R Z7627 u110 110),Z329⟩,⟨Z1299,(R Z5413 u120 120),Z1299,Z1299⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6334 u110 110),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3415,Z7105,Z3415,Z3415⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4721 u124 124),Z7748,(R (R Z620 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5551 u107 107),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2683,Z6662,Z2683,Z2683⟩,⟨Z3651,Z7204,Z3651,Z3651⟩⟩,⟨⟨Z859,(R (R (R Z5025 u15 15) u107 107) u120 120),Z859,Z859⟩,⟨Z1803,(R Z5750 u124 124),Z1803,Z1803⟩,⟨Z2878,Z6831,Z2878,Z2878⟩,⟨Z3875,Z7345,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4302 u124 124),Z7486,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1125 86),(R Z5321 u91 91),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2046,Z6094,Z2046,Z2046⟩,⟨(R Z3235 u64 64),Z7019,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4552,Z7654,(R u68 Z365 68)⟩,⟨Z1340,(R (R Z5450 u91 91) u120 120),Z1340,Z1340⟩,⟨(R u112 Z2490 112),Z6406,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3471,(R Z7124 u110 110),Z3471,Z3471⟩⟩,⟨⟨Z641,(R Z4935 u15 15),Z7800,Z641⟩,⟨Z1568,(R Z5578 u124 124),Z1568,Z1568⟩,⟨(R u53 Z2729 53),Z6728,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3721,Z7232,Z3721,Z3721⟩⟩,⟨⟨Z917,(R (R Z5052 u15 15) u120 120),Z917,Z917⟩,⟨(R u53 Z1885 53),(R (R Z5812 u107 107) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2930 121),(R (R Z6880 u64 64) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4056 u15 15),Z7400,(R Z4056 u15 15),(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R Z4364 u91 91),Z7533,(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨Z1160,(R Z5354 u107 107),Z1160,Z1160⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6158,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7042,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4629,(R (R Z7684 u64 64) u110 110),(R u65 Z422 65)⟩,⟨Z1404,(R (R Z5484 u91 91) u120 120),Z1404,Z1404⟩,⟨Z2581,(R Z6491 u64 64),Z2581,Z2581⟩,⟨Z3548,Z7152,Z3548,Z3548⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z4962 u15 15) u91 91) u120 120),(R Z7837 u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1614 32),(R (R Z5677 u107 107) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2751 117),Z6753,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3778,(R Z7261 u110 110),Z3778,Z3778⟩⟩,⟨⟨(R u4 Z976 4),Z5207,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1939,(R Z5854 u124 124),Z1939,Z1939⟩,⟨(R u57 Z2953 57),Z6905,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R (R Z4109 u15 15) u124 124),(R Z7422 u64 64),(R (R Z4109 u15 15) u124 124),(R (R Z4109 u15 15) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,Z7444,(R u65 Z23 65)⟩,⟨Z1023,Z5256,Z1023,Z1023⟩,⟨Z1990,Z5958,Z1990,Z1990⟩,⟨(R (R Z3073 u44 44) u64 64),Z6953,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4478 u107 107),Z7589,(R u86 (R u78 Z268 78) 86)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5394 u124 124),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2345 u110 110),Z6266,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3373,Z7079,Z3373,Z3373⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4690,(R Z7722 u64 64),(R (R Z540 u76 76) u91 91)⟩,⟨Z1487,Z5526,Z1487,Z1487⟩,⟨Z2661,Z6602,Z2661,Z2661⟩,⟨Z3619,Z7190,Z3619,Z3619⟩⟩,⟨⟨Z756,(R (R Z4999 u15 15) u124 124),Z756,Z756⟩,⟨(R Z1736 u42 42),(R (R Z5721 u107 107) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2818 53),Z6798,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3839,Z7304,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4260,(R Z7467 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1110 86),Z5302,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2022,Z6030,Z2022,Z2022⟩,⟨(R Z3180 u64 64),Z6990,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z334,(R Z4520 u107 107),Z7634,Z334⟩,⟨Z1309,Z5417,Z1309,Z1309⟩,⟨(R u112 Z2435 112),Z6350,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3422,Z7110,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z626 78),(R Z4728 u124 124),(R Z7763 u110 110),(R u78 Z626 78)⟩,⟨(R u86 Z1544 86),(R Z5557 u107 107),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z6694 u110 110),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨Z3682,(R Z7211 u110 110),Z3682,Z3682⟩⟩,⟨⟨Z888,(R (R Z5032 u15 15) u120 120),Z888,Z888⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5794 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2884 u64 64),Z6842,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3879,Z7354,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4307,Z7501,(R u4 Z152 4)⟩,⟨Z1129,(R Z5326 u91 91),Z1129,Z1129⟩,⟨(R u112 Z2058 112),Z6106,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3244,Z7024,Z3244,Z3244⟩⟩,⟨⟨(R u68 Z372 68),(R Z4600 u107 107),(R Z7663 u110 110),(R u68 Z372 68)⟩,⟨Z1353,(R Z5456 u91 91),Z1353,Z1353⟩,⟨(R u112 Z2500 112),Z6422,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3489,Z7129,Z3489,Z3489⟩⟩,⟨⟨(R u78 Z681 78),(R Z4941 u15 15),(R Z7807 u64 64),(R u78 Z681 78)⟩,⟨Z1595,(R Z5582 u120 120),Z1595,Z1595⟩,⟨(R u117 Z2737 117),Z6736,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3738,Z7240,Z3738,Z3738⟩⟩,⟨⟨Z941,(R Z5056 u15 15),Z941,Z941⟩,⟨(R u117 Z1907 117),(R Z5816 u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2936 121),Z6889,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4066 u15 15),Z7405,(R Z4066 u15 15),(R Z4066 u15 15)⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4380,Z7546,(R u1 Z186 1)⟩,⟨Z1169,(R Z5360 u124 124),Z1169,Z1169⟩,⟨(R (R u106 Z2187 106) u110 110),Z6174,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3323,Z7047,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R Z4638 u124 124),Z7691,(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z5494 u91 91),(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R (R Z1441 u76 76) u91 91) u96 96)⟩,⟨Z2600,Z6506,Z2600,Z2600⟩,⟨Z3570,Z7160,Z3570,Z3570⟩⟩,⟨⟨Z736,(R Z4967 u15 15),(R Z7841 u64 64),Z736⟩,⟨(R u32 Z1623 32),(R Z5683 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2755 53),Z6764,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3787,Z7275,Z3787,Z3787⟩⟩,⟨⟨(R u4 Z984 4),(R Z5214 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1949,(R Z5858 u120 120),Z1949,Z1949⟩,⟨(R u121 Z2979 121),(R Z6913 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨(R Z4114 u15 15),Z7426,(R Z4114 u15 15),(R Z4114 u15 15)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31220 ok31220)
