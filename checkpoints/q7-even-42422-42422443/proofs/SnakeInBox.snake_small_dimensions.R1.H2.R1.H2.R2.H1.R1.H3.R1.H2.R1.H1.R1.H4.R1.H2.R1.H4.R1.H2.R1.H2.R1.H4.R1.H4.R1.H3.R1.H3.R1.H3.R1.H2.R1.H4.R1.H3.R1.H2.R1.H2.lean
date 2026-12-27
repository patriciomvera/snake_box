import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s22463 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1144026463994478597) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 9372062982216054931510) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523155985) (lf 7010483405318030360596) (lf 44535523155985) (lf 44535523155985)) (lf 16712130791)) (node (node (lf 81000834017446539126980612) (lf 1144009971319816220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 9298140910026889052236) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388745191374922) (lf 8117423161029972967450) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3260681)) (node (node (lf 14429905047) (lf 8043564137036567134252) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198956) (lf 9372062999808240975958) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510288929) (lf 8117540266714912718896) (lf 6510288929) (lf 6510288929)) (lf 3244369)) (node (node (lf 2214830105) (lf 963865983540953134) (lf 2214830105) (lf 2214830105)) (node (lf 5436416071) (lf 7969687071156861091852) (lf 5436416071) (lf 5436416071)) (lf 7449927759) (lf 3506559))) (node (node (node (lf 106501) (lf 1035945568885194757) (lf 106501) (lf 106501)) (node (lf 846773498580123812) (lf 1008908577555513402) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698602707) (lf 8117396136133673811988) (lf 14698602707) (lf 14698602707)) (lf 136905775456441)) (node (node (lf 1140973581) (lf 1116994970222805020) (lf 1140973581) (lf 1140973581)) (node (lf 466985) (lf 8265105228598277226574) (lf 466985) (lf 466985)) (node (lf 51133398294605) (lf 7010555469509138186272) (lf 51133398294605) (lf 51133398294605)) (lf 3375389)) (node (node (lf 14563877013) (lf 7896134299634698403884) (lf 14563877013) (lf 14563877013)) (node (lf 12819325103) (lf 9372063005305799114848) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 8560280146579838173246) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 11611185315) (lf 9150593962542034059310) (lf 11611185315) (lf 11611185315)) (node (lf 15638077641) (lf 8117360102938608271372) (lf 15638077641) (lf 15638077641)) (lf 15638077617) (lf 5637373957))) (node (node (node (lf 79791760605869320014184452) (lf 1135030260460388448) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 8486511182484352008250) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426915254295) (lf 6936696430122569564182) (lf 65426915254295) (lf 65426915254295)) (lf 2056411)) (node (node (lf 11879587985) (lf 1135020364117164060) (lf 11879587985) (lf 11879587985)) (node (lf 103916399648939) (lf 9372081009808703979598) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977997) (lf 8117423164328507850784) (lf 123709890977997) (lf 123709890977997)) (lf 3457327)) (node (node (lf 15944730714125) (lf 9150566939844758159404) (lf 15944730714125) (lf 15944730714125)) (node (lf 499769) (lf 846777893270290488) (lf 499769) (lf 499769)) (lf 16712016103) (lf 3309929)) (node (node (lf 8486322024707295297670) (lf 7600977392753112088630) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 5903633721598635327502) (lf 1679437) (lf 1679437)) (lf 2023669) (lf 1035922479140667397))) (node (node (node (lf 1812045835) (lf 837764092583575580) (lf 1812045835) (lf 1812045835)) (node (lf 450611) (lf 9371873843126332932172) (lf 450611) (lf 450611)) (node (lf 48934106603545) (lf 7231844337501482516506) (lf 48934106603545) (lf 48934106603545)) (lf 1040509)) (node (node (lf 5704425491) (lf 1035947767908483100) (lf 5704425491) (lf 5704425491)) (node (lf 68723570860077) (lf 1135033558256894036) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843407) (lf 7010591501604692099110) (lf 1843407) (lf 1843407)) (lf 3473723)) (node (node (lf 85837127663781805736280084) (lf 837765193840148526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 6789068428839538032652) (lf 1613893) (lf 1613893)) (lf 1007727) (lf 3506553)) (node (node (lf 15637815465) (lf 1135007169977679926) (lf 15637815465) (lf 15637815465)) (node (lf 990906280989769868) (lf 6789077440436839301140) (lf 990906280989769868) (lf 990906280989769868)) (lf 958549) (lf 918836583665713157)))) (node (node (node (node (lf 1138821) (lf 1135020364117164037) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 8486421110491804434490) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101206735) (lf 7969714097152671875092) (lf 15101206735) (lf 15101206735)) (lf 17114783959)) (node (node (lf 918813498284261508) (lf 981884780365135900) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104703966975552176150) (lf 9371954907919625748556) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12765696388194831515674) (lf 6125057710773940551712) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195149)) (node (node (lf 2214797335) (lf 819749695819005996) (lf 2214797335) (lf 2214797335)) (node (lf 4228341807) (lf 9298167939321234718810) (lf 4228341807) (lf 4228341807)) (node (lf 15101305041) (lf 8117414170323392626744) (lf 15101305041) (lf 15101305041)) (lf 3424597)) (node (node (lf 15100813465) (lf 1135002771931168814) (lf 15100813465) (lf 15100813465)) (node (lf 7047028805) (lf 6789122472035066576908) (lf 7047028805) (lf 7047028805)) (lf 7449731119) (lf 112159246352389))) (node (node (node (lf 1155205) (lf 1008926172358901850) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 1144016568389894202) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 8117414150532183326740) (lf 14698569875) (lf 14698569875)) (lf 136904835801273)) (node (node (lf 2214731789) (lf 112155823800348) (lf 2214731789) (lf 2214731789)) (node (lf 101717040758936) (lf 8265123242996786741326) (lf 101717040758936) (lf 101717040758936)) (node (lf 51133398229021) (lf 7010591498306157215776) (lf 51133398229021) (lf 51133398229021)) (lf 3522845)) (node (node (lf 7969822190145161576596) (lf 9298086849239174463532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 140200551833775) (lf 9372081023002843512934) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563297027211302) (lf 8117540278809540624454) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490139)) (node (node (lf 56628540153895) (lf 9371981913024715604014) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107537483) (lf 7010609501709550452748) (lf 6107537483) (lf 6107537483)) (lf 15973613744) (lf 123154362794012))) (node (node (node (lf 1646727) (lf 1135033558256893957) (lf 1646727) (lf 1646727)) (node (lf 8781505959783715651726) (lf 9150620990736868098106) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384979) (lf 7969786155846221561878) (lf 14564384979) (lf 14564384979)) (lf 139104664395965)) (node (node (lf 1543675923) (lf 123151745450012) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 1117010363385823316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520908) (lf 8117450185926272122912) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3391797)) (node (node (lf 51129237069837) (lf 9298167914032467279916) (lf 51129237069837) (lf 51129237069837)) (node (lf 466993) (lf 990893081346408504) (lf 466993) (lf 466993)) (lf 2040041) (lf 3285391)) (node (node (lf 3288670245) (lf 9298077847537477845046) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939107644646129676) (lf 6493974567954688507918) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2056439) (lf 837765197262700590))) (node (node (node (lf 11476770955) (lf 1135001672419213340) (lf 11476770955) (lf 11476770955)) (node (lf 12282388643) (lf 1035940071327039564) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297449857048) (lf 8117288053041151606810) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 1024121)) (node (node (lf 83418980732527781374738436) (lf 1035951066443415580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1024061) (lf 8265123247394833252438) (lf 1024061) (lf 1024061)) (node (lf 17114554575) (lf 6936804530807277813808) (lf 17114554575) (lf 17114554575)) (lf 3473729)) (node (node (lf 1319067) (lf 9150422825756193669166) (lf 1319067) (lf 1319067)) (node (lf 918844288368394372) (lf 7674512144379207122956) (lf 918844288368394372) (lf 918844288368394372)) (lf 811051) (lf 3375485)) (node (node (lf 3959791659) (lf 9150548930943806783542) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551622) (lf 6493947549655459119124) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2023543) (lf 963872583899070522)))) (node (node (node (node (lf 1597575) (lf 123154362794068) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 7896134307331279798330) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027432081) (lf 8117306064141126238228) (lf 14027432081) (lf 14027432081)) (lf 16577650871)) (node (node (lf 1171471) (lf 1144014369366392860) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 9372081008709192351820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569883) (lf 6494001599448057430048) (lf 14698569883) (lf 14698569883)) (lf 3244303)) (node (node (lf 5972893717) (lf 9297978762848117375020) (lf 5972893717) (lf 5972893717)) (node (lf 8523341871) (lf 9371981937213971415130) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961617) (lf 7969885253729721565240) (lf 123709890961617) (lf 123709890961617)) (lf 3359063)) (node (node (lf 11208532131) (lf 9150548926545760272430) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 7305631306099873546252) (lf 13490512069) (lf 13490512069)) (lf 1958063) (lf 138547525812229))) (node (node (node (lf 122887) (lf 1135026961925505114) (lf 122887) (lf 122887)) (node (lf 91277957943850287122169894) (lf 9150548933142830039098) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632900) (lf 8117423157731438084116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1121531562716496056)) (node (node (lf 5436088337) (lf 1117004865827602460) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 8486511193479468286030) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 8117396142730743578656) (lf 53332555767837) (lf 53332555767837)) (lf 3260711)) (node (node (lf 12550627475) (lf 1008900880974118956) (lf 12550627475) (lf 12550627475)) (node (lf 516157) (lf 828743701940862996) (lf 516157) (lf 516157)) (lf 1108016365787996326) (lf 3408225)) (node (node (lf 100617059360931) (lf 837769591886659638) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698520779) (lf 7305766414088694906892) (lf 14698520779) (lf 14698520779)) (lf 958515) (lf 136348502523932))) (node (node (node (lf 1253521) (lf 1135043453861691397) (lf 1253521) (lf 1253521)) (node (lf 3288719405) (lf 9372062984415078187066) (lf 3288719405) (lf 3288719405)) (node (lf 14430134471) (lf 8117423158830949711894) (lf 14430134471) (lf 14430134471)) (lf 1139548161054572732)) (node (node (lf 10403094675) (lf 139646433132572) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1035947767908483156) (lf 1548349) (lf 1548349)) (node (lf 138553297944780) (lf 7969930276531855818784) (lf 138553297944780) (lf 138553297944780)) (lf 3522869)) (node (node (lf 51129505521685) (lf 9372062976718496792620) (lf 51129505521685) (lf 51129505521685)) (node (lf 4765294659) (lf 5903597691702104670220) (lf 4765294659) (lf 4765294659)) (lf 16712016073) (lf 3424627)) (node (node (lf 11342766245) (lf 9150512902146787754038) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 8117288046444081840142) (lf 114912724082829) (lf 114912724082829)) (lf 1728691) (lf 1135002771930857479))) (node (node (node (lf 13624270987) (lf 918829986595848220) (lf 13624270987) (lf 13624270987)) (node (lf 4094107669) (lf 8043744298613848326220) (lf 4094107669) (lf 4094107669)) (node (lf 136904298930377) (lf 8117360110635189665818) (lf 136904298930377) (lf 136904298930377)) (lf 3162371)) (node (node (lf 10201768068) (lf 1117019159478976540) (lf 10201768068) (lf 10201768068)) (node (lf 4094009373) (lf 9371927891819419615318) (lf 4094009373) (lf 4094009373)) (node (lf 2089175) (lf 7010609521500759752752) (lf 2089175) (lf 2089175)) (lf 3375437)) (node (node (lf 10403111055) (lf 8043699246124900122670) (lf 10403111055) (lf 10403111055)) (node (lf 56630687948871) (lf 5903633720499123699724) (lf 56630687948871) (lf 56630687948871)) (lf 1958091) (lf 3473789)) (node (node (lf 12550774955) (lf 9150566945342316298294) (lf 12550774955) (lf 12550774955)) (node (lf 14027448523) (lf 7674539170375017906196) (lf 14027448523) (lf 14027448523)) (lf 8121147447) (lf 1116994970222804997)))) (node (node (node (node (lf 1335443) (lf 138546787287045) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 9298086856935755857978) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 7674638249566820237332) (lf 5839167571) (lf 5839167571)) (lf 8121032793)) (node (node (lf 11745239183) (lf 963872580610506780) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 1117005965339295822) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 7969741125347505913888) (lf 53332555817045) (lf 53332555817045)) (lf 3211543)) (node (node (lf 12416393367) (lf 918828887621337132) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672815) (lf 9150621011627589025888) (lf 69823216672815) (lf 69823216672815)) (node (lf 15637979301) (lf 8117459208518689669180) (lf 15637979301) (lf 15637979301)) (lf 3178841)) (node (node (lf 12013854883) (lf 9150566940944269787182) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 8560009903114404757516) (lf 14027399365) (lf 14027399365)) (lf 16040714415) (lf 100064618266652))) (node (node (node (lf 1171591) (lf 1117015860944044037) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 8486484160886587736122) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726246480931749908) (lf 8117540251321749930004) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007707)) (node (node (lf 14026940559) (lf 981897974504865820) (lf 14026940559) (lf 14026940559)) (node (lf 94905178115550791936065562) (lf 9298194954321929224270) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718556749) (lf 7674692299359418548256) (lf 68725718556749) (lf 68725718556749)) (lf 3506477)) (node (node (lf 18143888236565) (lf 9150548925446248644652) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228259873) (lf 828747000475746330) (lf 4228259873) (lf 4228259873)) (lf 1908841) (lf 3408231)) (node (node (lf 6715398561535624495238) (lf 8486340043499488362550) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893197963) (lf 8560280119092047478796) (lf 13893197963) (lf 13893197963)) (lf 811091) (lf 819749693805658117))) (node (node (node (lf 1646745) (lf 1144050653720461432) (lf 1646745) (lf 1646745)) (node (lf 11879686313) (lf 8043708269816829296716) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 6493974574551758274586) (lf 1777753) (lf 1777753)) (lf 17114718399)) (node (node (lf 12013756563) (lf 1117010363385823260) (lf 12013756563) (lf 12013756563)) (node (lf 8389107771) (lf 1035951066443415636) (lf 8389107771) (lf 8389107771)) (node (lf 17114603739) (lf 8117360116132747804708) (lf 17114603739) (lf 17114603739)) (lf 3522871)) (node (node (lf 33537050976269) (lf 8264961095818015064110) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 5682263784414951669772) (lf 13624729795) (lf 13624729795)) (lf 1007725) (lf 3375481)) (node (node (lf 11879653541) (lf 981884780365381686) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301325) (lf 8117414147233648443406) (lf 121510062301325) (lf 121510062301325)) (lf 8121131093) (lf 918834384642424837))) (node (node (node (lf 1155085) (lf 1008901980485435420) (lf 1155085) (lf 1155085)) (node (lf 11363716797751540088852) (lf 9371909871923351961676) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1117015867454570648) (lf 7010609509406131847194) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3383707)) (node (node (lf 12282175639) (lf 1144050653250650140) (lf 12282175639) (lf 12282175639)) (node (lf 139100906021037) (lf 9371954913417183887446) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321753) (lf 7969876242132420296752) (lf 6510321753) (lf 6510321753)) (lf 3539277)) (node (node (lf 1237135) (lf 8265069182209072152622) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 6789095450437302304780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389501005) (lf 3383707)) (node (node (lf 11745452171) (lf 9298167919530025418806) (lf 11745452171) (lf 11745452171)) (node (lf 13893198023) (lf 6125039689778361270292) (lf 13893198023) (lf 13893198023)) (lf 7986798679) (lf 112155823800325))))) (node (node (node (node (node (lf 286731) (lf 1144026464598868044) (lf 286731) (lf 286731)) (node (lf 59926403915789) (lf 9372080996614564446262) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632368042000) (lf 7231844334202947633172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16712130775)) (node (node (lf 112711552835723) (lf 837769590141796380) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638307581975) (lf 9371927886321861476428) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388745191374874) (lf 7969930273233320935450) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3293449)) (node (node (lf 7896026202252887867526) (lf 9150368781461153497132) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16912982188) (lf 9372081014206750490710) (lf 16912982188) (lf 16912982188)) (node (lf 6510223393) (lf 8560280138883256778800) (lf 6510223393) (lf 6510223393)) (lf 3293521)) (node (node (lf 2214830097) (lf 981880382318870574) (lf 2214830097) (lf 2214830097)) (node (lf 7047028807) (lf 8117261023746805940236) (lf 7047028807) (lf 7047028807)) (lf 7449927727) (lf 3539327))) (node (node (node (lf 172037) (lf 1135024762163740677) (lf 172037) (lf 172037)) (node (lf 792728653582860428) (lf 1035930175722389562) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134467) (lf 7010609506107596963860) (lf 14430134467) (lf 14430134467)) (lf 136905641238745)) (node (node (lf 2214731791) (lf 1135009369000722460) (lf 2214731791) (lf 2214731791)) (node (lf 991289) (lf 9150548944137946316878) (lf 991289) (lf 991289)) (node (lf 68725718605909) (lf 7674638256163890004000) (lf 68725718605909) (lf 68725718605909)) (lf 3440925)) (node (node (lf 12416458905) (lf 8043708252224643252268) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866543) (lf 9372081019704308629600) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 8117459212916736180292) (lf 57731273252903) (lf 57731273252903)) (lf 3391835)) (node (node (lf 11611218085) (lf 9298167915131978907694) (lf 11611218085) (lf 11611218085)) (node (lf 15638143177) (lf 7010591487311040937996) (lf 15638143177) (lf 15638143177)) (lf 15973810384) (lf 117656804573212))) (node (node (node (lf 1187975) (lf 1144037459580928096) (lf 1187975) (lf 1187975)) (node (lf 7010555477762724118670) (lf 9150593969139103825978) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419557713788998) (lf 7674566193072293806102) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056379)) (node (node (lf 14027071633) (lf 1144027563506122780) (lf 14027071633) (lf 14027071633)) (node (lf 103916399648923) (lf 981902372551442516) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 7305793446681575456800) (lf 139103322218715) (lf 139103322218715)) (lf 3522863)) (node (node (lf 33537051025429) (lf 9298140892434703007788) (lf 33537051025429) (lf 33537051025429)) (node (lf 499761) (lf 972878681226281016) (lf 499761) (lf 499761)) (lf 16712016103) (lf 3359083)) (node (node (lf 2751782949) (lf 918834385179476022) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947140) (lf 6124994650483552600078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056437) (lf 1116987273641295877))) (node (node (node (lf 1812062219) (lf 981879282806915100) (lf 1812062219) (lf 1812062219)) (node (lf 483379) (lf 963882476215369804) (lf 483379) (lf 483379)) (node (lf 66526963769431) (lf 7305631313796454940698) (lf 66526963769431) (lf 66526963769431)) (lf 8523817057)) (node (node (lf 1946361877) (lf 1117012562409111580) (lf 1946361877) (lf 1946361877)) (node (lf 68723570860061) (lf 1144040757645852756) (lf 68723570860061) (lf 68723570860061)) (node (lf 2089185) (lf 8117414160427787976742) (lf 2089185) (lf 2089185)) (lf 3506491)) (node (node (lf 85837127663781805736280076) (lf 7896044228741662457902) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926090784102505085681668) (lf 6936642381429482881036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 909387) (lf 3539321)) (node (node (lf 15637881001) (lf 1144014369366638646) (lf 15637881001) (lf 15637881001)) (node (lf 990904631520952460) (lf 7969669061156398088212) (lf 990904631520952460) (lf 990904631520952460)) (lf 16980582645) (lf 927843786880041018)))) (node (node (node (node (lf 1204357) (lf 1144027564110495822) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 9150503897146556252218) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448465) (lf 8117288049742616723476) (lf 14027448465) (lf 14027448465)) (lf 17114783927)) (node (node (lf 7527046280383705464964) (lf 1008906378532012060) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015777091763) (lf 9298194953222417596492) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853203) (lf 6493992592248802672672) (lf 14832853203) (lf 14832853203)) (lf 3260685)) (node (node (lf 5972893719) (lf 8043600165833586163756) (lf 5972893719) (lf 5972893719)) (node (lf 8523341883) (lf 9371954915616207143002) (lf 8523341883) (lf 8523341883)) (node (lf 15101304993) (lf 7305766438277950718008) (lf 15101304993) (lf 15101304993)) (lf 3473749)) (node (node (lf 15100813457) (lf 1144009971320127534) (lf 15100813457) (lf 15100813457)) (node (lf 5973352521) (lf 6936696424625011425292) (lf 5973352521) (lf 5973352521)) (lf 1958119) (lf 9060384773))) (node (node (node (lf 1220741) (lf 1035947767908483077) (lf 1220741) (lf 1220741)) (node (lf 34637904994319) (lf 8043744288718243676218) (lf 34637904994319) (lf 34637904994319)) (node (lf 981902380672499858) (lf 7305766418486741418004) (lf 981902380672499858) (lf 981902380672499858)) (lf 1121531563521933528)) (node (node (lf 3288473613) (lf 981896874993221660) (lf 3288473613) (lf 3288473613)) (node (lf 136351858475176) (lf 9150566958536455831630) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605853) (lf 7305739403486046912544) (lf 68725718605853) (lf 68725718605853)) (lf 3178785)) (node (node (lf 1269787) (lf 9371873825534146887724) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 9372081032898448162936) (lf 17114325175) (lf 17114325175)) (node (lf 128108608413863) (lf 8560280150977884684358) (lf 128108608413863) (lf 128108608413863)) (lf 3539291)) (node (node (lf 56628540203047) (lf 9298276001523035996206) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107553867) (lf 7674692288364302270476) (lf 6107553867) (lf 6107553867)) (lf 15570960560) (lf 126450682527749))) (node (node (node (lf 1187973) (lf 1135033558995271782) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715618958) (lf 9298194943326812946490) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564384967) (lf 8117360108436166410262) (lf 14564384967) (lf 14564384967)) (lf 139105000128732)) (node (node (lf 1812111379) (lf 126450682986524) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 1135024762163740756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123160135155916) (lf 7674737335355692335136) (lf 123160135155916) (lf 123160135155916)) (lf 3424565)) (node (node (lf 51131384569883) (lf 9371954890327439704108) (lf 51131384569883) (lf 51131384569883)) (node (lf 466977) (lf 1044936275599843384) (lf 466977) (lf 466977)) (lf 1908937) (lf 3482023)) (node (node (lf 7046766629) (lf 9371864823832450269238) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114897932) (lf 6789122473134578204686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2023635) (lf 1008901983103090734))) (node (node (node (lf 13624254603) (lf 1144008871808172060) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1117004865827668044) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 6789194537325686030362) (lf 136904298930391) (lf 136904298930391)) (lf 1024097)) (node (node (lf 83572884127876) (lf 1117015860944044060) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094009373) (lf 8486484176279750525014) (lf 4094009373) (lf 4094009373)) (node (lf 1794255) (lf 7010591507102250238000) (lf 1794255) (lf 1794255)) (lf 3522881)) (node (node (lf 1319063) (lf 9297996778346138517550) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 7969660049559096819724) (lf 1630279) (lf 1630279)) (lf 614443) (lf 3391869)) (node (node (lf 3959808043) (lf 9298122883533751631926) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551566) (lf 6789095454835348815892) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8523817079) (lf 981886979388424197)))) (node (node (node (node (lf 1204363) (lf 126450682986501) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 8265069188806141919290) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206729) (lf 6789149498030877360148) (lf 15101206729) (lf 15101206729)) (lf 2039929)) (node (node (lf 43433863553039) (lf 918836583665713180) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076653869361651925142) (lf 963883575726997582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698504347) (lf 6789149504627947126816) (lf 14698504347) (lf 14698504347)) (lf 3195157)) (node (node (lf 3825475609) (lf 9371765739143089799212) (lf 3825475609) (lf 3825475609)) (node (lf 34638576148527) (lf 9298276025712291807322) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013430876934635680) (lf 7969930289725995352120) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3408215)) (node (node (lf 11476967587) (lf 9298122879135705120814) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 7674566187574735667212) (lf 14027399367) (lf 14027399367)) (lf 17114718439) (lf 94560953008133))) (node (node (node (lf 188423) (lf 1144034160575987717) (lf 188423) (lf 188423)) (node (lf 91277957943850287122137102) (lf 9298122885732774887482) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 102762089264516544363790356) (lf 8117450179329202356244) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1121530463204868280)) (node (node (lf 5436219409) (lf 1135019264605519900) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550665770) (lf 9150593980134220103758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725987057741) (lf 7010609512704666730528) (lf 68725987057741) (lf 68725987057741)) (lf 3375405)) (node (node (lf 12550627467) (lf 1035922479140995116) (lf 12550627467) (lf 12550627467)) (node (lf 4228325425) (lf 846758100450377748) (lf 4228325425) (lf 4228325425)) (lf 1071984270166769830) (lf 3440993)) (node (node (lf 127005338427555) (lf 7896044233139708969014) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980235) (lf 7969849200743446724620) (lf 13758980235) (lf 13758980235)) (lf 974947) (lf 138547525812252))) (node (node (node (lf 1384593) (lf 1135043454465704056) (lf 1384593) (lf 1384593)) (node (lf 11215841098488869093392) (lf 9372080998813587701818) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577650887) (lf 8117459187627968741398) (lf 16577650887) (lf 16577650887)) (lf 2089087)) (node (node (lf 12013707411) (lf 981902372551442460) (lf 12013707411) (lf 12013707411)) (node (lf 499771) (lf 1117012562409111636) (lf 499771) (lf 499771)) (node (lf 138553499295948) (lf 8117504229121800667168) (lf 138553499295948) (lf 138553499295948)) (lf 3408183)) (node (node (lf 33537319477261) (lf 9372080991117006307372) (lf 33537319477261) (lf 33537319477261)) (node (lf 13356277955) (lf 6493893502061884063756) (lf 13356277955) (lf 13356277955)) (lf 16712016041) (lf 3506547)) (node (node (lf 11879653543) (lf 9298086854736732602422) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849541) (lf 8117315068041846112270) (lf 121509793849541) (lf 121509793849541)) (lf 1126035163149123762) (lf 1135002772669693998))) (node (node (node (lf 11476885643) (lf 95663149137948) (lf 11476885643) (lf 11476885643)) (node (lf 3825508373) (lf 8486466156383682871372) (lf 3825508373) (lf 3825508373)) (node (lf 136904298930329) (lf 7010591495007622332442) (lf 136904298930329) (lf 136904298930329)) (lf 3416479)) (node (node (lf 1237015) (lf 1135033558256893980) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 8486511197877514797142) (lf 8389107757) (lf 8389107757)) (node (lf 2089167) (lf 8117414165925346115632) (lf 2089167) (lf 2089167)) (lf 3440973)) (node (node (lf 1269911) (lf 927837186387722286) (lf 1269911) (lf 1269911)) (node (lf 127008023044291) (lf 8117243009348296425484) (lf 127008023044291) (lf 127008023044291)) (lf 1958059) (lf 3506557)) (node (node (lf 11611234443) (lf 9298140897932261146678) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300559) (lf 7969687075554907602964) (lf 114912858300559) (lf 114912858300559)) (lf 8523800679) (lf 1135009369739460666)))) (node (node (node (node (lf 1597587) (lf 139646433132549) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 9371873833230728282170) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 8117360107336654782484) (lf 6107603027) (lf 6107603027)) (lf 8121032761)) (node (node (lf 13892968591) (lf 981886979388424220) (lf 13892968591) (lf 13892968591)) (node (lf 466999) (lf 1135020364117213262) (lf 466999) (lf 466999)) (node (lf 53332555817037) (lf 8117315077937450762272) (lf 53332555817037) (lf 53332555817037)) (lf 3227927)) (node (node (lf 14563877015) (lf 9298077842039919706156) (lf 14563877015) (lf 14563877015)) (node (lf 105015911309487) (lf 9298194964217533874272) (lf 105015911309487) (lf 105015911309487)) (node (lf 16376463556) (lf 7969930291925018607676) (lf 16376463556) (lf 16376463556)) (lf 3211609)) (node (node (lf 801734203301724323) (lf 9298140893534214635566) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14564270277) (lf 8117315066942334484492) (lf 14564270277) (lf 14564270277)) (lf 16040927441) (lf 102258473926661))) (node (node (node (lf 1237127) (lf 1117015861816655968) (lf 1237127) (lf 1237127)) (node (lf 105015240155303) (lf 9150566947541339553850) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726248130400518164) (lf 8560280123490093989908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1007675)) (node (node (lf 10805715085) (lf 1008919572671741980) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124557991190806554) (lf 9371981930616901648462) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51132995575837) (lf 7969840204539308245024) (lf 51132995575837) (lf 51132995575837)) (lf 3522861)) (node (node (lf 18143888236557) (lf 9298122878036193493036) (lf 18143888236557) (lf 18143888236557)) (node (lf 516145) (lf 828750299010629664) (lf 516145) (lf 516145)) (lf 13282196222757367775272) (lf 3424615)) (node (node (lf 8486285992611741450374) (lf 9150422830154240180278) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504387) (lf 5903624714399380570126) (lf 14698504387) (lf 14698504387)) (lf 811059) (lf 837764092583575557))) (node (node (node (lf 1646761) (lf 1144052852273938437) (lf 1646761) (lf 1646761)) (node (lf 11879686289) (lf 8486430127586663841868) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 6789122479731647971354) (lf 53332287348821) (lf 53332287348821)) (lf 1148555360443678910)) (node (node (lf 14161240211) (lf 1135024762163740700) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 1117015860944044116) (lf 4094124077) (lf 4094124077)) (node (lf 1843419) (lf 8117414159328276348964) (lf 1843419) (lf 1843419)) (lf 3359035)) (node (node (lf 51129237020685) (lf 9150404811357684154414) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161600707) (lf 5903624713299868942348) (lf 14161600707) (lf 14161600707)) (lf 893003) (lf 3408249)) (node (node (lf 12416524453) (lf 1008906378532257846) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 8117423154432903200782) (lf 121509793800333) (lf 121509793800333)) (lf 991349) (lf 981884780365135877))) (node (node (node (lf 42334217707533) (lf 1035923578652311580) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950563344404) (lf 8265123241897275113548) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1117012018962432152) (lf 7674692296060883664922) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178761)) (node (node (lf 14429659287) (lf 1144052852273938460) (lf 14429659287) (lf 14429659287)) (node (lf 12685099180) (lf 9298194958719975735382) (lf 12685099180) (lf 12685099180)) (node (lf 6510321697) (lf 8117450194722365145136) (lf 6510321697) (lf 6510321697)) (lf 3440975)) (node (node (lf 1564823) (lf 9150512897748741242926) (lf 1564823) (lf 1564823)) (node (lf 8486466157489772093574) (lf 6936669403027247153164) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8389500973) (lf 3408255)) (node (node (lf 12550758563) (lf 9371954895824997842998) (lf 12550758563) (lf 12550758563)) (node (lf 8781587041621250719886) (lf 6493974571253223391252) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7986798647) (lf 981896874993221637))))) (node (node (node (node (node (lf 286739) (lf 1008919575289135182) (lf 286739) (lf 286739)) (node (lf 90671650296583557193433100) (lf 7600977394952135344186) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448525) (lf 7305631310497920057364) (lf 14027448525) (lf 14027448525)) (lf 16712130743)) (node (node (lf 112711552868493) (lf 100061195714588) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855654) (lf 9150593979034708475980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388745191309338) (lf 8117504225823265783834) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3326217)) (node (node (lf 1253401) (lf 9371729710346070769708) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 8486511200076538052698) (lf 1564735) (lf 1564735)) (node (lf 12986944727638820388896) (lf 7010609525898806263864) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375445)) (node (node (lf 6509830173) (lf 1008901980485746734) (lf 6509830173) (lf 6509830173)) (node (lf 5436416069) (lf 6051252709085342334988) (lf 5436416069) (lf 5436416069)) (lf 8523735119) (lf 3277185))) (node (node (node (lf 303109) (lf 1135024762902249558) (lf 303109) (lf 303109)) (node (lf 846773498580123788) (lf 1116994970223018042) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134419) (lf 7674692292762348781588) (lf 14430134419) (lf 14430134419)) (lf 136905641238713)) (node (node (lf 3288473615) (lf 1144016568389681180) (lf 3288473615) (lf 3288473615)) (node (lf 136901614297257) (lf 9298122896727891165262) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294557) (lf 8117360113933724549152) (lf 51133398294557) (lf 51133398294557)) (lf 3473693)) (node (node (lf 14563942553) (lf 8486430109994477797420) (lf 14563942553) (lf 14563942553)) (node (lf 17114325179) (lf 9298276032309361573990) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 8117540277710028996676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440987)) (node (node (lf 774711505958748292) (lf 9371954891426951331886) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 7969822179145682452492) (lf 1663051) (lf 1663051)) (lf 15973810352) (lf 119852807454725))) (node (node (node (lf 1253511) (lf 1144037459715145824) (lf 1253511) (lf 1253511)) (node (lf 8781505959783715651750) (lf 9298167921729048674362) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788950) (lf 7969714098252183502870) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 2072701)) (node (node (lf 14027202705) (lf 117653516222492) (lf 14027202705) (lf 14027202705)) (node (lf 103916399583387) (lf 1008923970718318676) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766861) (lf 7674728328156437577760) (lf 139103053766861) (lf 139103053766861)) (lf 3309873)) (node (node (lf 51129237069845) (lf 9371927868729675431980) (lf 51129237069845) (lf 51129237069845)) (node (lf 499745) (lf 972878682836893752) (lf 499745) (lf 499745)) (lf 15638257865) (lf 3391851)) (node (node (lf 3288670247) (lf 8043699250522946633782) (lf 3288670247) (lf 3288670247)) (node (lf 100344237589254090412032012) (lf 8117243010447808053262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007251) (lf 1144008871808172037))) (node (node (node (lf 9597722763) (lf 1008900880973791260) (lf 9597722763) (lf 9597722763)) (node (lf 3959873587) (lf 981896874993287244) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 7674566195271317061658) (lf 66526963769429) (lf 66526963769429)) (lf 1040505)) (node (node (lf 5704458261) (lf 1135026961187029020) (lf 5704458261) (lf 5704458261)) (node (lf 499757) (lf 1144050653250650196) (lf 499757) (lf 499757)) (node (lf 17114554583) (lf 8117423167627042734118) (lf 17114554583) (lf 17114554583)) (lf 3522875)) (node (node (lf 85837127663780156267462668) (lf 8264979110216524578862) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953868503918762827780) (lf 7010429357724455305228) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 909355) (lf 3187075)) (node (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8117243013746342936596) (lf 1695823) (lf 1695823)) (lf 2040053) (lf 102260219002885)))) (node (node (node (node (lf 1138823) (lf 119852807913477) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 9371864826031473524794) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432137) (lf 8560009907512451268628) (lf 14027432137) (lf 14027432137)) (lf 16577781975)) (node (node (lf 918828891447050372) (lf 1116992771199516700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091735) (lf 9298276018015710412876) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853195) (lf 7010501426313609642016) (lf 14832853195) (lf 14832853195)) (lf 3162383)) (node (node (lf 2214797333) (lf 8264961094718503436332) (lf 2214797333) (lf 2214797333)) (node (lf 4228309039) (lf 9150621008329054142554) (lf 4228309039) (lf 4228309039)) (node (lf 15101272273) (lf 7969849224932702535736) (lf 15101272273) (lf 15101272273)) (lf 3490133)) (node (node (lf 123156108083344) (lf 8043744282121173909550) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047094345) (lf 7010483400919983849484) (lf 7047094345) (lf 7047094345)) (lf 2089199) (lf 119855827861509))) (node (node (node (lf 1351813) (lf 1117012562409111557) (lf 1351813) (lf 1351813)) (node (lf 25841409253391) (lf 8265105217603160948794) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076869) (lf 7674701299961603538964) (lf 51133264076869) (lf 51133264076869)) (lf 1121531563521933496)) (node (node (lf 5435957261) (lf 1008918473160097820) (lf 5435957261) (lf 5435957261)) (node (lf 136351858475160) (lf 9298140911126400680014) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332555767885) (lf 7674674284960909033504) (lf 53332555767885) (lf 53332555767885)) (lf 3244321)) (node (node (lf 50031738724379) (lf 963864884029325356) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 666609717308719116) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 8117540284307098763344) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 88858040197222780681601030) (lf 9372062977818008420398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 7969840193544191967244) (lf 13893214411) (lf 13893214411)) (lf 958563) (lf 126452897726492))) (node (node (node (lf 1253509) (lf 1144040757645852677) (lf 1253509) (lf 1253509)) (node (lf 8781505959233624260750) (lf 9371981919621785370682) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577667287) (lf 8117414151631694954518) (lf 16577667287) (lf 16577667287)) (lf 139105000128700)) (node (node (lf 1812127763) (lf 136347495596060) (lf 1812127763) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 1144031961552699476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295962) (lf 7969885240535582031904) (lf 138553499295962) (lf 138553499295962)) (lf 3473717)) (node (node (lf 18143888187405) (lf 9150620983040286703660) (lf 18143888187405) (lf 18143888187405)) (node (lf 401441) (lf 1130512370738184252) (lf 401441) (lf 401441)) (lf 16712016073) (lf 3359091)) (node (node (lf 3825606697) (lf 8043708257722201391158) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082885) (lf 7674566188674247294990) (lf 114912724082885) (lf 114912724082885)) (lf 2023603) (lf 1035923578652311557))) (node (node (node (lf 10403045515) (lf 819750793317302300) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 1135019264605585484) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043081) (lf 7010555466210603302938) (lf 136903762043081) (lf 136903762043081)) (lf 991329)) (node (node (lf 83572884127876) (lf 1135030259721961500) (lf 83572884127876) (lf 83572884127876)) (node (lf 8389107757) (lf 9150566962934502342742) (lf 8389107757) (lf 8389107757)) (node (lf 2089179) (lf 7969822198936891752496) (lf 2089179) (lf 2089179)) (lf 3547567)) (node (node (lf 1319055) (lf 9371783754641110941742) (lf 1319055) (lf 1319055)) (node (lf 56630151028807) (lf 8117234002149041668108) (lf 56630151028807) (lf 56630151028807)) (lf 109412288176133264657432618) (lf 3416479)) (node (node (lf 11745468587) (lf 9371909859828724056118) (lf 11745468587) (lf 11745468587)) (node (lf 12322920480632667160590) (lf 6936669407425293664276) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8121147495) (lf 981886982408585274)))) (node (node (node (node (lf 1335435) (lf 136347495596037) (lf 1335435) (lf 1335435)) (node (lf 103915460059301) (lf 8486430117691059191866) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206673) (lf 8117315071340380995604) (lf 15101206673) (lf 15101206673)) (lf 66528440164409)) (node (node (lf 9961448974183116652550) (lf 927843783054671900) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 981897974504915022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 7305658338692754096160) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277077)) (node (node (lf 5972959257) (lf 9150422824656682041388) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 9372063002007264231514) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 7969849227131725791292) (lf 843875) (lf 843875)) (lf 3424599)) (node (node (lf 12013838499) (lf 9371909855430677545006) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 7969714092754625363980) (lf 14564270279) (lf 14564270279)) (lf 16040911023) (lf 94567060045852))) (node (node (node (lf 319495) (lf 1144034161180262490) (lf 319495) (lf 319495)) (node (lf 97318524510375) (lf 9371909862027747311674) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400632852) (lf 7969930269934786052116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1024123)) (node (node (lf 9731956877) (lf 1144026463994478620) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665754) (lf 9298167932724164952142) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555702301) (lf 7231970441589584003104) (lf 53332555702301) (lf 53332555702301)) (lf 3440941)) (node (node (lf 14698373275) (lf 1144008871808499756) (lf 14698373275) (lf 14698373275)) (node (lf 4228325409) (lf 972858890016981012) (lf 4228325409) (lf 4228325409)) (lf 1108013067185733798) (lf 3514795)) (node (node (lf 127005875298467) (lf 8043618185729653817398) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 8117423153333391573004) (lf 13893198019) (lf 13893198019)) (lf 974931) (lf 139646432673797))) (node (node (node (lf 1646737) (lf 1135043454599921784) (lf 1646737) (lf 1646737)) (node (lf 97318524526737) (lf 927853679062138956) (lf 97318524526737) (lf 97318524526737)) (node (lf 16577650839) (lf 8117504223624242528278) (lf 16577650839) (lf 16577650839)) (lf 14093884496544902529086)) (node (node (lf 14161191059) (lf 1008923970718318620) (lf 14161191059) (lf 14161191059)) (node (lf 4094124077) (lf 1135026961187029076) (lf 4094124077) (lf 4094124077)) (node (lf 15101288663) (lf 8117540257918819696672) (lf 15101288663) (lf 15101288663)) (lf 3424567)) (node (node (lf 51129505521677) (lf 6863008546213539004462) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624713411) (lf 7674485122781442850828) (lf 13624713411) (lf 13624713411)) (lf 909421) (lf 3539315)) (node (node (lf 12416524455) (lf 9371873831031705026614) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 7674638246268285353998) (lf 121509793849485) (lf 121509793849485)) (lf 2007157) (lf 1144009971924451374))) (node (node (node (lf 13624369291) (lf 963865983540641820) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966112292) (lf 9150548943038434689100) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1117015867454570696) (lf 7969822186842263846938) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3514795)) (node (node (lf 10256632912558071889926) (lf 1144040757645852700) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8389107741) (lf 9150593984532266614870) (lf 8389107741) (lf 8389107741)) (node (lf 1144037465285902542) (lf 8117423173124600873008) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3457357)) (node (node (lf 1269903) (lf 7896134300734210031662) (lf 1269903) (lf 1269903)) (node (lf 7896134315035445444742) (lf 5903651734897633214476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1663147) (lf 3539325)) (node (node (lf 11745452195) (lf 9371927874227233570870) (lf 11745452195) (lf 11745452195)) (node (lf 14027448519) (lf 8117261028144852451348) (lf 14027448519) (lf 14027448519)) (lf 8523800663) (lf 1144016568994218042)))) (node (node (node (node (lf 1597603) (lf 139647037456468) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 963872580610719802) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 7010591491709087449108) (lf 6107619411) (lf 6107619411)) (lf 113643491687329514818043960)) (node (node (lf 7600842263877932630150) (lf 1008908577555300380) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 1144027563506171982) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057755) (lf 6789194540624220913696) (lf 68725987057755) (lf 68725987057755)) (lf 3277079)) (node (node (lf 10805780629) (lf 9371864818334892130348) (lf 10805780629) (lf 10805780629)) (node (lf 12819325111) (lf 9371981940512506298464) (lf 12819325111) (lf 12819325111)) (node (lf 16376463524) (lf 8117540273311982485564) (lf 16376463524) (lf 16376463524)) (lf 3227993)) (node (node (lf 1351717) (lf 9371927869829187059758) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 6789194529629104635916) (lf 15638012101) (lf 15638012101)) (lf 16040927409) (lf 102263641554972))) (node (node (node (lf 1368199) (lf 1117015860944044039) (lf 1368199) (lf 1368199)) (node (lf 97318524477583) (lf 9298140900131284402234) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 5903651740395191353366) (lf 1761367) (lf 1761367)) (lf 2072827)) (node (node (lf 11879456909) (lf 1035941170838618140) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559987) (lf 9298276019115222040654) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718556701) (lf 8117414157129253093408) (lf 68725718556701) (lf 68725718556701)) (lf 3408175)) (node (node (lf 33537319477275) (lf 9371909854331165917228) (lf 33537319477275) (lf 33537319477275)) (node (lf 516129) (lf 1130506871703568422) (lf 516129) (lf 516129)) (lf 1621361843598065704) (lf 3457383)) (node (node (lf 8486322021408760414342) (lf 9297996782744185028662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 7010429358823966933006) (lf 14698504331) (lf 14698504331)) (lf 679987) (lf 94563637493765))) (node (node (node (lf 7379454317793767374980) (lf 1144052852743716988) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 797232803100295312) (lf 9150512914241415659596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48934106603593) (lf 6936696432321592819738) (lf 48934106603593) (lf 48934106603593)) (lf 8523849849)) (node (node (lf 7748434236364146507923) (lf 1144031961552699420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 1135030259721961556) (lf 4094124061) (lf 4094124061)) (node (lf 17114603735) (lf 8117423166527531106340) (lf 17114603735) (lf 17114603735)) (lf 3391803)) (node (node (lf 51131384569877) (lf 9297978763947629002798) (lf 51131384569877) (lf 51131384569877)) (node (lf 14161633475) (lf 6051198665889813790732) (lf 14161633475) (lf 14161633475)) (lf 892971) (lf 3424633)) (node (node (lf 15637749925) (lf 1035927976699134006) (lf 15637749925) (lf 15637749925)) (node (lf 990906280989769924) (lf 8117540248023215046670) (lf 990906280989769924) (lf 990906280989769924)) (lf 8389566549) (lf 1035927976698888197))) (node (node (node (lf 42334217805837) (lf 1116988373152940060) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950965997588) (lf 8486484170782192386124) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1117015867454455960) (lf 7969840201240773361690) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3211529)) (node (node (lf 12282159251) (lf 7600842279266732589100) (lf 12282159251) (lf 12282159251)) (node (lf 138551150198956) (lf 9371981935014948159574) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510288977) (lf 8117459201921619902512) (lf 6510288977) (lf 6510288977)) (lf 3457359)) (node (node (lf 1564815) (lf 9298086850338686091310) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 7010456379322219577356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315497005) (lf 3441023)) (node (node (lf 12550758539) (lf 9150620988537844842550) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 6789122476433113088020) (lf 1712209) (lf 1712209)) (lf 7986667575) (lf 1035940071326973957))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035941170838618117) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 918836584202731578) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448521) (lf 7674566191972782178324) (lf 14027448521) (lf 14027448521)) (lf 17114783975)) (node (node (lf 774698310208405636) (lf 963870381587218460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855638) (lf 9298167931624653324364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584816600607743361050) (lf 8117540254620284813338) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178765)) (node (node (lf 1677910037) (lf 7600878308063751618604) (lf 1677910037) (lf 1677910037)) (node (lf 4228341815) (lf 9150593986731289870426) (lf 4228341815) (lf 4228341815)) (node (lf 15101305049) (lf 7969840217733447778360) (lf 15101305049) (lf 15101305049)) (lf 3391829)) (node (node (lf 10625756950164750401552) (lf 1116988373153251374) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973286981) (lf 6493974566855176880140) (lf 5973286981) (lf 5973286981)) (lf 8523735087) (lf 9059926021))) (node (node (node (lf 565253) (lf 1144031962157006934) (lf 565253) (lf 565253)) (node (lf 34637904994343) (lf 1135009369000935482) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698569923) (lf 7969840197942238478356) (lf 14698569923) (lf 14698569923)) (lf 136905641107641)) (node (node (lf 5435957263) (lf 927853678659469340) (lf 5435957263) (lf 5435957263)) (node (lf 136901614297241) (lf 9371909873022863589454) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605901) (lf 6936804522011184791584) (lf 68725718605901) (lf 68725718605901)) (lf 3490077)) (node (node (lf 14564139161) (lf 9150512896649229615148) (lf 14564139161) (lf 14564139161)) (node (lf 12819292335) (lf 9372063008604333998182) (lf 12819292335) (lf 12819292335)) (node (lf 108203214782563847118798886) (lf 8560280149878373056580) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473755)) (node (node (lf 1368103) (lf 9298194936729743179822) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 8117396131735627300876) (lf 5302231115) (lf 5302231115)) (lf 130857454665904) (lf 119855827861532))) (node (node (node (lf 1384583) (lf 1117019159478976517) (lf 1384583) (lf 1384583)) (node (lf 8781442908838841073806) (lf 9371954898024021098554) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419007622332438) (lf 8117288050842128351254) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 114852565098911132447113276)) (node (node (lf 7674638256168252850316) (lf 119852807913500) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9224227824150620029098) (lf 1035945568885194836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218701) (lf 7969876233336327274528) (lf 139103322218701) (lf 139103322218701)) (lf 3375413)) (node (node (lf 33537051025421) (lf 9150593961442522431532) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825606689) (lf 990893079735795768) (lf 3825606689) (lf 3825606689)) (lf 15638257833) (lf 3457387)) (node (node (lf 7046766631) (lf 8265060179407863906358) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947084) (lf 5903651735997144842254) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007219) (lf 1144008871808172039))) (node (node (node (lf 10403029131) (lf 1116987273641295900) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 1008918473160163404) (lf 12550856883) (lf 12550856883)) (node (lf 103972048137830297584074776) (lf 7969714100451206758426) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1040481)) (node (node (lf 5704491029) (lf 1144034160575987740) (lf 5704491029) (lf 5704491029)) (node (lf 499741) (lf 1144052852273938516) (lf 499741) (lf 499741)) (node (lf 1794263) (lf 8117504232420335550502) (lf 1794263) (lf 1794263)) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 8486340039101441851438) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13758931139) (lf 7305577262904345001996) (lf 13758931139) (lf 13758931139)) (lf 811083) (lf 3219847)) (node (node (lf 3154485291) (lf 8486466144289054965814) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 5903651739295679725588) (lf 44535523106831) (lf 44535523106831)) (lf 2072821) (lf 102263641767994)))) (node (node (node (node (lf 1204359) (lf 123154228576340) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 927843783457488954) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206733) (lf 7231862348601457147924) (lf 15101206733) (lf 15101206733)) (lf 16577781943)) (node (node (lf 918828891648401540) (lf 1135007169977434140) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802505339063) (lf 9372062994310682837068) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853147) (lf 8117306070738196004896) (lf 14832853147) (lf 14832853147)) (lf 3211535)) (node (node (lf 3825410069) (lf 9150404810258172526636) (lf 3825410069) (lf 3825410069)) (node (lf 8523341879) (lf 9298194960918998990938) (lf 8523341879) (lf 8523341879)) (node (lf 15101272225) (lf 8117423177522647384120) (lf 15101272225) (lf 15101272225)) (lf 3539285)) (node (node (lf 2617548835) (lf 8265105211006091182126) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 7231844329804901122060) (lf 7047159881) (lf 7047159881)) (lf 1958095) (lf 126452897726469))) (node (node (node (lf 1613957) (lf 1117012563415990362) (lf 1613957) (lf 1613957)) (node (lf 34637770711055) (lf 8486466146488078221370) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 7969849205141493235732) (lf 48933972254741) (lf 48933972254741)) (lf 1121531563521802424)) (node (node (lf 3288604689) (lf 1035940071326973980) (lf 3288604689) (lf 3288604689)) (node (lf 136351858360472) (lf 9371927887421373104206) (lf 136351858360472) (lf 136351858360472)) (node (lf 68725987057749) (lf 7969822190140798730272) (lf 68725987057749) (lf 68725987057749)) (lf 3227943)) (node (node (lf 10404224881745549475850) (lf 981879282807242796) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1144019321196298414) (lf 828739303894351884) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1108016365787996358) (lf 3375457)) (node (node (lf 127005875314855) (lf 9372080992216517935150) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980291) (lf 8117414146134136815628) (lf 13758980291) (lf 13758980291)) (lf 958547) (lf 136347495137285))) (node (node (node (lf 1646725) (lf 1144040758250029158) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 9298276008120105762874) (lf 1450033) (lf 1450033)) (node (lf 14564384919) (lf 7969849206241004863510) (lf 14564384919) (lf 14564384919)) (lf 139104999932092)) (node (node (lf 10134659219) (lf 138546787287068) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 1008926169741606996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520908) (lf 8117459193125526880288) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3506485)) (node (node (lf 33537319477269) (lf 9371981911925203976236) (lf 33537319477269) (lf 33537319477269)) (node (lf 11806195463340117327904) (lf 1130531062436134972) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 16712016041) (lf 3391859)) (node (node (lf 7046832169) (lf 8265069186607118663734) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301387) (lf 7969714093854136991758) (lf 121510062301387) (lf 121510062301387)) (lf 2056371) (lf 1135002771930857477))) (node (node (node (lf 11476787339) (lf 837765192095219740) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 1144026463994544204) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043033) (lf 7674638252865355120666) (lf 136903762043033) (lf 136903762043033)) (lf 1729451534465302624)) (node (node (lf 10000416900) (lf 1144037459110920220) (lf 10000416900) (lf 10000416900)) (node (lf 8389107741) (lf 9298140915524447191126) (lf 8389107741) (lf 8389107741)) (node (lf 1761487) (lf 8117396151526836600880) (lf 1761487) (lf 1761487)) (lf 3342661)) (node (node (lf 1564833) (lf 7600977388355065577518) (lf 1564833) (lf 1564833)) (node (lf 56630687899719) (lf 8559955859918876213260) (lf 56630687899719) (lf 56630687899719)) (lf 2056431) (lf 3441021)) (node (node (lf 11611234467) (lf 8265123229802647207990) (lf 11611234467) (lf 11611234467)) (node (lf 114912858300615) (lf 7010456383720266088468) (lf 114912858300615) (lf 114912858300615)) (lf 8121147479) (lf 1008908580172857402)))) (node (node (node (node (lf 1597579) (lf 136348368306260) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 9150512904345811009594) (lf 103915460059277) (lf 103915460059277)) (node (lf 8265082710607389065360) (lf 7010555462912068419604) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 66528306077785)) (node (node (lf 9961593089371192508422) (lf 102260219002908) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9076653868811560468630) (lf 1008919572671791182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 7674593220167616217120) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 5973155865) (lf 7600977387255553949740) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705583) (lf 9372081016405773746266) (lf 69823216705583) (lf 69823216705583)) (node (lf 16443580581) (lf 8117423179721670639676) (lf 16443580581) (lf 16443580581)) (lf 3490135)) (node (node (lf 11476983971) (lf 8265123225404600696878) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 8117288045344570212364) (lf 15638012103) (lf 15638012103)) (lf 17114718383) (lf 95666571690012))) (node (node (node (lf 581639) (lf 1035951066443415557) (lf 581639) (lf 581639)) (node (lf 105015240155307) (lf 8265123232001670463546) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762974708232082422267924) (lf 8117504222524730900500) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1040507)) (node (node (lf 11879456911) (lf 113255335444508) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550600218) (lf 9371954909019137376334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 7305757417884556427296) (lf 68725987057693) (lf 68725987057693)) (lf 3457325)) (node (node (lf 981886983751221386) (lf 8043744281021662281772) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 516153) (lf 990873288526495764) (lf 516153) (lf 516153)) (lf 1108016365720617126) (lf 3359079)) (node (node (lf 127005875364007) (lf 8264979114614571089974) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 8117540246923703418892) (lf 14698537163) (lf 14698537163)) (lf 974899) (lf 139647037456412))) (node (node (node (lf 1384601) (lf 1144050653250650117) (lf 1384601) (lf 1384601)) (node (lf 11879702701) (lf 7896134317226884448332) (lf 11879702701) (lf 11879702701)) (node (lf 9076770979996205891734) (lf 8560280124589605617686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783935)) (node (node (lf 12013723795) (lf 1035945568885194780) (lf 12013723795) (lf 12013723795)) (node (lf 4094124061) (lf 1144034160575987796) (lf 4094124061) (lf 4094124061)) (node (lf 15101288655) (lf 8560280130087163756576) (lf 15101288655) (lf 15101288655)) (lf 3473719)) (node (node (lf 51131384602653) (lf 819750795330633774) (lf 51131384602653) (lf 51131384602653)) (node (lf 14161584323) (lf 8117206980551277395980) (lf 14161584323) (lf 14161584323)) (lf 893027) (lf 3252619)) (node (node (lf 15637749927) (lf 963870381587464246) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 8117360104038119899150) (lf 121510062301381) (lf 121510062301381)) (lf 8389599349) (lf 837769595309211702))) (node (node (node (lf 7453250302387237781643) (lf 981880382318559260) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716799950966112276) (lf 9298122895628379537484) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1008925627905540248) (lf 8117396139432208695322) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3547567)) (node (node (lf 10256777027746147745798) (lf 1135043453861691420) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 68723570745373) (lf 9298167937122211463254) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 7674728336952530599984) (lf 1843297) (lf 1843297)) (lf 3490125)) (node (node (lf 1564827) (lf 8043708253324154880046) (lf 1564827) (lf 1564827)) (node (lf 8486430125394151096454) (lf 6493947545257412608012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 137454927036586) (lf 3359103)) (node (node (lf 12550791339) (lf 9150593966940080570422) (lf 12550791339) (lf 12550791339)) (node (lf 131405666967695) (lf 6051252713483388846100) (lf 131405666967695) (lf 131405666967695)) (lf 8523800631) (lf 927853678659469317)))) (node (node (node (node (lf 7158066364012550996100) (lf 981902372551442437) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 981886979388637242) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 7969822183543728963604) (lf 6107586579) (lf 6107586579)) (lf 136905775456473)) (node (node (lf 1187857) (lf 1035930175722176540) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 8043744299713359953998) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 6936768493214165762080) (lf 53332555816989) (lf 53332555816989)) (lf 3195163)) (node (node (lf 12416393365) (lf 927836086876094508) (lf 12416393365) (lf 12416393365)) (node (lf 140200551866551) (lf 9298276029010826690656) (lf 140200551866551) (lf 140200551866551)) (node (lf 16376168612) (lf 8117540274411494113342) (lf 16376168612) (lf 16376168612)) (lf 3277145)) (node (node (lf 11342749859) (lf 8486511175887282241582) (lf 11342749859) (lf 11342749859)) (node (lf 14564335817) (lf 7010555458514021908492) (lf 14564335817) (lf 14564335817)) (lf 16040730801) (lf 113258757996572))) (node (node (node (lf 1630343) (lf 1117015861950873696) (lf 1630343) (lf 1630343)) (node (lf 131404458762415) (lf 9371927876426256826426) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 6789122477532624715798) (lf 48934106488855) (lf 48934106488855)) (lf 2089211)) (node (node (lf 14026940557) (lf 1117005965339246620) (lf 14026940557) (lf 14026940557)) (node (lf 105016045559979) (lf 9372062995410194464846) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718491165) (lf 7969849211738563002400) (lf 68725718491165) (lf 68725718491165)) (lf 3440943)) (node (node (lf 51129505521691) (lf 8486484153190006341676) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094107697) (lf 846777891659677752) (lf 4094107697) (lf 4094107697)) (lf 1908967) (lf 3539303)) (node (node (lf 8486322024707362447494) (lf 9371783759039157452854) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8043708269824413548682) (lf 8117234003248553295886) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 111830139851395718072385586) (lf 981879282806915077))) (node (node (node (lf 1006739467) (lf 1144052852877934716) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 9298086866831360507980) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 7010483408616565243930) (lf 66526426882133) (lf 66526426882133)) (lf 8523849825)) (node (node (lf 1220629) (lf 1008926169741606940) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 1144037459110920276) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843415) (lf 8117360117232259432486) (lf 1843415) (lf 1843415)) (lf 3440955)) (node (node (lf 51131384569869) (lf 9371765740242601426990) (lf 51131384569869) (lf 51131384569869)) (node (lf 945866985711370435) (lf 6493920523659648335884) (lf 945866985711370435) (lf 945866985711370435)) (lf 909411) (lf 3449251)) (node (node (lf 12416589993) (lf 1116992771199762486) (lf 12416589993) (lf 12416589993)) (node (lf 936861435992506508) (lf 5903633724897170210836) (lf 936861435992506508) (lf 936861435992506508)) (lf 1024117) (lf 1135007169977434117))) (node (node (node (lf 80999653353768227677749252) (lf 1135002771930857500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 9150566957436944203852) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8117414153830718210074) (lf 1794139) (lf 1794139)) (lf 3227913)) (node (node (lf 118209782145171) (lf 783720898799976492) (lf 118209782145171) (lf 118209782145171)) (node (lf 16912982202) (lf 9298276023513268551766) (lf 16912982202) (lf 16912982202)) (node (lf 53332287299617) (lf 7969930285327948841008) (lf 53332287299617) (lf 53332287299617)) (lf 3490127)) (node (node (lf 855771900466610318) (lf 9371873826633658515502) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4899528773) (lf 7674539165976971395084) (lf 4899528773) (lf 4899528773)) (lf 8523735143) (lf 3473791)) (node (node (lf 1417261) (lf 9298276005921082507318) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 6936696429023057936404) (lf 53331750412365) (lf 53331750412365)) (lf 17114800375) (lf 1117004865827602437))))))
set_option maxRecDepth 524288 in
private def p22463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147431681db1c19386e2f28e198a9218aa70bc267063a0ee270ac5830be61952705c25b081538162f985f515f5350e1538e0a8b8717dc2c38637062206ac6ec85c30db12ed62f28d430a3518ce1a5834d173a04ec63546318c6217043194473976a30c40a68cc0824b04940c6447188e211ca536ce05116629b42528a809c2704e40a68b829c2311bc22b4e0f8b9a171c706c62b0c5a049c1544e0b854a0172704c6050aa60a943164c2d971a30040ad8cc0977b2ef461683e71855381e01d803d052d2eee5e38b5102822eea702ce05097612a456a4e05919e12844724e038b1e10142d4440b8b1e102c2d44e018c0a0a9c07c8292880f163c2a884070b4537fe28a85830bf606ac2934dfd8bfe373235bc74b0d6d37ee1d58d3a9bf3163c2d24df798b22fec0a08b8699c306ac6704df583d635d2156c1eb055937ce2a186011b9537c610885769bdf37b40d3824f046137b62a18deb8b1616926f4c31f1b99379e20e84828dfb1d2c37e4de59bc62e2c0a08c5c9bc704e40a68b7a88d310bc2344de1805e37226efc26304e937760f482d51ae9376e31b857f0ca91cf639e874b0dae3766130829b0509375e2b985a89bab1b0437046f38de616fa33ec67d0081374e2c784090b4537462c881f7063609326e7c58f080a168a6e6c58d0cb5372e2c585308e771cec3af86fa9b9317942a4851a9b8f046402e47198e321a5e3b2869688e711cc02e474f9b521c9a38dc76d0e9e16fa344c1870d121a6a234c46901d21c6c349c7670d2537166e2866109462c2a6e2c66115bd11a61c384688cfb15bc33e47cb893a1f2a6e1cacf097229ea3e5c4a70946299a32fc7d50cbe1f2a5a7c0c901ed2d361b88b1c895b12b45a68a8709422b725a6c499093629b2256cb09150212b456a4b3d88e6213e20a805c90970c2c18489ae8ea30c1c50146d58ebe1b5238ec75f0ea216fa364c76d0d911ab63ab871c8d1b1aac3b2868c8d131d5c35645c986160c3c4de45c38dda1e0c32a456f8ece1a22291cdc50b9215bc2e18dbf1b8615242d285a30a3618b40ef80c5005e01746b3884b0ade1724298803f0c7e0ba42918661109d212e2b785c90a6200fc321884b0fe60b4c291cb4f167a148c5a64dc58b9215bc2e185510b460e7c3154dc38a9217242e1862b024e18b26e0c361086136fe32182fe8d0311a402086810e3d19fe02084030cfe1d5c3804dbd824e0172394c5f5083a120c39487350dc61e0415b85650ca935de2c385f51aed36ee12b8db98b2209226dbc2b71b6612226dac26f04da363a3a2c63f0b2e1d126d9c6e50dda1caa6d8c63f0c0e164c32d47158ebe1c5237fc7350dfd36be09381df018a01726d6c6ed0dc936ae36b8da98e961cf26bac63b060e35d26d2c6431b4935f628a8d7c9b4f0dc42924da5858e171c3264da383be0aba6c8cc31029e330269cc6431a6a0b3469c826d04de36426d0c41d0901367e34080409a6b190c2ba81fb03fa34d23a3c5910b5115b63a3856c8ed7164412246738ce61daa6cec2670d85366e0fb85769b33363c2bb47218ef21c826bcc64304ce35e2222c45b088911e63218267063a0b2223ac47500b211e21dcc61102020a5a1dac3b9076a007a294c5150a51365e1d68d688e8b0c8c32d43298652196a3a1c1d703a2147233cc6790e8615b235ec56d04621d143b686bc8ceb19d43944d958c860c841674d938eda1c8a6c8c3bd0776007a6c7c3b3075e007a6a6cd4d0e45363603a835d01b6007a6c5cd810ef91bd63a586f49b13131c3274d87883612842404d858bce14726c1c09b03ee0c8412446c38c22040414946778cee1b0a6b6c6371ad90cfe19f82848d7f1afc6c0c75f0e7535fe0f582309afb0dc42944d6d83ce0c4412886551ada08c26bdc56d0e4e1d2c3a34d79863a0b1a6bbc63903d60c5c0968d4b9a9619526bac265056535ce20c84429ae312041e387210ef21bc26b7c7210ef21da2360c74b0d8135b6360874b0efd34ce01e81b90b2a3572340c7490d010a3614682a8999703040c6423b807a074c11d81b8810f00a410e808681ab035406985d299871644043806b03f215da078c02b01e111363078d328893112422685d28a5b14b42bb4359807e0d641d683748703330c1c0837f1989330e6658385198535ae1fc8d6b06f60de41fa835307b935ae1c8839307b90fe61fc8d309ad3190c0f8857699130eb42bb41c9838a07246444d67807a075402e40eb81a203aa6b2c0d1023e03aa6b1c6411abe0224229c1ed076215da228c45308a2174a6b0c03f072e0172110c2211abf00a40434d5d83a200f40c881bc9ab700f40e981be8db718d436d86e30cf219d43b48729090612142d7855b0c8d356631e85e70c99355e1d0805c9a7f34fc32387691aab19e436d874d056615a42df4d3f8aae15742df82b30de71d443af86de819f033c07746b58d6a1bcc69f856b0791354e02884769aa3106422d84429a9f1de436d4d4d8ce61dea69fc57d1a7d352e6a082b69a9318442e94d478c820ec424a4d458c7a0ec432885c509291bae33b86ea9a870e6c3154d418ef61b763b686dc9a7f01f410542ad84c60aca155c2ad00ae0aaa69ec265057134ee31c841b094612023bbc7790eed34e624a85d1059934de175807d02c534d624a84270852007a699c595036e14da698c35906f934be1d3837107d1) (q (ReplayFast.packedGroup 6 0x21ca771c29908b218ba770c1e905653b7e0c881b89dbb188c30f85d29db70eb476cc5991cc93b5e2ca82449dab15c41ef4ed387aa15da768c26d03f60b32362c69701e9094e34186c504a526fe1888309061a26fa767c05b00b20aa2002c0f5000a06b22b7c0630ade025a766c123031914c63078595036e14c214ac3d10aed0a4614a85cd05213b2e06c8067058604da764c0d90ba503a606480e89d8f032c0a080e88adf15bc0404ec580ce02222b7c56f0d1d3b0e130829b04e93b0604d832e9d7f10ac2e94ebd8de60ab275dc26504a93ae605280a31945025e03180969d6f02c40538bc899f30e2c1c28cf88e071cb43814eb58d061cb429e4eb3883a106456b4eb18bb617845724e398bbe38e26b5c3911ad5218616982e505ce2182757c02f00520f7a756c36b088d3aae0b386a90e1d3aa60f88ea11cf93a9e32182671a913a9609080f09d4707c41654ea18b8e0b32743c2671d0d3a7e13782cc9d3b116c073841908691a6605d808e8d271a4c34c4e9b8b0e195274bc2e71d2d3a6636582769d2f1b2c74ac5e11d270a6c1308e9181ce09da747c2611ca93a3613382929d1716142fa86549ceb0c8c0fb87450b9a0b3a6fec2f70d2b17746fe468b84ce0c7c73a8e7680ff01fc34586949d13098c16982b49d0f0c6c742c1f7059d3a0e1d483c89d031c843504e7f9a360b1a73ec2f90c9939ee0db8296850f0a6c13082869cf301e41ef4e778c160c7c32d4e758ae60b3a739c2d1033a09f2738c2670ba539be130871c9cdb15ac15d4e479c8e1932194c60b0b2e0ca2735c5ed0e3939a613481ba9ccf07b41244e6583da15da731c41b090539861d5858907d90ed61da85769c9b0b8c0968e4c9cbf159c24042f38bbe15ec17947138e0e1c4a394c12d0e5138c62ef8e309cbb117c2184e5b8af2384272cc1ab0461395e2fd81ab1bfe36ae6d5828485e70bcc3234e558a2a17ec38e4e538d0a1da223ec05b00ae11f2222c419088939466d984849c5b15a47164e4f84ca0ad2726c6db056916fe36885be9c9707540df4e498a721472723c5c10b8e196c2b982c6976b10645da4e4585aa390e0f482b69c8316642bb4e3f83e20b1a1abc35706d138f62f0871c9c6f039c0b045358a5e14d42ca87431c6e06e271dc195034938e607382f50872191c38687729c6f064428e4e3586a60dd2719c4c70c9538c617a864686c70d8c3738040976b117c22147598bce192a388c7110eb115362a68bb49c5f07dc1264e2d8cea1d32715c1df0551389e22187150e4938960fb82c6999b140c27e8ccc9c2b12846d087369c271dec6c987369c2335bc3234dfd8af6191a6f4c5e70a35126e24d83a90e81379e262864a8edb0ffc3b64de38dfa1c9a6e6c41d094e0ea42404dbb8bc618b26dbc41b1b4f0eac2404da18862361e37787249ae307ac15d4d6d8df61c542214d6b86a60de239bc3a90e6d358e31d8db69a7f18e46b842558c6a34fa05cc25501712cf62098b3c8e5318ec3944cc38052330a69ec0291ac534be2fc8da6969f161c6b64779807e35aa3b6c5811a5d1d9e1e78e268ecb1454712475f8c6e38523aec63f1bd10ca631f83288eaf05447094755829e378a156c63b05591d4e0198b4e8e9718dc6f347498c0638423a0c6391b410a3608c828c8e6f18e46c342b78c760ada292c5150a490d8e013836281030084040407f804201fa07bc03301ed03d601980f4812b00c404a40978062025a0d6c03503590d96013836481d3008c07447358c7634f2293c5150a4d1c1e3b687068d0b1de434247118ef21cda376c7790e211ac63a486b08d171d2434546af8eae1aba34dc7570d351b6637686d88da31bb436846bb8dda1aea354c6ed0d511c5e39a87168e1b1cd438646f78e6a1bda353c7350d4d15b63a5856c8e131d7c3ae46cb8ebe1b2a377c75f0e111b9e37386ee8e5b1cb43a046c58e5a1b1234fc7670d3d001e3b280068b7f1d542df474d8ea616fa342c74d0b7d010634280408d071a0c020467b8cf601026a5c3170b0e18dc09681eb1a951b9637286ed0f061952391c77b0eda1c8c24442b38c760aca15dc63b05750ad631d82b4857318ec15c46478c6a191a32ac6370ca9121631c8484891318e424444818c721202241c6390905121e31c84869b1318fc6fe4d838c7e3732291c63d0a4535960f68dba9a6707446994087817a021a6a2c5991b0534c631e8d8887f300fc1fc402b80563592075c02b01d506e601e81b8837700f40dd41bd807a06f20e0c03d03810de601f837886fb00fc1be4377807e0dda1bac03f06e90dee01f837a987b00fc698465b8c7e196a0dfc03d037d0b3e32182ce892b190424a4671898a3512046c02901190226014808881df00ac077409d80720272067c02b019d040e01d8102811700a4045408f8052023a076c02b01d9069601681a486d300bc1b442c78c860b1a164c64305910b2e32182ca859b190c16646518c7a1942327c63d0c9d193631e864c8c9718f432540078ce2001a5b8cb7117be050461e4d1b83fa07ec2e984238846109400f4ce999d232e427e8cba99d3140c2808d1a88d304440138468993f33a46538349193d33a61a5834d19d138a61ae83bf002610aa713c3f10a12105a712c57f0a4d02e60f680b9017e091c6ae82229c4707dc18d82489c4300e401e82469c3f06dc6f94e1d8bca) (ReplayFast.packedGroup 6 0x3aa26fec4bd1bf939de0538eb890df02cc75b47658be61d923a9c1070ea51d76305875c87ef3b9c437406580ca0fda71ac1d11dbd01be05b806e816b02d479f4391872238d2699c1911a6521ee2cc809b0499170e0f483150565156646485c315be0b9c73b8a2104c6156456e88c90aba21ec15c84ed159e3b2436d487b825a3dea2acc5e70ab121d609684848ab3170c56f864d1cee28842ac88c905ce16342ae8f51033a086478a8adb0bb621ec7c086c710ea276a7a8c5c315be192c2ac858d0c7e147c28e85390a7e2b647c089db0e7a261412b81ed0b52088c2bb80bf00d63d427c0c5c315be3dfe2c68f7d8c160cac32d4e779cee170c56f8add0cd22b6c7b4c5ff1b12152418f8e1c9cef15640f885c315be0be41928da48b8723242ac85c305ae0bbc5108add1e0a3dfa2e1c5590aaa1574332866115b62b7478285e3144219341858263056636b43c185491ede08646f68ad90be619522acc9310af62b742f3857d14ce1d646ac8de7159e1d7c56c85c315be39dc1eb851b0a3e372429c85589cef170c56f858d126215f4533857b15ba179c3ac875f15b223246f38acf1ab20b4431e85a90b4614e47be83d30aee3da44c28f81144239dc39e89da9f030ac417d4f698ab6157419481f7046e276c5108f69060e04b4562841d1ac53df6498857b15ba179c28f857d14ce1d646ac8de7159e1d7c56c85c315be16342d185390a92156656d819d05f617b42c682d10ab2155c73b89db0bb61cf47778985083a0c8c7b48ac48b8724c42be8a670af62b742f387590ebe2b644648de7159e356416884970c7a3df451085c3130a16440fb857707a637247bfc66515b51d7e29f8ef907ae146a2e1c3110af62b742be8a670bce379c5678759092e156c2e185f30ebe276c5a7877b034e364c240841d1c2e2b127bec55b0aba0c2c0968e51056d3dee2768ace9ef336cc15c4f779a9a19527bac3d90b5136f60ef8dbc9ee71c6c36982848cf70e2c059867a9ee302fc04744a785a6129a1fac39307ea0dea7b7c5e50a3914ae29583769edb16641fd4f6b817a3d7a005c121001603b26abcec911be231c25788e480eb07846ab407380ea01cc2bb4f358b1e3222253c263095a3cd413b43c38af20ea425383c29ed318246c14f678b2e0cb432d4f658bc638ca729ce3104c2394a125c5c50b9618ba121c24b0ae6090a550c4e309e22a827b1c5e506a6174c136801e9ec3099c7124f5f80ce357a764cec90932127c24e88ce9ebb237c5678f5b897a2c2203bc08303e601da25ccf5b119212e44564f5b897e12f45334ec99d9223b425188c89d9312ac2528adc81d3041c074471f9b3e1c7c23340db81b63b227acc05700a60632005c00f001604841cf805c9e8302fc7a04f57891e13327aac0131abd3d4e29581bc9ea30f6c0444f4f824e18a41d1847a9e9b0d4c1c883689e970e6c23b468982121a2407b4f498c16196a78ac5490b49370e1ca83749af307c46bc428f80ca02d4044428b851e0a2c2e94a6d81a23d22455c00b001e0172004c009001a01721b1c03706a20d8a454c06900d615da3e5c1d11e290fde05a8d5e87e70fcc1fb8576895b0b4c18482ac87a30cac19681b8848309042568dc3095e12cc53242418f9612b211cca6d0472090425e84b91155090611c88c7097e299211cc4ab0946129c454420d847209042bb408b817e0f44035808a840b08142ae820c9e9304840764d5380aa354a7a3c1e303b614721f1c3e3082d01be03782390139355e0628d569e8b018c04a47558eaa2d6409e8b629e8727ec1838a469e830f640444f3f80ca027279ec139019611a279dc05300a20aba79cc05900b60aba79bc8cd15a604b4512411d823a03c2362c0d101dd1aae36286aa9e6b353c3634f338cca2a22798c2b90ad6121a797cd8708693cb620e84828e5b096c2d446838e5a1a0a39ec5fb061a37fc0d5873c9e57039c5724f2984b2078c2d24f27883a3952373c1751ac90d9608f80f08083010437383649e4b049c02e81df03b6088a791c0bf082d3c8612b85a49e3f078c1544f1d81ce2b7a78dc72b1b5a0ad278cc3ab09093c5e2768b069e2b06440d24f13817a357a788c26d03f60b1a0eec51f03ba146a787c0bd018a0f7a786c59f0aed3c2e06081249e1310742444f0782ee0b3243fc87f11013b966f98ded1e06074c7724f058bc639f2781c58b0a86168a773c87f1102138c19288791b123b9a43fc87f1e05396e30282929b9b37342538e5a90ff21c4330887e9e07199c43c4f01881e168a697c5151a5d3bfe2f1864c8923174424584911a6a0b3a77ec2610bfa1a1277dc5e31bcd3bde3028e709deb019c1654e718c8639c2778c1d904b9377e390873690e321c42f18ddf10f93b96062825c9bbf138c77b487b8546377a43bc267058d21d66a78d7490e338cc438864b098621dc1d48873083618e424b8ef110fa21d4772850909021c9477c887b0a2a1c7477d826310de098443686651de93bee2c68ef69df314fc2c585a29def199444046798cf21aca43ac5ef0bd621d426e88809deb39dc4404ef19de23bce1b08dc89de3192c2618877092e21cc71988710752106c77284811c2a19d422c87811c3617a42ff86010c0a220443d886d0afe0c3c32a4eef9d8609842df4eed8e421202775c2610d093ba637e83e89dcf19b443e4ee58bc2))) (q (ReplayFast.packedGroup 6 0x3a9e20290151f5536362c39024982f179c738431b89ce0c6a229c6410b22114a18dc6652066099c8148b430c26210c47780e706360c147e1833b067a385c3618d9903aa3cec1b282af04ba048c5fd431b961623bc25280e710862114133831b182e269218dc63d06363a1c7b086c518623fcc3248ea71b1a06c470b4c17863a1b0c7e18f3b06ca252c7cf8251182d40ce5a186652063291c5858fcb11dd40ae6a68da6a0532d0c7f85027862225926ccc03d0c86164474381f7036204c46cc50258b0a25e27f9c5911b353fc6332866916453d6e2c88e649d5f3b247ad8d569c8f0c2c18489a499db18fc2cb8d9a9997179c28f4b45894a3eca5a1c4ed0cd216342ec86131d5e3dfc81282ab05462d1431c841b09e211d47f8845f16863fcc1928e470cb6343417c85cd06760cf46768caf02d20304665832300ae09727f8c8d513ca12941738e930d8e1c846db8aa0968b0a8c30982ab0bb213c446f89ef08ea2ba41738e930832117c3638b43168a3baa757c5d90c260ac431d8eaf1fe2106c2788f7f08ea0aac151902708be17bc5a1902905a640ac132871d0dbe35d40f58879205f0c1c816c12d1d1140ae7e5888aa0530cb476f8d0d05f60cec12b8ceca04f3f2c46a4ff18c263fc42788f7f05460cb423a8ae9055627bc22f83071a1940963098b09099a3b2452284f1064a11d457b8db108be13cc58d8779156a0dc4694500b825a358a7f8c5d91fe2039c46f4ff1932e0a8c2534eaf91da0b5c2ec8613099a2c24764841b025a3ecc4fc84f10656409423a8af71346117c1848d1e8d3f402c16743e39fe21c6a0fac53f0b4d013e20d84a30d3d012e213842903ea15da017c04f005e00a402583e31d5d3eae2028faa954313cc5505025883613cc2788ab515ee36dc22f85ef1c4e0dac1b8844d1635408e20283ad07bd39260ce85e71c913f2e16b84a5025a106c2ec82631f963f1a7e1c2f910ed3ece31d85f1060e09947d98fde80e701cc7e1415982b22dd2810c2610b7e3a4a7f9c5d9136e2274775826105ce1b1c7f9501f8d761caa775c5f11dd5407624c8db6a0370da428f402d805e00b428f4fb588323ed280cc1910445405e28a8581075615b207fc0ff084a0372298c53f0a6139ae28a8e6a8d3f0b64183869e9a37184468d501580ca0fea809c2a3135940460f382510411403e454808ca01b3d3428d468784ca1774343500b83e20c0a804c5dd0c6a401e20c8fb69fe315a42dd82b28d0f10647f84007800e1a1a165c303059533be7f28ceea00b128c731442b894610aa801c5e503b9400625184bd11cd3ffe0a08b969ffb039c6184ffb826a3d4a7fcc1f706420b2a7fbc19d1d8514be300852e9feb0e9c2b64ff385363a427f8c5fd04a93fbe14d82769d7704b47d74537807a00fc29b46b18aea088a0d6c1ad0d621a7234fc5f11d7504be34f812e9f5f106c7d74fed82563a1a7f2cfe519e91a36346818686670ccc1a38cc09fd7008c01384389fd3059413d86cb0d453ede28a8fb6866b0cd40b040d581aa03ba0fcc70d0d9d07d60fc81f5003d3f9e0968fe29fcb0cd46524fe3861207ac15b4fe19b5234ba217c42f19a93f1e1518fc69fbf0c1c7274fdd85ae0c240f58fd89fb71bbc21c4fd9825a3e5c7ebcdb3056d3f562508e829fa700741b381dc9fa309ac00f4fcf9b261b742438fcd8ad60ada72ec4191cb93f2e79886c69f9316641db85769f8f098c7484fc580ce04da7cbc12d1f2d3cc63908d4f1e613f0e06d81369f833e5c74081649f7f34241b28c289f7b3de47cb4fbb8e42121a7dcc13918ed3ece7d986df090e159c38e4fb78bf21c7235fc2310d7e149a7dac45f08693ece31d87250e561c746d6856905750e6e1cd83689f2f12847cb4fb1883612947d7c3ab090d3eb61d58d629f570eb41f04fa996921b1a7d3c6d51bb139be2f88e6e841301f42be82089f4b015c028825c9f4730a45d7814d19793e862be856c9f3f077c12e4f9d82b2056c65e4f9b86aa0efa742c3ab09110c8e1918e849f3314542fd81ab1ee53e5e20d8f94974f31dc658813b174d3e561d484869f2722a40444f91817a023a7c7c19d1ddd30b67c78f9102a230b27b0c31b1ec10e760ee839d06d115061aa83688a3b17942a0851c985b3e440a28c5888e711cc616815102aa2d927c8cbe9027e2fea7c7cca5183604e46384f8d85460a6c5004f8b94060c344d74373807e0dcc00f4f8983aa06ea76bc0bf1ebd06de0db8ed69cf7183c73d4b4996922d1c3424f8789761294541442b8836121a1aec35d08553e1607e801e9f0317441618494873b077402d839d1f013e0e703801e8e871d0c0dd4f81834a14720eec51f03ba0692294cda90a513dee6808c1b085e33ea7a9c267063a0b3a6a2c2571a8936560fb8d949ea3019c0464f3f83d609940d586d7850a08c436086d69deb19a43308ae4936326c4185830713c526c6514830f13613b861d88d689dbf360c2e0864c9a0b0a6c1838d049d730a6c1868d0490ef07c443b4def9bde37ca1cbc44d0a620e5c1ba4e7f875221d2726c08d00d23bd26d2c1f11b49213e209884e85b7098c16d8ee086ff190c73f436386fe0d8a68dc6431a3534fe1d48d3e8d130334344456f814215ba70ac4ab1c99170e20d8e148a5709942e143b3872e14aa03bc3b300ed3ade0eb8f529a5f16046974ea985f2) (q (ReplayFast.packedGroup 6 0x17c4132841b063601c439a8e2d11f621ac2f38f830bb219942f882650c760a7c1838ddd07c61b7c3698e6b050a23d40d3853280e30c6c20d8f830bb219942f882650c7641ec71688fb0c7a0c1c33685e707c6012c3698dd9034e14cc47a851503563bbc438819d0b2207b412b8f5b048e147c82a80711f350c6e1688665063641e2716c41b0c7604b47cb8e2d1f791cd620d8f830bb219942f882650c76247445a81e91f0e04b439a507b8c760dd445a50799ab223ea37fc6ff0dc541be1cf84169a77106c2518e5f0c8e155c2ad871d0e4a34ea7c1cf8309c619a47c1866520de41de2638758a0eb138c7c1507389b63e0a838c40f0b5115a6392872b0e3a36b42b482b89f0719b402547358e6a1b7c7c186e2a0df23ec332831b09b62c5a836caef094a236a835c8fb094a2c5a834c41b08322bc2833c2d705b223ea832c2570b4d415e16b9056a0c707bc0dc4e6d8dba364c7364f218b223c82830c58f07f5417e29f8ab883eb162c0fa43b58b1e0ed2736ce6d09113fd62bc8ff4a0bb103c77c4ed98c7a3b62709ce130ca940ae81586b88a67162c29950558b32415282dc1ed0b22095c12250599b5a1e0c3718675083a19542b18488a0af04b472750558136091a7cac4a91f2934f64548d3c9d77129475d45178bb2099428b504d8b0e4132829c1ed048d41462b885a4a09f0a3c123420f841e15da826c58512f9412e20785aa9bff36a46ff504983e20972823cd4f055914d63068534892b379c1d884c50b8a05dc24a4517853a09de07382dd04ed08ee2c585170a7e183411d8dcaa08b0e8479150438b16145a7dac5d91f69410601d803902fd14ce29f85329d333a643b745358a363d3429a452b85be14aa81fc5c11b0540f60d586df0daa0a121bac4a506e940ee20d841915d140363be86548a67403429950398bce1d7c3ac4fa181ce1a147d04e5f8ede1da438e87211cbd40ce1478222a06312f41718686a0530e8420b4fd19f6e1df27d0c6c704ed080e31d81e9074e3e82100c5bb0402080c2b64fa98e1a10d27c1c71d0cea159c2434f43892e1d62749c42308ad344638e87250901305e21a8d870901210e048824c8de70ff42d546b98b0a195228bc53f0b491396323855b08550dd620d80e70bb2098c09682dd06ea121c2b585670de60ae2210c57304490fae1fe83ea872f3d8478881ba86eb098c2ec87250e5619d437786cb1b5a10d413b82b90c2a15a43a6404f8e42398a025c04f0d72012c60b82f91d52123c327404b80963e0c3328a468097184c21084750d72013c02585d90cca3e0c57c841908be17bc15182d304c63d0c4d282570b220dd42d28e930a720f8c3ad861c86eb2be432081ed1f92095c2c88577156e16a42d283bb07420e5c20b8375163a3cec1b88d108843013c210866509ca291a210c6b9009e012c2ec84210546199428b90331f51145e32081ed1f92095c2c885a90b4a0e8420b853f017110868198611009e108435c804b0bb2199442288430546145c7d4c9a51e87129c07388ee8a2f19040f6859104ae3f2473285a50b520eec1de83a11e463ccc11185170ba53cce1348fd09d270c2c7a14c179f063fc235ccf8320523e0c35c8fa905f60c0c168804f0c82012c2ec8c170cca2a244fd8e930eb21b3435b9011134a12347f94c179f0640c235ccfa905f61ae4332875d12951ae660b8fa905f6099c168804f0096176481c903b168a3ccc25d866515f22694073841908be404421a870d0d7140ee81890399f521d7417d4c17809e3ea41818c1705f53e467b88f910b5140de187830b136d39660f382511cb140d625d88eca067139402750318cca23ba814c665129540963bb86b2982f10843088c16a01f04e46134fcb80fa2ea27d4cf831ab23fc27c1c4ed009d30be8078bac809f19940274b47861e222a432c30f06222562176c86505da0bac476404f8096013c6178ff094f70be46ac404f9f06013a456c2f90993132c327404f8cd222b4027804b0bb2184c12084c916121d7431c841b05460aac4fc8b471cde1c9439b46bd8a2a160c0d586bc90cb25241778864915b013c02585d90c262a2453d841b1f960b443ae89c705560a8c26588ad0be23a4c13084a51f513f2e0258a89009e19a454383251dbd3f1e04d8242809f013c7c1c04b185f132c3ac404f9fe23dfc33489f91612291418d804e96930b4c1748a4496870bbc16b8a44809f222c476889d009e237a025c04b205213143ac404b9686012c33282e711dd012e332902900960a8c30982ab168617644fd8b0b04c217c431c841b11de3a4c25286c71dd62d2428a8b3f0c921d7c58e4b45826a36523b0cd931cbd0c6e16b85d9083604b45a2404f8bb2013a025c665009500be18e826707623fec09a84c503fa07ec24a84eb0b96109c214802f1f05012e025831b168621144218af905463fc447780e70ec22c2c7fd8135098a34d23b0c5ef08be10642ec84a5086a1c1438687210ec236dc30e8ab70a72373a59acd0d06ca30ba025c665204a184c18d847516861764422884315f2291c7f8841908be17bc31d82d304c6391c31e859111de3f2c0738fc716161b1c1d884c500961a143628b34a04b19948148613063611d45a18af908be40941d884c51bce1714477849501ce1b140bb8c2e87c718ec36e83e2a04b2d0c818404b8096125280ac60f1b95) (ReplayFast.packedGroup 6 0x1af63048af5083a12ac241448583ce094435e432391d604ac5a58323074a0eac1d48ab3150a380c2028f6b07be2b6c1f083610bc2106c07384a50eb61b92191c6530a962d2c4a382eb03660c8c5428adb0bc2106c07384a509121c9439586750dde1b2c3548781087205840b28361069601e48118e91156616dc35c432385d615f4254807d19da12141a687270dea1adc1e4820506c2067466541b39696251c321883f10760c146b889a103ee06cc1338e87025623ac1918b4502622c1c19e8e6b074a1d146768a851b320ee427a4ced895212147408d368e8b21ec0d883b4864735c44d08329036727dc155883b107e0c3c5908d71134223ac5a58745064604cc098812b053613c457a85fd09da2c1c20e859703ee0c144a384f302d205d45598249049a0eac78981a709121c9c6d48daf00fa2a146768d8f03662c646bec5811af936be19e8b888e8b0c3c5908d710e8a26826b8c31116420c343ae89f68e8b17343a24b4b969629ec58f4bdd8bc2039c13d4bcf81de1b1474f4bb5897e15e47184b4b91d6177c5d189f704c218d4322854b09da0c942788d83160e2bd42798b4b0956107455987251b4d2e8e3228f7f0a952d2e304860715ea3c9c58c4b41826a2c1a59fc6450a952cee2c383110ca91b9624b8e6315b516d62de85b5062e1b946b84b3196620c1c4fb4b3186520c244d04b2f88ca2c8422d8b00949b419c45282ef14a5292e2c685a2949312dc6ab4a41864a360a51cc57300d2021c7ba4a2f8b46169406284168a1f2f442878bdc944717bc5da446588ca012a50ac59112b7095c838431592b60c544b44a099bf6128c70849b99fc21c9a4b3c07d1745227e7bb874a8d07179434147078a9216aa341c58d0bfe111229dc6830a750de61ca8378888b152478a8e1b0a9a168c6d7862c850312a422242338466290459782331482292c5118707145e0a0451c841d0cca29242f18f650c96282424b8737113e1c94377872f9de61b4e07385e108710a0611984db148108ce1198a390cce13b452642338e0e28bc140823308b6288a222c57d00fa34fa140c499144508ce119866d149108ce3698707145e107444f8a230b1a3dfc27985ff1b1226e450a8f67060a05f40b785fd1f06259c39387250e4216240c286c10e2a1cbc282844508860ff41f385a30b522f3c7a7824f17960a041194a4b94962cc43358a40967312ac7c14b318cc22cbe2718a4c8e0f13c4526866514921c1c520846b0c06386a378cddf0de11d6e7ed87248e0f13c4369c66714991b3680e80e708363cba35ac2610bc21c6a357c015003204da11ac1d3032e08d40dc40058d361abc002454b9ec62c7c3308b208a6b178c3254437843a3daa18dc07d0afa1ad211dc23b167e176413f861305560a7c13a85f10cda012c18d875904c20b4424b8649098e130c21b80e71d221b3436386cf0d6e1a9c29a8a3f15060be44a2807d1ca6059c4ce833d0b223e441908ba28a6b18e420d8b310d0a047407880ef0d8a2ce459d8051002604ec0448b2e886f239c31c841b086e2d2c7c78d84886f229429f854b11ea145439e8eef07ee067473585410a3d0c6e59f823b063619b4025826105a2176414f85f104fe14e430c8437092e192426384c30da6237447386390836361429a819d11ea145477746d381ce3a44367870d08760d846f4461b9f521b3a21bc75904750c6e20c845f04762cfc16885d9053e17c418d861d0eb61c1c3648ec3033a179c3ac851f092e370218dc26104762cfc16885d9053e14e418d843701ce186c748443788be19b4025826105a2176414f85f11ba6230c3ac84c311ce36dc369872486373d0c11dcb3f05a2176414f823b08be1064130866911f6039c74886cf0e1a3ed421b849720d612ec1b08f631522103c1d883dc847708ec18d8f628477098459f82ff060607c430985d904fe0aac14f85f10c72106c33488fb1f662cc436380ef0d8a034c7758019059e1454594823b16052cc620d863901ce3ecc59885be86372d04334831a968319a458b4b3f9ab2176413f861305560a7c334826111f60b9c7d98b41167e1b1c775841b08322c5c2738b029f670b9c7484f9d9b2a36d47354e4183ee39027c3c19d04093e0e20e8da69deb01640c64e7f8dc619d425a8e7e9d0704b4682c49f1e3118362548e82848f16440f68257048d08962c881ed04ae413c11242758cca01c413a866d15bd09d6332807105623bd457382750a670bec6ac42758cca01c44688ef515ce184c758827f055618f416b829f060e099415885f11f0e125c2618ad720ae04b436f8fb30d961b5475982751bb22b340ce81a71f060cbc4c58d0518e614cc3248ae30b1618340394f878cca01c477a875915cd3e0e2c881ed04ae41dc123d033048d3bd603886131de915b61d4856c9ec719b47f84e6b8c863fca017c4db005d394e17590109c9305347ce4e2d8c823f226ffc63d1cc9369617c8da48ec7177c7294735807e3d8a384c993134e0dc44be46d38d961c2413a8e490c39186e0fc8fb48a6717c46fa85170dc2186c6ff451784ca40f46fa431b89aa2c0a038d0730cd201c214ec4e3009501c683a866500e22c5c33288e7053a25146ee86df0d96145a14ec66511ce0b742ec85f1053a145c36386d11a9e1d8c6fa899d0b22095c2d285a90a72187423287590a12012a038c5d90cca)))) (q (q (ReplayFast.packedGroup 6 0x39c618833d02d2302a3f3c839063a3f0c1bf84df0cc2199c56e437f89e20c7470b837f10762b9c7e187cb0fcd20ee18e8d9d04ce380426f837f09e2139c41c8fc301e22c5c59184cd1d9223ec07381851862302c19d8ecd0182306a41cce17063a1f2c6ce81d509be139c41c87e7099920e641d88391ec120ee7728397107314d418147e78a9236123f1cd95036606ea34fc69f05911916313844886ff191433585e504ce0c7427384f11b3a013426f8b0b0c22381c68d837f1ea600ac56f8303099a3b2447780e718620cec19e8c1b1816096c76646cd89621b32026c31d1b3a385c0ea8de1009a0aba3ebc8590cd221723e4c6650cc2214a3c2cda90ec91d6e74c86468a1f3ccc6a444d58aa2154c02e447b89aa1fd423d8045009213c423b44d588f6199c3f7447b8a0e143c3ad87ed09aa0114024847b0fce14d43f984bd0f391d6e28787e7094a1e723a2c5930c0e14da287c50f09c21f8a287c5070a1a00fc01e84590e8a138c26f84db0fea1fa43f685f5083a369c81587250e2a110c1b882330a1e0f9c6738283045e1f5c22687c88a1f00e419e850e8e8b00fc01c803b18a631541f38bc487e3163c1f885a28a5f150c29743eb84ae35942d4809107d51bde2fb830f1bb119de30882690ba50cfe2c48265060e17f40d5866f0e721cfc36e86770db237d419f8d7e85bf0b7c72146e9834e210a35ecf3b1d9916ee13085e105363dca0fdc58303f515962fa9058892b18e420d85e11f410f162f08fb285b70be40f88ea10ca10aee2bd82f70c8d0ace1d58f831bc60fb2118c41d20b239b415d877b0aca1952045c41d1d0900a62dd86bd163e0f1458380291bce0f1458380290d7a2c7c26288eb0116290c2e285d51a8e2b6c09586c504c60b7407382b50dbe1b2c13b81690696125460040298d7a2c7c2f3808b1486098c56d85e111d60b7401482b30dbe1b2c073827b033a2a1425d83c5160e08c438682db0872106437b42db86c2147a014cadb05b6022c52181eb13420f1458381e51c5a2acc12b88eb05ba098c54286e91642178407380290446067413d86c70eee3a2c37bc4e715e90d5605c8416805316441e28b0700520d541fe872c85b723ac542894700fa022c52182df03d208c43538adb09760b6c07386e102ce1adc1a682088dd30f1478b46bd878a2c1c2768b3e8cdf17e46be45bb878a2c1c0458a43061613b459045178bf6145a2dcc2db1a823a2a1e2c08b148623ac09682310cea0f1456d45b3883638f22d6c5f31bb50f2e18585f5083a0b5c096848920b23f321e3c12d078b129473140698b7216b42d985bb04a900a611886f70cea022c521883f00f200a41e088eb09763e5c1b78b0706c219041e584d30bce356428f83c5043e0f1c04683a7002a004c03483b515650f2e11886f700f223ac25d86750116290c7cb8b070cde193c58f8579079519be11886f700f223ac25d836f06c219d40458a431f2e2c1c1e283cb878e0e9c2758ab2878b15e42be8b1f128e179c10f851e86df0f2c2ad83c486ab190469e42e19b6206ea118c08b148623ac16b82e1163e08c436786e304c612b44d0859104ae37fc79085a907421d642f383cf15b6178407384cb04f60eec0ce901a85c3022c52186e305b20b846ba8ba313ed0b860458a430dc607ac4d088eb0116290c322854b06522cc44fb90571e2d0afe170857b03d21b8c3b984ab025a191c2d882b884631b8c4a3808b148637744fb823113420ca4590830b05b508c6371808b095a290a0fdc3131bea06ac6ea8230836709b40fd82ce811706040458e8713ee0a6c155832103662d2c4a3883f107623ac7ce8591150a3e444b3408b83662d2c4a389a103ce09441aa866f1642161c35e831d13ee17dc2a588eb04c20a6c36b81ab1632022c1a786e90d6e082481c8a84811726841b7866f0d7a0c744fb8b211696251c15f858703ce06cc14d85f704a2098436b81ab1632190c2c5857705561d143ad85a901162e723adc36f134219bc35e831d13ee23ac32181811696251c1288b210bee0aac14d858703ce06cc13086d703562c642c587450f0a04e47d2875b01e22d823c2cc6b16f21d6e45480868e8b1af418e89f713420a6c4758b4b128e0aac1288181029a04ec6358beb0dcb3e9407846bd9696251c4d08251030206cc47586bd05563cec7a98f9f1d9a07f46368ca11abe04ec5cf46bd8cde2c844d086bd0efe1b9457a8d9d13ee17dc59d46e58cde2c844d085f516751af63378b210d7a2c7c47589a10b0e0d545a5894704a2079c0c081b3107e20ec35b86c1041208c454281a70bce1d643af8fd3163206ac4fb8f53052207f40fd8f848d7b2cfc337c1810cde1a2c155466f830219bc34589f68cdf0c945a58947134209440d9827f053633ac6c186071632356c670436f93420d545a5894704a206040d9847913ee0dbc1928cf11f4a368c75c436f9ab2152a1aacb4b05ca251a191c3a919d906060c08b40835300741be41839e2239ac71283550b8e07720c0c32316420c944758323164204ac0d98643107a20e435e8b1f0e8a17a430486070c162bd458c89f70eb6163476f8169058a0aac372857705361c941fc8ca90daa342c3378183030237641b787850352367a3adc7450b821af43258b1e8e8b0c8c6c18b208d7b23ac1918b210256360c5a589470d7a19d43b98dfd15b5) (q (ReplayFast.packedGroup 6 0x17544238efb0ffa13a425a880707fe0dbc3e086f88bab082c41584d9106e1eac2ea87fd096a1a8c40980270046119421946a3841620ac26c88370f5612d424382d10042008c35147c18d521a860c281668bab1e3c42485e70416379c41544878f1e3564424420b8416204c25287aa8417082c3d541f9883617847f581f904f5082e17380210046082c2ae855b0baa08cc09681650d421c846a784870b7b16f415c45d5841617543e0857d0ffa1e3c42485e71c6620dc01080231026106c2f08feb0d47061475545d58f1e2124010802305f23aa4326812b0baa1f722d8c6a308361bbc7f5420b8416178440945af8b6216bc0108023025a059479886a084170084011820b0fbb059435186ef10261f3620d8fea8417388c403820b09e62132105c20b1042199c26f8836841704ac096823304161f7418785f70c72009420e87cd0caa157c77747cd804e008c3be86ef0872204a105c78f109200840128e8708f23d4c02687cd05f20794410858706221f0410585f5204a1952711c12b025a08cc711884d1c5a1f74743804d0f9a2084717c311083a17d48154e2d8bee0c3c815841b1025388e7118f8309e22082711c78f1092008401380230e4e1cac37a86a90c1a059c3fe81850bce38cc41b4e178bbe3b0a708c6ef0d963fac2de827a8f1f1e3c33488468f1f1e3c341866110991356085811117c900b601684d48a1f00b42874683805a1a0a222c02d0889381e0168f9c876b00b41da4dfb805a3cca427c02d109d36f60168dbc8e6b00b439a4deb805a3c92248c02d0921108e01684229a8700b46a14471805a11c259ec02d167934d60168d349a7300b469c4d8f805a363a6b3c02d1acd35860168d60803f00b400f405d805a017244fc587113d165e0d58596862b0c5418c83171375362e01685cf04de09b40f883b48b2f19bc6c58e8a8b2706fc72581d70c6106ee2cb859303750b8619482e09a7718d469d45b38c7216ca6b8cd711c6908c62fa8230913f17d444f4a098bba28226f1d00120d537062c78dc09b3312c46cc4de18c863902521c49f148520ee332883a8b6b161c2da4ddf8bb2397213bc5e104ed376e05d8ecc81ff09ac07f4dd5823e048431847638c6a1d8a6e3c6391cbd37061d68ea69b7f12a47e04db58c6a3fd213bc26304ed36be2f08e9086eb18e41ba4da38bb639ba199c3331fc90d8e01383629b3b12f471c4d9b867a0cdc6534d998bc23a72328c5e30ca135fe24d8de30ed907d678981f49afb373c70181e10b1e0eb47d580bd1b2e39ac12e4d719aba150c79087ca9aaf00b479983b886b314bc6f985231bda3c0c2a2823506b23c3242ac5471bd5094e0e2803302160e3c129468d81461a32417c82f0f6212ac42a473b8c22040422b45258a4a1cec1f44d49852239a41494599813616641908e2e97a7008c0108b5a845708ac1148ce4844f2f5c5e9822717b512ce2598b23096a23ea259c4b3097e23ba69ec24f0b4934de01685cf1b6a366a696c017003604da68dc1f30106088a21dc10b01ed10ce21d85af0865342e016805d1b7a07843164075805a031403a8dbd0c5933c62a48f6e99db00b401d8dc699d717742518e11085515162c5840d0a8a168a61acc3509fa14046034c35986a140c6044517860e145a5bbc14d02722dda0fdc1eb03f5339e0d5866e99c316342d24cdb862e07ac8054ccb894a36da297c58b0a5d328625185dd0af2384439b4c6d82020a423bbc7770d8d1f261a5827c805b3784016429d8c02150c315402d805a1f2414e4c6b98122e540a08c6698ab3c6c2414ba38bfe3d9a429cc0b1ffe31a2217ccc9085e302a3ebc4bd0d0d0a766f0829d005a1f5a40bcb6317fe04ec5f6480f8226307a14ec29d09c6203c3368816853b214c14e84e300510a7614e88538cda00b43358852973f0dc46b94b9d8b8e1b0a016c5e700592d2e01e803b0ba2172c14b4575807a00e42ba857104992d162618534968304c41378d94967f18f46df4b3186e62322590c5e51142179c33488a28fcf19b445041ad8fce3b247ae40f5835a03d2346c68d1e892c7e83684bd0946234a58cc04503192c1e33287b095eb198446d465b82de196a21cc41908712b6e56d8aa909562ad256dc4b7093e2ab2559cab314be12ac52c4ab3895212fc5564a858a160632524c3d91ee1290e25a84b7150127de1878954934319a450049678bf6160c1898f3e895f259c46888fb095e23ba4b3c96715be12f45914967896e12c4573494780a20aa2475c0c11d99217605e80091abd216633688f8908719a4547483f8cd223e241ecfb70dbd09c6138827319b520e641c80288fc7199401443eb8b220faa2b9cf2b11f10e5e1cb85030a0234b21cbccd509fa334a1bfc8fb01ce2b9a0c0c5730b49013e2c88e22809b0c74278837f1c2e36740ea84e7055e1f8c026839705a2137c02786650cce0602027c12b1076060458a88f915ca039c24f818502c2013c350483b8cda20e60258ade8a97152c3338f630cd62caa0dac1fd02663d4a026c04d0c22099c18e8e071b3a385c08081270fc604cc09881b48fc70c746ce811f024e013470b81d50c22099c7038101059e1f8c07f81fd03691f9e5248ec91aae12c456a4373809600a20dac611036a0dcc749437f863a099c2738e0106fe20e40f88fc301e23d4c3f386610cce137c4768eaf099a) (ReplayFast.packedGroup 6 0x20045fd40eb81d61a7c17f4213842615da407cc25027231ea0afc815101e204c5ad815f1815205640a8153029e055c5b648159f4605440aa8b62902705747248b96901f2e2c7248bfe872b0e541bd4215842a15da406c141172520260a8815516dd201e0a6815116ad20060ad8b868fff056c5cc431f863e3a323fec26f003d0086011802500422d723f8c60b1a9100d601980348d2702bc3f840b38fe202cc3494041804a0e240204035806a00c45e147f780661fda3fdc03117891fe60b984568fef00c45e04791822e203a058c0390f2101fe03f8bc901422e1a056c0b10fee02b40538b508fef2e4c0508bcc816302a405880a316a91fc673b886f17a901fe05480a316a50186030807e86870d0c64f4107821a041a349c0a51799045605280ab16a1041e088810718890426084811517c503a63a9869301d11fae3328aaa8fcb074c0dc47558fba054c3aa47e1803a07723efc143028e2d6a3eecde5102d0006114800084e72d6c5c482731709017e030805f178d04966a981248fb72ac450989790a2e273a3ecc879067e222a3e6c66711cd1f2627188a48f8b040c0bf435f9b1e0d7c00f445188a23b923e1c41d1c4e3e0a222c5e5088901d630080748f83363c6b447bf894640146b786948327064c0d241178222045408b8bfc8c37098c073861b17b9065628f90030032065475f47bd86c2400a3ddc19b003d1ee609682308f6b23a471988ae8f5f2fbc62f814d16f91eae0cc81bc8f4b2f3464b822919451e862fb85f30bea279a3cdc17f013613d23c5c2630f151e4e0a0813b18011e4605b805c8f1f1e3c65784fd19591e3e28185011a2500ee01d803d05211e3625287888f1709844db478984c6106c0968f310b611e1e77e87048e33107420d892c8e2f353435c46f99ab6066a379c2991b750a160d385f705091bc6096841d18a91b360968f188a23144483746bb995232341398c008d231a142d84009801222ac09b405b80b6015c23b45bd8b0a195474585ad0bee279a2b5c3891d6903d636e8d93025a03d4241856b0b7918b62f086cc89cb177427242b783d60c5c15b45639dd21c9a0ebc2e7204107560dc81d503ae18b22afc6690051146e29f851a887707b483143358216119c38c843a838b0b34768826f076903d624f8874812b158c2af8d10800b17942e94003878a039c19a4001838a001434880950002000c07a46b582423d2a352c3171d351a8e1d484a9090114de35a877a80eb178c2a18ded1e0614dc6dd862b073e049c03a42df825a0b7a347ce03099512ee300852f0a860dac31584590885114630085431bda387c25d8e0c87f70be4321858f075a10146e78e0303c2097405b84a107f63cd416084508b631c1436385e101ce09dc77184348b5f3f5c7d7455d89460eac6758faf0aba3de2097c12f0d1d15b631e858b0aed14360d78547202912ee0f081d31b950ae60968e7f057112861d68f0f016e35ac1fd43af8cda2c0218dc66b160509e631c856c84170ebc1af41fd8c8615dc6b481fd1fa6007a102c021004a009c0118c1116ba0f6c60741f983f20814105827905de0c6a13cc31b04f212843c542798d0609e4250c4ab0042009401185dd0f9a1c3c35486d10f92059a18dc7870d060c6a243c5ff0c5d0dbe0ed82a8863719843da420b840a082c0fc42798cc2206a105c4db0f1a19843418832840b07e433084e310ad07e6105850d03f22054105850d03f2136c41682050f860c6c3ff84a10bce356473e82d104f10c6e69882d105f21ebc3f884a5090d09e63d784870fe1081683b87ff1ab20b44012802700461ebc2f084bb1c220c6a0fcc20504f23d942f18515004a14d4326849709860b440fc87930f7e121c31c841b0f76138c3e285e10be63bbc3dc86051dee37241abc54d06ad07e62f1864d05a214d426184971eca009401380231e0a07e43f585e104c609ec367870d0872137c40f41f985a20094011836f03f21e6a1b7c2d10042009c24387e10bc21f3438586f519e215241b782190de5121e0108023025a16bc2d8816484f308142f18021004a008c3de8f050a6a19343f2849709860b4413187a1101a04b42d78fe8840b1a8c7b285351dfe125c26182d1040a14d426184971eca09e43fd841b0f12386c24386830bd218143fb88010fb21836187902a84f33bfc16885350986125c01280270c1a1e9418d86cb1c36181413c87da8c1b15f401080270de23f52102c021004a009c01187f90f4220342be860d0df21aa435d8167069a0812351c5070a691756377831a8a1b082c3c888510baa11642358819104617e428684870d06202442d83711ae61c5c3c085490b462cec2c887ce8d43105412d85aa8bab21442ea848710a11756404854909be208c2cb87df103217942ea866310b617fc3154663861e3a2a2eac77d0d9609e60128023053609842f082788b2f152430285e50c5513660c4818b00b9121e2a48dd287ff0c642cb41f984c607e2105c78f1092082c41583ff106e130c26c84870cca21321ffc7ab07fe12c440943ff841620ac3c7884907fe1ff42628487109a198c26cc535108d0ffe243884d07fe198c42343ff8f1e21241ff86a509b20b4477f43ff8042009c37a836f07fa0ffc403858f09d315242d144d98f56008401186a0890f1eac105882b0f1e212401080270046136441b848705a2))) (q (ReplayFast.packedGroup 6 0x110454dc28d10eb199c52644418882077c43a866714a521d60ef885303be110416b866711f5214e27c84fb1975110633581de851b34742808cbc84ab198452341df90ea279c5a48d1d197a0d341a5833d19e6342468b81df051a313412a8af716122c8c39488ec84ab19844298af9083a110413185df04a921d643a89e785fa291a43acdc515ee2c245918263061608c409688ec90b7214c25588ee90a719845854849874623e2409cb4711dd031e20880c6900f204c6234805842e0a5479145a7900e2f4213aca4704ea27ea23dc8cd0932238a237c2950b5111b65cd8c15029a326a225c66511f51126042841110a110c654484a916150cce544807d129506ee19981bb19610e8e46888a500e222420ddc333037633ba15ac3830712348a055c3a3073e169a054c0a9194a02ac5cb40a9815e02a45d0423f87460e7c2d540f589ce03d421882b51e16190c2f1885b047d10c622484f11092112427889e708da11bc07a8449115610c4429846d08de03d445584310cc211b423780f5115610c4301844b0b1e1112218c44909e210c4585444b88920ad402689f9061e17dc20d8ab5035a40aa218c41b09e2112416884591646252c25185dd0d2a1dbc3778ef308610bf63308a44856b112c297844909de13c417e8a9b08f620a440288110a6a132c1e084970bc60b4415a8874953703d4237846d11560bea17ec44901ea11bc23684cd05fa003400787a9026e021c0768f0b06810ad618582b493cf21043308844906722ac181481b8836305a160c26f05820ed2224c60310360134366423f8c8611bc301846d047e20cc1618448915f04b42d7481b89e2199c07a846f08da116417d88ab0f6e2074277881a85fb0bf4455c25904b6017242dc2bd089103d627880f49093215c56f47b58ae216a2306c5f70c1916ee28a85fb061a06ac2dd40f581ea1cc602686f38c061b362a48e1c81eb139c07a468f8b22026473340f585fe37b429a849701ea1bcc3338a21159e2b6418586cd0d1e2a5a366c5f30d721dec6c986cd11911bce07a82ff0a6a125c30185e308de0b4439886f30996380c45d8aa90f12284a379cded0a6a125c2f1860305a2132c1e0885b06160ad446f88291092164437989968b6f0a6425342b5883636dc815872b0b6e17cc6d682b5025a1ed242dcded0a6a125c51b8233083617cc815831112ca22ac17d47318cce03d617f8535092e0b4422c885b14522b7c56b84cb11a203d47018a9c81eb04b40c28e8301ea1cac3988dad0a0a3f8c1fe87471315216e17f885b10eb291c5858535092e178c30182d10f1223ba42dc2ff0a6a125c30185e305a2116442d84cb1c06230c55787891435216e29a85e30c060b44265885b05f622ac43a88e7133a1bce2a480e70bc21bcc2534875a03a21d43958dad095922ae2c88dff11030f3c2d448758f1a2202437d02f12bd216e51f862d1149215e3308adc90a7198458448519daa16a2426c41b1b424072424c5a50b52104401646a59a821a9240dc80b108a18b427388348aef09846d7423f8072206a11bc237047e15da423c665117d03de3a980f7019a2fa241bc75301ee03345f3482189ce13323c8cdfb0525043608687908a9f18e480b431f85ce3a52129c60b063d0426086810883a3076c0d241a38a9e068a0c8c1d10321009601282528a4b1604292475b8bbe1d6a242c30d09091cd63218734901322a44044037806e2082419c44f02fd205e01486651071202640b8d5e8fbf2c6c2558b0486870d0c40484bd09562a523aac0a3015e2f5a18ac3150eaa29441898a008eab0c544d6415d960e1eda0abc75502ba055c605813d17e9055e0ab814b17cd05763aa815d029e1f7a3aac75517fe055c614475582ba32f409c8c7e86831d541a0883316ea056c5f34833829205145ad41a383463dba068c0d1026d20b666b834d1a0520ae0cd8d8e90130d0c54d84a515590d0e45b88c1094622e20a9c34302a51ffe4048cd70ffe3032411c64b05fd045668d82fa80ff045403f481f875233aa0a9c153193d0d8e1b1813b02722d82406c80d17e2207c632480d901a207c09d8b68901b20346034819832615da0aec15d02ae051462e4817842e15da3abc8171bed1a4e1d68f6c8adf177469d443b867e268a1a0c7570eaa04fc0aa8b58822b02bc08a41ef83de088a059c693016508ae21d8e350445054e1a283411939051e115881881d7054c0a38cbc81a703b406980ea87cf0f9c2b747f186521fc22f8c5df1b9908ae11585f1180d08ae1158818903702dc68547558eaa214a40ccc85186e04e4669422b82a204fc5f842278456089c40c8cf482af05440ab813f17d92056180815e82a7054c40a8baf027631fa0a9c13d02ae054a404c809187605345dc48019002206c0aa815116bd20860198c52902f205c5bb813b16bd207e09c814d16fd201e4038bbe90372e840a68c1a903308bc66f47df828631a22f8c14518c917b62f785f10bda279a3eec049008a11da0ddc3391a1d06460c881ba8eab1d5c5fa813b16d905663aa87dd0fbe05645f3481796ee2fa21b1cb79029a2faa030c81710320d8c0a080611d8d0d8e62c8c6118b60d8c631481997f630145fe83631805205e5c78b9117122e1c1b1c1cd06c520560aa813f16f5054e0a98b82828f2e5c0a38c6890272dcc0a68be4845708ac1134801994a) (q (ReplayFast.packedGroup 6 0x3d4c07389fb166e1e1c21a40eb883203aa08dc9fb060e1a1a035cadf08322c8c2ee84af0c6a1334269806b0576252c22989a501d6291c0f88ee11ea6162c4fd8b1d01db0a6c130830d1f3103ae2ee82e319e2067430d406b88321dbc37780e70869002e0b8812501d6190c00585e31dfe14d478284511d4a1f746a9805b00c2132c04784eb091a122c2888e6b04ba1d5c2d58edd057a08c2030c4c51c0e0fec27a400b81d605c409280611aa6016c005806b0682048423b80ed1682097411f406b82e201840058d53024a023c6af806b06ba0c0c0ab4083871a14f438184028017049426684d3091a046c041805b1aa61ad400583de82371efc269408386060562030c0eb0c8605c40928d531d4a018427a84cd0b1e35f47c9834080c33a9402d87dd03e23d4c09284eb046e0ec47038359037e018469c83411a8e087c7c080830852109c3dd406189d607c47a981251d4a08dc1ac83950fba381c6c683b100b60f8c22c8497091607d46b480610b3e16741ef8e0f06c21a7c18286550efa1bbc42b80e70865018675281250fba13ac11b81f11ea60d641ca848b03ea354c0ff823f1bd615241ac805b0fba381c0df8395047e11dc08d8105024a3a943ab8d8d07820f8c1468e0f0b561a7c1eb830502fa195403f877d0d9618cc1a4823d0aee01820fac1f107b60f64041820b03ea087476887fd059907d62d485ab0c46187c0fa42379aa61f7426984b920de34e41a0821d185a16ac31482b683eb190c2c585d3072a09bc136835e81d705c4092828b09ea03ac31e8535080e07d426584771c060eb408d8fa5046e1e6a0fac5351dfe18f42658e0304223cd2075c28b09ea1334320852301d63eac20281f481d704940b881ad1aa6023c18080ea8c830a2c27a84cd0b1e05c40928d530a46101c23b81210682055c10e8e031f250a2e40a8eff05f620542f18de70a6a122c2468eff0c8205c40928ea51eb62d445a9871d065e0a2c30285491b752d4e723902696a313ac6a98511043a1c1a40ac12502e220547528a6d85fe055a40ac171024a134c75282ff02b21efe1ed8dc88d4b164412b85a886f317d42f98af286bb016c6a986b500160f7217ec3170d4a0ab2118c33b0e3905c60b888ef04622274321813509ea19844768eff0a6a0b1416fcf35099508c60b8826311de2354095830b05be08c446f42df891e14d405b417182561f740b884f50b1e0b7c56f8b0b094a398c392872b0d961aa46d68815148e190c17e894b05d61efc1bc8b2285bf04943ee8d5302e213d42c78a6d05be190c17e8f5f06ba0de677f853509960b14644435d9eae0c0c0af42fd8262190c2c78d8b1ad20d7476e83f085bf05c427a858f02ea34b416f853500ea132c1bc83ad080a418216fc17102562d4416f82fc96a305dc0b88175025635941468b5116a52056252849385ae000e13180031d1105c65368d5302ee04ac0928641091e13ac09a84930a6a20540b88a47095e293472382ff1a2d20567ad8cc3102905c617e8b430cc20c2c57b8ab502e2268a259c4b306663d445d74b559676409472942df8cc20c2c57b8b091292159416f4b53946e2914516896509561eba5a8c66115ee2c246bb89a282e305c47454b4d861640aa3d7c311113d1e4e46a88ef0bea116445d906f1d163c0c3be88e90e2a2e7a38ec7af0f262e3409c8b6485db2ff45c4814118b50ade1a68349196108f61a68349179630fc0008c9282e3350415b40b785da23b2036c06d016e05c411e809c8e2f145438e8fb70be62be21e5c5f50e2e0f2a391c72316752d2600e8dc2956f099470a45718ae2168a54dc0e71589279e255887b86e21f0a43acc79184605045d4485b934a0c245234853961604b452348198212041c60441958fc206521ccc3990a81189640c8cf08c43189431085d28ef313f462140d180ce034211ec23d0521193e42d8b22896712cc54444b989722a1c81a8adc8b73116c46c456b8ad623321c1c38f070634a22b5c4631189112e3e5819310f5110605f8ec4885b2b9c22d8b0283eb163c6e088a903ea1de2208c6651519103622588f687cb107481d8ac487c717d42fb89e4872f178c77b434b988e333c21f8cd4868b098c16983e2838b199457640978c9e025a04fcb2f159a118c22d8ae4812f025c0e2809e85db1984477428d85d20b9c476409f813e279c04b84eb051a027c169854b068a198457c8ab705da34642978b4c8343068467843459a3a2c8c1858d1702f6313457b843f1a320bb61c88dc8851b027c4f3828d013e025c1768661095d0bb657b8b2305da13ac55a42ed92920c2c2dc428d813e279c2578661012e13ac146809f15ee2c8c55a830b1d161dec36e88ed068a0bb409f8cbb196605ec620843f196e0e4465a842d15b90d16095817702ea3f8c6b289a285db31e47f18e4f13460c9c4fc428d813e2d220efc411081a017204fc097013e071609a8d38813f027c54d412f839615aa04fc87510a5025e0d681df051a071427a83e5197a0ac419e834b069a345c6848cf302f605f40bb83211f3e31345ec8c7f013e02f4066809700c603ac097428d851a0bb40ef81c5838a13d2146c1ad051a11040d681df09ea07141cb8f71068a199c3358b97152223ec03e8952838b190c0f88d8b038a05dc71f44418882077a5a3c19d19e12ac679a84f4888335f427a41df83be) (ReplayFast.packedGroup 6 0x46c544837916162c8c17785f086f32c8c0f884d31ff626944fd85fd061a2ed43b786d51bb2069c0d58b1d1be6152a142ceed0d65025e08d83790992025c120c3211cd615d47034097850a025c1bc811b0482109a264c11b050a025c1bc866500523bfc32184b9858a2ac2213c66500520f8e1fd84f486f31f8c04b8285099614d21b3cd4d0b59090608d8097050a0be429e84c8812f0a1408d854b0482025c1818ff908f20f8c1b383590cc2252458d89f9134606ac5a7409782560904142854b0236002c18180970a4a3b941bc866115ee2c244d1841d16761ebc3bd84971b2612e204bc303099e1984420809684830a142a5811b03e209047a983e306ce0d64330884113f22c6c703830f134616b40d58fa70ef90d9e3308af716122a1c20e86a30e4a1b2c28842418a9604ac0f886430482198457b8b090bea3cd455a808b0b0a0eac39386750dfa1e0459d8e8b13460c141f541a1834237241b3801e848309043308af716121ebc4d1859104ae351479085a90aa2105c190868e876f0eac6bd8f82850b046c09a828509d63aa41db86650052178c21d853508a2109c2468e6a884f0f8c31b84270aee263c4bc8959133e10642f0866304c23f422bbcb3b0efe1df435b86cb0aee394c18f89c68aef0c7c4864285823604d4275800b0a960a141818ed10ad10a160f884d31ff60f8c3308af7156a268c4fc831116760a6c13083ff0efa2c6c36a82851be515a62a48cf103a218c2045caf71612022c55a43fb8bc63bfc77283fa8a7b0edc32181f115610c065a08321060239aa292cb41064239ac78885751b1d14464fc831f15b9134e09a864316820c847ad830183660c0225ccb091082190c005812b09120eac55a8f35058a025e0b4809681e703cc75644958b22388469b448b8caa1df43bd87610b650ef67c4829687770eb46f04301877a0eec180443b863a0e5c5a58490860315d400f428b871e1a0208dc00b02360a2c1808a2c880f0a6c24a4301948e28841b985e3083217d431b829d046614542f08e1b0c0a26dc3c585bf063d0a2e180828b02362b7c58582d71072178c57c8eb3080e1e32180c28b0236002c3f185e30a6a3bfc24b829d05a20de41858301158a2ba4579903b025a15fc7e784338ef61952180c30b0fc6178c14e83791dfe0b4429a84970e522b3c582851520760c2c31d82630bc2095434283010c0a16c2145c11b00160a2c57c883915be178c20c8535092e0a7458e85150bf218ec13185e10d22101e16b863b0bd218144fd830704a90a2e08d828b076f131429a87e28517046c2038ac506e63bfc17d800b0bc60a7457982d7158a18f454d85e10866279414d8517131e3d6c1db828a8867178c005860506be18bc2db898e880f1f8c08d840703e9109e2ac898514ce2b644ed8931152e0e9c2424407823618f400584071eb60edc40b828b84ae18f47ad85910bc60a741af8f2105161ed2203c1250c7a199401485e30a6a3bfc24b82d1080e109c219858f076e37c478a4433883217d431d80eb04aa1dec74589ce884f10642fa860507b23a2c27583d112f1101e16885f505fa26121ecc77b01d7106407543d1a08e16c21c6c3710a490d8e240813f09110d7e2c8832704ae3594347809b0b5240a4790435d883a0bb43a5434584c6176c176430193de279481b812d0aca40b2176c63b0ad10af64cb898f12f20aee096808a856f35c4358428d9046194208dc00b16863fc4014811b15ee2c8c5228add0bea18dc20c830b0b2e27e412ac2650bc20c7c6aa86c6823709545a18ff100520a343308af915be12bc08d428d8016165a145c55106a909d60d3866e84db12f4510400b801611d211fc36305d9087610e8809100a1ed211ec3b509e908de0fb90488417164405a41718cca09d2092cb5310b5002e22c800b0bfe13cc0928f671b123bfc29a8f7f02e20c941688497041613b4279823715422ba451689e5075604b4728902e846f02ac5098a37136e08cc2fe887a84630c246b14125801613b427984591b123dfc1828325065a05c4092820b91aa22ec445889d10f20cfc4744125968604920b8cd891be614bc6e1801d00b60f42092c061145a284c4db8a37148a08cc2fe89e680c301845748af7156e2792030c0ab00c22b6c3ef84ab087627e2055c061083a04b4241872b1b5a01ae7f18fdf12b101864f78997160a0cfc554400b82e2002c47787a911aa17d403585e31aa63bfc29a80ab0416114403084cb091604941cb88128417002c47788d50bea01ac6a980ab03e904960358535001623246a984eb098a1e4a055ceff05a214d431e8f05113a0bf443c859104ae3d6c05587670b5103ae2f0834480d702dc005c06b0a6a002c03580eb12960bac57c8adf0832354c2f1884502e2049422c849704163a9477f84510bc2039c03084350666023c3858b5b19e21adc1a68f86841703ac03581f585f63bfa075c06b1e0a14d4035800b15f22b7c20c8d530c7a291c31d80eb09d6123426285111eb626947818b1d04c6178425687170dbd03ae52382d7092e2b7c27a84cb1616214c76d8e63134a1cac6d68fe280d7002c57c884502e2049422c8b231aa6016c56f84af0bba106403580eb12960bdc34a876f0dde10d406f834102ae023c1808e0704ba26941288c2c81d711640358adf08322c8c2ee84af0c6a03ac52381f11d4a))))) (q (q (q (ReplayFast.packedGroup 6 0xeac59c87270cea1bf415f83e30cd225441f585310b022c9a1f1c5910a4618142f285491b9215347048f211e02150431241898362202c1bc40ab8cc2136c578818913ea02ac56b4189831220d41bcc591012f181422240618096136c030809714a628641bc896a834310742fa84a920560dc420e84a903421a8a1bcca3d146610742fa831120560c4e2528a26812f018402584db012e26bc5818ac1162e0aec3958dad149a3f9a04bc097025a0c4c5528993075616d416b8cda862717d41898333857619d43c0830b1d150c4e4be82d71a95025e57785f5012d09ee3328b12845b14e46978b0e80c3012c26d8061045a09ec51f8a351436294452682cd8bae3734506840f1df20b34119427b862609ec25585f5083a197450b8969062240aa189c65d147508b6330822d025a12ac17186db0cd23f9c4d6422d8cc2136c0c4c6691629018602584db0c260184330896d147e28d450d858907562ce439386fd1b5237241c8852f046614541b88d2f0cde39841f481c7045a024c6da808280d318144da406189b60b8c3308061132a2a9c57881eb095604b418485af15990186171831300d20184255812d0db63f9c437406985c6181403484ab025a0aec36d8675057e3f9c3ea89050346152470d86a108e101a61718835133a0c247598ad7097a01a407c8b110bf20622030c2e300c227d2189c2e3155e25fc7f382f7825a12ac17186e31b5a19d43ba84e515390af63328a4e853f2d1c5ee41898c76098c2f08ebc81f314342a18f03109e2cf415380f903123754094427b8cba28c2136c665153109163348b00836319a455f406d83620914036824c83431c9c1598da9045e19ba05bc665159102ae1839030812f01ac4cd408b883a04b41a282ba80d70b7417e406195ae06844ce404b812e13cc005809700960c94035404b801622ec46a8097113a0184474804b00d736245984061812e1634005806100ea2cc2030c00b11da157c00587a90d06025a025c32b065a1f62005c09700c2002c19284ed0eba36246c18db11b4a00a42e084f30096192c24b808b1cea04ac4ed8acf07ca2b6431c84830a2a01aa045c04b13b62b3c54b8ad9130a1564498863907561212035cda30e49002e04b84f3012e0184005806b142613b4045802900962882045ca37145a16340458075046501ae04b8061001602ac014804b158a002c04b8061015600a402580b709da3dfc0358f670b82192c24b8acf083a04b4241872b1b5a40bc4ed40eb84ae359482d8f5b051e3574358406b8bda0b5c03580eb0dc619d47a183331f060a7c3ed40ab816e13b416b8f7f1b12178c29a832d090e125c14c80ab06f2279205bcf7f0b1a36c403a8305065a00a4276804b05ae01ac3718675057a07ac56783e5152e04b47d6408b8bfe0eac20e85e30c56022c29c89b8811709ec2404061816e018404b832504d901865a180b7148a0bdc58d809709da2c24096831313f20994030802909e62bdc584841d0bf22ad404583710e4e1c941768da90e2a34bc30b844280c336242798305065a0182189c32b04db3624014804b15b902de04b80b70bfe157a075cb0513de2aa4075899706e216040d585290dc102de04b8a41012e0bdc05b8b430cd200a46c484f3060a0cac1968061145a28dc1368a13136e0c4c3a78f8286f328b45798517131d0c4e1198ce712c90bde005809705ee00a4025831315b90cce4f28f83139d01ae075812d00d50c4e00580970abe0bde6c4854309da05dc0b7832506560d6431884cf06ca29b2166c4ab050b10742f783711b4e1f0c3938da90c3234ba11ec5fd03560c346d5866e83430c4c3eb40eb932e37d44f740b789da025e05b809711de23542fa800b166223242f18535053a106424b88e90afe03ac46f85971116204c130848a81d7025c00580b71662178c14e88e90a2a2354464841901d623bc2fa863709d610ec45d888b102614dc2de40eb812e227405b88ef0016199401485e3053a23a4477857f061623542fa88c901d610ca08dc2571e2902de05b8097812e046c0d0823d15f2211414282cd05ee381c1f1883885ef131429a8838859b0b9c17c81f10ce211e41668b0b15be2f3c4fd825f01ce2ccc2fe8406850b025c08d81a1047a190c09a883909723bfa13dc4970a69068604b8b230342252c2bd8af9023609ec3278e3105ee0ccc14289fa86672be4585841d0c9e2c8c2ef85fd04c2371a17bc64f16162c8c4a5857b1c621da4390841d0256120a13dcb2305ee04d456f8dfd01ce1dbc13d828584ce0c7434f427b8d962b7c41c85df13f60984804827b163a067428e41a1847a046c0f8809716462be417a8285161606847a989fb0bfa09842b78ade8343211409881330342152a175c5df05ea191c3b187690ace3eea142cb230bbe0bd40f886351ff62b7c25789fb0832039c2fe831f05360984363875b0aae1a1211ec09706f2046c57c842712960ccc17588450c8608f45448b0b07522be420e8431129626941428e52847b07dc5a08321036608f21bcc00b0236025c1bc8427107210ec2b48dc90a9200741b48ecf0c610bae1758a89025604d45858431083a3e5439586a91e3a0592213c09702360de4782883886f3025c08d83790992133c591894b05ee2a2418184b3084d13265448135084f252c5918303176a3fe43b889a50d6e394a1bcc09715f2) (q (ReplayFast.packedGroup 6 0x2bbc2fa8aad13360c4459d877d0daa034c4f983ff1bb22c3c0d386651be62c4a069c4db162e2bbc4cd831d04ce1a7c069827b162e266c1888aad0c0a38040788ad501ce05cc0ba840f1cb60a5c5de8f0303523e22069c267063a2c5c2fa831115022d544a18e3f0cca2c4c70080d315aa08e42688ffc879724444ae8b5513910f161fe8f028787103c1f043b78b020c5a1c8c99514f2394c49e43759226257c72989ca862f0dc437e8da907da1ba433741d7861e276203cc6350006012c33084db155e2bc42ef8669162a0dd42078f03162214542fc8ad71d6601e40eb89f480f3378c1ba840f1e062c4417a831d04ce1a7c09580791bfa0c5c4a2407981ce103c3b8876f0ee636a437786a71a5e1b4c0b2853906c201e476a8f0086eb2a0c25f8bb50ede1bbc56b8eb30e5d0d7654e8a6113aa12f4073857904c20a6c3ad4345942a0c0c292431790ee33c410c870680c30a8c0304097812e1a8a16ec5db06fe2b9c6f182d788be206a15fc08d011e019400981b500a21f12124c2f1127508b62ca8248823713840254003809613840014097a03e394a034c5e101ce129c184829b07a218144fa4061853627c2001c04b09c6000c0258061143628d4514841909b628fc2528db70e4a1bbc397823114a101860018061009601a404b8665146102de2f38d591ce6147a04bc04b00c2000c034811b016e025c1169077199619d43c087250e2a1bbc39386fd094a106c2f382bf0756161481583050c6e282c3068b3b137625a42c883eb0a622454119857d04e90afe6ef8a2306c20dc412ac51b046508c60738fb4845b199450b411b89b6199451d40b78cca2892034c069016e28443f48a1d0836332c252860d0cea26cc3c0860501f208cc2f98445167616444b140b79eca02dc2f185f5083a046c2c2822d19961294393872520561bf46d48715097608cc1b88d2f0cde0acc3e183e9088e14e4141822f08b20ff431585a30c0a16444aa422d883a17d45038eff09521a8c8158727060a0c444d88da912c208b417d411b883a283c50284a51de61a8c39286ef0da501a608d8069168a28aa034c5e30c6e17d420c84db1dfe0b446e483910a5e08cc28a82fb19e206742a487ed03461a8405585e11dde01a208dcb45143d02de1d583a91409000e02584e30005022e33c8e5280070184001804a80d719944a0400380d6136c08d80b71d62000c5538acd16022bc48348375094a3aec07387250dde1b2c21a861504ed000e045831705ae08c409684a51d761c9439586cb0d5236b40014231962a098c07382a3078a1b3c3868f431f6902de03584db02360afc12a80b70462071215fc06b09b6046c16e8263057e17841a282bb0fd50d162fa812d094a0d7215fc263057e0cce3328ad286270b7420d828c8237164477f811b05f50af682d82fa81172b9456b8a9d05ba022a146c5e104c604b41468eba84ab2a4c5518255153d0a363c685e905d907ae2f1828c80d7136c03581eb12fe26744c582319d7604b425287250e561b2c3548dad092507ae0f582bd0836129409682dd04c617841898ccb0e4208c417685e30bd216c2189c30b06250af64c6897705770c2c2fa83d91d1508c620d84a5025a0b7413185e105da17ac1db41eb92e6260c199898080d7136c0f5806b057641a41188f651a620b4418b858906120af41e14317954e0c5c557423185760d1416b82311fba162483483c395e20c240f5863b04c6039c2f084ad094e1b8436f82a30d823edc58a8def16210d161a28a60862f2afc2f7837485772a745668ad705761cac6d68ad7025a35641688fe280d741dc03542bd894a22ba12ac5eb06e901ae7a184db05ae0c5c0f582bd04aa22bc035866515da0a7e13184ad0dbe1b2c14f4255857a0c5c0f583cb0bea106439482550cca0f0a12ac5e30c760f4412a860513990af618b81eb057a01ac5318ac3074e04b42da8d6280d717d403543cb953e3f6452b42bd862e2a5415e8a9287872aac54c8fd914b90ede4c885f504c60d721a2caaf1fba2a72189c9750e5225da17bc92b1ca62982118c1eb14c22a0c53c812d083a0eac118408b8bde022a171c5f51c250b362e48750857f0c2c3dc42bd825a227a030c04b09c201820c4c31113ed02ae238862a812f17ac2fa8a3080c3012c271804b09b60184055809716062b045298b1705761cac6d68189205e280a0c4ca53057604b420e8a4d03122cac2f7834481e711340798e7a836f07b412b905b036e069c3378b288313217c1bc40978312025c5198a19083a0af44de83130c190af615e87f306f109d61b88515083a369c15983b70e4e02440f28da904ea0932116c1ed04ae416c0db81a70cde08ca04bc189012e17241168aa513d617dc8178d410d7108b62e483cb0459025e0c48591057e2094332809715fd0afe199822d825a164416b830b0e5215947228ab312b624a20c4caef155a09ec51e830b1d161dec36e877f1b5206244f9852b1286095c7908ded0459062641883788157164426d80ab0cc228fc51a8a1b16721c9c37a8a4d059a29442a48dc91e02168c1b08a0d07fa0f0a055c2e30cc202ac0968189057e2a9c4f682650aba2b3215fc12d09560b8c15f86db205e268215fc12d09560b8c2c882f7167219d436d82bf205e046c48942f793aa0bdc8174189815619840c48245104e0de20c4c3270312) (ReplayFast.packedGroup 6 0x1cac188830f0d5223f40a5890682a305540b281a902a229c453e80e7027e0dc44e2831d04ce0e5c7008e2901e239ac0b1897082a305540b28637074e054457580f302c226320a8c15502ca05440d441b19c5239aa0d4cac314ca2b442fa807d06e22d544c183211cd616447148c3d1f220e5c0eb8bb082cb24bc49b893f01ce04fc1b8890b063a099c1cb8e011c5203c4735890102c70c44615835b06f9055652c8923152a2a7c0a8c41902a10236309864302aa058c0b2818320d2054404641a38e4e1bd40cacef30791060e1d5863914de2b34571857d0b0203cc4c583210b2209d20b2c3ab127a1f1c49a891d129e17840738f8306e21604393881b0dfa36a422e846107d234bc3378401038e3ad20b1c63914c224ac55d83a901e625fc0b0cdc90a9239ac1cc857082ab25145788a8315ae3acc0a8cdc919e20d840ce85d50da5052e7f6816082930cf4171413f863e1ddc331408da0d229e47c187250dde1b2c369831f06c2272c3028194802f023400b8015073903e65d380f902aa04fc5bc40f981f2316a0a2c1450292054409f8bea82933ee4610414598b632c40a28bfc81f305245c4408b8afa079c04540f38afa14540f385830115038e28a858304f1020e2fa81a8803f012c270801e80f306ac186826105361b5a00fc04b09c6000c0258079003e020c0718ac116060c841a282e7083a07dc3218a9109521a8c393872b1b521aa4079895306060b2c03e8e4d02562ea419e816281e7095c0db904301d5038e00f80790006020c190804b01c62a941d580f9049224ec1818f610a4a39344f580f314ed03e62c2905b1e42095c1f581a70a721bec6c090430eca2bea071c32103ee11fc20e80f90952038c1d5814b06060b2c7b08525025627242448d4d0cc5052e50a823881c7107407140f9883a0c840fb847f01c60eac2c28f830e4e1bf41f58303059614940998183077e39aa071c32105ce038c18189291ec2149472689d314be03ce1878fca81c7285482d8f2114be069c29c86a30e4e1e1482f40d384ce03ca041c01f00f211fc0418b0301a6378c57340d395823e0c39286cb075611fc57382dd06fe178418f881b1656280c055c4590b2d020e00f807908fe012c0418aa5132602ac58f8aca81570c44055841b159502ae412902b0c1a38142f589eb01f22bfa041c01f00f2000c0258083094a26240698311060612a423f841d068602ac1d584a51d161dec6c9848906c604ac0a4814b08f227841ff80e302ca068c2c5854520e23c047d281e109b221745c540d388fe0d0c0f880d3095211fc1a180ab081e12944f083ff01c63be40b241a38cca20ba0b2c6651649038e2078f0315c1034e1d585f5083a3d4c095872281570eac2fa841d05ce2cec188877b0f06364c375848906c604ac0558303123611e412883cb05360d3a055c41d075617d459d877b1b26122409583630f061bac18882e703e23d4c4e4829b07fe0d3c5458411049e37b2041c5f500f2107400f80030096020c18180ab1f0640ac39586a906220b9c306833d12ba11e40958e37131102ae2fa897d12522cec3d786650efe04ac55e86c108f23b944e980931571029e07382d6810717d420e904d03e2020c7c1902b0e4e1cac6d486a91c5e1f4c3e787d105ce183419e866512ba26ac7a980f90256269c384816102c634bc33787c30566038c07380a1038e0a2a041c1f10bea10744be8b3b0f5e1df43bd812b0daa364c7a986a313a6297c37b81ab081e3be455c401f8006020c1908b4103ee01e433080a705960c0c09581331e2202ac4138183003d02ae712825f1ec212ac31c841d01562ce433a877301a60bcc2fe891281571074255892b13aa15ec2fe82ea814f012c00180790106198405382450a923c82053c321095605941d58b390e4e19d437e877307d615547184093861a160c72c408380f212ac001804b0cc2020c5538995012624f42bd82f303ce1dc42a786b715fa41741c84093848a07c42ef82ef104e12ac31c847f012638c42ab8cf10bca15240d1819d0d4202ac56685e90c0a41a477789ec81271dbc3b486cb0e4209ec56640838006012c25581b1167219d43b982f30126020c4828ee5052d024e2558b390cea1dcc718855505ea1c9c6d486fd0bbe3734421840f0cd23be459380931359020e2558b390cea1dcc71885550bbe0bd46e687250d961c9c6d486fd0756184c103840f1e060a5c4d483711a5e19bc15983e9038e029c04142978c2612ac59c86750ee638c42aa82f50e4a1bbc3938da90dfa177c6e6841d01261cbc571409387560dc4697866f1cc20fa40e380930105081e4018cf10bca15240d1819d0d423b0c0558605139506c617a84ab12fe0594495857b05e609440f387710d6e081c0ce8cf1036105960d8841d0956059471882970e4a372437783610da62a720b2c1f105ea107425587690ee61c8435382970632103c7818abb0a2a17e43b189d51ea62a7409580e71b3a10ac0b28361074a39e218cc7690e420bd420e8a611f2a04ac7a9835c852f156c240427b9f620c7c0958f5313d906a62c3831904c2395480640d38ee6177c71885570e9901e6001804b00f2136c5778aad01a60d1419081f7162e17d42c28a81074e06a44f9830f0cc61dfc3be86fd0daa37640d3859107d609340ba82ca83533d841818e8706421b9a069c4db162e))) (q (ReplayFast.packedGroup 6 0x5e04b82e700d2199c0c284f7026a13ac01784c5013e11d4079808b0c92005c01d8f8d05562e946578c750282047460f403b863a00ec2488e710bd2183c3368abf15ca04fc593408b88f2022a079c2f901e6022e7c682ab1a0d00be0348135012e199c0c282db005e022a05bc0431631022e27b80b7013e11d46438cd50d3204745db8141187100be03484eb026a03f404b8667076200bc0aa808b103a34d42b640fd80d213dc0d0814b0996199c0348097168213dc04f847501de03f20a5c069034213dc1dd84f4812f01a433384f70a6a025c0a584ca80f3160c03c414b8cce01a404b8f0509ee046e05584f4812f3c1403a8535098a0684275843b01163664385870f0d6e1b4418f83748117262c54e89e315c601f6130829b047901a6333808b075e199c045806900fa046c49e8a3515e204b427b8eff012e265425686e30cea3414069858f154d022e333806900fa022a069ccf104323c52045c4f7099614d4045407d8cce034c1d780d30cce01f40d881a91b321c143878d4f0da212b4809827680fb164406982e700d2199c0c284f70c7a027c23a814b05f630bc65d811d184e039c537807d126906c63368a50829716446ff848d016e06140a4ccd5023a03f633680fc81a70b9c034866709ee01d404b80d3146a265414f8acc81a7034c5148a0d0466366438586fd0eda13ac50d40d389d6034c0a48d9908b61c146a786ed095a060c4d4414994de2b8c4c5876d0dfe12b2069c2630c7625fc54e8abb095a178420c883c80d306c433382e700d20ebc5788a350bc63bfc17d8acd014e41a41468aa680d306c43338069011719b40698a5080d30b9c2f185351dfe01d424b82fb1d66029c0db81490bc2116c045862d029601a44ce414995c62b5c0a48a9c836f16446ff8257032906c626285350cce05540d4c66d15c9055627b84b101ce2cbc23a81551871068e52883091359068609a8300812f164477f807505f63c8412b809706be15441aa85a8832b220429a403b808e0114157803a830717e45cf4167893e12c456b41659b663a0a0b1c49f09622b4a0adc4f909f62e540ad8c0880eb162c03a4161987233540a68bb682ab1b1407784291a8d05462f78d2f0e2218720a4c5f906e216040a4414b945228fc22d862c8117286c5578abb0bf2022a09fc371027d05261d58f830f861c9c27e8ee8827f36643898d508117127c045411b85e229e451a8af104c607a415c408b883a098c096808a81fb2b942b984b1187103ce18e8fc281a72c5457283c71b0e366205bc4b1096a29ba055cdcf0aa61014781858f1c0612841d68de104b9029e2c783ad0c7a3bfc6f88e028137163c6cb40978b1e18f47058f9301363b6412b835f056e414a046cf510d320afa045c2ed1e59020e696803b026e03f43c8406d896e127c58b406b803e1d6400f800305a2012c26d811b14f6125c26386490106005c036808b00d60234053866514ea2b2403e841b01ce183404b8dbf13d23fb44c840a78756161431b85f5083a3e0c81587270e4a1cac19e83370d961aa40aa8f830e4a1c5420e85f520560c4418286650c1a277c535898701a6052a046c719011a199449c408d9b4e19d43c087250e2a1c9c30683ab0b0a17d47458b3b0cca0c14481890f03ee16440698317129901ae0358333038a19942fa8a7f01ce04fc03e8b5513e226642988e871cd62c3461e86c506e22d9a045c06d011a18e41d580a7015641a405b8b0114f208ec073807d13da36fc18e812b1d0e06cc4ca839d0b12022c00d80ef165902de7c187250dde1b2c1188573151e0c7c03e8097140236fc7f689ac815729bc566818300fa15f47598d3f07fa3be2053c3ab1d6224f449a80a712a102367588945162a2bc45418ad708be039c1518eb3074e01f42be84350e161c3c37a86d107920d8405b406d811a1fac055826d00da199452e406d88360ea403e857d0e6e025c39387250dea1b2c1e483610cca25ec2f080e7063e07dc190859103ba02dc4e88f53053201b2055c917124e247c49083a90bb6029a046cabf155e2a9c530892b153a08ec073807d13aa3ed46df82670e1604ac6ca86b705ee25fa041c01f0c92012c263849700060b4426d811b14f6184c22881f9011a18dc0a880830b0a0eac0a480ab19961c9c392872b0cea1bd436586a90f0203cc0b18a7302c216b20b1cccb0cea1e0439586a90e4a1b2c39383ab0b0a18dc7458161867a0cdc0aac5e101ce36bc13e820102cd03ce03e857d032902ae001801f0096136c24b84c702a2020c0798a6314d217d420e83710c1a1f0c05589c281e7000c00f804b09b6125c263815101060eac31b861300fa052c56385f301e626041908e6b0b2238a461e8f91072e275c187860d0b5a2ec420f877d06da141c36a8bb3066a0a1a0a5c3ab0b0a17d420e8f8320562d543068727060a0cec19e86b704120c8c0f2812b1ea627740a5895682930eac38c860d09021c94377872f0291052e2c883168293161448c892d121224cc0d08397036223fa041c1490296106c0aa8a5714b6039c041896f1cd60e947148481072e1c9474b89c0810717842fa841b0c6e2cec3d780830efa04ac4e086ef063a10e40d987bc82ab15f403e83a903461cda0a5ca9314aa17d420e8b55050225cc1fe8e6b0a9215c20a4c917123e248449280e70bea1cdc2bf81491c26) (q (ReplayFast.packedGroup 6 0xb9c1a48cf280b3001c27381ad099a01640bb81ba80b3001c08f84ef0036148c27381ad099a180c3098157028a045c61680f505fe0c0c10b81cd0c6218bc09085530b8e1a7c0bd8129022a021c05f8d608037033c0778ea501e2006c318811500b2150c1bb4121851e380c105846e823f001c278854a823720840ab411790420d02034c06918d50456301824b08ad043e6eb810e821304240dc41138f6a40a4828410f8b562144086c5190445042e051822b021321540e041078a06140409c8c828147065c80c404197ae33ec7bd8cd9194a00c405181cb008102ae6c88d1680a303c407780511ea902766108cb1029e3422043c145013e30b4003843d028e02ac04e808680e7162c03940fd854600a207dcbe118260a0c60e40738c220134039409f8212027a07cc1c91922070c64540f39b2a07dc121822d0f5503766848c21028631da066cd8f07b9025e0f68097044500060b084d5100e169c000846c80771744212803a815b040407d82a8815702ac0198c468157302c66a8c47004619ec34b8836810f001c21e8347010d027627f8c390272321a043c087016632c46058cd3194a33545e881cd00460e2c04e409f820e20640858bde813b00c438f406980d22dac09d8bf280d3053409c8b8080b7016c034409b813633441c38cc481370e2c1c28cc6812f399c6998242810f043408b808680c7018c65d4087810e32ba045c6f90445021e08781131811020e63e8bad0282309a03cce2b06de0882034c80f1971018e8078c7c80af04c402b406198f630940a08baa80bf0c2c0c4405b80b604f40a78bf080b731940a18c0680af04cc39a405599c6345c1178bd88077019c163813680330e2c233401780aa3bd2005c4cd1f7e2ebc0a08c7e800f001c03482e7002e13b427984e30016061402f8475003205dc0b986c500c636c403c80571b0617a401d8c3f17fa32bc3c780e707ea19b4564843f195500ee151803a80af36c430587f10522094c7be819103a604540414019800e005c271847500be002c27984ed00d218fc0318019060a0c94195865902fa195c02b80f100b2014402d82fb05fe087406a864901f219b40b1806080b706141738ca7197619b427c806080af11d4173805705f601dc02d8087042e11ba02dc23f0cda056c030405782a633a40ac815711523c4c1e782128033018c02f801709c6002c0c284f305ce36c403c805b019e03c4077817f00ae014400c80130fe206f404e8e750579016e173801709c6002c0c2805f00c601e4034863f00b6022c11f83370e39016e173801709c6002c0c2805f00c601e4820805b00d101e66cd8cb280c7005c0038f7f0555017e00b84e309da001c03486bd02d205b40b5816f016e3d64031811d00be01e402d408b8b1a360c2e0864b14723b4a03cc11d0b1a360c2e085cd0b9601e473a80819aca0bea03cc0dd1b623d6405b81bf00f20bec0d98d8f03f901e631f8079043208444158df080f3192c31f85a9079e0f5c10a851e80b7163402d405f9dbe0b9c26681ad00be342461482c91d4638ec13840639eb21af4305829105260664170405f85ce0bfc26681ad18fe342461482a301ce3cda029c053128d016e17f83030d3e06cc13787c0800f005c2ff8f6700d20b9c271800b0b1a362432d832502ee001c17f805b01e2047c0908dd502a61684674405b8b1a18fc0ab815907aa0f6c4548f41149616a42a98f0f04260972003c01709c6002c0c28d8902fa17fc2c6865b02f61fdc0bb8325060a01a47bf835909da3d9c27983c10c7e3bfc29a85e305f607fc06a805b090e18ac7948ecf055214e41bd8051020a08745dd8b71000e168440684fd199a319c1f38b94800f2eec5e983590b2607fc29a8497078216a40ca875700fe0f5c10a805f01ce2f9c5fb8b5b180a2fe460180cd00c6063c0408351000d017e03c800100be275a03cc2e704c201e44b089810de2260a03cc73d04522b1c02fcc95087e326202dc0d503fe1fdc1ac83c11aa6016c3ee83951c1a00b42a88629020a08745e9823f05420d243ab85a11be2086405683d304e60e0402f867d010101b6036871c80d3005c03484e3001501a600b84ed00d100ee14d803b13a2277c09f89fc80c30b9c030406980d21d6427b84ca80c30a6c03089bb04c61bc401d406d86761d5a034c2e7002e13b400f866b0cda061400b8a4309e613dc267806915fe01b46c4406989ee133c034806d864a0bfc0b78cbc80d336246d88b13157a2a346bf8b2480770a6c15189e8802f00ec00b801f0636005c00f803b00d219ac58b806d1522022c24d406d80d200ec00b801f0cd62c5c27b854b00f201b404b809b0155025e5608f8301171c943778d9915cd01e600b801f007601a403682e709ee152c335885f162e294c20e8263025a31541668379109501a601d8017003e0c6c00b801f0cd601a2035cf03072628ba034c03b002e007c0c284f70a9613ac57384af085a2b046cc87050dde1bb439981830a0a0f14594403b802e199c00f4017802e01ac6ac40178cce005c1d78667002e01a427b803b0a6a3c1408d84ca80773c1449e807515fa068421d899513da09440f3802f8bf601e200bc02f002e025c034866709ee18f4265809f0cda2c54572862d157e163c2028f351c06373c0f082370bce1d7c250402f802e025c333818509ee059c04f84750291) (ReplayFast.packedGroup 6 0xbec4308159010605bc76688eb10ea030c03084fd0e8e0492010c00709be005c35e8020801706b40054021800e005c0108019010e056400082fa8033001c26f80171bb6021c00384df002e009400c80f50c4e193408d4019800e00943018613010e000403284df002e00c402680410bc6014c3158d5f011e078c78f8015078214d4056810503a2125c52483db02fe081419081d51f3e001c21e80350166015c00c809b01f2016c38f898501ce302200cc34d003231bc60c8cf71e7a33fa00cccf908061c0434d86ad01ee0064624405b8166026c07c867f0f49015e61a8107013603e46cf869d0ea61de46224041800e021c000830309be046a018c025000207d40438096804b001c26f8017006200840124031824e11f4157402580020bec0038001010e137c27881571492016c430881709fa018a010c04d05550006003800100d2006e26f8eff01ea180c2f18e18800300940038069003605d40b9817702d2005c01584df09ce00ec59f82ff01ea0b0c026813303e213340d684731aca000410c8e2b008a00842e28423053a022a010c02109be05a40ba84e7035a13342d3803102ee11cc0b9809f0c06184c3fc862100ae1ffc19e8cc9191e2e5c050812e800301fc400810b000100ee266815e804b001c03486030036139c012863d14f6178c06d8fc4804b006c033806902ea05cc0bb8169002e00ac0ff800709be139c278806f009a07c40298ec5078200ec07a84371d96087c26681ad1bda3594725819b044e00940368422804b027c32186030ff2015c3108025067601046814025844e33d46728cdd1a4231445ed8d1f014a009201dc04d00a63b140f8813100ce180c0b9817709be139c02c8f11007601e42e38045024e1d2431587c100ae13342cd80cc80df01a400d817502ee05a400b802b000e137c27384f11f8a0bfc17380d90a46359426681ad015632f409286450a023472000c80700020a0c2364069803605d40bb8017000e13bc26f84e709e20aac0268d6500e5006e00384df09ce005c00d804d00d205b40b7806f1d9a23ac05b80c30176021431e8d590bc607ac08e80f5099603fc03b80990cee1cec2878d8f06a60f7a04cc5d10846028c1dc40858176030c17f84210e5901be0348017000e137c35e4069800e139c00d804d010e025c03781eb09be3bfc07a84cb0c22178c3158017054e0a942a8808500d200e4058805d03be375c086844880d3001c03784df0036013404380971dfe03d404280690c22178c315855109ce07ac27884ef0996125c1688017054e0a9404e809900ba22ac063409d89fa20340ef8667013902160378007003618440268087012e178c26f8eff01ea18ac2a884e703d613c427784cb092e0b4400b80851a8602743338098813b20d440587f50626207204cc7ef10221e24414406f802e3cec79c80070036013404380970c7a13bc26f84e709e2205c037859104ae3d6c2d487670eb1025e00384df05fe046a043c365002d01b632f87d280a31bcc155401b802e0aac3798006802f006c00384f109ce137c277806d00a205a40b6816f002e013436185c70c9a0bec6b2806f005204943328853054631ca00bc01b000e13c426f84e700da01447ac816f02d605b40b484ef012e14cc0d9801701e6042408e8087107600a43338a010ae603ea04bcda51aca01bc04e4017836602dc00b8f5901823c2c12e82370b223654703824d145e17342e88eb708ad01b630185e30c5e03d43264051800e006c028804d00da0bec430864d01a22e72036c06d00a2001c02684f109be13bc273825700e7205c037c66d0cce068c17380be80a3001c26f84f100a2021c36288170cda199c0c2807280a301b400384df09ce13c400d810f14f60144043823f14f601bc19086e4810f03f43338f8c80a3014441d80290cce06147c680738ae62ff2037c4ef0c7a033c0bf806f059e171c2e680d480db001c26f84e7003618f40a982d1010e025c02680d105f61b0c63685c704d209ac41180dd00da01cc3a1406d81de01b204bc01b000e13c426f808702a613bc273809902ee05d404b8a7b0201025e16882fb013a025c3368315017d026600d800709e2137c27784e7021e29ec07883210131043e04e866d0cce06147c68a51162a04b462d40dd8c7a0d7c7ad83cf021d02660fb8d9501ba39ac24a80990225021e00384df09e2006c043804d14f60194080c0f106420372078c8170cda199c0c28f8d135a25441288c9c81bb07dc6dc4087800e054c16884e7003618f417d82170242021c08080d102fe3b2c36140d1800e13bc26f84e709e20c141938817017f19b43338abf135a294458a81650559021e00d815305f6085c31e800709e2137c090821f09ce021c0bb80d1017d021e0a982fb042e087c00d800709de137c278863d0242021c067817b017f36e404e866d030a0c5435d409d82e200a2043c12102fe0cbc2c88f2108de41142d4401b8036001c27884df02e6113c0bd8455010e0bfc05f854a810f001c00d816b02e6137c067811a80b33c1c163401b800e137c02c8007023e180c00d8f0b0bca18ba00dc00709de047c00d8059010e0c0c07a825b04b218c40948d610229021e27381ad099a027408d8177066e02aa02cc00709be001c08f860309ce13bc26681ad003601640b4816f010e03d417f80bf8c5e171c34f408781ba)))) (q (q (ReplayFast.packedGroup 6 0xe001806280cf012c04d856a807300e4732403180ce1d62004c0090061017600482c0809b00244554049801220ca023c009088900b6004802c808b002434140438012213a01fc0091a8500e60048d8e801f002402e400d8cd6236a004c001001202146ac87b280130024007832b0f6e2c1c004800f06561edc01f852f0f5a17cc1938063001a1e7416882fc801f00343ce82d1001202143d98799001e1e5414d8039065e057401ec63d0a6a164404b403980121d1419687ad0a2e018a007c799001a1e740048ddd0dc236b43608783001e1d1419687ad0126018a007c009060a00fc3db815d0a5e16b43d6400d801202143d9803f064a0c8418e82f90f6e018c3cc879504a2079c332802f01561ec2004c039001e0034004803d008602dc820813709da0572021c009007a1ec427180a2801300e40228043008e01240048a85208100f604285350f6500e604287b3008a010c01c818d0a161d6201cd041025604d43d380ad092e02c43d880391b121eda01cc0b30f3e161478c86750f0200e42fb85f50f3201343d14039807a00e432a8b3b061e1e5c6e88798816302c405140b3807a166427780630f5e1e8a058c74509c613c427987ad0f521e8c3cf85f908c621ea056c0850f6614d43d88013014719943db408581460212055c52f0f59028e271866b0f51024613289670122395a050c00100c50276128802e813711942dc40998bc2401a033c50b00cd025e3528f211eb6095c6f680b907421d9a003c50b0a0e001a04ac6670fc501ee02584f100f623bc1b9853500ea125c47485f309ce237c20d809509de22ea04ac60d2056222c185804d1139024629c8d3c811f181477f85491c3615346dd8025054e11da046c579103d00460f88ffa800b33c42a48dc90bca00642918e1b0d9a0e6c0028e09002211c43508e3a81170d347bd4087892e14d400c8238810717ec041401f911e23ec46d88c107fe23ca00cc5492096103c2b8801f0786168c2c88f6f017a006200fc40f1eca007a042c6610f6d020e2c181ab0d7d0206278804a80f70004464407188961f2c0ec8fc6800b18146e483570009018e43f8f7f00c601c443e40638f2e1a0a02fc9bf00be018a03bc307010901ce45283071121019e283805880c7257c183896c80b3138c003c00700b2131c261800111ce138445c88c700c6226c26f82bb11a5018e04b8094800f138c003403b916e221419f88ca800f000402c84c70986125c00384df0076019c04784e100e6018c20d84e1169a211a039cb2111262264450845f0bb2170c041836104a9019e01d84e100ea137c033841b00e6165c20d87a1061640ac45388bd0afe384a039c0751dfe226444a82330bea1614815837105660c141888091010221c2033c897116e232c462830b0be61074815403b89c222d4468808711f2137c2ec88c311ba17bc22f85c30f86179c1b083710a3623d2003c00100b2131c01d831d1b4a001c0338077009a018c0da84c70986023c39b86750f022cec4388f611cd6192427083bf1f361f82033c31d1b4a022a003c04d063a3694263808d04fe234446e886b05ca019c47c845f00e6192447c82a311a2117c2f0886b116a13dc03d80991e723d1c00385390a7e23d40a884e11185026619e8cae80f7343459a8bb3197e3ce479d8f4701ca038403d8ced030e1aac62740739a2a0cf465d4067898e022a01dc0590002131c033809700ee01640008497098e025c047807300761994446403b8bc20c3c130841b0076384a033c4c700ce025e782808a80cf23e403388d0812b1994471408f8cca2332045c54919e215a470d8631033e18147678006810f01d447a85e1083618e439b87251d1e165c448408585b21a1a041c89b050a2252038c87307ee01c4436407f91b2221c462807111310166284801e804317e41c6401f8042130400f805911ca138c260866111cd0166271801f00b223ec04188a30616233c20d849700563c0c270807f11e5020e01588cf083623ec24b8f0309c223cc46085f30afe0eac6db902b0e4e0c141888ee709be07dc2c8831711b50166330801f11a2016452688a5107e3c0c47a82630ade17e426f88dc80b3007c015801f09be234446e8f0311ea138417485f9118615bc504825f0af621ac0f88cf10e0e086402c407f8be640ac460407985e621aa03bc665116101ce2f585f7111901be2c8906480db26e47c1402b881a00ac41f401f89ee137c00f406989ee007a033c23b11210196185888280c717ac2fa88d880c31f94084405b82c611ea02bc4991099005e11a801680a3096c2244041879a0e6201dc561012900d625184e48013123c0044031818a0e7c6de402b8cca198447b402588d603d2010c4db09a1006610d8ef0802f065c0844015877a0a4a009d03f0c95002e00a800d002607cc1da40079b0a37a40d2801d06d100060038017000201340284001801605a400b802b0002001c26f84e700320bec0108627004a193401d4025802e006401086290002002c7b58ed70b55008600082fb0032002c0bb8169002e00ac00384ef09be139c0108eff007500863578d2d1ebe3dac0338ed70086014c2118d570e760ecc2d540198002001c26f84f105f635642a5400b800e008439880210032000400384df09ce005c14c802501ea189c32688610015009600c8001000e137c2788017010e) (q (ReplayFast.packedGroup 6 0xcdc00e807b1b6216344788f49004a223418682ab00c639ac73a84f307f205a445f83711955007600983050062362400e808f00810076018800d0cce00742c88046803b007400983051b12239c03a88f50a6a125c00786050082010c2c88e6b03ee0e943a08727076e33c403888c2804b2284183888c802700c4006801d00261f3400e8013005e00c40068d8900e5004e018800d0cda00f401d841d00620034017807b001e219c16a82b10b1a004c7a4849709e6009201ec03b056200f201dc031007600343f3803b006200340178d8900c100ee018800d005e00ec009853500f500ee040803b007e125c20e8031001a04ac24187270cce0b14017843d00a2164473583a500ae36246d888f109e60edc45f40578062007431e82df09e90146360800f003a00c4031805110d623e427a81e700ea027447a809b116901460078d891b621d7443388f10126223201fc03b010200bc21e800f036600fc16781e503ee018c0288d891b621d7404b40518062003421e801d09ea132c04e807a807f007401885cd00ba360c27a403b806200340178edf1dfe01ea017c07f003a00bc4738031001a00ec039824f003a0cb40318eff00ea0b4447083250656226c0fd8888807700740078863006e238c196806303ce094403a8ce111c214e4041832b111100de01880a2805f00dc04a80370076003c435806304a2079c03a88f5007a00bc18e8890807b3bfc00782fa8077003c01b886b0062003401d88f90642229419388910bfa377436f86e30e2a19d424d88b503d6125c4688f831aa2230c1b58ec1007d00ee1908327074500de192841d09e60cac018800f10c2003400e82fb01023bfc02d80259142223443388bf03d235d46d98da6801f00c4000800d0cce000400e80370062009427a8037003a239c01288dd006200340078eff00ea029c47a88b51afe230c2c780d2806f0004279800f1b120c1401e806300ea163401880251e0a001c006801d1efe00dc44d888911c20a6c04840378c72107401b8263095a00ec36f86e3013219d480e88bc806f225c11985bb1105003e00e8001001e0204471400f80620004006800f004a020402888d91162228424d872b1b5a12b40318037065a003c31e83291b6203aa028c01d0062003c4564037806200da007c001010200744718089117e0eac03f88f9004a2364018800d119a016c03384750bc2407402b881b0e4a0d8406f8715030623c43038d8300a21514195816f02f6003c1558128811301fc27988f880ff00c405640618cce2292005c00b1e6a102c044402589e2009201bc001011500960408001004a006c47c402580620004056401d804a199c00e4025806201fa00ec03100fe000427684eb1186234401288b5003a0184448884900ea23d42fd803709ce001a030c00109da00c4040808f11f1007600084ed00c2224421d801c80c3000427688d100c221ac782823b11f1018600081a100c6079c128800109da234411d802f11f201d447a4025800213b42628535003b020447c400f8b16003c2a380b2802f148c6f9852f0a863c0c00b80610a5a18c41f7801d004a370a04dc57d01c50256018808b80f60032040c0310cda000400640738cda238a034c4f70101019600088e6807b0ca401e405f87560dc42b18f0880b30a54220404380e60c3c032404180c60104186889080830c44031403f880a1a4a01bc4190eda0dc422d8d6c8067008c3184027800203a2011c0230316008c09180270b2e38aa013c023024600b42d5804303b633c2011c5490162008c2cf8040804701641b2802702ea05e404380010302414401180b10a46006430984f7013e00cc01b8cd5194a335c62381cf019211a466480b70152025404d4037810e02e404380190c2613dc01b834d18e100de0658f3d006e315c6818d27015e3d34344843f1a5500de1c7834d189633ec19a8f4d087e33f2019cc0b069a306a013c18106ca02c420a8413007e016401180370065008e04380190c26008c01381f918663d34297403781621054209803f00b214d41b2808709be13dc0b9811902f601a42718d6702061dac11380d7059e017c6188bdb1982320468f81110d1900ce02c8087105a01640438033039e072c0e38cd91ae2337a019c08700b200cc04f80b10032137c30984f7014a1d5405b803707ea148429d838f07123492019c0330ff500de02c8755013e184c27b8037056a02e4045868081730d3468040b79e9a00dc1c18eb4814b027c66a87f7194a2f441c780a50e3e1a041a58f4d085d021e26d8086816b356c3f28b490a5d010667881db1b92148c78a84e900823c341078192816701342d240b180b2144a056c667001902ae335800c814719b4006405d8b9e0172040c4e30101027605383fa81370fcc05a40958b2208342d2407f89ce012a006c08111de1984006407b812a2162022c4e30095003603d88ec800f001c46e800d09c62352006c00d1132001c46e804500fe23640038ba311b901fe00388dd113201fc022c04500c501fe00388dd0c260ca403f400795ea194c332866711b223540038534808b0b4c2c68f7d110e0a6c28b88d700ea138c02288d8812f219c446809d11e1021614d82a31119011633680808007000c4b2866d0089000e04284f70005021604284f112d902163328045810a25944b480450cce25b2042c4f709be) (ReplayFast.packedGroup 5 0x22d426d806519422342001c025003a3624001802103ee000400680670cce002a001c01d004a362401b800304ce01d200ec0270256000400e80250042012c00c802900ca00c445a808d11a100a600c808709be1984187831100ae011c01e805100c61d2c1d482671c3e38940fb85910e4e01041db801b00b200fa001c0030cd60492012c01d000200aa00ec4e3003a3dfc6c480290cda19ac02d8307004900a601480350cd20c1c0174037806e199c432403780f619ac4d2830d13f5009e09a80218002001a00ec01f1481000e03f800306220072002c6050009003e013800c800f0114015800700a6001c00680390085001e00c8039000e013c0184007807200f401b865309be001c02e803f000a1814300800f0082018c28a802080bb00e401e84df00ba135c02b405d800e00dc18580390752107400280870c0212041b3804080b31024352404589c6014a01cc03900a619ac26e8044807300dc335802b0cc2003401c84df0c0a01cc0034053801a009c027c5ff007300e40318005001a00dc027858d0cd6014c2798051007e13c4003833f0082150c297835900d5014e7bf804f800a012e006866b0087199c0184039807200140554039800a00343338f67006100861d3858506163a2c3bf820300a61a9479083fd0a72150c0108040806f00dc00687c90cc2010a01bc66b0085007e271801e806b19a401b401f8bfe007c00080278cd619b402e401f8c12012a005c257003e002c448401f809e05d4743400b80160c8482d400b84ae002c6f6802a8017095c13f81f10c86007c6ae80390016088a00fc25711ea17ec28a81f1006218d439c873f1b2619cc36486d900b2114c47382410a4a0c8409582d10ed600d40d385df04c20a6c00f871b0512107401340598e7e1b6439c86c911ea17ec13f8643006203ac1828059034e376202cc225048e0b440ce8e16807323d42fd88c30b0209fc12b859103e2190c1908b4101d61dac01c8241034e35740f780590a4e14e40374073912223440188077010e01ca00fc2611fdd003e007801e8057003c015407f801e212a03dc00f1f150126007804880eb003c34f4073801e12ba038c00f0359019e00782ca80c3003c764405d801e23da02dc00f149d015e00788e480a7003c4344051801e223a023c00f11b5010e00788a28083003c479403f801e230201ec00f116500ee00784cc806f003c4fc4031801e23ea017c00f1489009600789fe803b003c529401b801e0c0a009c0531d9e105a007c001003a178c326800f05f600c400e800d00263da400d866711b9006e00d801d806e004c46c84f10129004e00983050062003421e866d067a))) (q (ReplayFast.packedGroup 3 0x18c46e85df0c6a00246bc866b1122003401488f51bda3c0c6f98543081202d40194009800e003c7b488dd03e2177c31a80091122099c0088f530c0a0c74473812b1c02004c47a854d009a005c29c802d1c16230c03680870031005e2d58df907fa008446140138a5e37b4781839300910026003800f1ed2002c03188dd03e2190c13f802911ea37b4781854306b2005c0048f0d00460fc4009402980fa03b4461841d09d6239a013c0870055003e000800f00d200aa012cf61014100862c0805e803b01e40184019893a12ac0064003803a000c330830f0622000400380631d0e0142001c003004a138c00080190062) (q (ReplayFast.packedGroup 2 0xa004c00f010e0182002c661000a002426f80aa800b0ba4003801b000a01a4276801f064a3da4038803b1e22345c005868b04ce00947b0816902ea05cc65e80550526005419c81af1e760974679400b8556021468440058bbe0ba4055802b004e00743b786cb000a33c47fb88908013001c0078f690016) (ReplayFast.packedGroup 1 0x8007000a000c2768031015a136c001c005001e000c7b480308007000c27080ac8007001402b8009007e02b426f80470bea107481583050662))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22463 : (runProg 6 (evenMask 217) (s22463,get4 s22463 0) p22463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h26 h32 h64 h78 h79 h90 h96 h106 h111 h114 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s22463 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4509,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,Z5507,Z1082,Z1082⟩,⟨Z2034,Z7073,Z2034,Z2034⟩,(R u121 Z3027 121)⟩,⟨⟨Z251,(R Z4783 u78 78),Z251,Z251⟩,⟨Z1349,Z5685,Z1349,Z1349⟩,⟨(R Z2316 u47 47),Z7366,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3355⟩,⟨⟨(R u79 Z538 79),Z5065,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5815,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u64 Z2473 64),Z7678,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3691⟩,⟨⟨(R u32 Z770 32),(R Z5268 u106 106),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u4 Z1825 4),Z6774,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2818 53),Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4601,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1124 u118 118),(R Z5544 u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2121 121),Z7124,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3087⟩,⟨⟨(R u4 Z335 4),(R Z4823 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5718,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2353,Z7425,Z2353,Z2353⟩,Z3451⟩,⟨⟨(R u68 Z587 68),Z5139,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u79 Z1593 79),Z5851,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2613,Z7792,Z2613,Z2613⟩,Z3733⟩,⟨⟨(R u114 Z897 114),Z5295,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u68 Z1863 68),Z6825,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u120 Z2904 120),(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4668,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,Z5567,Z1165,Z1165⟩,⟨Z2199,Z7192,Z2199,Z2199⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z377 68),(R Z4857 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1478,Z5752,Z1478,Z1478⟩,⟨Z2376,Z7457,Z2376,Z2376⟩,Z3540⟩,⟨⟨Z657,Z5169,Z657,Z657⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6495,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,(R u114 Z2694 114),Z3799⟩,⟨⟨Z969,Z5443,Z969,Z969⟩,⟨Z1924,Z6902,Z1924,Z1924⟩,(R u121 Z2930 121),Z4169⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4754 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5662,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2246,Z7299,Z2246,Z2246⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u26 Z450 26),(R Z4878 u78 78),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1509,(R Z5781 u106 106),Z1509,Z1509⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7579,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3594⟩,⟨⟨Z675,(R Z5225 u106 106),Z675,Z675⟩,⟨Z1712,Z6737,Z1712,Z1712⟩,(R u53 Z2727 53),Z3863⟩,⟨⟨(R u68 Z1015 68),(R Z5471 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1974 u118 118),Z7042,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 (R u26 Z2956 26) 57),Z4373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4545,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,Z5527,Z1100,Z1100⟩,⟨(R u120 Z2064 120),Z7077,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z276 u78 78),(R Z4805 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1365,Z5692,Z1365,Z1365⟩,⟨(R Z2321 u47 47),Z7398,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3373⟩,⟨⟨(R u4 Z551 4),(R Z5092 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1555 32),Z5821,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2482 111),Z7693,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3710⟩,⟨⟨(R u79 Z791 79),(R Z5275 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1834 4),Z6782,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2822 53),Z3926⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4624,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1135,(R Z5550 u106 106),Z1135,Z1135⟩,⟨(R u121 Z2128 121),Z7133,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3098⟩,⟨⟨(R u4 Z345 4),(R (R Z4839 u78 78) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5725,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2357,Z7435,Z2357,Z2357⟩,Z3458⟩,⟨⟨Z595,Z5146,Z595,Z595⟩,⟨Z1597,Z5868,Z1597,Z1597⟩,⟨Z2639,Z7823,Z2639,Z2639⟩,Z3739⟩,⟨⟨Z926,Z5306,Z926,Z926⟩,⟨(R u53 Z1879 53),Z6839,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4701,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1179,Z5578,Z1179,Z1179⟩,⟨(R u111 Z2216 111),Z7233,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3203⟩,⟨⟨(R u1 Z389 1),(R (R Z4861 u78 78) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,(R Z5758 u106 106),Z1496,Z1496⟩,⟨(R Z2395 u106 106),Z7464,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3564⟩,⟨⟨Z661,Z5176,Z661,Z661⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6519,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u120 (R u114 Z2703 114) 120),Z3823⟩,⟨⟨(R u4 Z982 4),Z5452,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1949,Z6934,Z1949,Z1949⟩,(R u121 Z2935 121),Z4200⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4766 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1276 121),(R Z5667 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2268,Z7303,Z2268,Z2268⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z462,(R Z4884 u78 78),Z462,Z462⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5789,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u111 Z2441 111),Z7633,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3617⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z5232,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R Z1760 u106 106),Z6742,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2732 53),Z3873⟩,⟨⟨(R u53 Z1032 53),Z5478,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1998 u47 47),Z7056,(R Z1998 u47 47),(R Z1998 u47 47)⟩,Z2999,Z4388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4564 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,Z5533,Z1104,Z1104⟩,⟨(R u120 Z2072 120),Z7091,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3041 121)⟩,⟨⟨Z281,(R Z4812 u78 78),Z281,Z281⟩,⟨Z1388,Z5707,Z1388,Z1388⟩,⟨(R u111 Z2334 111),Z7411,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3385⟩,⟨⟨(R u4 Z561 4),Z5100,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1562 32),Z5831,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2491,Z7713,Z2491,Z2491⟩,Z3716⟩,⟨⟨(R u65 Z840 65),Z5282,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),Z6786,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u120 (R u117 Z2836 117) 120),Z3966⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4644,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1151,Z5556,Z1151,Z1151⟩,⟨Z2157,Z7141,Z2157,Z2157⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z352 4),(R Z4846 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1447,Z5733,Z1447,Z1447⟩,⟨Z2361,Z7440,Z2361,Z2361⟩,Z3503⟩,⟨⟨(R u79 Z637 79),(R Z5150 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6125,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,(R Z2661 u113 113),Z3759⟩,⟨⟨Z954,(R Z5421 u106 106),Z954,Z954⟩,⟨(R u117 Z1905 117),Z6849,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2918 57),(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4721,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1184 32),Z5585,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u111 Z2226 111),Z7261,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R Z3209 u118 118)⟩,⟨⟨(R u65 Z418 65),(R (R Z4867 u78 78) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1500,(R Z5763 u106 106),Z1500,Z1500⟩,⟨(R (R Z2399 u78 78) u106 106),Z7474,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3570⟩,⟨⟨Z665,Z5191,Z665,Z665⟩,⟨(R u1 Z1663 1),Z6716,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2709 120),Z3837⟩,⟨⟨(R u68 Z999 68),Z5461,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,Z6942,Z1954,Z1954⟩,(R u121 Z2944 121),Z4247⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4772 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u26 Z1300 26),Z5672,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2285,Z7339,Z2285,Z2285⟩,Z3317⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4895 u78 78),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u26 Z1517 26),Z5795,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z7643,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3671⟩,⟨⟨(R u79 Z742 79),Z5250,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1782,Z6749,Z1782,Z1782⟩,(R u117 Z2744 117),Z3877⟩,⟨⟨(R u117 Z1058 117),Z5485,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u111 Z2005 111),Z7062,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u57 Z3003 57),Z4409⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4581 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,Z5540,Z1113,Z1113⟩,⟨(R u57 Z2086 57),Z7112,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u79 Z315 79),(R Z4817 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1394,(R Z5714 u106 106),Z1394,Z1394⟩,⟨Z2349,Z7418,Z2349,Z2349⟩,Z3424⟩,⟨⟨(R u68 Z580 68),(R Z5128 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1571,Z5844,Z1571,Z1571⟩,⟨(R u114 Z2602 114),Z7750,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3725⟩,⟨⟨(R u65 Z851 65),Z5289,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),Z6791,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2848 117),(R Z3992 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4661,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1158,Z5561,Z1158,Z1158⟩,⟨Z2161,Z7163,Z2161,Z2161⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z367 68),(R Z4851 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1472,Z5745,Z1472,Z1472⟩,⟨Z2365,Z7447,Z2365,Z2365⟩,Z3533⟩,⟨⟨Z653,Z5162,Z653,Z653⟩,⟨(R u32 Z1614 32),Z6249,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2666,Z3786⟩,⟨⟨Z964,Z5426,Z964,Z964⟩,⟨(R u117 Z1913 117),Z6879,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2926 57),Z4129⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4726,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u120 Z1221 120),Z5655,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2242,Z7295,Z2242,Z2242⟩,(R u111 Z3257 111)⟩,⟨⟨(R u65 Z430 65),(R Z4873 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1504 32),(R Z5769 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 Z2430 111),Z7508,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3579⟩,⟨⟨Z669,Z5215,Z669,Z669⟩,⟨(R u65 Z1698 65),Z6732,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2723 53),Z3858⟩,⟨⟨(R u68 Z1008 68),(R Z5465 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1965,Z6997,Z1965,Z1965⟩,(R u57 Z2949 57),Z4321⟩⟩,⟨⟨⟨Z228,(R Z4777 u78 78),Z228,Z228⟩,⟨(R u26 Z1312 26),Z5679,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2291 u106 106),Z7353,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3341⟩,⟨⟨(R u79 Z525 79),(R Z4902 u78 78),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1535,Z5801,Z1535,Z1535⟩,⟨(R u64 Z2466 64),Z7662,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3679⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5261,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1815,Z6768,Z1815,Z1815⟩,(R u53 Z2761 53),Z3881⟩,⟨⟨(R u117 Z1065 117),Z5492,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 Z2014 111),Z7069,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z3013 57),(R Z4473 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4512,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1095,Z5508,Z1095,Z1095⟩,⟨(R Z2056 u56 56),Z7074,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z3028 121)⟩,⟨⟨Z264,(R Z4799 u78 78),Z264,Z264⟩,⟨Z1358,Z5686,Z1358,Z1358⟩,⟨(R Z2318 u47 47),Z7383,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3357⟩,⟨⟨Z543,Z5070,Z543,Z543⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5816,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u64 Z2474 64),Z7683,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3694⟩,⟨⟨(R u32 Z772 32),(R Z5269 u106 106),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u4 Z1828 4),Z6775,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2819 53),Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4613,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1125 u118 118),(R Z5546 u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2123 121),Z7128,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3092⟩,⟨⟨(R u4 Z339 4),(R Z4824 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5722,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2354,Z7428,Z2354,Z2354⟩,Z3454⟩,⟨⟨(R u68 Z589 68),Z5140,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1594,Z5852,Z1594,Z1594⟩,⟨Z2623,Z7799,Z2623,Z2623⟩,Z3735⟩,⟨⟨(R u114 Z903 114),Z5296,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u68 Z1864 68),Z6830,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4670,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1176,Z5569,Z1176,Z1176⟩,⟨(R Z2210 u47 47),Z7196,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z378 68),(R Z4858 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1479,(R Z5753 u106 106),Z1479,Z1479⟩,⟨Z2377,Z7461,Z2377,Z2377⟩,Z3543⟩,⟨⟨Z658,Z5170,Z658,Z658⟩,⟨(R u64 (R u32 Z1621 32) 64),Z6513,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u120 Z2697 120),Z3801⟩,⟨⟨(R u4 Z973 4),(R Z5444 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1945,Z6904,Z1945,Z1945⟩,(R u121 Z2931 121),Z4177⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4760 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5663 u106 106),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2248,Z7300,Z2248,Z2248⟩,(R u64 Z3270 64)⟩,⟨⟨(R u26 Z452 26),(R Z4880 u78 78),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1510,(R Z5782 u106 106),Z1510,Z1510⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7593,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3595⟩,⟨⟨Z676,Z5226,Z676,Z676⟩,⟨Z1734,Z6738,Z1734,Z1734⟩,(R u53 Z2728 53),Z3864⟩,⟨⟨(R u68 Z1016 68),(R Z5472 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1975 u118 118),Z7048,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2973 121),Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4552,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,Z5529,Z1101,Z1101⟩,⟨(R u120 Z2066 120),Z7078,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z3038 121)⟩,⟨⟨Z277,(R Z4806 u78 78),Z277,Z277⟩,⟨Z1368,Z5700,Z1368,Z1368⟩,⟨(R u111 Z2322 111),Z7399,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3376⟩,⟨⟨(R u4 Z555 4),Z5094,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1557 32),Z5822,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 Z2484 111),Z7698,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3712⟩,⟨⟨(R u79 Z793 79),(R Z5276 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1836 4),Z6783,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u120 (R u117 Z2833 117) 120),(R Z3934 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4629,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1137,Z5551,Z1137,Z1137⟩,⟨(R Z2131 u106 106),Z7138,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z346 4),(R Z4841 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5729,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2358,Z7437,Z2358,Z2358⟩,Z3469⟩,⟨⟨Z599,Z5147,Z599,Z599⟩,⟨(R u79 Z1598 79),Z5872,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2649,Z7828,Z2649,Z2649⟩,Z3741⟩,⟨⟨Z935,Z5310,Z935,Z935⟩,⟨(R u53 Z1885 53),Z6842,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R u120 (R Z2911 u118 118) 120) u128 128),(R Z4029 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4704,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1180,Z5579,Z1180,Z1180⟩,⟨(R u111 Z2220 111),Z7234,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z4863 u78 78) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,(R Z5759 u106 106),Z1497,Z1497⟩,⟨(R (R Z2396 u78 78) u106 106),Z7468,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3566⟩,⟨⟨Z662,Z5177,Z662,Z662⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6525,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u120 (R u114 Z2704 114) 120),Z3830⟩,⟨⟨(R u4 Z986 4),Z5453,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1950,Z6935,Z1950,Z1950⟩,(R u121 Z2937 121),Z4228⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4767 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1277 121),(R Z5669 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2274,Z7332,Z2274,Z2274⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4886 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u32 Z1514 32),Z5791,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7634,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3619⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z5233,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1765,Z6743,Z1765,Z1765⟩,(R u53 Z2735 53),Z3874⟩,⟨⟨(R u53 Z1038 53),Z5479,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2001 u47 47),Z7057,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z3000 57),Z4389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4569 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,Z5535,Z1105,Z1105⟩,⟨(R u120 Z2073 120),Z7096,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3052⟩,⟨⟨Z291,(R Z4814 u78 78),Z291,Z291⟩,⟨Z1390,(R Z5708 u106 106),Z1390,Z1390⟩,⟨(R u111 Z2336 111),Z7412,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3413⟩,⟨⟨(R u4 Z563 4),Z5101,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1564,Z5835,Z1564,Z1564⟩,⟨(R Z2506 u128 128),Z7718,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3718⟩,⟨⟨(R u65 Z843 65),Z5283,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),Z6787,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2843 117),(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4645,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1154,Z5557,Z1154,Z1154⟩,⟨Z2158,Z7148,Z2158,Z2158⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z353 4),(R Z4847 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1469,Z5735,Z1469,Z1469⟩,⟨Z2362,Z7444,Z2362,Z2362⟩,Z3527⟩,⟨⟨(R u79 Z639 79),(R Z5152 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1611 32),Z6129,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R Z2662 u113 113),Z3760⟩,⟨⟨Z956,Z5422,Z956,Z956⟩,⟨(R u117 Z1907 117),Z6851,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2920 57),(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4722,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1205 u56 56),Z5586,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u111 Z2232 111),Z7274,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3211⟩,⟨⟨(R u65 Z421 65),(R Z4868 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5765 u106 106),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7475,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3574⟩,⟨⟨Z666,Z5192,Z666,Z666⟩,⟨(R u65 Z1689 65),Z6719,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u120 Z2710 120),Z3840⟩,⟨⟨(R u68 Z1002 68),Z5462,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1955,Z6967,Z1955,Z1955⟩,(R u121 (R Z2945 u113 113) 121),Z4248⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4774 u78 78) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u26 Z1302 26),Z5675,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2287,Z7344,Z2287,Z2287⟩,Z3331⟩,⟨⟨Z493,(R Z4896 u78 78),Z493,Z493⟩,⟨(R u26 Z1518 26),Z5797,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z7648,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3674⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z5258 u106 106),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1805,Z6760,Z1805,Z1805⟩,(R u117 Z2745 117),Z3878⟩,⟨⟨(R u117 Z1059 117),Z5486,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2007,Z7063,Z2007,Z2007⟩,(R u57 Z3010 57),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4585 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5541,Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z7114,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u79 Z327 79),(R Z4818 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5715 u106 106),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2350,Z7419,Z2350,Z2350⟩,Z3425⟩,⟨⟨(R u68 Z581 68),Z5136,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1590,Z5845,Z1590,Z1590⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u118 118),Z7754,(R (R u114 (R Z2607 u113 113) 114) u118 118),(R (R u114 (R Z2607 u113 113) 114) u118 118)⟩,Z3726⟩,⟨⟨(R Z859 u113 113),Z5290,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u68 Z1859 68),Z6814,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 Z2891 120),(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4662,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1160,Z5563,Z1160,Z1160⟩,⟨Z2162,Z7168,Z2162,Z2162⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z371 68),(R Z4852 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1473,Z5746,Z1473,Z1473⟩,⟨Z2366,Z7448,Z2366,Z2366⟩,Z3534⟩,⟨⟨Z654,Z5163,Z654,Z654⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6305,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R Z2691 u56 56),Z3787⟩,⟨⟨Z966,Z5428,Z966,Z966⟩,⟨(R u117 Z1914 117),Z6886,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2927 57),Z4133⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4729,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u120 Z1224 120),Z5658,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2243,Z7296,Z2243,Z2243⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4874 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u26 Z1505 26),(R Z5771 u106 106),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7527,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3589⟩,⟨⟨Z670,Z5219,Z670,Z670⟩,⟨(R u65 Z1700 65),Z6733,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2724 53),Z3859⟩,⟨⟨(R u68 Z1010 68),(R Z5466 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,Z7005,Z1968,Z1968⟩,(R u57 (R u26 Z2950 26) 57),Z4337⟩⟩,⟨⟨⟨Z244,(R Z4779 u78 78),Z244,Z244⟩,⟨(R u26 Z1313 26),Z5680,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2292 u106 106),Z7356,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3351⟩,⟨⟨(R u79 Z526 79),(R Z4903 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5809,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u64 Z2470 64),Z7663,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3683⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z5265,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1816,Z6769,Z1816,Z1816⟩,(R u53 Z2762 53),Z3882⟩,⟨⟨(R u117 Z1067 117),Z5493,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2026,Z7070,Z2026,Z2026⟩,(R u57 Z3014 57),Z4481⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4528,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1097,Z5521,Z1097,Z1097⟩,⟨(R u120 Z2059 120),Z7075,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z3029 121)⟩,⟨⟨Z270,(R (R Z4803 u78 78) u106 106),Z270,Z270⟩,⟨Z1363,Z5690,Z1363,Z1363⟩,⟨(R Z2319 u47 47),Z7384,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3359⟩,⟨⟨Z546,Z5072,Z546,Z546⟩,⟨Z1553,Z5818,Z1553,Z1553⟩,⟨(R Z2476 u47 47),Z7688,(R Z2476 u47 47),(R Z2476 u47 47)⟩,Z3707⟩,⟨⟨(R u32 Z774 32),(R Z5270 u106 106),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u4 Z1831 4),Z6779,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2820 53),Z3890⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4616,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1126 u118 118),(R Z5548 u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2125 121),Z7131,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3093⟩,⟨⟨(R u4 Z340 4),(R Z4825 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1429,Z5723,Z1429,Z1429⟩,⟨Z2355,Z7430,Z2355,Z2355⟩,Z3455⟩,⟨⟨(R u68 Z590 68),Z5143,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u79 Z1595 79),Z5866,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2634,Z7808,Z2634,Z2634⟩,Z3737⟩,⟨⟨(R Z911 u90 90),Z5297,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1871,Z6834,Z1871,Z1871⟩,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R Z4017 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4672,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1177,Z5570,Z1177,Z1177⟩,⟨(R Z2212 u47 47),Z7197,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3158⟩,⟨⟨(R u68 Z379 68),(R (R Z4859 u78 78) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1481,(R Z5754 u106 106),Z1481,Z1481⟩,⟨Z2382,Z7462,Z2382,Z2382⟩,Z3550⟩,⟨⟨Z659,Z5171,Z659,Z659⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6515,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R u120 Z2698 120),Z3803⟩,⟨⟨(R u4 Z976 4),Z5446,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1946,Z6913,Z1946,Z1946⟩,(R u121 Z2933 121),Z4185⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4761 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1248 57),(R Z5664 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z7301,Z2254,Z2254⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R u26 Z456 26),(R Z4881 u78 78),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5787 u106 106),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u111 Z2439 111),Z7601,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3596⟩,⟨⟨Z677,Z5228,Z677,Z677⟩,⟨(R Z1738 u50 50),Z6739,(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u53 Z2729 53),Z3866⟩,⟨⟨Z1023,Z5474,Z1023,Z1023⟩,⟨Z1977,Z7049,Z1977,Z1977⟩,(R u121 (R u114 Z2974 114) 121),(R Z4381 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4557 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,Z5531,Z1102,Z1102⟩,⟨(R u120 Z2068 120),Z7080,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z279 u78 78),(R Z4810 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1373,Z5705,Z1373,Z1373⟩,⟨(R u111 Z2323 111),Z7402,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3382⟩,⟨⟨(R u4 Z557 4),Z5095,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1558 32),Z5829,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2485 111),Z7700,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3713⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5277,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1837 4),Z6784,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u120 (R u117 Z2834 117) 120),Z3942⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4637,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1141,Z5552,Z1141,Z1141⟩,⟨Z2147,Z7139,Z2147,Z2147⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z347 4),(R Z4842 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5730,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2359,Z7438,Z2359,Z2359⟩,Z3471⟩,⟨⟨Z609,(R Z5148 u106 106),Z609,Z609⟩,⟨(R u79 Z1599 79),Z5957,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2658,Z7833,Z2658,Z2658⟩,Z3756⟩,⟨⟨Z938,Z5311,Z938,Z938⟩,⟨(R u117 Z1900 117),Z6843,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2916 57),(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4705,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1181,Z5580,Z1181,Z1181⟩,⟨(R u111 Z2221 111),Z7253,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z4865 u78 78) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1498,(R Z5760 u106 106),Z1498,Z1498⟩,⟨(R (R Z2397 u78 78) u106 106),Z7469,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3568⟩,⟨⟨Z663,Z5184,Z663,Z663⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6544,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u114 Z2706 114),Z3833⟩,⟨⟨(R u4 Z987 4),Z5456,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1951,Z6940,Z1951,Z1951⟩,(R u121 Z2938 121),Z4233⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4769 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),(R Z5670 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2276,Z7334,Z2276,Z2276⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4887 u78 78),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u32 Z1515 32),Z5793,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7638,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3620⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5234,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1771,Z6744,Z1771,Z1771⟩,(R u53 Z2736 53),Z3875⟩,⟨⟨(R u117 Z1053 117),Z5480,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2003 u47 47),Z7058,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z3001 57),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4577 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,Z5537,Z1107,Z1107⟩,⟨(R u120 Z2076 120),Z7103,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3062⟩,⟨⟨(R Z302 u15 15),(R Z4815 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1392,(R Z5709 u106 106),Z1392,Z1392⟩,⟨Z2346,Z7416,Z2346,Z2346⟩,Z3417⟩,⟨⟨(R u4 Z564 4),Z5112,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1566,Z5836,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7736,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3719⟩,⟨⟨(R u65 Z845 65),Z5284,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),Z6788,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2845 117),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4648,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1156,Z5558,Z1156,Z1156⟩,⟨Z2159,Z7158,Z2159,Z2159⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z361 68),(R Z4848 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1470,Z5736,Z1470,Z1470⟩,⟨Z2363,Z7445,Z2363,Z2363⟩,Z3530⟩,⟨⟨(R u79 Z641 79),(R Z5156 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1612 32),Z6149,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2663 u113 113),Z3763⟩,⟨⟨Z958,Z5423,Z958,Z958⟩,⟨(R u117 Z1909 117),Z6852,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2921 57),(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4724,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1211,(R Z5653 u106 106),Z1211,Z1211⟩,⟨(R u111 Z2234 111),Z7279,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u65 Z422 65),(R Z4869 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1502 32),(R Z5766 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u111 Z2428 111),Z7479,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3575⟩,⟨⟨Z667,Z5208,Z667,Z667⟩,⟨(R u65 Z1692 65),Z6725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2721 53),Z3841⟩,⟨⟨(R u68 Z1004 68),Z5463,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1959,Z6976,Z1959,Z1959⟩,Z2946,Z4252⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4775 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u26 Z1310 26),Z5677,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2289 u106 106),Z7348,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3337⟩,⟨⟨(R Z514 u15 15),(R Z4897 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u26 Z1519 26),Z5799,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u111 Z2448 111),Z7656,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3675⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5259,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1813,Z6764,Z1813,Z1813⟩,(R u117 Z2751 117),Z3879⟩,⟨⟨(R u117 Z1062 117),Z5487,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u111 Z2008 111),Z7064,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z3011 57),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4588 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,(R Z5542 u106 106),Z1116,Z1116⟩,⟨(R u57 Z2095 57),Z7119,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3076⟩,⟨⟨Z330,(R Z4819 u78 78),Z330,Z330⟩,⟨(R u26 Z1398 26),(R Z5716 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2351,Z7423,Z2351,Z2351⟩,Z3427⟩,⟨⟨(R u68 Z583 68),Z5137,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u79 Z1591 79),Z5846,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u118 118),Z7759,(R (R u114 (R Z2608 u113 113) 114) u118 118),(R (R u114 (R Z2608 u113 113) 114) u118 118)⟩,Z3727⟩,⟨⟨Z864,Z5291,Z864,Z864⟩,⟨(R u68 Z1860 68),Z6818,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 Z2892 120),(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4663,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1161,Z5564,Z1161,Z1161⟩,⟨Z2189,Z7173,Z2189,Z2189⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z372 68),(R Z4854 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1474,Z5750,Z1474,Z1474⟩,⟨Z2367,Z7449,Z2367,Z2367⟩,Z3538⟩,⟨⟨Z655,Z5164,Z655,Z655⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6412,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R (R Z2692 u50 50) u56 56),Z3789⟩,⟨⟨Z967,Z5429,Z967,Z967⟩,⟨(R u117 Z1917 117),Z6892,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2928 57),(R Z4149 u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4730,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1229 u96 96),Z5660,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2244,Z7297,Z2244,Z2244⟩,(R u64 Z3265 64)⟩,⟨⟨Z436,(R Z4875 u78 78),Z436,Z436⟩,⟨(R u26 Z1506 26),(R Z5772 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u111 Z2433 111),Z7535,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3591⟩,⟨⟨Z671,Z5220,Z671,Z671⟩,⟨(R u65 Z1703 65),Z6734,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2725 53),Z3860⟩,⟨⟨(R u68 Z1012 68),(R Z5468 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1971 u118 118),Z7027,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z2952 57),Z4349⟩⟩,⟨⟨⟨Z248,(R Z4781 u78 78),Z248,Z248⟩,⟨(R u26 Z1314 26),Z5682,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2294 u106 106),Z7357,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3352⟩,⟨⟨(R u79 Z531 79),Z5062,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5810,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u64 Z2471 64),Z7669,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3684⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z5266,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1817,Z6770,Z1817,Z1817⟩,(R u53 Z2763 53),Z3883⟩,⟨⟨(R u117 Z1069 117),Z5500,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2030,Z7071,Z2030,Z2030⟩,(R u57 Z3015 57),Z4493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4533,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R Z5522 u106 106),Z1098,Z1098⟩,⟨(R u120 Z2062 120),Z7076,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z275 u78 78),(R Z4804 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1364,Z5691,Z1364,Z1364⟩,⟨Z2320,Z7388,Z2320,Z2320⟩,Z3372⟩,⟨⟨(R u4 Z548 4),Z5091,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1554 32),Z5820,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2481 111),Z7692,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3708⟩,⟨⟨(R Z780 u15 15),(R Z5274 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1833 4),Z6781,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2821 53),(R Z3894 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4620,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1134,(R Z5549 u106 106),Z1134,Z1134⟩,⟨(R u121 Z2126 121),Z7132,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3094⟩,⟨⟨(R u4 Z341 4),(R Z4838 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1430,Z5724,Z1430,Z1430⟩,⟨Z2356,Z7434,Z2356,Z2356⟩,Z3456⟩,⟨⟨(R u68 Z592 68),Z5145,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u79 Z1596 79),Z5867,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2635,Z7813,Z2635,Z2635⟩,Z3738⟩,⟨⟨Z917,Z5305,Z917,Z917⟩,⟨(R u53 Z1874 53),Z6835,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u120 (R Z2908 u118 118) 120),(R Z4020 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4697,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1178,Z5571,Z1178,Z1178⟩,⟨(R Z2215 u47 47),Z7198,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3183⟩,⟨⟨Z384,(R (R Z4860 u78 78) u106 106),Z384,Z384⟩,⟨Z1495,(R Z5756 u106 106),Z1495,Z1495⟩,⟨Z2388,Z7463,Z2388,Z2388⟩,Z3563⟩,⟨⟨Z660,Z5175,Z660,Z660⟩,⟨(R u32 Z1623 32),Z6517,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u120 Z2699 120),Z3806⟩,⟨⟨(R u4 Z980 4),Z5447,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1948,Z6917,Z1948,Z1948⟩,(R u121 Z2934 121),Z4187⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4765 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1274 121),(R Z5665 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2267,Z7302,Z2267,Z2267⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R u26 Z459 26),(R Z4882 u78 78),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5788 u106 106),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7619,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3613⟩,⟨⟨Z678,Z5230,Z678,Z678⟩,⟨(R u114 Z1744 114),Z6741,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u53 Z2731 53),Z3868⟩,⟨⟨(R u53 Z1027 53),Z5476,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z7053,Z1984,Z1984⟩,(R u121 (R u114 Z2977 114) 121),(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4562 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R Z5532 u106 106),Z1103,Z1103⟩,⟨(R u120 Z2070 120),Z7087,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z3040 121)⟩,⟨⟨(R Z280 u78 78),(R Z4811 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1374,Z5706,Z1374,Z1374⟩,⟨(R u111 Z2325 111),Z7407,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3384⟩,⟨⟨(R u4 Z560 4),Z5099,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1560 32),Z5830,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2487 111),Z7701,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3715⟩,⟨⟨(R u1 Z814 1),Z5278,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),Z6785,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u120 (R u117 Z2835 117) 120),Z3954⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4640,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1146,Z5554,Z1146,Z1146⟩,⟨Z2151,Z7140,Z2151,Z2151⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z351 4),(R Z4844 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5731,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2360,Z7439,Z2360,Z2360⟩,Z3501⟩,⟨⟨(R Z620 u15 15),(R Z5149 u106 106),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1601 u96 96),Z5985,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2660 u113 113),Z3758⟩,⟨⟨Z952,Z5312,Z952,Z952⟩,⟨(R u117 Z1903 117),Z6844,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2917 57),(R Z4037 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4708,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5584,Z1182,Z1182⟩,⟨(R u111 Z2222 111),Z7260,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z4866 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1499,(R Z5761 u106 106),Z1499,Z1499⟩,⟨(R Z2398 u78 78),Z7470,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3569⟩,⟨⟨Z664,Z5186,Z664,Z664⟩,⟨(R u32 Z1627 32),Z6564,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u114 Z2707 114),Z3835⟩,⟨⟨(R u4 Z989 4),Z5457,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1952,Z6941,Z1952,Z1952⟩,(R u121 Z2941 121),Z4245⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4770 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),(R Z5671 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2278,Z7337,Z2278,Z2278⟩,(R u64 (R Z3285 u56 56) 64)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4888 u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u32 Z1516 32),Z5794,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7639,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3641⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z5247,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1773,Z6746,Z1773,Z1773⟩,(R u117 Z2743 117),Z3876⟩,⟨⟨(R u117 Z1056 117),Z5481,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2004,Z7059,Z2004,Z2004⟩,(R u57 Z3002 57),Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4578 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,Z5539,Z1110,Z1110⟩,⟨Z2078,Z7109,Z2078,Z2078⟩,Z3066⟩,⟨⟨(R Z303 u15 15),(R (R Z4816 u78 78) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1393,(R Z5710 u106 106),Z1393,Z1393⟩,⟨Z2348,Z7417,Z2348,Z2348⟩,Z3422⟩,⟨⟨(R u4 Z566 4),Z5127,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1568,Z5837,Z1568,Z1568⟩,⟨(R u114 Z2601 114),Z7737,(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3722⟩,⟨⟨(R u65 Z849 65),Z5285,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),Z6789,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2847 117),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4653,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1157,Z5559,Z1157,Z1157⟩,⟨Z2160,Z7159,Z2160,Z2160⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z4849 u78 78) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1471,Z5737,Z1471,Z1471⟩,⟨Z2364,Z7446,Z2364,Z2364⟩,Z3531⟩,⟨⟨(R Z650 u78 78),Z5157,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6153,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,(R Z2665 u113 113),Z3784⟩,⟨⟨Z961,Z5424,Z961,Z961⟩,⟨(R u117 Z1911 117),Z6874,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2922 57),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4725,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u120 Z1212 120),Z5654,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2239,Z7288,Z2239,Z2239⟩,(R u111 Z3256 111)⟩,⟨⟨(R u65 Z427 65),(R Z4871 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1503 32),(R Z5767 u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2429 111),Z7484,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3577⟩,⟨⟨Z668,(R Z5212 u106 106),Z668,Z668⟩,⟨(R u65 Z1694 65),Z6727,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2722 53),Z3854⟩,⟨⟨(R u68 Z1006 68),(R Z5464 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,Z6978,Z1961,Z1961⟩,(R u57 Z2947 57),Z4316⟩⟩,⟨⟨⟨Z225,(R Z4776 u78 78),Z225,Z225⟩,⟨(R u26 Z1311 26),Z5678,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2290 u106 106),Z7349,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3339⟩,⟨⟨(R Z515 u15 15),(R Z4901 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1520,Z5800,Z1520,Z1520⟩,⟨Z2454,Z7661,Z2454,Z2454⟩,Z3677⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5260,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1814,Z6767,Z1814,Z1814⟩,(R (R u117 (R Z2752 u113 113) 117) u118 118),Z3880⟩,⟨⟨(R u117 Z1064 117),Z5491,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2013,Z7068,Z2013,Z2013⟩,(R u57 Z3012 57),Z4469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4589,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R Z5543 u106 106),Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z7123,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3086⟩,⟨⟨Z334,(R Z4821 u78 78),Z334,Z334⟩,⟨(R u32 Z1401 32),Z5717,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2352,Z7424,Z2352,Z2352⟩,Z3443⟩,⟨⟨(R u68 Z586 68),(R Z5138 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1592,Z5850,Z1592,Z1592⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u118 118),Z7787,(R (R u114 (R Z2611 u113 113) 114) u118 118),(R (R u114 (R Z2611 u113 113) 114) u118 118)⟩,Z3729⟩,⟨⟨(R u114 Z894 114),Z5293,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u68 Z1862 68),Z6820,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2895 120),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4664,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1164,Z5565,Z1164,Z1164⟩,⟨Z2198,Z7191,Z2198,Z2198⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z373 68),(R Z4856 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1475,Z5751,Z1475,Z1475⟩,⟨Z2368,Z7456,Z2368,Z2368⟩,Z3539⟩,⟨⟨Z656,Z5167,Z656,Z656⟩,⟨(R u32 Z1617 32),Z6493,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u120 (R u114 Z2693 114) 120),Z3792⟩,⟨⟨Z968,Z5430,Z968,Z968⟩,⟨Z1919,Z6897,Z1919,Z1919⟩,(R u57 Z2929 57),Z4157⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4732,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1235,Z5661,Z1235,Z1235⟩,⟨Z2245,Z7298,Z2245,Z2245⟩,(R u64 Z3267 64)⟩,⟨⟨Z440,(R Z4876 u78 78),Z440,Z440⟩,⟨Z1508,(R Z5773 u106 106),Z1508,Z1508⟩,⟨(R u111 (R u79 Z2434 79) 111),Z7574,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3593⟩,⟨⟨Z672,Z5221,Z672,Z672⟩,⟨(R Z1706 u113 113),Z6736,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u53 Z2726 53),Z3861⟩,⟨⟨(R u68 Z1013 68),(R Z5470 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1973 u118 118),Z7038,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 (R u26 Z2953 26) 57),Z4361⟩⟩,⟨⟨⟨Z249,(R Z4782 u78 78),Z249,Z249⟩,⟨Z1341,Z5684,Z1341,Z1341⟩,⟨Z2295,Z7358,Z2295,Z2295⟩,Z3353⟩,⟨⟨Z535,(R Z5063 u106 106),Z535,Z535⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z5814,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2472,Z7673,Z2472,Z2472⟩,Z3686⟩,⟨⟨(R u79 Z752 79),Z5267,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1822 4),Z6773,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2817 53),Z3884⟩,⟨⟨Z1076,Z5506,Z1076,Z1076⟩,⟨Z2032,Z7072,Z2032,Z2032⟩,(R u121 Z3026 121),Z4501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22463 ok22463)
