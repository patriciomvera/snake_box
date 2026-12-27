import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s21601 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135024762902249558) (lf 155653) (lf 155653)) (node (lf 3959808043) (lf 8486466146488078221370) (lf 3959808043) (lf 3959808043)) (node (lf 118761350267028) (lf 7969669057857863204878) (lf 118761350267028) (lf 118761350267028)) (lf 136905775456441)) (node (node (lf 10403029131) (lf 1035930175722176540) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 1022398488668962828) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 990873288056373268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408159)) (node (node (lf 84023517438318590189256710) (lf 1026932871938015262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499311) (lf 1022424878290599968) (lf 1499311) (lf 1499311)) (node (lf 107598678076773038304280612) (lf 8191201130125690634266) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3514795)) (node (node (lf 18144022454287) (lf 9298185929530488422446) (lf 18144022454287) (lf 18144022454287)) (node (lf 13893197963) (lf 6051198665889813790732) (lf 13893197963) (lf 13893197963)) (lf 1958095) (lf 113258757996574))) (node (node (node (lf 1335435) (lf 1135043454465704056) (lf 1335435) (lf 1335435)) (node (lf 103365502861452) (lf 9372080998813587701818) (lf 103365502861452) (lf 103365502861452)) (node (lf 135804653084887) (lf 7231844330904412749838) (lf 135804653084887) (lf 135804653084887)) (lf 2056379)) (node (node (lf 1171471) (lf 1117010363385823260) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 1022399588314824718) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087639) (lf 6789095455934860443670) (lf 6376087639) (lf 6376087639)) (lf 3211569)) (node (node (lf 3825475609) (lf 1135026961187029022) (lf 3825475609) (lf 3825475609)) (node (lf 11953832472922519257092) (lf 1130506871703568422) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870067985174806694) (lf 1044923081459892256) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359091)) (node (node (lf 2214830105) (lf 9298086853637220974644) (lf 2214830105) (lf 2214830105)) (node (lf 990904631520952460) (lf 5903651734897633214476) (lf 990904631520952460) (lf 990904631520952460)) (lf 811091) (lf 1026916381612605486))) (node (node (node (lf 188423) (lf 136347495153692) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 8043744299713359953998) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 8191201123528620867598) (lf 1777753) (lf 1777753)) (lf 1040505)) (node (node (lf 3288604689) (lf 837765192095219742) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 1130524462681915412) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418639) (lf 6125057705276382412822) (lf 69825364418639) (lf 69825364418639)) (lf 3473723)) (node (node (lf 50031738724379) (lf 6863008546213539004462) (lf 50031738724379) (lf 50031738724379)) (node (lf 7896134315035445444742) (lf 1130522266342981692) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 1044925280483147812) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3441023)) (node (node (lf 15369314469) (lf 9297996782744185028662) (lf 15369314469) (lf 15369314469)) (node (lf 113813078204559) (lf 8191075021639542636556) (lf 113813078204559) (lf 113813078204559)) (lf 8121131109) (lf 837769595309211702))) (node (node (node (lf 1187973) (lf 963869282075574300) (lf 1187973) (lf 1187973)) (node (lf 33538661720085) (lf 9298140915524447191126) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 6936669407425293664276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260685)) (node (node (lf 12013723795) (lf 981884780365135902) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1130491477735243802) (lf 1548349) (lf 1548349)) (node (lf 6376071201) (lf 6789122479731647971354) (lf 6376071201) (lf 6376071201)) (lf 3408207)) (node (node (lf 33537051025421) (lf 7600977388355065577518) (lf 33537051025421) (lf 33537051025421)) (node (lf 1646789) (lf 1022439175700070488) (lf 1646789) (lf 1646789)) (node (lf 2056395) (lf 7969840217733447778360) (lf 2056395) (lf 2056395)) (lf 117656804573212)) (node (node (lf 3288670247) (lf 9371972910223507357750) (lf 3288670247) (lf 3288670247)) (node (lf 1728659) (lf 8560280119092047478796) (lf 1728659) (lf 1728659)) (lf 16712130775) (lf 1135009369605242938)))) (node (node (node (node (lf 155659) (lf 1135026961925505114) (lf 155659) (lf 155659)) (node (lf 1400971) (lf 8486484160886587736122) (lf 1400971) (lf 1400971)) (node (lf 52232775721031) (lf 6125012664882062114830) (lf 52232775721031) (lf 52232775721031)) (lf 136905708339384)) (node (node (lf 11476787339) (lf 963882476215304220) (lf 11476787339) (lf 11476787339)) (node (lf 11437512781245968695318) (lf 1022405085738827788) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6241869853) (lf 8117414150532183326740) (lf 6241869853) (lf 6241869853)) (lf 3211553)) (node (node (lf 819738705199775878) (lf 963883575726948382) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 139650460467374) (lf 1022438072430329888) (lf 139650460467374) (lf 139650460467374)) (node (lf 1044961022799544484) (lf 8191345245313766752282) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3408231)) (node (node (lf 52229017165839) (lf 9372062977818008420398) (lf 52229017165839) (lf 52229017165839)) (node (lf 51132458688581) (lf 6936642381429482881036) (lf 51132458688581) (lf 51132458688581)) (lf 16040911023) (lf 136348502523934))) (node (node (node (lf 1597603) (lf 1144052852743716988) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 8412679180088710447180) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 8191075022739054264334) (lf 135804250415255) (lf 135804250415255)) (lf 8389500989)) (node (node (lf 113811198713999) (lf 1117012562409111580) (lf 113811198713999) (lf 113811198713999)) (node (lf 94300641405253634983526424) (lf 1022405085873045518) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6376054863) (lf 8117261029244364079126) (lf 6376054863) (lf 6376054863)) (lf 3408183)) (node (node (lf 10805780631) (lf 1135032458745249822) (lf 10805780631) (lf 10805780631)) (node (lf 13758963909) (lf 1044959919260631078) (lf 13758963909) (lf 13758963909)) (node (lf 66527500755017) (lf 8117414157129253093408) (lf 66527500755017) (lf 66527500755017)) (lf 3252619)) (node (node (lf 2617548835) (lf 9298140896832749518900) (lf 2617548835) (lf 2617548835)) (node (lf 12322920488879339946054) (lf 6936669403027247153164) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 2056439) (lf 1144009971924451374))) (node (node (node (lf 1237127) (lf 819750793317302300) (lf 1237127) (lf 1237127)) (node (lf 12148170915) (lf 8412697195586731589710) (lf 12148170915) (lf 12148170915)) (node (lf 14564384969) (lf 5682272796012252938260) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 10805715085) (lf 981880382318559262) (lf 10805715085) (lf 10805715085)) (node (lf 9150418326558640242840) (lf 1130491477466808342) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122610245099727) (lf 8191183113528157863958) (lf 122610245099727) (lf 122610245099727)) (lf 3547567)) (node (node (lf 102264984453258) (lf 8486322024702932336686) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466157489704943750) (lf 1022435875822960708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909387) (lf 1044926379994775590) (lf 909387) (lf 909387)) (lf 3277185)) (node (node (lf 56628540203047) (lf 8412634131997808754742) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695949) (lf 828739301008605196) (lf 1695949) (lf 1695949)) (lf 7852564533) (lf 1135007170716205110))) (node (node (node (lf 1253521) (lf 1135006070465789980) (lf 1253521) (lf 1253521)) (node (lf 103915996995749) (lf 9372062999808240975958) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610379350227) (lf 8559982885914686996500) (lf 122610379350227) (lf 122610379350227)) (lf 3260687)) (node (node (lf 7748434236364146507923) (lf 1144014369366392862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570810909) (lf 1022424877887946778) (lf 68723570810909) (lf 68723570810909)) (node (lf 761889) (lf 7969714100451206758426) (lf 761889) (lf 761889)) (lf 3424599)) (node (node (lf 33537319477269) (lf 8486421103894734667822) (lf 33537319477269) (lf 33537319477269)) (node (lf 1908937) (lf 1044959922884509788) (lf 1908937) (lf 1908937)) (node (lf 8389501029) (lf 8191246184813662093372) (lf 8389501029) (lf 8389501029)) (lf 125351036682247)) (node (node (lf 3825541157) (lf 7600977394952135344186) (lf 3825541157) (lf 3825541157)) (node (lf 14698569923) (lf 6936642382528994508814) (lf 14698569923) (lf 14698569923)) (lf 17114783927) (lf 1026932874152804428)))) (node (node (node (node (lf 1138821) (lf 1135032459349426276) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 8486529196882861523002) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151174) (lf 7231817309306648477710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056315)) (node (node (lf 7453250302387237781643) (lf 1117004865827602460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416639143) (lf 1022420478901846028) (lf 12416639143) (lf 12416639143)) (node (lf 6241755165) (lf 8560172037099036901396) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 1253401) (lf 1135020364117164062) (lf 1253401) (lf 1253401)) (node (lf 12685090977) (lf 1044959918857977888) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563847118798918) (lf 8117306070738196004896) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539303)) (node (node (lf 52228882882575) (lf 7600896326860307644468) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758980237) (lf 8117234002149041668108) (lf 13758980237) (lf 13758980237)) (lf 1949928) (lf 139647037456414))) (node (node (node (lf 303109) (lf 100059182252060) (lf 303109) (lf 303109)) (node (lf 11745452175) (lf 8412697194487219961932) (lf 11745452175) (lf 11745452175)) (node (lf 122609976533143) (lf 7305658328797149446158) (lf 122609976533143) (lf 122609976533143)) (lf 16980590780)) (node (node (lf 927837190414786694) (lf 1135032458745249820) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 136901614297269) (lf 1022424877082640398) (lf 136901614297269) (lf 136901614297269)) (node (lf 6375989279) (lf 720658406972850198) (lf 6375989279) (lf 6375989279)) (lf 3522871)) (node (node (lf 12416393365) (lf 1144040757645852702) (lf 12416393365) (lf 12416393365)) (node (lf 1630279) (lf 124809468690480) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 7969885240535582031904) (lf 136904835916005) (lf 136904835916005)) (lf 3375485)) (node (node (lf 11476983971) (lf 9372080995515052818484) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 8559982881516640485388) (lf 13893198023) (lf 13893198023)) (lf 2056419) (lf 1026919680013271092))) (node (node (node (lf 598033) (lf 963865983540641820) (lf 598033) (lf 598033)) (node (lf 12282388627) (lf 9150611994532729618510) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043033) (lf 7231799298206673846292) (lf 136903762043033) (lf 136903762043033)) (lf 3178761)) (node (node (lf 1543675923) (lf 1135002771930857502) (lf 1543675923) (lf 1543675923)) (node (lf 11585104750433446215706) (lf 1022424877619511318) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1144036915530088654) (lf 8191201127926667378710) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3342661)) (node (node (lf 981886983751221386) (lf 7600896323561772761134) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7047028807) (lf 1044959921273897028) (lf 7047028807) (lf 7047028807)) (node (lf 614443) (lf 8191345251910836518950) (lf 614443) (lf 614443)) (lf 95666571690012)) (node (node (lf 127005875364007) (lf 8486466144289054965814) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679561) (lf 8117396131735627300876) (lf 1679561) (lf 1679561)) (lf 8523800679) (lf 927843786880041018))) (node (node (node (lf 1646745) (lf 963870381587218460) (lf 1646745) (lf 1646745)) (node (lf 103916265447573) (lf 9298194960918998990938) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510733439131) (lf 6936696429023057936404) (lf 121510733439131) (lf 121510733439131)) (lf 3277077)) (node (node (lf 10182836931263069331460) (lf 981886979388424222) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685107381) (lf 1022439171539320858) (lf 12685107381) (lf 12685107381)) (node (lf 843875) (lf 8117306067439661121562) (lf 843875) (lf 843875)) (lf 3359067)) (node (node (lf 51131384602653) (lf 8043744282121173909550) (lf 51131384602653) (lf 51131384602653)) (node (lf 6107537483) (lf 5903597691702104670220) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 8191327255104513048646) (lf 8523735143) (lf 8523735143)) (lf 138547525812252)) (node (node (lf 7046897705) (lf 8486421110491804434490) (lf 7046897705) (lf 7046897705)) (node (lf 14564352149) (lf 5682272792713718054926) (lf 14564352149) (lf 14564352149)) (lf 2039929) (lf 1144026464464650316)))) (node (node (node (node (lf 1138823) (lf 1135033558861054054) (lf 1138823) (lf 1138823)) (node (lf 12684927117) (lf 9298194943326812946490) (lf 12684927117) (lf 12684927117)) (node (lf 122610110882003) (lf 6125039686479826386958) (lf 122610110882003) (lf 122610110882003)) (lf 1007675)) (node (node (lf 9887797112474236461060) (lf 1135020364117164060) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 135802102669463) (lf 1130524462145044492) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353243) (lf 8560280123490093989908) (lf 16980353243) (lf 16980353243)) (lf 3408175)) (node (node (lf 5972893719) (lf 1135024762163740702) (lf 5972893719) (lf 5972893719)) (node (lf 13624729795) (lf 1022438072698765348) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 828750296124882976) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457387)) (node (node (lf 10551960965571011592206) (lf 9297996781644673400884) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14832738501) (lf 5903633720499123699724) (lf 14832738501) (lf 14832738501)) (lf 958515) (lf 837765197128482862))) (node (node (node (lf 1351813) (lf 117653515780124) (lf 1351813) (lf 1351813)) (node (lf 1369121227842846736) (lf 9371972922318135263308) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798002144061571222) (lf 1044913185855242254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17114718431)) (node (node (lf 2214731791) (lf 1135043453861691420) (lf 2214731791) (lf 2214731791)) (node (lf 136901614297257) (lf 1022405086275698708) (lf 136901614297257) (lf 136901614297257)) (node (lf 52232909938719) (lf 7305631311597431685142) (lf 52232909938719) (lf 52232909938719)) (lf 3309881)) (node (node (lf 14564139161) (lf 6862999539014284247086) (lf 14564139161) (lf 14564139161)) (node (lf 98531217821732469624815622) (lf 1022438074040942648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 8191345248612301635616) (lf 136904835915945) (lf 136904835915945)) (lf 3473789)) (node (node (lf 10773348927599102173188) (lf 8043618185729653817398) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13893165199) (lf 6936696424625011425292) (lf 13893165199) (lf 13893165199)) (lf 1859763) (lf 1135006071070359604))) (node (node (node (lf 1187975) (lf 1116988373152940060) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 9298276019115222040654) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 5903651739295679725588) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 10403094675) (lf 1135006070465789982) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 1022439171270885398) (lf 103916399648923) (lf 103916399648923)) (node (lf 139652943757518) (lf 8191345243114743496726) (lf 139652943757518) (lf 139652943757518)) (lf 3260743)) (node (node (lf 51129505521691) (lf 8486340039101441851438) (lf 51129505521691) (lf 51129505521691)) (node (lf 13490512069) (lf 1130525565549002822) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 999902477677985840) (lf 1958091) (lf 1958091)) (lf 102263641554972)) (node (node (lf 8486322024707362447494) (lf 9150566945342316298294) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107619411) (lf 8117450174931155845132) (lf 6107619411) (lf 6107619411)) (lf 7986798647) (lf 1026922978548154426))) (node (node (node (lf 1006739467) (lf 1144014369366392860) (lf 1006739467) (lf 1006739467)) (node (lf 846777897163571348) (lf 9372063007504822370404) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9224371956933029675210) (lf 8117288049742616723476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227927)) (node (node (lf 1237015) (lf 1135009369000722462) (lf 1237015) (lf 1237015)) (node (lf 2072765) (lf 124805307564064) (lf 2072765) (lf 2072765)) (node (lf 1859747) (lf 990876586591256602) (lf 1859747) (lf 1859747)) (lf 3490139)) (node (node (lf 51131384569869) (lf 8412697177994545545262) (lf 51131384569869) (lf 51131384569869)) (node (lf 14698520779) (lf 8190993956846249820172) (lf 14698520779) (lf 14698520779)) (lf 8523735087) (lf 98965106622494)) (node (node (lf 12416524453) (lf 8486430117691059191866) (lf 12416524453) (lf 12416524453)) (node (lf 14564237461) (lf 6789077437138304417806) (lf 14564237461) (lf 14564237461)) (lf 8121032793) (lf 1026938371845161046))))) (node (node (node (node (node (lf 286725) (lf 1144031962157006934) (lf 286725) (lf 286725)) (node (lf 1433771) (lf 9150548933142830039098) (lf 1433771) (lf 1433771)) (node (lf 120960373522580) (lf 8117243010447808053262) (lf 120960373522580) (lf 120960373522580)) (lf 136905775325369)) (node (node (lf 11476770955) (lf 1116994970222805020) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796951) (lf 1022399588180606988) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810525) (lf 7969822183543728963604) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 84023517546404981246148614) (lf 1035940071326973982) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2089143) (lf 1022425977802244128) (lf 2089143) (lf 2089143)) (node (lf 128108474179749) (lf 8117450182627737239578) (lf 128108474179749) (lf 128108474179749)) (lf 3375461)) (node (node (lf 52229017165851) (lf 9371972905825460846638) (lf 52229017165851) (lf 52229017165851)) (node (lf 14698504387) (lf 6124985642184786214924) (lf 14698504387) (lf 14698504387)) (lf 1958063) (lf 125353251864606))) (node (node (node (lf 1597579) (lf 1135043454599921784) (lf 1597579) (lf 1597579)) (node (lf 12617810060) (lf 7896134317226884448332) (lf 12617810060) (lf 12617810060)) (node (lf 122610110881943) (lf 7305631307199385174030) (lf 122610110881943) (lf 122610110881943)) (lf 2072701)) (node (node (lf 43433863667727) (lf 1135024762163740700) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 1130485979371716622) (lf 1515577) (lf 1515577)) (node (lf 6376087631) (lf 6936669408524805292054) (lf 6376087631) (lf 6376087631)) (lf 3244337)) (node (node (lf 5972959257) (lf 1144034160575987742) (lf 5972959257) (lf 5972959257)) (node (lf 11953940561512800755716) (lf 1022424878693253158) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1908841) (lf 7969822190140798730272) (lf 1908841) (lf 1908841)) (lf 3391859)) (node (node (lf 10625473221738958618640) (lf 9150548929844295155764) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1695823) (lf 6125012663782550487052) (lf 1695823) (lf 1695823)) (lf 811059) (lf 1135002772535476270))) (node (node (node (lf 319495) (lf 138546786844700) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 9150548944137946316878) (lf 3959873587) (lf 3959873587)) (node (lf 5973401673) (lf 8191237152325639897102) (lf 5973401673) (lf 5973401673)) (lf 1024121)) (node (node (lf 9731956877) (lf 918829986595848222) (lf 9731956877) (lf 9731956877)) (node (lf 136901614280857) (lf 1022401787874983958) (lf 136901614280857) (lf 136901614280857)) (node (lf 52232641437727) (lf 999881586956959766) (lf 52232641437727) (lf 52232641437727)) (lf 3506491)) (node (node (lf 50031738740763) (lf 7527091332868290822190) (lf 50031738740763) (lf 50031738740763)) (node (lf 8486430125394151096454) (lf 1130524465366270012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 8560118002699601379364) (lf 893027) (lf 893027)) (lf 3473791)) (node (node (lf 15369412773) (lf 7600977392753112088630) (lf 15369412773) (lf 15369412773)) (node (lf 122609439694991) (lf 8560009903114404757516) (lf 122609439694991) (lf 122609439694991)) (lf 8121131061) (lf 1026920779524898870))) (node (node (node (lf 1253509) (lf 1026919677798285340) (lf 1253509) (lf 1253509)) (node (lf 103916265447603) (lf 9371927891819419615318) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357895706) (lf 7969687075554907602964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293453)) (node (node (lf 14161207443) (lf 1026920777309929502) (lf 14161207443) (lf 14161207443)) (node (lf 33539064504349) (lf 124804904910874) (lf 33539064504349) (lf 33539064504349)) (node (lf 778273) (lf 6936696432321592819738) (lf 778273) (lf 778273)) (lf 3440975)) (node (node (lf 51129237069837) (lf 7896125293534955274286) (lf 51129237069837) (lf 51129237069837)) (node (lf 14564270277) (lf 1044959922616074328) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 8191201146618365050936) (lf 2056363) (lf 2056363)) (lf 119855693643804)) (node (node (lf 3825541159) (lf 9150620988537844842550) (lf 3825541159) (lf 3825541159)) (node (lf 14698602707) (lf 5534689832924518449166) (lf 14698602707) (lf 14698602707)) (lf 16712130743) (lf 1135009369739460666)))) (node (node (node (node (lf 286731) (lf 1144034161180262490) (lf 286731) (lf 286731)) (node (lf 12550791339) (lf 9150566947541339553850) (lf 12550791339) (lf 12550791339)) (node (lf 52232775720983) (lf 693632411162066958) (lf 52232775720983) (lf 52232775720983)) (lf 136905708208312)) (node (node (lf 13624270987) (lf 981896874993221660) (lf 13624270987) (lf 13624270987)) (node (lf 11437512780695877238806) (lf 1130491476795719692) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 68725718605901) (lf 8191201126827155750932) (lf 68725718605901) (lf 68725718605901)) (lf 3277089)) (node (node (lf 963853893275631750) (lf 981897974504865822) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548473) (lf 1130524463487221792) (lf 1548473) (lf 1548473)) (node (lf 125909249589412) (lf 8560280126788628873242) (lf 125909249589412) (lf 125909249589412)) (lf 3424615)) (node (node (lf 17044242358287) (lf 9372080992216517935150) (lf 17044242358287) (lf 17044242358287)) (node (lf 51132458639373) (lf 7231790286609372577804) (lf 51132458639373) (lf 51132458639373)) (lf 17114718415) (lf 138547391594526))) (node (node (node (lf 7158066364012550996100) (lf 1144052852877934716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 9150548943038434689100) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 6125057700878335901710) (lf 122609976631495) (lf 122609976631495)) (lf 8389369917)) (node (node (lf 113811198697611) (lf 1135026961187029020) (lf 113811198697611) (lf 113811198697611)) (node (lf 11511308765289750265880) (lf 1130491476929937422) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523604055) (lf 8191048005539336503318) (lf 8523604055) (lf 8523604055)) (lf 3424567)) (node (node (lf 12416393367) (lf 1144039658134208542) (lf 12416393367) (lf 12416393367)) (node (lf 15369576645) (lf 124806918242352) (lf 15369576645) (lf 15369576645)) (node (lf 13282128667113555558440) (lf 8191201133424225517600) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3449251)) (node (node (lf 11208532131) (lf 9150620987438333214772) (lf 11208532131) (lf 11208532131)) (node (lf 12322920488879339945998) (lf 7969687071156861091852) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2023651) (lf 819754097153851444))) (node (node (node (lf 1368199) (lf 837765192095219740) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 9150566958536455831630) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 5903633724897170210836) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 1187981) (lf 1026916379263352862) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 1130494776001740822) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 7305757412386998288406) (lf 140202699612375) (lf 140202699612375)) (lf 3178821)) (node (node (lf 119857170497674) (lf 9150404811357684154414) (lf 119857170497674) (lf 119857170497674)) (node (lf 1646665) (lf 1022438074846249028) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 8560118003799113007142) (lf 909355) (lf 909355)) (lf 138547525812229)) (node (node (lf 88858040197222780681601030) (lf 9298077847537477845046) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214353) (lf 846753699786522636) (lf 13893214353) (lf 13893214353)) (lf 2023543) (lf 1144014369970962486))) (node (node (node (lf 1384593) (lf 1144013269854748700) (lf 1384593) (lf 1384593)) (node (lf 103915996995733) (lf 9372081014206750490710) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610379350219) (lf 6125039689778361270292) (lf 122610379350219) (lf 122610379350219)) (lf 3293455)) (node (node (lf 1220629) (lf 918836583665713182) (lf 1220629) (lf 1220629)) (node (lf 12685107381) (lf 972862188551864346) (lf 12685107381) (lf 12685107381)) (node (lf 729121) (lf 8117288053041151606810) (lf 729121) (lf 729121)) (lf 3473751)) (node (node (lf 51129505521685) (lf 9298077843139431333934) (lf 51129505521685) (lf 51129505521685)) (node (lf 15638143177) (lf 1044959923018727518) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 8191327249606954909756) (lf 7315693645) (lf 7315693645)) (lf 125353386082332)) (node (node (lf 7046766629) (lf 7896125300132025040954) (lf 7046766629) (lf 7046766629)) (node (lf 14698569875) (lf 7305577264003856629774) (lf 14698569875) (lf 14698569875)) (lf 16577781975) (lf 1026932874287022156)))) (node (node (node (node (lf 1204357) (lf 1135032459483644004) (lf 1204357) (lf 1204357)) (node (lf 12684976293) (lf 9298185936127558189114) (lf 12684976293) (lf 12684976293)) (node (lf 103367511432038939215151126) (lf 7305604285601620901902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1024123)) (node (node (lf 1155085) (lf 1135019264605519900) (lf 1155085) (lf 1155085)) (node (lf 12416639127) (lf 1022424876948422668) (lf 12416639127) (lf 12416639127)) (node (lf 8389369885) (lf 8117459186528457113620) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 1677910037) (lf 1144027563506122782) (lf 1677910037) (lf 1677910037)) (node (lf 12617973920) (lf 124805575999524) (lf 12617973920) (lf 12617973920)) (node (lf 108203214782563847118798886) (lf 7969741125347505913888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309929)) (node (node (lf 10551960966121102983190) (lf 8043618184630142189620) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 121509793849541) (lf 8191020978444014092300) (lf 121509793849541) (lf 121509793849541)) (lf 974965) (lf 810743599364210734))) (node (node (node (lf 565253) (lf 102258473943068) (lf 565253) (lf 565253)) (node (lf 11745419407) (lf 8486484170782192386124) (lf 11745419407) (lf 11745419407)) (node (lf 135804653068439) (lf 846754799298150414) (lf 135804653068439) (lf 135804653068439)) (lf 2089087)) (node (node (lf 927837190347636870) (lf 1117019159478976540) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12416639145) (lf 1022438071222370318) (lf 12416639145) (lf 12416639145)) (node (lf 8523603999) (lf 6789122477532624715798) (lf 8523603999) (lf 8523603999)) (lf 3178809)) (node (node (lf 14563877013) (lf 1135043453861691422) (lf 14563877013) (lf 14563877013)) (node (lf 56630151028807) (lf 138003608223792) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016103) (lf 8117459193125526880288) (lf 16712016103) (lf 16712016103)) (lf 3391869)) (node (node (lf 12013854883) (lf 7527109351664846848054) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 6125039685380314759180) (lf 14966972619) (lf 14966972619)) (lf 2056403) (lf 1026919680147488820))) (node (node (node (lf 598041) (lf 981880382318559260) (lf 598041) (lf 598041)) (node (lf 12550824099) (lf 9371972923417646891086) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 7305586274501646270484) (lf 16711885001) (lf 16711885001)) (lf 3211529)) (node (node (lf 1812111379) (lf 1144009971319816222) (lf 1812111379) (lf 1812111379)) (node (lf 94905178115550791936065562) (lf 1022425977131155478) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610177982670) (lf 8191237156723686408214) (lf 122610177982670) (lf 122610177982670)) (lf 3162439)) (node (node (lf 18143888236565) (lf 7896044228741662457902) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973286981) (lf 1022435875957178438) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 990893079265738800) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 100064484048924)) (node (node (lf 6715398561535624495238) (lf 9150548930943806783542) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679505) (lf 7969840193544191967244) (lf 1679505) (lf 1679505)) (lf 8523800663) (lf 963872583899070522))) (node (node (node (lf 1646761) (lf 981884780365135900) (lf 1646761) (lf 1646761)) (node (lf 101716973625493) (lf 9372063002007264231514) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733373595) (lf 7231844334202947633172) (lf 121510733373595) (lf 121510733373595)) (lf 3293461)) (node (node (lf 12147925139) (lf 1026922976333217822) (lf 12147925139) (lf 12147925139)) (node (lf 139100906021045) (lf 1130525562596212762) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 7969741122048971030554) (lf 1876195) (lf 1876195)) (lf 3391835)) (node (node (lf 33537050976269) (lf 8412679163596036030510) (lf 33537050976269) (lf 33537050976269)) (node (lf 6107553867) (lf 639588116121894924) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 8191345279398627213400) (lf 7449927759) (lf 7449927759)) (lf 139646903238684)) (node (node (lf 11342766245) (lf 9298077849736501100602) (lf 11342766245) (lf 11342766245)) (node (lf 14832787605) (lf 5903633721598635327502) (lf 14832787605) (lf 14832787605)) (lf 8121147449) (lf 1135020364721520718)))) (node (node (node (node (lf 1204359) (lf 1135033558995271782) (lf 1204359) (lf 1204359)) (node (lf 12617859236) (lf 9371981919621785370682) (lf 12617859236) (lf 12617859236)) (node (lf 119311441748167) (lf 720654008926339086) (lf 119311441748167) (lf 119311441748167)) (lf 2072827)) (node (node (lf 9731940491) (lf 1144027563506122780) (lf 9731940491) (lf 9731940491)) (node (lf 12282388631) (lf 1022439170599796748) (lf 12282388631) (lf 12282388631)) (node (lf 16980353229) (lf 5903651740395191353366) (lf 16980353229) (lf 16980353229)) (lf 3457327)) (node (node (lf 2214797333) (lf 1144031961552699422) (lf 2214797333) (lf 2214797333)) (node (lf 14161600707) (lf 124805710217254) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 972865486348222496) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506539)) (node (node (lf 1318945) (lf 9371783757939645825076) (lf 1318945) (lf 1318945)) (node (lf 13758931085) (lf 675616913140924428) (lf 13758931085) (lf 13758931085)) (lf 974947) (lf 837765197262700590))) (node (node (node (lf 1613957) (lf 119852807471132) (lf 1613957) (lf 1613957)) (node (lf 167129056083984) (lf 9298194953222417596492) (lf 167129056083984) (lf 167129056083984)) (node (lf 9076770979996205891734) (lf 7305739393590442262542) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1148555360443678942)) (node (node (lf 3288473615) (lf 1144050653250650140) (lf 3288473615) (lf 3288473615)) (node (lf 136901614297241) (lf 124804502257684) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451407) (lf 7969714098252183502870) (lf 69825364451407) (lf 69825364451407)) (lf 3359035)) (node (node (lf 1269787) (lf 9150395804158429397038) (lf 1269787) (lf 1269787)) (node (lf 127007486173379) (lf 1130525564609478712) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712016101) (lf 8560280130087163756576) (lf 16712016101) (lf 16712016101)) (lf 3539325)) (node (node (lf 12148056227) (lf 8412553067204515938358) (lf 12148056227) (lf 12148056227)) (node (lf 16040845519) (lf 7305631306099873546252) (lf 16040845519) (lf 16040845519)) (lf 1728691) (lf 1135006071204577332))) (node (node (node (lf 1253511) (lf 1135002771930857500) (lf 1253511) (lf 1253511)) (node (lf 31339638579221) (lf 9372062995410194464846) (lf 31339638579221) (lf 31339638579221)) (node (lf 52233044189211) (lf 6125012668180596998164) (lf 52233044189211) (lf 52233044189211)) (lf 3326217)) (node (node (lf 12013707411) (lf 1144013269854748702) (lf 12013707411) (lf 12013707411)) (node (lf 12550824091) (lf 1130525562327777302) (lf 12550824091) (lf 12550824091)) (node (lf 778333) (lf 6051252716781923729434) (lf 778333) (lf 778333)) (lf 3342663)) (node (node (lf 15944730714125) (lf 9150422825756193669166) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646791) (lf 1044959921408114758) (lf 1646791) (lf 1646791)) (node (lf 1958059) (lf 891820483057057840) (lf 1958059) (lf 1958059)) (lf 112159112134684)) (node (node (lf 8486322024707295297670) (lf 9298140897932261146678) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761491) (lf 8117459182130410602508) (lf 1761491) (lf 1761491)) (lf 7986667575) (lf 1026922978682372154))) (node (node (node (lf 1812045835) (lf 918836583665713180) (lf 1812045835) (lf 1812045835)) (node (lf 828761849185206420) (lf 9298276032309361573990) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675162) (lf 8191075026037589147668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277079)) (node (node (lf 30238650343447) (lf 1144016568389681182) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532087) (lf 1022418281220735008) (lf 1532087) (lf 1532087)) (node (lf 1876069) (lf 8117396139432208695322) (lf 1876069) (lf 1876069)) (lf 3539291)) (node (node (lf 85837127663781805736280084) (lf 9298140893534214635566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758980235) (lf 5534689831825006821388) (lf 13758980235) (lf 13758980235)) (lf 7449731119) (lf 100064618266654)) (node (node (lf 15637749925) (lf 9298086856935755857978) (lf 15637749925) (lf 15637749925)) (node (lf 14832672917) (lf 6936651389728249266190) (lf 14832672917) (lf 14832672917)) (lf 8121032761) (lf 1035945571099918422))))) (node (node (node (node (node (lf 548869) (lf 1026940570734198874) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 9298122885732774887482) (lf 1400995) (lf 1400995)) (node (lf 120960776175764) (lf 8191029986742780477454) (lf 120960776175764) (lf 120960776175764)) (lf 136904835801273)) (node (node (lf 13624254603) (lf 1135009369000722460) (lf 13624254603) (lf 13624254603)) (node (lf 31339772698647) (lf 1022401787203895308) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241869901) (lf 8117396136133673811988) (lf 6241869901) (lf 6241869901)) (lf 3490079)) (node (node (lf 84023517546408279848181766) (lf 1135019264605519902) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2089135) (lf 1022435873407041568) (lf 2089135) (lf 2089135)) (node (lf 127558718603460) (lf 8117459189826991996954) (lf 127558718603460) (lf 127558718603460)) (lf 3457381)) (node (node (lf 18144022421519) (lf 9298194936729743179822) (lf 18144022421519) (lf 18144022421519)) (node (lf 14698504331) (lf 666609713886167052) (lf 14698504331) (lf 14698504331)) (lf 17114718439) (lf 125353386082334))) (node (node (node (lf 1335443) (lf 1144050653720461432) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 8486430127586663841868) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 7969714093854136991758) (lf 135804250415303) (lf 135804250415303)) (lf 8389566557)) (node (node (lf 81604190059559036492267526) (lf 1144031961552699420) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 66524279136309) (lf 1022401787338113038) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523604059) (lf 7231817313704694988822) (lf 8523604059) (lf 8523604059)) (lf 3260721)) (node (node (lf 5973155865) (lf 1035953265466703902) (lf 5973155865) (lf 5973155865)) (node (lf 13758931139) (lf 1022438072832983078) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755045) (lf 8117396142730743578656) (lf 66527500755045) (lf 66527500755045)) (lf 3424627)) (node (node (lf 10805772432) (lf 9298122882434240004148) (lf 10805772432) (lf 10805772432)) (node (lf 43435743043599) (lf 693631311650439180) (lf 43435743043599) (lf 43435743043599)) (lf 679987) (lf 1135002772669693998))) (node (node (node (lf 581639) (lf 139646432690204) (lf 581639) (lf 581639)) (node (lf 12282405043) (lf 9298122896727891165262) (lf 12282405043) (lf 12282405043)) (node (lf 8120901719) (lf 8191327224318187470862) (lf 8120901719) (lf 8120901719)) (lf 211114689265784)) (node (node (lf 10805715087) (lf 927837185984806942) (lf 10805715087) (lf 10805715087)) (node (lf 16711622825) (lf 1130488178931875862) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 1044917583901753366) (lf 69825364418591) (lf 69825364418591)) (lf 3522875)) (node (node (lf 120409073868947) (lf 7600878309163263246382) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466154191170060422) (lf 1130525564877914172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 828753594659766310) (lf 893003) (lf 893003)) (lf 3506559)) (node (node (lf 8412526037914533249156) (lf 7896125297933001785398) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131405532684431) (lf 7231862344203410636812) (lf 131405532684431) (lf 131405532684431)) (lf 8389566565) (lf 1026920779659116598))) (node (node (node (lf 1384581) (lf 1035926877187244060) (lf 1384581) (lf 1384581)) (node (lf 101716973740197) (lf 9298194958719975735382) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584816600607743361050) (lf 8117261028144852451348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162383)) (node (node (lf 12013756563) (lf 1116992771199516702) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 1022420479841370138) (lf 68723570860085) (lf 68723570860085)) (node (lf 761945) (lf 7231844337501482516506) (lf 761945) (lf 761945)) (lf 3457359)) (node (node (lf 51131384569883) (lf 8043699246124900122670) (lf 51131384569883) (lf 51131384569883)) (node (lf 15638012101) (lf 1022439175968505948) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 8560136028093227171896) (lf 1663147) (lf 1663147)) (lf 119855827861532)) (node (node (lf 7046766631) (lf 9298194941127789690934) (lf 7046766631) (lf 7046766631)) (node (lf 14430134467) (lf 5682263785514463297550) (lf 14430134467) (lf 14430134467)) (lf 17114783975) (lf 1144016568860000314)))) (node (node (node (node (lf 286739) (lf 1035953267547095140) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 9298140900131284402234) (lf 11745452171) (lf 11745452171)) (node (lf 48934106488855) (lf 6789095451536813932558) (lf 48934106488855) (lf 48934106488855)) (lf 1121531562716496056)) (node (node (lf 11476885643) (lf 1026932871938015260) (lf 11476885643) (lf 11476885643)) (node (lf 12416639155) (lf 1022408384273760268) (lf 12416639155) (lf 12416639155)) (node (lf 68725718605853) (lf 7305793440084505690132) (lf 68725718605853) (lf 68725718605853)) (lf 3195173)) (node (node (lf 963870386017198214) (lf 1026933971449659422) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548449) (lf 1022439171941974048) (lf 1548449) (lf 1548449)) (node (lf 1892455) (lf 6125057710773940551712) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 52228882915351) (lf 9150404814656219037748) (lf 52228882915351) (lf 52228882915351)) (node (lf 12249124504285601153036) (lf 7305577262904345001996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040714415) (lf 138547525812254))) (node (node (node (lf 106501) (lf 95660598870044) (lf 106501) (lf 106501)) (node (lf 11142328842871013425166) (lf 9298122895628379537484) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 122609976631447) (lf 7305649321597894688782) (lf 122609976631447) (lf 122609976631447)) (lf 114852565098911132447113276)) (node (node (lf 783705509597364358) (lf 1144034160575987740) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11511308765289616048152) (lf 1130494775464869902) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376054815) (lf 6051252714582900473878) (lf 6376054815) (lf 6376054815)) (lf 3473719)) (node (node (lf 14563877015) (lf 1117019159478976542) (lf 14563877015) (lf 14563877015)) (node (lf 15369609413) (lf 124807723647024) (lf 15369609413) (lf 15369609413)) (node (lf 13282196222757233557544) (lf 8117450185926272122912) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3187075)) (node (node (lf 11476967587) (lf 9298276004821570879540) (lf 11476967587) (lf 11476967587)) (node (lf 12322920488879339913230) (lf 8117261023746805940236) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 2023635) (lf 837768495663366196))) (node (node (node (lf 1630343) (lf 918829986595848220) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 9298140911126400680014) (lf 12550856883) (lf 12550856883)) (node (lf 14564384921) (lf 6789077440436839301140) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 1319057) (lf 1035923578652311582) (lf 1319057) (lf 1319057)) (node (lf 11585104750433446281258) (lf 828744801452490774) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 140202699612367) (lf 7969840199041750106134) (lf 140202699612367) (lf 140202699612367)) (lf 3195205)) (node (node (lf 119859250946194) (lf 9297978763947629002798) (lf 119859250946194) (lf 119859250946194)) (node (lf 4899528773) (lf 1022439174357893188) (lf 4899528773) (lf 4899528773)) (node (lf 811083) (lf 8117414160427787976742) (lf 811083) (lf 811083)) (lf 9059942428)) (node (node (lf 88859811120685952419553286) (lf 9150512902146787754038) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1695945) (lf 972854491231944716) (lf 1695945) (lf 1695945)) (lf 8121147479) (lf 918836587625283642))) (node (node (node (lf 1646737) (lf 918834384642424860) (lf 1646737) (lf 1646737)) (node (lf 99517816152213) (lf 9298185953719744233562) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350171) (lf 720657307461222420) (lf 122610379350171) (lf 122610379350171)) (lf 3195157)) (node (node (lf 83417800140907063963435012) (lf 927843783054671902) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548475) (lf 1022438072027676698) (lf 1548475) (lf 1548475)) (node (lf 1585318752055656480) (lf 8191075029336124031002) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3490135)) (node (node (lf 33537319477261) (lf 7896134300734210031662) (lf 33537319477261) (lf 33537319477261)) (node (lf 1663051) (lf 5460875833932270125068) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 8560262131081817030716) (lf 8389501005) (lf 8389501005)) (lf 126452897726492)) (node (node (lf 3825606697) (lf 8043699252721969889338) (lf 3825606697) (lf 3825606697)) (node (lf 14832836819) (lf 8117234003248553295886) (lf 14832836819) (lf 14832836819)) (lf 16577781943) (lf 1035940073541779532)))) (node (node (node (node (lf 1335429) (lf 1144039658604183652) (lf 1335429) (lf 1335429)) (node (lf 11476967565) (lf 9371972912422530613306) (lf 11476967565) (lf 11476967565)) (node (lf 103367511432038939215052822) (lf 8117261024846317568014) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1040507)) (node (node (lf 9887580933094851559428) (lf 1035941170838618140) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16577405111) (lf 1022425976460066828) (lf 16577405111) (lf 16577405111)) (node (lf 68725718491165) (lf 8117540251321749930004) (lf 68725718491165) (lf 68725718491165)) (lf 3227943)) (node (node (lf 2214797335) (lf 981902372551442462) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 1022418281489170468) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 8117315077937450762272) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359083)) (node (node (lf 10551960966121102983182) (lf 8412553066105004310580) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 112713566560397) (lf 8559955859918876213260) (lf 112713566560397) (lf 112713566560397)) (lf 958563) (lf 819750798618968110))) (node (node (node (lf 1155205) (lf 112155286552604) (lf 1155205) (lf 1155205)) (node (lf 1071952929991475342) (lf 9298140910026889052236) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571270) (lf 972855590743572494) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14093884496544902529118)) (node (node (lf 1187857) (lf 1135033558256893980) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 1130525561790906382) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 6936696430122569564182) (lf 52232909938767) (lf 52232909938767)) (lf 3227961)) (node (node (lf 12416458905) (lf 1144050653250650142) (lf 12416458905) (lf 12416458905)) (node (lf 56630687948871) (lf 127558583386160) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 8117540257918819696672) (lf 15638257865) (lf 15638257865)) (lf 3416479)) (node (node (lf 1351717) (lf 7600896327959819272246) (lf 1351717) (lf 1351717)) (node (lf 13893197967) (lf 720652909414711308) (lf 13893197967) (lf 13893197967)) (lf 2056371) (lf 1035926879268028468))) (node (node (node (lf 79791760605869320014184452) (lf 1026916379263352860) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550824083) (lf 9150621001731984375886) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 8117243013746342936596) (lf 16711884953) (lf 16711884953)) (lf 3227913)) (node (node (lf 1812127763) (lf 837768490630152222) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 1022435872735952918) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 139652943790294) (lf 8117459187627968741398) (lf 139652943790294) (lf 139652943790294)) (lf 3211591)) (node (node (lf 18143888236557) (lf 8043618181331607306286) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047028805) (lf 1022438074980466758) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 1044936275599491120) (lf 1958115) (lf 1958115)) (lf 100064618266652)) (node (node (lf 8486285992611741450374) (lf 9298122883533751631926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113263389507728) (lf 8117414146134136815628) (lf 113263389507728) (lf 113263389507728)) (lf 8523800631) (lf 981886982274367546))) (node (node (node (lf 7379454317793767374980) (lf 1116992771199516700) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915996881045) (lf 9372081016405773746266) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245066907) (lf 7305631310497920057364) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 12147957909) (lf 1035930175722176542) (lf 12147957909) (lf 12147957909)) (node (lf 1548469) (lf 1022407286104293408) (lf 1548469) (lf 1548469)) (node (lf 1892579) (lf 8117315074638915878938) (lf 1892579) (lf 1892579)) (lf 3440987)) (node (node (lf 51129237020685) (lf 9150548926545760272430) (lf 51129237020685) (lf 51129237020685)) (node (lf 13893214411) (lf 6936615359831718608908) (lf 13893214411) (lf 13893214411)) (lf 7449927727) (lf 139647037456412)) (node (node (lf 12416524455) (lf 7896134307331279798330) (lf 12416524455) (lf 12416524455)) (node (lf 14832836805) (lf 6124994650483552600078) (lf 14832836805) (lf 14832836805)) (lf 8121131113) (lf 1135020364855738446)))) (node (node (node (node (lf 1335431) (lf 1144040758115811430) (lf 1335431) (lf 1335431)) (node (lf 11409850508) (lf 9298276008120105762874) (lf 11409850508) (lf 11409850508)) (node (lf 119311441748119) (lf 6789122473134578204686) (lf 119311441748119) (lf 119311441748119)) (lf 2089211)) (node (node (lf 13758472331) (lf 981902372551442460) (lf 13758472331) (lf 13758472331)) (node (lf 12282290327) (lf 1130525561656688652) (lf 12282290327) (lf 12282290327)) (node (lf 138553297944780) (lf 6125012669280108625942) (lf 138553297944780) (lf 138553297944780)) (lf 3522863)) (node (node (lf 3825410069) (lf 1026940568519524382) (lf 3825410069) (lf 3825410069)) (node (lf 8338874188302428700867) (lf 137999849750566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8781695141208057757862) (lf 990879885126139936) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391)) (node (node (lf 18144022470673) (lf 7896125296833490157620) (lf 18144022470673) (lf 18144022470673)) (node (lf 14832738445) (lf 7231799293808627335180) (lf 14832738445) (lf 14832738445)) (lf 974931) (lf 918829990421299246))) (node (node (node (lf 1105927) (lf 125351036698652) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 9372062994310682837068) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 8191183109130111352846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523849849)) (node (node (lf 2214731789) (lf 1144052852273938460) (lf 2214731789) (lf 2214731789)) (node (lf 12416622761) (lf 1022424877485293588) (lf 12416622761) (lf 12416622761)) (node (lf 52232909873183) (lf 8117288050842128351254) (lf 52232909873183) (lf 52232909873183)) (lf 3391803)) (node (node (lf 32437673631771) (lf 9297969756748374245422) (lf 32437673631771) (lf 32437673631771)) (node (lf 127008023044291) (lf 1022424880169648188) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016073) (lf 6936723459416915230756) (lf 16712016073) (lf 16712016073)) (lf 3383707)) (node (node (lf 125906229436579) (lf 8486340043499488362550) (lf 125906229436579) (lf 125906229436579)) (node (lf 14966972559) (lf 7969714092754625363980) (lf 14966972559) (lf 14966972559)) (lf 1126035161941164210) (lf 1144013270325116980))) (node (node (node (lf 1384583) (lf 1144009971319816220) (lf 1384583) (lf 1384583)) (node (lf 33538930286613) (lf 9372081009808703979598) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232909905995) (lf 693635709696950292) (lf 52232909905995) (lf 52232909905995)) (lf 3195149)) (node (node (lf 14161191059) (lf 837769590141796382) (lf 14161191059) (lf 14161191059)) (node (lf 12550758555) (lf 1044959918186889238) (lf 12550758555) (lf 12550758555)) (node (lf 6376103969) (lf 6125039693076896153626) (lf 6376103969) (lf 6376103969)) (lf 3391821)) (node (node (lf 33537051025429) (lf 9297996778346138517550) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564270279) (lf 1022438076188426328) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 972886377069330480) (lf 1859787) (lf 1859787)) (lf 112159246352412)) (node (node (lf 1384489) (lf 9150611981338590085174) (lf 1384489) (lf 1384489)) (node (lf 1794259) (lf 8117540246923703418892) (lf 1794259) (lf 1794259)) (lf 17114800375) (lf 1035930177802911802))) (node (node (node (lf 1812062219) (lf 927843783054671900) (lf 1812062219) (lf 1812062219)) (node (lf 846776247694688404) (lf 9372081023002843512934) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9224371956933029609626) (lf 8560009907512451268628) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293463)) (node (node (lf 47832447049751) (lf 927853678659469342) (lf 47832447049751) (lf 47832447049751)) (node (lf 1532079) (lf 1022420480244023328) (lf 1532079) (lf 1532079)) (node (lf 57731139018789) (lf 7969840201240773361690) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 9371927869829187059758) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893198019) (lf 5682263784414951669772) (lf 13893198019) (lf 13893198019)) (lf 1958119) (lf 102263507337246)) (node (node (lf 15637881001) (lf 9371873833230728282170) (lf 15637881001) (lf 15637881001)) (node (lf 120960776290500) (lf 7231799294908138962958) (lf 120960776290500) (lf 120960776290500)) (lf 8120901689) (lf 1117010364392734806))))) (node (node (node (node (node (lf 286727) (lf 1135026961791287386) (lf 286727) (lf 286727)) (node (lf 1532075) (lf 8412697184591615311930) (lf 1532075) (lf 1532075)) (node (lf 1761367) (lf 5903651735997144842254) (lf 1761367) (lf 1761367)) (lf 136905708339416)) (node (node (lf 10403045515) (lf 1144016568389681180) (lf 10403045515) (lf 10403045515)) (node (lf 11437512781245968695334) (lf 1130488178260787212) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8389369947) (lf 7969840197942238478356) (lf 8389369947) (lf 8389369947)) (lf 3522847)) (node (node (lf 118209782145171) (lf 1144026463994478622) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114292407) (lf 1130522264463933472) (lf 17114292407) (lf 17114292407)) (node (lf 127558718603428) (lf 8117540254620284813338) (lf 127558718603428) (lf 127558718603428)) (lf 3359079)) (node (node (lf 52229017165847) (lf 9298276001523035996206) (lf 52229017165847) (lf 52229017165847)) (node (lf 1679437) (lf 6789068428839538032652) (lf 1679437) (lf 1679437)) (lf 16040911055) (lf 126452897726494))) (node (node (node (lf 1597587) (lf 1144050653854679160) (lf 1597587) (lf 1597587)) (node (lf 26941189349391) (lf 8043744298613848326220) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311441649815) (lf 8117288046444081840142) (lf 119311441649815) (lf 119311441649815)) (lf 8389566525)) (node (node (lf 81605370651179753903570950) (lf 1026940568519524380) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11511025036863824265240) (lf 1130488178395004942) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6376087583) (lf 7305604289999667413014) (lf 6376087583) (lf 6376087583)) (lf 3309873)) (node (node (lf 10268893333) (lf 1117018059967332382) (lf 10268893333) (lf 10268893333)) (node (lf 15369543875) (lf 1130525563401519142) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498697) (lf 8191183119025716002848) (lf 57731273498697) (lf 57731273498697)) (lf 3506547)) (node (node (lf 1335331) (lf 9150566944242804670516) (lf 1335331) (lf 1335331)) (node (lf 52232104501263) (lf 6789095450437302304780) (lf 52232104501263) (lf 52232104501263)) (lf 111830139851395718072385586) (lf 1144009971790233646))) (node (node (node (lf 1171591) (lf 810743593928343580) (lf 1171591) (lf 1171591)) (node (lf 12550840499) (lf 9371909873022863589454) (lf 12550840499) (lf 12550840499)) (node (lf 8120901705) (lf 8191345238716696985614) (lf 8120901705) (lf 8120901705)) (lf 3416479)) (node (node (lf 1187983) (lf 963865983540641822) (lf 1187983) (lf 1187983)) (node (lf 16711622809) (lf 1022405086409916438) (lf 16711622809) (lf 16711622809)) (node (lf 69825364353055) (lf 7969822184643240591382) (lf 69825364353055) (lf 69825364353055)) (lf 3350935)) (node (node (lf 120409073868939) (lf 8043600166933097791534) (lf 120409073868939) (lf 120409073868939)) (node (lf 8486466157489772093574) (lf 1022425980218163268) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 846767993437683750) (lf 892971) (lf 892971)) (lf 3539327)) (node (node (lf 1368103) (lf 8043699250522946633782) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 7969741114352389636108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389566517) (lf 1135007170581987382))) (node (node (node (lf 1646725) (lf 1116991671687872540) (lf 1646725) (lf 1646725)) (node (lf 101716973740181) (lf 9298276023513268551766) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825607806998102042) (lf 8191048004439824875540) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244303)) (node (node (lf 14161240211) (lf 1135007169977434142) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 1130506870898262042) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241853473) (lf 7305631313796454940698) (lf 6241853473) (lf 6241853473)) (lf 3490127)) (node (node (lf 18143888187405) (lf 8412634127599762243630) (lf 18143888187405) (lf 18143888187405)) (node (lf 1777865) (lf 1130525567025397852) (lf 1777865) (lf 1777865)) (node (lf 1126030763894587562) (lf 7969885255928744820796) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 125353251864604)) (node (node (lf 3288670245) (lf 9298276005921082507318) (lf 3288670245) (lf 3288670245)) (node (lf 14430134419) (lf 5903624714399380570126) (lf 14430134419) (lf 14430134419)) (lf 17114783959) (lf 1144016568994218042)))) (node (node (node (node (lf 548883) (lf 1035953267681312868) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 9371927876426256826426) (lf 12550758563) (lf 12550758563)) (node (lf 52232641372183) (lf 6936669404126758780942) (lf 52232641372183) (lf 52232641372183)) (lf 136904768684216)) (node (node (lf 13624369291) (lf 1035940071326973980) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 124803965386764) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369933) (lf 8117450179329202356244) (lf 8389369933) (lf 8389369933)) (lf 3227941)) (node (node (lf 963870385950048390) (lf 1117005965339246622) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515681) (lf 1130525562998865952) (lf 1515681) (lf 1515681)) (node (lf 57731273252903) (lf 7231862355198526914592) (lf 57731273252903) (lf 57731273252903)) (lf 3506535)) (node (node (lf 52228882915343) (lf 9297978767246163886132) (lf 52228882915343) (lf 52228882915343)) (node (lf 14832738507) (lf 7969660049559096819724) (lf 14832738507) (lf 14832738507)) (lf 1958121) (lf 139646903238686))) (node (node (node (lf 172037) (lf 98959536406556) (lf 172037) (lf 172037)) (node (lf 11142328842320922066958) (lf 9371909871923351961676) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 135804653068487) (lf 6936723447322287325198) (lf 135804653068487) (lf 135804653068487)) (lf 16980590812)) (node (node (lf 927820697673220230) (lf 1117018059967332380) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12416639157) (lf 124804099604494) (lf 12416639157) (lf 12416639157)) (node (lf 8523604047) (lf 6125039690877872898070) (lf 8523604047) (lf 8523604047)) (lf 3506487)) (node (node (lf 10805780629) (lf 1135033558256893982) (lf 10805780629) (lf 10805780629)) (node (lf 8412634141899923931268) (lf 124809334456368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257893) (lf 8191237162221244547104) (lf 15638257893) (lf 15638257893)) (lf 3219847)) (node (node (lf 12013838499) (lf 9372062981116543303732) (lf 12013838499) (lf 12013838499)) (node (lf 100949364644899552838074382) (lf 8191048000041778364428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023603) (lf 927840488210939956))) (node (node (node (lf 335889) (lf 927837185984806940) (lf 335889) (lf 335889)) (node (lf 12282388643) (lf 9371927887421373104206) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043081) (lf 6936651393026784149524) (lf 136903762043081) (lf 136903762043081)) (lf 3383707)) (node (node (lf 1204243) (lf 1116988373152940062) (lf 1204243) (lf 1204243)) (node (lf 11585104750433446281242) (lf 1022418280549646358) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 140202699579599) (lf 8117414151631694954518) (lf 140202699579599) (lf 140202699579599)) (lf 3293509)) (node (node (lf 119859250946186) (lf 7527109347266800336942) (lf 119859250946186) (lf 119859250946186)) (node (lf 5973286983) (lf 1130525565414785092) (lf 5973286983) (lf 5973286983)) (node (lf 811051) (lf 8191201136722760400934) (lf 811051) (lf 811051)) (lf 95666437472284)) (node (node (lf 127005875298467) (lf 8043744286519220420662) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695889) (lf 990868890009862156) (lf 1695889) (lf 1695889)) (lf 8121147447) (lf 927843786745823290))) (node (node (node (lf 1384601) (lf 927841584031383580) (lf 1384601) (lf 1384601)) (node (lf 103916265447589) (lf 9371972930014716657754) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510733439179) (lf 6789122476433113088020) (lf 121510733439179) (lf 121510733439179)) (lf 3227925)) (node (node (lf 10182728842672787832836) (lf 963872580610506782) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091067) (lf 1130524463084568602) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 8560009910810986151962) (lf 827491) (lf 827491)) (lf 3539287)) (node (node (lf 51129505521677) (lf 9298086850338686091310) (lf 51129505521677) (lf 51129505521677)) (node (lf 5302231115) (lf 5682236762817187397644) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 8191345264005464424508) (lf 1957999) (lf 1957999)) (lf 136348502523932)) (node (node (lf 7046832169) (lf 8412634134196832010298) (lf 7046832169) (lf 7046832169)) (node (lf 14564352197) (lf 8191020979543525720078) (lf 14564352197) (lf 14564352197)) (lf 16577650871) (lf 1117004866834595916)))) (node (node (node (node (lf 1597573) (lf 1144039658738401380) (lf 1597573) (lf 1597573)) (node (lf 12684976269) (lf 9150620990736868098106) (lf 12684976269) (lf 12684976269)) (node (lf 103367511432038389123694614) (lf 8191048001141289992206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1007707)) (node (node (lf 81000833945388945089052676) (lf 1117005965339246620) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107859607) (lf 1022438071088152588) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 8191345242015231868948) (lf 14832853197) (lf 14832853197)) (lf 3260711)) (node (node (lf 3825410071) (lf 1026938369496236062) (lf 3825410071) (lf 3825410071)) (node (lf 13356277955) (lf 1022424878559035428) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8191102054232423186464) (lf 128108608413863) (lf 128108608413863)) (lf 3391851)) (node (node (lf 10551960966121102950414) (lf 9150422829054728552500) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 121509793849485) (lf 5682272791614206427148) (lf 121509793849485) (lf 121509793849485)) (lf 958547) (lf 819750798753185838))) (node (node (node (lf 1220741) (lf 113254932398108) (lf 1220741) (lf 1220741)) (node (lf 1369121227842846736) (lf 8486529206778466173004) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8191327264458147414166) (lf 999877188910448654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783967)) (node (node (lf 1140973581) (lf 1144040757645852700) (lf 1140973581) (lf 1140973581)) (node (lf 16711622839) (lf 1022401787740766228) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 7231844335302459260950) (lf 69825364451415) (lf 69825364451415)) (lf 3277113)) (node (node (lf 14563942553) (lf 1144052852273938462) (lf 14563942553) (lf 14563942553)) (node (lf 98530627489893313900199942) (lf 1022424879901212728) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257833) (lf 8191327234213792120864) (lf 15638257833) (lf 15638257833)) (lf 3441021)) (node (node (lf 10773132748219717271556) (lf 7896044233139708969014) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14966972615) (lf 6789122472035066576908) (lf 14966972615) (lf 14966972615)) (lf 1859795) (lf 1116991672560844852))) (node (node (node (lf 1106053) (lf 1035923578652311580) (lf 1106053) (lf 1106053)) (node (lf 6863008549520194945170) (lf 9298194954321929224270) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1117012018962432152) (lf 8191029990041315360788) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3260681)) (node (node (lf 10134659219) (lf 1116991671687872542) (lf 10134659219) (lf 10134659219)) (node (lf 12685107355) (lf 1022438071759241238) (lf 12685107355) (lf 12685107355)) (node (lf 139652943790286) (lf 8191327228716233981974) (lf 139652943790286) (lf 139652943790286)) (lf 3227975)) (node (node (lf 33537319477275) (lf 8412553062806469427246) (lf 33537319477275) (lf 33537319477275)) (node (lf 7047159881) (lf 1022439174492110918) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 990895278289027120) (lf 2056431) (lf 2056431)) (lf 102263507337244)) (node (node (lf 8486322021408760414342) (lf 8412697182392592056374) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 8191201122429109239820) (lf 1728595) (lf 1728595)) (lf 7986798679) (lf 981886982408585274))) (node (node (node (lf 1138699) (lf 1135007169977434140) (lf 1138699) (lf 1138699)) (node (lf 846777897163571364) (lf 9298194966416557129828) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245001371) (lf 7969714097152671875092) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 810731505810817156) (lf 1116994970222805022) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16980091061) (lf 1022408385615937568) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 972862187813339162) (lf 1859779) (lf 1859779)) (lf 3473755)) (node (node (lf 51131384569877) (lf 9298122879135705120814) (lf 51131384569877) (lf 51131384569877)) (node (lf 13758980291) (lf 8117206980551277395980) (lf 13758980291) (lf 13758980291)) (lf 8523735119) (lf 95666571690014)) (node (node (lf 15637749927) (lf 8412643141396086767674) (lf 15637749927) (lf 15637749927)) (node (lf 14832836757) (lf 675618012652552206) (lf 14832836757) (lf 14832836757)) (lf 8121131065) (lf 1144027564110495822)))) (node (node (node (node (lf 1204363) (lf 1144040758250029158) (lf 1204363) (lf 1204363)) (node (lf 12617859212) (lf 9372062984415078187066) (lf 12617859212) (lf 12617859212)) (node (lf 122610110881991) (lf 6936696425724523053070) (lf 122610110881991) (lf 122610110881991)) (lf 2056411)) (node (node (lf 918813498284261508) (lf 1026938369496236060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16577388695) (lf 1044959917515800588) (lf 16577388695) (lf 16577388695)) (node (lf 1826911) (lf 693636809208578070) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 5972893717) (lf 1117012562409111582) (lf 5972893717) (lf 5972893717)) (node (lf 1613893) (lf 1130504672680280102) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 999887084515098656) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3482023)) (node (node (lf 2214846493) (lf 9150512901047276126260) (lf 2214846493) (lf 2214846493)) (node (lf 121509793800333) (lf 8117243009348296425484) (lf 121509793800333) (lf 121509793800333)) (lf 974899) (lf 1026916381478387758))) (node (node (node (lf 122887) (lf 126450682544156) (lf 122887) (lf 122887)) (node (lf 3691421747) (lf 9372081008709192351820) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 8117414147233648443406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040509)) (node (node (lf 3288473613) (lf 819750793317302302) (lf 3288473613) (lf 3288473613)) (node (lf 12416622745) (lf 1022438071625023508) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 8191075027137100775446) (lf 69825364451359) (lf 69825364451359)) (lf 3440955)) (node (node (lf 50029859676187) (lf 9371756733043346669614) (lf 50029859676187) (lf 50029859676187)) (node (lf 127008023109831) (lf 1022425979681292348) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016041) (lf 828752495148138532) (lf 16712016041) (lf 16712016041)) (lf 3408255)) (node (node (lf 12148088997) (lf 9150422830154240180278) (lf 12148088997) (lf 12148088997)) (node (lf 16040714383) (lf 8117288045344570212364) (lf 16040714383) (lf 16040714383)) (lf 8389599349) (lf 837769595174993974))) (node (node (node (lf 1646727) (lf 819754091852234780) (lf 1646727) (lf 1646727)) (node (lf 31339638464533) (lf 8412697199984778100822) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961290) (lf 6789095454835348815892) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244301)) (node (node (lf 10403111059) (lf 918834384642424862) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 1022405086678351898) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778329) (lf 720660605996105754) (lf 778329) (lf 778329)) (lf 3457357)) (node (node (lf 51129237069845) (lf 9371783754641110941742) (lf 51129237069845) (lf 51129237069845)) (node (lf 15638012103) (lf 1130524467245318232) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 999920069864292400) (lf 1859755) (lf 1859755)) (lf 113258757996572)) (node (node (lf 2751782949) (lf 9298185933928534933558) (lf 2751782949) (lf 2751782949)) (node (lf 1728707) (lf 8191345237617185357836) (lf 1728707) (lf 1728707)) (lf 16712130791) (lf 1116994971229945914))) (node (node (node (lf 9597722763) (lf 963872580610506780) (lf 9597722763) (lf 9597722763)) (node (lf 846777897163456660) (lf 9372081032898448162936) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9224362949183415074970) (lf 7231871355800711905300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490077)) (node (node (lf 84022336846697872777953286) (lf 963882476215304222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2089147) (lf 1130506871300915232) (lf 2089147) (lf 2089147)) (node (lf 107598678076773038304280644) (lf 8117414153830718210074) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490145)) (node (node (lf 18144022454295) (lf 8486529190285791756334) (lf 18144022454295) (lf 18144022454295)) (node (lf 14698537163) (lf 5903624713299868942348) (lf 14698537163) (lf 14698537163)) (lf 2089199) (lf 102263641554974)) (node (node (lf 1400875) (lf 8412679170193105797178) (lf 1400875) (lf 1400875)) (node (lf 120960776290452) (lf 7305586271203111387150) (lf 120960776290452) (lf 120960776290452)) (lf 136905775456473) (lf 1135024762768031830))))))
set_option maxRecDepth 524288 in
private def p21601 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182c2ab85630b6a184430e861f102e1d24115892b08aa01d41e78b41045228545994b418c3e187450a8ab4925716a430587490c3a16d4310844b12560f3c03a812d05420c223a4c61f0c3a16cc2d485610aae18840ec829d03aa00a4010802502a21a9426b83430c8b191421f892a8d4b0f3c03a845109aa0d141e346458c3e18742d985a909ae0d0c55a8adb15e610fc5ac818b123224bc19a8910845716a430585570ac616d4308861d0c3e205c2f88b1f163a2ab40f6822b01762d0432287490e3a1a9411d4b4189de187c3088b4114e21744289870b0e561d0431a84ab089629825a0c61f0c3a1294593845500ea0f3c50a481789de0124023804b101220ac40d8235054215c42e887a50f92072425288170a2529d63ed853f0f4213ec3e28563058229d46d0801d16430714185821a94eb158c065830b043d293639586aa94731724392c72b0e4a169a332c72d0cc924ae30f861d125629d452e84b514d524ae4958e2b14c124ae25b84c11499204e2e885710876204c21c48178dbe18d2409c49f066218d436f8510901f3874360465d8e5e19723edc5570b211e862ab8e330f8a155c3d0853f0b211f162d4853d0f670d9c30347a1902e28e449585630aae18842c885330c0a204c3d08e2f05821ecc6d087d905ca1ec23d9c7db05ca1eca3d0c5630aae2d0415b8e351b562c8471d8047101e1f1411a81c90f4138ee2d98da11b9a00ec2004e35819a13ac57f48138ac6204440980751c5f032c10f4a6f819a01d240bc92b147216a4304853f0a7a29bc40b819b062529be408881300ea294e0668312947324ac16385a90c1604dc189492b8b520c2c305845512560c2c71a8e2f102f16a4304853d0a7e182c30f861d102e03341e7863f14de294c2518b0f142b112c26848178c3a18fc40b492b8b520c2c304853d0a7e182c71a8e2f05c2187c30e86210c7e29bc50a848709c6115440b83cf07a6294c51c83730ada36a40a1892a9c7336143544e378cce1a3e394868e902f205440b80749c6b155c719c53b0b2138c606380749c5f22c471689290c3e29b43108a130282067c1868ae09c5b187c310814c829f112c21c414d829e007c0a64e2b89762912714c2d10dd2119a1f5ce0b08fe159c1f583e9041208140154e278c2e090c0a18d8d08c21ba636286c90df51a0e1d686e30dca1cac38f86e90d06105427581969c13176c7044ddd8c3e3772712c72b0dd11b9e38086e69c471b243624e21860a24ea70fc6ad1c3b1c7c3864de18aa637843604e1b8606263270cc33f0a31385e6ce87309c2b090c709c619059938461ec84a108bd383e30c8143094e118a706c6bd0acd378e2788de29c1715742db847e9c1303f41454e07866a14426bec37907ba125c23f4d7b8c4235ec16f8d7d04a609546f4468b8d16195e32b80549af718842b2820f042235ea702c7290d69380e38b87350dc11ae637e86b89c030f6420947198e32154a6fdc57f0c751cce1bf8df886f718842dd825304aa0dec24046478c8e1cca105c20b0acd1bc62dd83fe8c631cf437842ef85de37ec310863085df0bbc6fd4dff8c4208440a382de9bfb01b403881a49aef0cfc6bb4dfb935a0bfc31f89ae8dff16046e3464b8c961bfa21ec0df021d0f7e1ef83e1005510de21e85ad086d37e62c0856686fb0e041be802a9bef13c428a4df589ea161c19f85eb0a4137ce2f3863a9be307dc0f985068e2b13d427c81d48c9f193c38a85529bdf154c398873d0e2937b624688668df3192c37c4deb8e6a1bca6f4c38506f5379e047814506f70e0c015437786f60ddc0154de5804e052a36fcde50e811af627b84f900551a7638f86de8d33188417786308c9313cc6e343a589e21af436086470c921a643848719045e14541d285528c9b193434e4de58e561c2a6f1c3350a29378638f87189bbf080412182d49bbb12643174ddb8de21cf4398422d8c2a18d46ed822c8d371c7c34d4ddb8d361c7c3a14dd98556015435b86578e3a195a6ebc3170685375601c81f3035607126e9c0bd0345037606e80db0b79374608485ef0215373e01b824504a203da6bbc5ed1aed106620c84210b79373601b813100e9372e026831906ea0d026e4c1f30435371e31082070acd371602581f500e9370e06c80f69b8305240a582dd1b7f11dc2b34dbd81b204c407b4dbb8c3e027c6dcc2031b6f0de42b34db5809a0d7c03a4daf806a36ba6d9c0e707ba052a6d8c4f50c3a17942de4daf81b209cc07b468d8e5e1a326d5c04b1b5536b60f9804b0356075a6d5c1d7002a01d2369c72d0da5066616a81990d031af439a86809b53184c6d38463059e1bc42cc864f0e6218b26d3c6130d761b0c327864b0e621be423084630b2e15143164da5814606526d1c61b0c61368616282c700e91c8630a85d50c69150e2a1862d0e62193c35d8721059a153c2d345438a86151c2d382cd1b3f1c9439586be9b3b1cf435d4d9b8c3e0f7423c438d86de0e326bccd790901366630d82f90c61365e27985049b2b19e439486669b2717bc2de4d918c3e0de423f4d8f858209e26c6c14305a9362e30f83e309920dfc23c4d898c3e0f8c264837f0901361e39f8d858e6a1af26c1c241059936061bf83e3090135fe30b814305a135f623f85bb05bd35ee23f8d7987d20fac0154d7789ea16240e885209aeb12a41b783350751) (ReplayFast.packedGroup 6 0x187c705471580961c525a0ce030aa52cce0a18da71afd2c9e2ee8608811702b4044808b0acd29de236814c86370d1427b831b0b7920765cc8c4b02b6326a406c5bd01d2203240bc3e507ce00aa406c55f0aba024435e47dd87660f523dfc0c7076a1efa1d8c203018e032c11a8dad04390c661d8831906851f6e2d586068f7f022c05747bd808e012c11a41d189ea07443ed47b58f6a130426389188f6b24442628a448f6314ec30347af8966129449047ad8bc2160427a85331c311d6e3ad804d086d1eae27c855f038a08723cec4ef09e229da3c9c36f07550aee2e885d314c90ae615d82b88ec71784225860a8eb7178421b843906360d0a3abc3db08011d3e0a9816717591cde096812b0c151cae1ee85bc85730ae403a47238e4605ac0b78b928e47325c0b38bde8e1b178c29f82b90c11007602e801d03891c2e6038b7102b62f9a35dcc21196e062c67246ab99d632f40c58c268a2b006400d814a86db323c681815b17b1015e403803700721c8c02b42cd89e215d42ec873680af1c2c355875b0c2600ec2828057002a0194395828103a62cec1b687930f621eb43da84ef0ad2080412182cd039217642ba86c1074a1c7c28a87ae86db0544385875b06da1caa28ac70d0b022c7c289436d80ae019400a828103a62cec3558613007614141b6879f0fb2203456d84f1039217642ba86c110161c7c291870d0a250db611f85c70d56184c01a8039007615a41b68799043a07fc2b2874f059a1aec39e87310c5a120c24a879c86db1aac28a863f06d91cde0e485128a2b015c03280150502074c59d86ab00c200442ee8dfb015a15a42e386130a2a2b6c35d873d0e6218b42418061006a00e401d8067043a15941d083d5099a124c39b45158502004c0318057021215a42e3861300721f743be81c90bb215d459985150eae124c316475b806a00e417082228e571aac31f872a8ea7107430547378eb6122c3b1472b8e561ef418187aa8e57184c01d85050b8e0db418187bf0f861e5456d85690d761cf439887530c590db601d8505102a202c564852306da2072355c039006a2c9a28ac23f09de1ce439b871f0e561c3435585150a260a1c198852309fa097c40b4b3b89ea1f6a599cd3d198230ac18681851a192c9e103821c964314cc38b4b1f8a46164258ec15b15bd2c1e66f8c6d02b62ed23a9c4930ea52b6e1008d82959733745d9815b18d51f6e29985df0fb51e761d0879c959314cc562c57d0b211b9638f86e489ff0e245dc815b19c50e260a9816717510db62b484ef0b8e184c01a803b0fca2b143d3820104820b341b686bb0e7a1c0c39884ff0c5a120c1c483a10fe1106e20d85bc958b1f943d3820104820b342ba8de0955b095c2de4aa38c320804166470b8e16201e01a80390fff080c10e470b8f4600dc01c870b0f721c8e16082f504fd1c2e3918533103215d4291803b0a0a204427780350072054410e822303fe081c17087e10c32090438587c70bb20724289880f05991c2e01c8035043a081c2ba801300221e2c0a4830310521744385849f097e131426388070ffe36043f94a759b3e169a33ac2450ce929062aa8590902f00dc01d8c7f191a143c648480b806a00e4401c5910ab608723edc57d0a351c8e39188290f8b15fc2c847238e461fcc3d0c5810b2118d630a86348e4712bc39147978b061642391c5770e2e1f1c2ea870a8e2f0adc2f186088a0b13cc282470b806a00e411182e105ea1ee410e861503fe081c3f0863504821cfc6c282cc8e0b1c2c39586e28a0b14ec282415182a200d401c856304391ad622584348d4b1c7c3824675856e09ea32ac7290caa0152336c12b00e919ae22a860a886319ac55a8aa7086205fc551466b830a0604562843115e518465878ae1155610c40c58ac889a31cb433a42839c3a1bda115c7350e46169a0a8c7a102a21f6c29f84fb0f8a16a42b1822b0c160a0c268801d05822c82268c5a91b42182a14ec72f0cd90a0e3e287a10fb6054411580cd07a60a0c27484e5160d0a0e1418b5f09d62c2a141c61f093908ae299853f09f617c430282830196033406383cf07a6112c05a80590c3e1874268834704562a7459d8b3316b22c3c55a802d00f207b40228121053a2b6c0c2866b044a08a43088b268cd708e405286a70dfa19aa308c04503b2075414080291bb20cbc1a68b4e853b0164308822504522c9c14e81d88c2307b405a806900b208e435187290d6a0aac140810c85071814299853f0a460a0a22ec2850f2d0a0e2e2856909de187430885b50b52158c2ab844b08aa01d402480470096202c11a82a10d4a205c49585750bb207242898aad163e2c7456587090e16089c14187350e561c5c39187410aa6169c1ec845d0c6a200a495c63f103d205e31f87ca9017187c30e863f10151a9631f87a88c8b0344080422b8c3a08ac25084a3094a291a115c61f0c3a08ac53184a9149d08ae25584af148105463ed85330a7e148c3d087c514ea16a430585570ac616d4308861d0c3e205c2d985610c4208ac180892b046a075c0148021004a1a941a1815109ae191450ac12d021124ae2d4892b0c151d2670286a2845716a430585570ac616d4308861d0c3e205c3a4822b1257031c22a80748e9313bc4c5897b130a12942b885d10c6a1d0c38f870d089611544bb80751c0e0f3c4b7422b8b52)) (q (ReplayFast.packedGroup 6 0x148276fcedf025a042c50a841d05363b6a771c53f00ae01d2770c533068d3b7e07080e31db53b7606681a49db717fc2de41b784be06da76cc0e301c216f276bc07f0186027c75580ad1dab0dd42c68e7e9da7049c0848c8d1b9e16f2768c253041e0b7a767c0ed054e1ae43394ecd8cb6072c11280ac9d97163c2b340ef82ce03ba764c0d302a603ba763c06f08ad3b1603484569d8703fc00681ca9d830d7c1a34d8186f2360275fc5ad07fd3af609b84569d770d4432a4eb98aca086a75bc3910acd0fbe1f785bc9d6b03942de4eb381a203ba758c1af03893abe13680f6853303b40048094851f0a6414785bc9d5b020404f4eab80fe030c0574ea98b7216ac1504e9b8106032c04f46db86fa3a6a02ac6790201003e32b80550cf61b6c081800f066d3a9e1f184389d4b01f4053465985260432296c6590d9a14b2751c1a9036d3a861008da50d020b4274fc5e30e253a7606280b09d37161c2b34e998102052a74bc5790c693a560f586568cc319843384e878bc63a1a749c0df021535fe1008d7e849b09342de4e918b0e17ac19f85189d1f154416a4e8d855e3a2e12282789cf7178c73d42f785ee368a744c2010e3d3a1e158860a9d0b0adc3b145478a8e18b2741c245056209da740c203043d39fe10185669cfb050c1694e7b856e182a73cc1c91c1139de1be85669ceb1a8c70282ac9ce7148c1664e7180fe00aa737c24305ce391a736c5e11cd1382e2e38e0a8e4315dc3904e6b8bba39a26ddc56d1b7539a6160860a9ccf049c0844e658bb207241668e1f050d398e27885d90e491a2e34581a29cc3090c7044e5f814615ec3c94e5d8b4e104a72dc0fd1c0139662b2821e9caf03f42ed8e0087570dcc051857b0755395612182ce9ca7369c1674e51825a0432713c3d90402389a727c37509a539360fa81d89c9701ac03781a49c1b051c0a282dd1c1939261ed83fe8e931d2411d4e47827a0b3a722c24704f1335e16b814c988b335c0c28c449c87070c2854e41848e16f271fc1bb0435141e2ef85069c7b17942c2863a8b1314c4317860707ea365a283c5310a0d147e37c84608a0f146428f858918fe141c0e94e3b87ba0ff2283c1ab0a0d38d618b83409c5f125c1ee8daf1af20cb41b584570266100a2d3c6ed0b4d38ae1ed83fc9c5307dc0e94e198366074a708c0dd04ce03da705c2e90c591b1e19086c700a9381e37c85a69c07021c0564dfb81be04ac0844df38616368a6f8c44b0c0d376e1b983d90e121c3c6f586e70dda119c1d7818b082d376671286f49baf04c407b46f38d8a1bca6e8c0870165370e06e80f69b7b196435382389b77376c3164daf87ba125c19683fc9b5713443284d9f810e02ba6c6c5dd0c75360e24283710df9360624b8d9a9afb12144094d79865a365a6bac20105ce18b470b82d09a7b031c0584d0d8b16323a681c41f08ad330624d862e95b70f64245881386e2117a3eec1ed1bb11eae1b9845e8ea7037c084474f8cb21a9c11d473d8ad218b239ac20105a91cbe2c5863a8d0712c434146158c2a204a1d2c57b07490fae30f83ea8e5b186471441998c3206622a1c6130a85022e023808a8c2313cc3d5443188621842116c57904591cae30f8d788e5300d46dd47278bae381a38fc6191b191c762b98d748e370e3c3ee47198b5a1d4a389c61f0e551c1e0b5874e871305a41c447018c322b6a322c0410c891bf630b8e1085a3186416840ed805e03b2288c4f10a2106de01881b6864300cc1904095805a025204bc02d012d0266016809882070104081410180820402082c041020903fe02080fe814b00fc05240a7807e029a0e5c043039503c601780f0864700cc19141b9806206e20e6c043039903be01780ee8673011419c4337808a0cda289c4f10a251b7639a86dc8db31cf438346978e3a1a5a348c71d0d21198638e86608cd31c7433446d78e3a1b6234ac7290d2919e639486788cdf1ca433746c98e521b5a358c6c90d611a1e36486868ddb1c0437646858e021a1233fc7010cfd1b4638f87188d8f1b1c36846db8d8e1b6a366c6fd0e251a9e37e86a68d271cbc366465b8e5a1a4a2d3c7270b4d154e38d855280ab196c02a46598cb20152329c65300a9194632880548d8b1b1436487470c691bce25f8143059e169430a82d10aa2167c2a586350e7e1cd4379846685ab186416a42cf8c320b3a169c61905a518b6309862c88c7185c23144678c2e119a22fc61708bd118630b846088cb185c232450189de140218cc04d063128560248a1482a3186c0a84c918c3a37ea647c61d1be532360248dd098ff13cc6f84c6b809a375a21ec049087930ae01b8dbc976700dc6e14b5f826236ba0e9c04b03a5075602581d483af012c0eb41db8096076a1a2c04d06890d260268348868701341a14341809a0d021a3c04d068d18ee30e863a83b3012c0ec447d8c3e11f223dc61f08f5120630f848088f3187c23c447f8c3e11fa04fc035013d0c7627b831c81ef00dc07b40b3808e02ca290c4f50a41042e024810a821f0124087410d80920432058c047016102b602380ac815f011c057410980920422283c4f30a0d142627985088a3f13d428f451d89ea147228dc4f50a35146627a8518838b00e40e2432f80760cba16fc62105bd142e279850a8c5f186c31747bf808e1efa5acc61f1af9007601c801c969f) (q (ReplayFast.packedGroup 6 0xdfc37f4f8d804200940a54f4f84820b8c7234ee38a7a3b8a36dc4f50db5000602080009c1b1884706461589e21852002c34f000910b60f4842c9da70d347a74ecf823a3b3a29cc5af0a71376e25e8dda8637013418d4d958316365270cc0d71da51bce2ec8e18897f12fc3794f518b0a3eb2537c04914dd170e15785c29e7b0e0c7c6439187223d420efc1df1e7903be08d80ee9f6704bc76e41b783d206da72fc4b11cbd003e0fd800e9f630ef469e450383f6140a7d7c1371eb109960fc8264852b049c14a4f4986ca3d227b7c1f71edd3a8e0ef8ea28e4f15cc393465982561962390c4c70e41191608986449bbf18646ef484b9dee212a776c1f31dd938d61ac8e3486330d6c18c4c6b86b231aa7d6c5e51e053eae0c2818718793e561258f94875712f41d54fa98bba32427d3c14108c53e9629d87169f4717b42904f71845e15441d7400f86ca3dc2002c045081a00060078005000219ec0814d9f818e0ef46cf45038a0607127d0c0cb073a3ab27cfc1371db93b861db841f1dc2115a7cec60506253e6e09b81a480fb060403e4f998ab6086a7cbc5e1087d023e047808d0acd3d760658f5c9f2b09240154f93877a38e606383d486eb16041ba8566828b1cac0a2802a94df04a4537428b84860a2c71c8e129c83188472045c3848a170a38cc4370bc21c6421a4f9186b60d0a6cacf4701aa3652762c06d1d8911f623e847f07c613627c7c3e3099611e27c6c023004e0fa40a4847e9f1708240484f898afa1462759c1131d653e1e095829302113e1629282ac979702dc5e54f83842a159a7c0ceb7013d3dfe18a834d0641004e00d801302663df61b380749ef704bc0d2488f8196223a7bcc3bd018e02ba7bbc1371eeb03240d24f7384be0ab2154c2810be20aa275ac0e71d6936566ca80fe9a1b04dc6864f718a0615027b7c51703ad3db61b584569b2f365c0e24f6b8192027a7b4c39b07a901ee03d80969ecf07f403a4f6587ba11fa7b1c079016e029a085ced902153d8614d829f0b793d7e1ae8340818701fc061809e9ebb0e6c04f429581ae042a146c295051a16f27adcead01b202046c0814a8f230f7423d478f8f221e3c03a4f5986ce115a75dc0451d753d5e009801b00e93d560d782568023004400c80748533197414c4ee780d201b47734f539db23d127a8c3b31e193d3e02283150d8d099613281c49e9b07f42a04ec982363b227a5c083010a159a749c4231d253d26281832e9e8f062c7524e93825a3a4a686c035019201d21dac3b5077e159a36ac34d062a0cdc19086930da90f162678d0c87830f041e285669e8b04b4211810a885b1ae415340e3885a038c0854f4387b6112c20040058dae195c002833696d70e841ea407d80fa02921c4c38916fa055c5c44ae595ca05b40ab8a8496c7157c27984f91e86027c03581c5043513865b184e116d53d0e2af821e9e8316dc18f84009e7f044c06880fe9e7b09847514f3b818601fc0564ae595ca05545484f3980f60252447c39d013d0a6614e8298911b223c292888c966b006402c809e965309cc5b04b1b96362cd40f08b28963707bc0f28b1a9e370d7478d4f379602054c5744f3580fe2aa2578cb6502b22bc20bdc17b0cfe1b0a799c12701ae03da5b0c4f309f22d82798c3b906853cbe27e8b009e5b03043a74f2b813e007c07b4f298b5616dc27a84f7087610e41db83429e4f0dac2a04f258aa21192791c4f309f207ec0e24f21877a3aaa78fc4a107b2118278ec06100d6032c3084f1b89ea13dc20f83449e3308a46de4f1787320d841974f1583fa1642789c285158d3c2e01b8f0a9e233c4454b8167157d3c460b5816f15013c3e7878b09152e059c0aa8abf1e022bb2787cf0f151205640b58a851e022a02787c16f02c605d456f8f0115713c3606583d496c307e40e24b5795f62bd412f8ab895b32d5c5b0840d15b13c2e06c80810d790b3e37d8e23059d3c261b984629e0f365c6ea4f0583ea075a781c5211c521462780c13317653bfe0628e0286f716ec1bd4efd8aca083c108872a9def0bfc77b885c8db31b643164e6d889639b277dc4f50bd63be21cfc401073e0ffa179c2f31b453be61ed85bc9b772b6c2458dba8e4f13c43934ef78c7e1a6442d4eef81fa32fa6bec12b02191b6636c873086f712041c2837a8f630f8c21a424d8bc6188412645c385ea09da2dfc0bf046e025432e86a08b2f15fc647458986ca0cba24dc49b10b6171442a8eef10ba16fc42c85dd0b8e211c160853b0c11126e24d88590b86162224dc49b0b130bdc423449b9dde21743178ddd10a61624427849b060621222c4ccc1109a3bbc42e85dd0b9221542cb84a31afa1bdc372858910a2112c3d845899dde21742ee85c910aa33042c4884d0e3a215a24dceef10ba17742cb872f099e127c266882d10a2214c07e84130dea126a209c5990b26165c5268e250512104c1518ef58882182a779c61d0bd23bc612285bc9ddf3bbc32088589ddf3bbc42a85c91de2211a777c63f10b63bbc2c985970c5e377442984a51afa1be43a2850507ea1ec42ef88570ae218d2778c63f05ee216a777ceef0c7e216a777ccc11099126e241845f09360dc44264eed8356074a775c50308013ba60e1821a9dcf0f6c22b41bb8446087c0dd820900553b9619684029c330b340e487110d620a2a29cc5391c32) (ReplayFast.packedGroup 6 0x412e2b585c5091618b27f3c1fd0591378e2b98de29ee312542b68e0a9b93187c7f341d99b92076273ec57b014612c47b846d18c321b4272ec2e70926385a71fc1431cfa1694230446787b2050c2334d75827a12546ba46d1897a050c1b986d10d821bdc71f8e889aaf12c46ab479389de15ac82587929aaf050c1b983ab0d821bdc6ab4e3f8b4a119a6abc4670b4a1cd26a6c5750a21193e30c864e85a704f41694c3f85d60c22527c4b1149d286e17e8ef6943303640a44a1791f20bf44684a119aae30fc1148d4c8da30804368454f8a9e119a1d5c6e5075528260a088b894031a4435b49f99c7e105a4f8c619048603f42ed8e5c833303f40cc49bd86763c0a4acc2e7117523d626686dc9103160c26046dd86fe1202343c57f1c65154e1ae8344832b1b7450c819514121a1c24b855313e11a1e36e8a19032a282450889f11b021a1c4fc84cd20b11a1e50889f1032a28245ac8d8111021b7450c849311ea367c31f8a1b06061a1c26589bd087a256450080fd0146300a508c6dd1432154e34385528df70dfc26684788dbb06546ee8a088aa7256431f8a1b0afe154c3218a168aa715b42478613032a282447a8fa9099a38cc4fc8a111cbe0dbc2bd84ef0b8a1b8437385530dba191c0ff838d0c5a024c170821e8d0f18fc1828a1a832b065450d863f1b3228620cac68713e212140ca468799822864243863f14360656182830312b226f444088f5094e067c09f905d0df61a1c0ca8193014603f482d505d88c611841b983d920b53d9e1b48f66a0b728041e289f8a0b318fc50d4f7d826e3df20a7c3db029d0ebe37283ae9d8719e434a8ec2a0af043408485e11db141560978bb2a0332edc0ba8c6e9fab0de48114e2f9b0213cc71784191b5d381e00f806901ed1eae30b8d8307b2381a25ac3d9096a1eaa784c1410912128c78442358b06080c80c8234841718841054db782ce3f52392c61f0e49130630f8db684cb174c26041af835e0992391c7231a7231ec0ba8bc0a043090c81090469bc308046f09046a0a7156423c50519cbe1b9c3614da586ce0f52340c19f027a12c46ef86811b49413e05184b118513ba617a8e4303863ba411182091eb9413603483d49c8f090c723504b86de2d02824c64d045d411e1218aa2a06f17ac81b4501836a1402822c20503a5410e18b832e9d1f36146f58e8e9cef160473b503f87fa0ffc194903e9d1f3a3c233504186c6100a81fc0f500e9140629185c10ad6140281dd03b044540f6101821aa0773a6c10d4c6b98d610ea3a3ce230e8e1b0c37c83d9096e18d42a48466a073160c11a5037867e10fa25dc577097618d2260c577098218d2816c579205940d61018234a06715642c8503185c624f2817c06b00d20b22816c57712dd14762be851ca057081c10f4e5b8402385a700c2010ad2385a28cc57d0bd614bc28c44658486185c0a1901708ca38026eccdd91cb53f2e266837f1f961cba814c0e1021d385e7098e170c5940462be9010a04f156411a4503840a140a1d6c0a30759409609a81a4a04700ec01a83a09e2b07e47cc8f14a043072435f8a4d050d407e0128148a03b0ec4792501b9db2043a71fce3f0dd54066061821c8d8b1b1416a45479b0a191c2a38e12901f377c40782cc9e4b0da41ea464f8402193a700cf2505a929d607e84b9027e38046ec84608a9b15442a68a750e3d405e12181430a9d40560408f6aa027023c0a450118a5e1642327c57b06de193a368c3730da1403e2ad821ea01b16ec12783830901402e0a18da71afd3f966ea8234849f093c7f24def86de15ec6f750098996165a377c5e70b791ac635886ee84d309a42de500787c6132c24050059f1e15648004df7839237da6dcc61f0b0636e2105c583041539fe2c18e7e8e5f13343975003827a3a82800c4cb191d3ffe0b98ba09f7b3ef47814ffd807600e42854ffb835608721f3c10707ce03a26f4cde91ff315742de4de9849237a27fbcf950b793fd60a1813d11593a9e2f08ea69fe7056c5df4ff18bbe1462368c57b0da13fbe025804d0a413fb62b2821c8d2f072c34b867a9fd706ac0ea4aad804e00a45564fe989e215cc3684fe787c616f27f2c25100551c962c6837f0acd119635f84650a9a1c927f1c14112453f862c285e50a35153e30c86f50df61c94711854f05a91cb60a1872c9fbf00e401a82229fbb04f40a188aa9fb7008c0138148996f32245ea81671a5130866108191196d3f6665d819118493f5e60f8cb5032234aa7c3c0df1f0d3f560b981751a513f4e6138cbd032234e27e8cd2719a23eae0c48bfa9a4f061c0c28c40999333246938cb303223072664cfab199206245fc4fcf973205cc7e6cc4b18f606445f34b9997822dc40c88b9885e3081c12382f105bd3bf60c48bf686f73bf41bd82de9f9716b42404fc9925e239c0e488d09f8f320467c815b179d0e561ca85669f8b33ec692815517a13f0e7a5809e9f8314c42ef851a999f30fc6948185199d37960118de49f7f321467d815b17a13ef6026833d005535c619a8d7098ff31fc0eb4ddb8ae60cd46ed8df69c7f38746fb469b8d361ab232cc2051c7d049e32c810d024e09e27ddc24302860f6453a8e549c1b0de47064fb98ad217142804de98b76092c6f4848087d30fa41c184789f6f0de46e34fb5840e086a7c6cf8d1da13eb61af83408dff)))) (q (q (ReplayFast.packedGroup 6 0x2cdc08e800d01da19cc35c82611e462d442fd82ac801b000c574807d166e098408e80eb005e16ac2db85b90b6213cc27a84f909ee097c12e8b17167a00e40e28f23003a375410c8b2d00e62d445918a93017e010c79c865f0caa3aec0068b471e622032001c07d166e000c12c825f162e3c8c520400380060a4a03bc55f0439000e03b8a93012a01f459b8261023a00bc27984f500063c8c6ea8b5116460a64021865310ca149c431400380fa16e407582790006077e1868b00812b02fc596407781d616dc14840038d2a01f459b8261023a13cc27c823904b2097c12e8b17167a00e40e2801d1baa08640358b231526077c04a807700f21af455880df1c062b44112800283bf197c33186a703bd09860f68b2c847308e43518261052703ac2db855f043a0a467d0840284c313cc59682611baa3c745918237044a08a47018ab084c301f407585b905ea09e211cc07d166e047433780f083bf01f459b8b2d03da047401784f309ea13e427b8f231baa07145a88b2300e63aec11b8b4704520d0c1dc8ab081a30bd4791407d81a21974596830f160201f406081df148237cc2aa855f09ea07f4838836921420adc6d090a30f7a1db43aa8b2303921d420efc0cb018e2a4c5588079012901f603e816702d62a4c0e6cfa1169501f6068865d15d201f4549815b165a02fc79c407d95d2034c0ef80d1053a07345808f37023603b412c8b61162e08e403e81e7165908e627a84f70696014411c831b16a200341a88ad10a522d1c33d83430cd20e8c1dc8f47156108e6065803516923c14149834f16a204ac5a381fd1b69077e0218297103e2c8a0e6c1cd0472034c068829d02ba03b412c826116c22c5a0e6c135019600d4068868d023e044c5a48ad106ce37145378b2303f22c5c18881df167901f65968b0102362ba401780c10caa199c1488ab100fa08a40e68b22852300bc580811b01822ba479b8f21169a060c345423986222cf2068c0d1039b0a4440f40d1964603445688113039a00bc02186770a52194c11c8b2c8a532b4427a84f706960a4c18d8b5106a22d1c1a18345076e0ee42038b4d15620644322431b83fa18148384293869616ac2dc85b109ea2d241a78f290635034659680d10473030414940d19646078406886a104710a4e1878b0081a304ac0688b23044a2cb41148ab10212007c06380ac81a30a4c06841cd83c22cb2068c2810cee2b4408980d11e7e040c2948b4d039a0c3c5588185160107361878b0102fe0732294c40709ea13dc205840f1692154c5a3429780860104591829715a1072e58b82a30b722af413d825f131900361a58f0506a2109c5a34003801a0a140f18003162e06a40e5865b0d3e14a434ac0c1165914a611c8b2c801b0a1435984d10cb6429400680ff030e06140bf8b4d156207366cf8ae880070a140f18043054e0aac12c8f23165a2d4406082370d461a5485281cd000614a432a509787ee425a18dc31b168d42960f1828503952abe05c80c1155d41e62aa90a520f21642852d0a50f2e429e0fb9070a14b16ac85186090602427a851c2b7103d428627984f500ce015c2a04aa1a14205fc0c08aa09e273c4c57d50a1958e062c5544ff581860f247554fe39fea3f8c4224e538286129c2438e52a13f13d427c81f703ad427684d89b113360b9c435509ba1360ba41718a20a13722f417288869e273c4c57b4e5d8b8a397284cc22505960c2272ec5691cb9425e2758b48a12b42545814f1789e613dc78b509595ee143c5884f0586aa0d5c5a4481f89ea13e478247cb8f96207c0e487a8a1273cbc5884b1d963a2ade0b38155156d42460fe9070a11f2d8410d4ac38abe086a110c55f044101b603683d1013d09be137821e954b2b0c552818515bd42360fb81d4963b2c7455c508b86d64162844c06d00d64162843c129034942160f481ed1625420e2d5860aa1030bd418947158e2a3aa283fc39b065d109e27a84f7084e0d12797cf2f15e941f62eb87aa8a27175c289507b9d520c0483cc1f70e2913f658c84fd16950d8e1b183fe81df0024077507786021c5283ac587067e3e8a839c8250c8620a2838c36920b138c62ad85909bb30d9c7184d93849e364a3ebc71d0e0a1c9a3e8c53d0a7e01d23e6c7cd0fa21f9c6cc863f0fc51f4e2f383e320d5162e1bf858a8fa3016c02f8fa908ae179c1ed906a8f9b41c43eb844120e61f446cc87e307921f341b88487093e012c321863f0fbe1f9c2258b3b06061f4c0ca877f0f821bf42eb8dd8a0e336643f190730fa213348385073a0e61f8c1d1805f00b233041ea50738096011c02486430c7e1f7c3f38b3b06060c140ca87c10efe1e6c05181c917ea03f422587d2a0e318fc3f3506f8b0a17947f7506d8a663fc225ac3d90e121c3c6f586ed096a1394208506b8092013421f5069859a0652733c0d71ccd408e2b290228d371a6c48f84b314e51a6e25284a7126908be704869b045d06661218198a0cf129c6d34e8f830232ba3a3c1c904020e922c5c58b078d12de25b83d90e8e3a3c16a873f0a9618d2832c35b0689418e1ee8480a0c309042e38e16898b174c2628634a0bf148c393500781fa0a2a6f1c5d71bc53fde30f855d070a3fda7fcc61f1ff212026f4c61f07c6132c2f38de9200d41762e886348a8716842ca859b0b46150a82dc20105a1416627a84f30a81) (q (ReplayFast.packedGroup 6 0x5632d8015002e0c0c7fe8814802f00543468fdf05c20c4400b8673100e3ff4408879f0fb219c482387670fd2388c39d8f70802f19cc18880171ffa204200bc23f1ffa1f644028e530f0500563468fdf05c219cc00a8037006a0c0c00b87c6806b005401b868d1fbe196c01a87e4807319cc32d9072806b0804339865b105215a4170803500721dcc10e90610ce6196c4148483092a408c3f840378cb6201c3d383030f29005634685c909f63f7c17086730cb6201c0318037006a005401c803b00ca019c140823f00c21e9c3d187990ad2202c10e854103fe3d4471e8ee10cba385a030c2810d1a3f7c17086730cb60184412801710410186339865b20e6173c15282810ce6201c00a857f00c21f8482390210d82206437285e51e0638f4198849f076e1e2c3f9857b0759018614080178ad215fc2e484fb100e018401a8015002e00e401d806500ce202c10e854103fe15942f28f031c7a0edc1a0900116d6120c31690610e721df43e783ab0fa91a36348868d0f6d1a4633980568d1b19cc32187b88d17059c0a98ba48b9b17343d546898392378a32dc67300ae196a339c2f91fbd19c624b8fd48cdf15f48364657847e195a334c2c10c11198e2e28dba8cc3071c59d465f8bbe14cc303465d8906101232dc6410c7e208232bc4ef1471169e1ec85a71cad194e63b8bbd02b633a2322ce0f0aa238fa315c18f031632fa2dfcc29031a2fca294c5ad0805149e2dd840089bb12b4777446182860b3e1678460890b03f4209444798f23fcc6754427971231c40aa8c6086c704846414359895235c2188cffd0f850a762f782451b910a661ac9042852708a411b41d787e216f205ac25101d101f617a80f680a30a74001404f80a2013c05a8003063e16dc7cd840080a30c44027c07b084e0d8c03e80b50b6e16e40eb801b01d20a642238369047201ec03e8363084e075c05a801f15f202ec554829915ea111c1498af70352000c13d8b03062a027c1c38051009e3c4c76686cb0641111e03d8003063e424c223429383ee0a4a14cc01f111e2c2410c8298888f01ec03e85b70aba007c447847f1612124c58484f3090e229a0ebc07b03ae01f2213c42700f90a7618f829c86c701f41b1842780060c7c2db8fa1084e0364201442780f6075a1b1c07d00f60d8c0ebc1d7155202ec57c43638b6e157403e801f0b7203a4447847f00f62c2405a8d9915be000c18f85ab09e60ff4079801306c6109c10c8b291baa2bf41508f1302ca21da213c0b500fa027c1c3807b00a2013c001831f15ea2be405d8aa904f62c0c18a83210d96424c18d81f71e262bdc0d48ecc86c713cc458848914d9075e01a84f909ee075a03ec07d06c602fc03d8af9016a3dec154434b8b5616dc1a5843a86c702d47cd807d017e01ec57c409580060c7c04a434b86b63ca2154cf41000501f61a5807b15120aa4001831f0b6e01f2154c07b05522a221a5c07b15120c4609782a9816a069213dc3b904f50a762db8402852f175412184b684f713d427b8f9084df0c5419b40998d2e03fa03dc0c1062201ec557409782d6056455d8f0b15c501ee79084e31661000e001809900f609ec188407b8696000c1b183f501320fe41548387084e0a5c54b807b15da3c4404b811b1ba6138c5b28d9f1d262acc0c28ad681df07bc0f881eb04de2caa04bc09900060d8c1fa83f90d12025c13d8f10812f000c1b1842701320a7476483f507f20aa41c380971d6609ec001836307ea026454b8a85150613747498a9a812f197414e80ef012d01ee05e8ec90cc201ea213c00306c60fd41fc809909d22afa137c55f162609bc5b0436380063c5c1b1407b82aa01ea1b1c36309d602621b1cb5d069713a404c432995da054c55f40d78092035a188c0c1017a2a3a149c4f509f208cc0ea409980060a4c5208f17161202642728b04847307f46e640f184ea3c8a04cc27b06c22a2457c80bf09e613dc197838707f20c6c55c8afb0472047404c865f0cde03c412c8f2316ad0ab60f082290b7d0a4e0018f1705250aa62db84f309ee0d8c19742998c562bf2149c0cd034a00ec2db84f309ee01c4037805b00d204dc149832e852f09ec0014293a07e16dc19483ff025e3d5c07b4291825e3dd213dc4f309ee0d8483f426195b20984204840b15a509865a9840f15a908e627984f706c23c5c1978b09073605d454441df86ba109a0ebc0471ce1068e0998f588007000c55e81a31f662c020d1c4e903462d2a06bc0d70d79072e24481ca839b13cc27a888c8397121c24288928347000c84b8abc81db22ac247888a81a712442498a34812b16dc1fe400d81924092001c003012a2a4c0068b011e6e05ac0e6407d826e1002006c0951526032403e8b3701d616ac2dc84f309f2392c0d2800d061a04a409b8b2304f22b447548b490c16071414285fd03950256001816702e62c041868b3c801b13d427c907703ad000e03e800d01d616e413c81df00062ba4069807d166e003412c82611d9e03ac2dc827b09ea0a046d68b23050a2b44021811d01da19cc35c82ad0be20a743448b2d0ce200bc06081a30cae060c1a58447169a2d24096842308ad003604a8b1700062ba4069807d166e047400680ed0ce61ae4338869104c213d40dc8ea31646219411c8b51214e0aa484f423980fa2cdc08e8f84812b000c57480d300fa) (ReplayFast.packedGroup 6 0xc9401543af8392130c19a83ae9237190c45d491590ee18fc43c429782860a5a356c4f30acd11261ed844908010ebe051857b1c1208bc3568551075d1f6602387d89217047c091812518dd1ae635c82949213032c1b08f6881333bb40fb80988c570604315488d9816337c0c28c9e898b3d3c6c384c49117050425b48218042208207cc0f90d5605fc0c28c1490cb050416748639fc623ea414c15902a6325a412c5d50ba2174c4e84821803e095a40fc13d09623a82169c04b03ee01d20bdc19f027a05ec16948198962067c801481797ae322c0b38d2a829f17840a74815936e26d43eb89b29023204425984ad094e298a408c8111246128448d48118956129448a480d806600c40168bc4901717541434807896212b45234805900a244c254891a900b12cc25784ab121102960a080a48fe312bc25284b312151fa61a6874e8fa732ac0c28c16846308c43df8566896b176c0e48335096a378a3d6c06b03a51e661c187d28e8b16f41fe831f00051bf65cd818516e518562ba8df68bff074c0fa81f70c11172e3218a68815302a481a459fa0820ffa2bcc203208915de0fc82228133026413b824903a5085606582150adf3d2c7c0454b85be3b442dc82550f85147e2448fa6897715641cb8f4b1ed502960e884a50a3d02661228276801707847618667014a00240058098882316bc30f8e2f1af217fc6d7437d9f42362a15dc5d50bc2112c3b183db00ce0a8c291828901f218520e8c63f08222b240e8426586b60ee471c41d184ca07441be84a50e8a0e044c282fd03290996208837d094a1d141c085790c6a172c2ea85d3100a279474282ba83a30744564841083a307441be84a50e8a0e0436189e50baa18d42a582d511690746208837d094a1d141c081d104ca1fa42f182811009074625d84110bc60a041be84a50e8a0e0452b853303a240b431a85d30df912ee1be87450d86129425d856f0af218d42cf85d31d1224622b7c41116420df42528745070215ba25dc41106fa12943a283810f5a12ec2b7c301130912ee1be84a50e8a0e0436185790c6a167c39a81411169104625287450c820df431f8577143a0e0453d84bb082215bc31a859f13ce1b0c4998e89100d15de1be86410c7e104417d89e68adf15e42bb8798882312943a2864106fa18fc36185d50c6a152c2bc8411130d12ee25287450c820df431f86c30ba618d42a58579130e0c044f3841191720b5417e8a1c85ab090c0a082d486fb18bc6cc84a50e8a19041c0841106fa18fc53d437d8e8a190420884590976099431f837c897712943a2864108221b0c22c863f0ade175425d837d86fa12722b7c9e70ade12ec2cf87f1100f0c044c347f185f6287450487348adf279c3cc85790c6a24cc2cf8e8905f62872208c7f10ade10442ef863f100b14cc37ec0670c120adc4ea44118fe2120c25287450ba60f6431a8549082115be3f88483094a1d142ea8635097615242b7880507b2104637e86f51c4a177c33785330662181c2208410900b18fc2ef8fef0bbe14cc03387b30c1229141e785c88fe312943a2838108b21fc42ea84bb10091fc62528745070211643f88265100b18fc52b87f3879212723f8c63f094a1d141c089e50fd33a14532479994ce261c4f38d7714b10e062b8905c86fb0f2452c41cf83e63faa083c5ed0b0e3fbc83a833f1d22073c08385b30f320e041e380891d95041e748907503ee073c19f85ed0b0e3fbc21a9037020e04b41be87d9078d15161ef831c88bf151422f47e58bba182a3f0c0810291035e11f8e64802b005406b47d9802a37623e8c0150fa11f5600a8de88fa700547fb47cf802a364a3e3c0151ef91f0e00a8e768f7300547de437b802a0dea127c015049d1ede00a900c8f4f005470647a3802a29ba3cfc0151f29051600a81448db7005436d4799802a205a308c0150c210ae600a82b887d700541f54795802a35ea1bec01506f91e2e00a8de686ef00541bb43df802a0f7a35ec0150d791cae00a872a8f0700546e2402b802a00aa03ac01500e906ee00a81ba8efb16bc3054773861a0c3c7d98d8f1c8a09fc2d7824b1cd2182409b81fb0a7a1dcc00881488ee7005402c80c91fb606ea36fc1c90dbd1cf62e2873c8ddf187437746df9bc61b7c13247678b6e16b42d9901a8d730f6c70c443388663bb2149c0bb05251ad61729060896f174c25b46958bb61a52030c04500c1034e24480d28d6712e472b426f869a09ba02bc38100ad162e266858a87cf09441f346a789961f4a350c2ed1f691a5e30c8fba811f023c6e0469587b229d2002c11900091a460198ed28d1b04f482d46739b9e075a338c181180519b61ed844b07fd19760f08f188cb7013402483e30bc210ea2e7c04d00920f8c7cb44339b5a14cc3cb428f88463942071c12b01c60a3c084810d08663b6224ac245092914de29b8ac48b9300546d040af8f7e02c405780890b06159a251c4af0946248a288c0151ecd12562f78ef880c30d44030446582fe04021d6cf5d111e10121d5c08108da052a1d4c3db0bc21ad2188c5110e0a0ea2055c02f005a2dfa033c5e11be1019605d80bf16ed018e104809d043901860188e9480af083405580908077088c10f8039835a071201ac015009219b200ac035002900de5cb818516dd00d617a8fde802f0f6423240158ce6015c00a82ff0071))) (q (ReplayFast.packedGroup 6 0x15125dfcca1181a06146704b1d8ce22c743488c23031632e21e3c581078d2ec65d88d1d017e2efa5d8c0c1017a2f3a5d4c3671f252e860018355069a2d6a5cdc4cb1f512e5e62381811a110e161c2888f1fd92e566c38e968e8f1d1c82344af895e2e3612085d11d2e361c5514b8b8042407a5bfcfd3171633640c28c4684d309a47aa47b7870a1eda558c6d306711f4e65c818b19cd18ae3158c13030a329a315c18102fe2ffa2dfc62b0b7e1f4c0c38ab0806f054c01b4aab954e2c3c570818f15552a9e55a8af303122a9a55ac18103062ad2149c0d50525286606f8e9893ab0f8c6c847f1894e12cc45644a389461fc448948079fa23f5a1b1ce4d16fd046e08d83628c5704ec31547d5823a2752232c4b3100d0df61be8d88810f021c50c4293822a11920f0c1e105251ee62eb8dda85b3039416c44bb8ac212ea32ec6a70fa915ce021865c862315cc1884645894e19122f5c5eb0f712d265608b4916152e2e0c3818918052e160c18189182928263f88a08849b093482b45578aae15841e34b71892212244b24aa9992634140ad8bda83d72aa40f54a939526312a5b3cb7102ea2f9a591c4d509b20dfc7b2470796461c1a5a5caf1160e2d9c76b4b4982d6054c5774b07970a2c1c0ac816f175d2c1e67681631781055e5c58b07169231e40ab8c6496932d240b28c58960f2e2c583816916952e2e5c58c71169232225c5cb071a52054c67f4829971620a4676815f18f520a6414816b18cd2e2e6848c9702a634e2578caf116192d9e5878b6702b22bca5c2cbdf1a12055469c4b819702055c0b88aee97032d0c0ac8ae696ff3bb40ed824904ed1c1e5c6816f192507c60f8870716fe2e840ba8c5896ff058c0af8b7e96fb3a947b18ba096e72fb45bb815b18292d4e0af8b5296a32dcc5a88183030e32a25b9cceb197a063469c4b6f818e380a56cc13d027e283256ac0d91d3129be160831294cb418c24e489595b234ec56a8c7c90df225443741b99c6e06e201bc167006d295e5378a64904b295c4124817902e3f3c7eb4817902e05b40b48a4f16d9205e6938fab102d29be5378efd19851c8e3918b6f1fa6061c5984b6f96de06240c3816b17c52dbe5cc81751f992d1e5a3815502a62e1a5b5cd21198a061461c4b6183f63ac25aec46d19ad1cb6100872c96af094c01542d981020b640a44b0782ee2d240af8ce2954b0de4727468b8d162c1a550caa11549025e57c8097165d1c1e38381f102b205bc5be4a578182295a5a9c17502ee2ea259bc15b02be05745ea4ab9840a08722bcc5791dda0872446c2c104ed1aee57a8b371a511aae02f805b08ad19c635d8ab9030205fc5fe44ff911a13fc0c0817f17ed13fe60d818b19611186791821c888f0f6423041f189fe111a07cc1f101f219c435540ed81a603b236ec3dd0db92d46684817f19b12d260b5817102b2318257bc8410c86210a37dc3dd0df50fa61f48de48017045c0054af595ea2bdc5ea815519fd2cf60b2817917412bd60ab817116792b6657a8c9902ce2f821bbcad906ee05bc0b58b84950b2a145a88c688d172d24345815517092d460b38bb095d32ba45f64377979e059c64043258aba0e820e5c377064a1512076c1cb01d92d36236849c8d7b16e42db86bc969705746754aaf8f3e09e2005c285001507c607c8ca883d707c45578d3f03d6355227fc70718ca05545c8442782720b221c4c389084e13fc7ff8c5896931a2c62e4b47974e059c62f4b1d99be33946708ce703da1a4255bc0731d8d2a160a9815517292a0658e8a89156e2a040a98a8495ef05bc0ac8ba884d7075c1358af6967b05b45d64b37977e05846754b31973e059c62a4b2d9172220c17288669647059c0b58bda95b3347456c8c6c962f09d410e4b1389e60fe4285813301ba3abc0eb4ac5962e2b145898b7f02f231e258bcb1702da05a40b88b90962f32dc0b5816f17112c4e0bb8db7177d2b165dc8db718e129b65368ac4960b187475a901286bb31f45e1815b19dd0d1e1ae83469603084c2b34af78266370a57ac16b02de2e52574c16702d62dda56cc17517692b560ba8bc28a8b15140154ad3808a010c01f8c3095a300bc019802d17152b165418c4b022e31ba0f8caaf03e100c60178031005a2e0255fc35d1a052af655683428d7b03a435e4aad89ee2ab254bc041152d2ae6608818519492ac60c48bf094db046c5364aaf83de079c0f68aa91a8507c60f88aa99e0e078a0f8c1e903e2350254bc043007e2fd2547c041151d2a4e12f8cac94eb3d8c7528ba494c729d45314a8f807e2fca1b1c90b06c52a0e08e811b022632ca37ec6fd176929d653a818102fe2f8a53acc4b03162f9a412c825183602dc5da4a6f830a061c61b4a6d824204546264a65983632c40c88d1e904b02f405c8b728d2f176c34b4531904a18d21b2c365062e0a64298834294c72f9462c8185189108de73a823694af02ec05f8b70949f06240c28c56948f04b422b4a3980661b1a504c4a7149d279630e861f09a9078e0f189e503de07846a549e583c635140f28d5483c7078c0f881ed1a9127560f48f728713109c0b6838893a317ac21d472d86e21cb24dacc1f19c6062c65a44ff82ba05845bf442789fe109a005c229001518ae2df862b02fe060c60245bf936a18ac2df49b5980e326c0c88cec912b2254166884e864b) (q (ReplayFast.packedGroup 6 0x3540538c14872b0f2426b43299f660c4a04bc141123d02166cc8085012e0ca430e8639072a1274028844d81963f0a1cac217073a014475b4085810a003404b814d02ae12741ce8156810b0ca430e83131c96032431c8395013e008404280830d5a071481d439586260ca431c80970192069402d814d210e027435e8f9b0c3a0e5204bcd99089a0c2c2268329060618e431b8097093a18742c880cb1e4a027c7e184cf104216dc0d18744812f0a447998217029a02741828f3b0c3a164475b83d1111e41e482c8aa100ba32ac04b8b2515ae2acc0058b38889b0a441948313060618e45dc859086533664194830d06520a4426b814d079216042c8849d01a640ec7918ac104290ca657c84d7029a0be410b844d0792320c571849d01a6008400f8b4906521f0a226caf909aa135c1ed8f330b021644571801f010a0edc07b806f089a41c421d85a917452be66cc84d7029a2be43f9815695f30c4c26b8dd7003e2b8e1e783c9013d2aee55d8af902a62b8a1f9c3f301ba30b2560cac115de05745a14b9588422e52655c48909262482653c48d19fd0ea67a183650751322e1858ac498e70e643ab4c6b86160e22612c34f1ab52a161cf849c9217019c29985e107b63d0c2258c6a8ca730945c9432d865a10022b9c90b0ca50786568870b0ca607842b983530d4631cc6878e050fa90d76542835c991316442c083d498c717ec44a4c5f80d20fb262dc3d506c21002629c07307a910be21781d29313314c4c4898698a71904321898a931318fc4c44055974a07b45d88bd50476045c02a86a2986f314c0a98ca6984b138c26f86528af32db42bc842f8a6e076a215c81d00161c2a1afc42f08560d7a5b6c1b11ff5145e28b908c82d705bc0b58b6c8adf032c2b74bd5997a2e7c0aa8ca8979b304c1a58dc2977304c47f34ba799ee05545e64acb9e463e0a4c8c991186e322a08ec11d15952e8e10b8566970f2f546448cfe967b027c011834295eb32a460a8cf9001633d20afcfbf15ea058c0af8b8695eb2e9c0ba8c5e8d771aec57a8b3d17712e3e028841896f705ac0b78b7a8837109420d4b83984e345465e8d2500163472485c90b171e0554631490b82ce054c5d5411d823a2e0c0aa8c5a823b059c0a98ba28237046c485811c978f33cc0aa8bc68247048c6124c77805200941a1807101ed30b612b85bc823b348c08e812118ed2f4e0db8c2c820f13d4083444f88a2113c03a415b99fa2f4c0ad8c8698772b9457e41af835e0b7a5f4c045007e30ea55ecbe902a6303a1afc35f1579322e4c889a090cb090c432440d9ad610346684bd79a02322c0ad8bd69913056c644439387fe0e4c2004c4f873210021cac39f1e960e5208fc11f189d0e5e0978dc2872b0f7c102856705520e5c1ca8404992b3d2c1d64c85892612444e54bff89262ffa61cc6e91e112f7627284e9177a05d463b49b1992a34d40b38bdc935f1c743728743070121961ec88648b9730e42e58a6a8b9b26bc31f8641135917062e085cc935f26c432189ae986330c417482e712710ae615c870d0cd601d25e7cf8d03891836220860c881310242078ccc97932f2468c816f1aa52e966428bcf02de05645d24bcf99f205545e74c8599be34740b18bb4976f3f145db816f02b22e9a5dbcbb719c12f466558c851a4a059c5e84caba03205ac0b78b86976f058c5db46578bb6195a652c5ad08011c2617a8a6e8c8f1c24323873c99431ba46ef440b9ad2359c2058cca993f0b8c380499185d20b9c4c84c9985ce264a188c335062112de12084b698db16ac63645358bda14d41ad8f8898df160c7194b47968e31ba64bc7071a652afe0998abe99270f3c2c08c831dc616425cacf0f04d50ca61948b088e032e54380423783da08da641c3c9166931be6378bb702b63382640c53f1d610fbe0d985fe87db3604756809f010a418a1d0c5bd07de0fb41d0400b8176002a63ec5af0c1131e6671818d19690ab660f818f19c502de05b8d9480f301e41564c719a4a31e412f8d1098db16e42db874498d3000c18f8324821f13ac0874c5d9c6a372c1d04039a01e38cc01c4c579ab231041148d4e853718042de410f89be33b2070c0e10536043a62ac18102fe2fea626ca4f17dd2ae604a8ab8989702041d64bb99772058c6714c258232049465940b98172346c6128d231976002c6894c49824204546634ab997e22ae426a4c398c7e19045334577879a0f3c6e640398446087c2bb8038986f0b8c4fd499ba136266c17389b0986b0f741ff40c181963ab205ccc37018202e461a4c379a3602ec6124c0d822e32ea605c2b70c1d2ae660683dd0dfe302a45ccab911710cee19d8544981b0f746068c0b89b2187c23c855918163ae2606c3dd0c3e1604606901301b20ffa618c85b206225725ffc49114592fc65f88bfe98470f4c1e88074982701c48264bff97fe137c2718d34982308140154c0d87ba2c8c23d4c0b842a3962602c0d920252fc626d8bf09807187c3994bff9ae613ac69c4bf189ca13a469b4bed818e369254ccb0b02aa2a62598cb3119792f8610b8eb71e192f1604e81ca95d32ba46134bc19ede14666ea85191b592e4e5c98c7b1782056c6764b93978a319c0aa8b92978b059c0a98bae84d309a43218ab98c8222f2134c8b90c7e22ea057c0c7015d095e12b826915712f0e7f6821d0412) (ReplayFast.packedGroup 6 0x370a015c009000e00ac6fe84cb1d7a4154031402b862600242368477000e187c2bf802b01a601445d1402b800e002431b857f08da187c2c8802b1e020364636808e8057132c266857f08ea11b40158c691609014e5ee89b08057304c7b683fe800f001c0158009016a033c02940ff85d20b9c46a40cf8192069402d8dfd1c96187c1c880cf01fe223c1ce8021003e020c78687c3043613cc0e240ff8c3e2d3c23e858107923f0a067c0c9034a016c7cd8dfd0c3e085c067888f073a008400f8f0d05521f0a067cb4f180611f205ccb531712058c63040b796b2304a029c00700a6403c72c80b50056002476e805b026e0fac234900f0b22029c20040b5800e3e7c004846d005611d41ff406388ea11b41ff4053861a001e05b8009016a11b403183c90b0200ac562837706fe187c17c8d9f076e20942c880b917a207b411d86a30cf23814562808f1cfe2c0400380cf01be0c24029828105560a9c07f84910c86190451f40ff95d22cc4638818501fd001e8098b0101be00c4536800681bb325c3838c7502ea2eea05cc55f08c102de03180b50792030205ac02b016e002403185810d162d1c0f681f108d22a041c4837f0992187c5808e7f180608141e683bd076e209411d86a31c0a0c2414080b908ae0fd4355812d016a2f0a05bc00900c60dfc264802b0c3e16041e483cd077a0f3c1db8e9b013e3f0c3568021003e16dc0018b4f15763c5c2008033156e115c7a29071038a044402781eb1742001a031c02b001202dc236806306ee0c4c26c84071b3e20942368bd103da11dc30f80511cfe0c2411d82810d46381433c80dd14da0aac15385fb112a163c0478b01019e040c5988b7b152503765e880df1d26023c08d858f18c60aaa031c009016e0c4c01582d908da136430f8062816f002426c83e30056187c5ac80b703e22a043458b4708d639fc0f68309050234f44128f8b04761a8c70280b9083e36941fa831d00b21f3a05ccb47023615cc2fe82aa816f00245ac84d9005624242248f0c80c72e3c724400784761d3c351868f008a00fc0038be917a62faa015c0090c3e018c0158f01176611dc23680d918da05240468df9182500ae7d9802a80ab24cc31f8934805700246ee806300aa002401583010f2e160c10187ff06d23c8c7c98c03206a13645b68bc08057018c02a80090c3e0c240158b4f1eca0dfc26c8c130bde370a015c28107ba0c4c799861f07ee0fec015807300ba01ac03781dd0a6e322407b82d320f607ec013801f019e20343e780ad09b20d1441283a3016e02e40918c49181a348a05cc23b0d3e19943518679152e1d3c05c80dd0ce20d3431540dd81fe13ac4c48bc70452300205cc0b90ce20d341a98d30817303fc5be8bf2816f2a5c27f80b909fe20940af80b7174e0d4c61240b799be2ed465880b7183500ae30f861100560ef426c80b10bde01a46e1402b8c220fec235861f1f16059c10e88030a1608141b485410bda03746e1802b1825059e30883f71e66187c1098c0309b217bc5e6415f8caa194433384d114ea03fc5fb402b81ee016c19d802a80c700240af8f01176603646d7806282bf2d64004406380de052401081c500c501b60cf89b480ab00241488313042e08640af806d01b60c2479980550e2a14d40b3406d8c3e0c043cb8583046a427c7a5806d02cf300c786405581a63ccc30f830900aa1c54399415f81a62d6206dc06b00de3caa05cc123189202e2069c0d90fc1015626c83db1e66187c18485ef00aa10ec1fb8133169e19ca02ac3091e6631dc02a8dcf00e201a459e4097978a1272032c09711ed0026004830b00c9021655b842680cb01940048085029a0c3c1c440658012034c032902f06060f3c26b40d38afe160426b40659bae006c2c883690471015618481d5007717bc1504009810a05346cc803b093a002402a80cd03e101560048069010a366401d80d3093a053479980f7019e01a41e78edd018e134c5db80f9080e0152004c0851b3200ec069849d0012053406d81f1034a04440af8fc703da37f42bf85911f260f545b98065076e00fc554832915a21fa41b640db810a366401d80d3093a00240a68f331ef62edc5d281ed060a18e45d883030b2215e411d8f250d3e0e8c1de866501f22e0c57a81551d4a2dda01dc3d301b6021401d830d010a036c01d80090c3a053454083030c720c1431b808b104a05345a3868b03da2a040f8861d079215e411d838f0732134c08e86a3160219e40b3828f023607820b3c3db080e20945a3868b03da2a041c38a6d03c2107c1d08257019e059c53180371639059e0f68101085630dc3488c5102ce2e720f0c5730bfa13ac0f0403b8626087c7258f9b034a0824102803b00b60f7c19640db80120214137806b00d2184407b83cb07c2036c37784d284df00240428f7b06260c0c18286371e6618740a683c90af234f4269840704de2edc5ca834b09ca0e545d5816f19d10e560ac816317790d2e5ea80f900aa035457a426f9e660fdc1a583f2801302146cc814d09ae13541d1840700120e5424e80d303e2057c7e38dfd03da0f3c64483bd076e0194554823b0d461b24137836d06530c34053c2230a06087a004c4d7079e021426b84d506520be47998407074605347bd8395093a034c5db8ba517622f540f6811704761a8c34f83bd0cf2199407c81010012))))) (q (q (q (ReplayFast.packedGroup 6 0x96427e81b91631002e0228b0900f6004c001803309e613d4035836b01562cbc7a682d303ba2ce4592812100861d3c0228003069a2d5478d827b03be2dfc559800b15ad02ae009908a812f07340098890812b004c27984f50fde1fb429287ea80fb0254022c09700fa011204bcd99008a025c04ec01305b2013402580490b5616dc27984f520d61aac13087fd0ff21fec29284e12129025e04e80450032223c04b409d808a004c3b886430edd025e0228013026e0274236851480d7004c84440458aaa16446cc801320e207ec0358077008a0e741f6849c808b01147d9809700260be41894097808a004c52080f120e2157c17a821d073a036a022cd9905523e7c52080450552004c27984f506d63d3418940459482004c154836b20b207ec2dc8ab703c23c6c2db8b5d01d2157c27c821d012e0df405540138026011403ec05b00b20692022c0131f3e420c00980cd008a0d9c2e44045802604d406685110fb5004e52080131f3a0752009c5550b2207541378133008a0f4c29f801300f9011613780f101a201142af826d043909be0688050808b034459781d508962c242aa8591000613d427b855316aa0d34022807b0be200cc3028b3902421f74140909f164a39441428ad684db2cd4110cd991e162d3c07640d18b560c2c30480d11b3207541b3855f08aa087464980aa83ab420c1548b2903aa0c2c110425780be01641ea41e78c7e228a0eac7db026216c40ea8c6c82d705ac84281e7162907561ce80cb166a14420b5d085165502765728c3b1512058456f4083800e075430e857f02d6032c7e1839b1c863adc10183d10792027409b865904ae0cec0ab8b5901e6134c24a8e2b0bd6020c02e85410b21095e00381370afe09bc040857f0c3a05340a480d308ee092c7c1827c8107001c09b865901e62afc1fc841904da3ae410d80830a89075612b800705e20ad4194861b03a90ca60038329092a05ac15a83090b060cee065839d1f850ca60b5825709aa13645ac858108990ad612b8137056a05965c08b0b15c2059457f42b5800e095c591816b092a0c242c180cb1f863b5415a4257800e0ca4310824702d60cec20c825701b20eac0408f5d1c550cee26c858104dd095e09b80071c8a188412380811b663e8412b432982d6020409b80071c5a29dc0a681491fb6034c23a801b04962abc12bc3ff0b3e04e412b431d863a190c31f8826863b20ac320882282d704dc0b58007062609cc111416b826e0e24562816b14ed0be62aa90910b210b6602f805d20b10b261648afb022e2b1a164c11502422b3a12bc41908ad08d64f2823483ab187c0ea42558ab6158c6024213836210ba092c12102490786211821282cf190c50f413785ea001a059c61f1b7d001e0b380b30b72157c00381e1026e0b7a059cd99000e0bfc0f08257000e059c0598291040e0b7c12a8dd7062502ce16480b3092e0752059c1e104ae001c10382df05921274235846902ce0bec3108df90d4202cc1898dfd1c9603247cd8eb11dd63222059cf15205e109c05942c9800e0bfc12b82c9000e0bfc0b3825703c2001c59a87950c42135c103854a85930f2415ac4d713aa1362159c57f1d6d09be31080c1040e3ada12bc167026f095c7ba813720aa312a12bc00702ce0bec16b86a104ae2d7c1894257800e0b5c0b3808106263c5421383ac8473403c1118e590c9207120b3c1e102cd049608b8125197508d626a873309b1084e1b38a4683d716041d9856683c30bb4003417f977e05fc60e818b196505fe0c0817f17f107563f984d6835b18fc52c41759e1e31b20b5c46d02d6188417f82dd06ea135a0b5c6991699059e815800682bf1244249890480ab01543208643126d048e574816b16cd046e0108019003e08243e140b58afe1132031c691167d00ae00885fd1ac900462fd85f91ac100261c4846d1589001e00480070056003400880631bae007c6158b5916c604c406d82c907ba187c1464011800e004400481230056133408d80b500c602ac0ab4123800e004405a80090c3e018c0ab830908d6080c8478e7e823701c403982c882072af460f40cf827a338c05bcca3030a303a008c0b5000e0c2c0ab802b056a0acc065888f073a008400c8011207614441b08d96816b00ac0048007016a132c30f83030afe02142c89091192902d601587e10036002423b80070c3e018c05a83090b06080c3cb8acb043502d615982b518460302031c30b000d00ae0048063099a001c181902f005630ac0988b5918a60b22015c00700c60c0c8179025001200ac63540b396b2316a031c007061e018c00380090c3e02cc6eb83dd16b2009c00d801f016a04c48178bb9059201cc64440b5856618442bb87cf09b102ce0318c6b000d018e0038c2b001200ae236830f1915001e00480070056018c26680b71db9023e0598e070161018e003857f0b22001c1898637060a15fc181802b00121334265836900c611ac234808f01570e74786406386d2187c5a78be100c5023e30f808f155a02ac0358b591e4902ae69e80ab07f60da41a090590ace411405a8521035a142c2a040b586d2416469e80ab06820fec781854106262c0428540ab904a2a043458b470ace07b408d85730bfa13ac055870b007e02d4114811d03ee411205acdbd088625d2047cec516b23692031c61f169e07c47b28aa51826) (ReplayFast.packedGroup 6 0xce027885910a2111442481b3105a12b442582430c323bdc24d8853029a102c57580328367013c42c86431bba216a027c82d1092214407e804f10ae13c40d983d910a607d42ee85db1096090c39787e50c0e213c15185230512387c39341f590a22124416804f10ae13c40d983d910a6177407e85db095a11042bf872f109e0cd420a86eb1c3a417c2c841b381fa176c256884b0486186424d822b13e21aa422081b2809f126c4258849105a21442568585082e013c59d41b385120a8c3f2404f8b0a177407e85db048618640e38e610d521abc11586ed07ae36c40d9804f03a6145c19881f50c1a105220bc84901fa176c256884b09de168442a85071f820cc40e384170d62398220cca1d0c822882206c5b307fd102e0a08143105910261738141194d0fee2f082c11cd2182422887d087e708246084181830231ec5f3818f18b106061f98bef0302319a1f9c18903062f92052cfe3110e0294507424f839e0a8204dc24f1d62026c10e43eb8ada15a451843e180d6182a1efc40b081210321e5c07f1a010f0615a83088623175c18840f19fb603c2155c1ed0e920aaa1dac0950bfa3322093c127156a2c3a1d6c2d706250eae0a18da8816704fc0a088f88007000c059411b8006046a19dc00306750e9e001856e8567000c15940b5800602d211ac0030469095600182548107000c04141eb800607aa1d0c00308350e5e0018396872b000c339429b80060a6a1c8c0031ec10e3e00188808717000c6014383800637e21bec0031de10dd6001901284d7000c135410b8006042a1b6c0031f050d560018b0086a7000c5824231800608c21a5c0030d7108560018214868b000c25d433980061252105c003041502be00180ae8653000c37741d78006075a14ec00305390c960018fc28647000c74f43218006372218fc00320ad0c6e00187c285f3000c6dc42d980061c92164c00309810ad60018e7e8553000c37f429380063eda146c00306e909ee0018e4084df000c1da426d8006370a130c0031ea509360018eb48443000c1e041f380060a320f2c0031df107860018ed883bf000c76b41d580063bca0e6c0031dbd06f60018eca8373000c76d41af80063ada045c00301150686001871282f3000c20c41758006371a0b8c0030e5105ae00185668263000c2de412b80060f6c3108763029e04ac1264127954e2b8206bc2a501ad04860de850a8207000c189828d061103c6011802907061caa03dc07b1ff103be1758e448027169400940e98712030c08140e390fe0b9443040e184062c5c74040db848a0a82015c13d027e282a008c011005635b203bc077126d034635082ed040e06bc18940ab850203f421e8cbe814b04fc431409d800604c4708829a812f31347e64095812a3f640c48187180102566228d3680ff31e40c18187194501f61758a6e80f71edc24040779222246446888e70dbe24ba035c00301c5018e1e48c5c80a30384093404f8a723fc2022c2ed205500ce2ed85a6802b12a425a40138bae27e2005c4890149000e520807d000601ac7cd4003808a004c27a800b0096013416c8003161242546cc881b09261db2001c00b002613cc27a803300061dac3b785250ed9000e005804b00260b6400180450b6231b43558407002a00cc0288b1b070e0124027809d009a05c40d0813700c5014602c804d0096006400184f5012a027c248838b151a2a54287876c8067002c024804f00260b64026804b00062b745ad811500660e1c58d86908067002c00985b1008a31b43558407002a027424f82d900b20064001809f153e01fc1c5875c802b004c16c804d17420124027804b007a0114001803315ae2c945aa8b69022a079418a850f15621942005c04500060c7c03b8325019601f41b38387002613d427b80d100f62c441aa80510266068c03a840700160f247c88b03062a0c8436586d3067242540f98ac2801701f40228003063e01dc1b3832501960144099807503ba004c0688f0b15be2d3c0d1807b16220d541c3800b006613cc27a84f704323cbc19186cf0d9a14ac00a88a70ed20f2422d8f91161a2c0c84a8423062a1e0c02782c90d8d0056001831f01a201ec5888051008a01dc19282191e5e004c03e81a31e162d3c00584f309ea13dc24483c91f220054524407b81a2000c03b8387001601f400984f509ee02ac18d81fb02d60f2455b8f911606136c5868423009e0b2434840159606011400985ab0b6e04dc578843f074e3cd400a4051808a014203bc045001601dc028801300060c7c2ae85b70b6213cc03d80d115120e2c04b848902ea05e457e813704ea11e47978a3081a313a4005407f802605c40b78a91026e2a6a03bc00b00ee13a4588407b808a088203bc01300fa011402881a3001601ac792862f1b1603b2021cd9901d9002e03e80450026000c019831f161201ec028813300162da41aa8043070e0c941b381a301963c2c203807515da077403b8ad7008204546d5829280ef101c02280030846077c00a8b6516aa01fc36a83a71565010e022807d00a204cc0058b6916120d9c0688045000601f4028813300162da41aa8b0900f600cc59780ef00ee2ca459c812101b607cc59280430e9d036e022805109e613e427b81c501e609d40dd40d180f60114001831f0196030478680c300ea2bb41d18ab303ba036c0df81811d4a)) (q (ReplayFast.packedGroup 6 0x15120bfc019039505ae00c81ba828b006468640ff8032144207dc0190fa1036e00c8798819f00643e3407580320c6a036c01906f5017e00c87a680bb00643cf405b8032051202cc0190db5013600c878a8097006403a404980321722023c1a30a5100761b883d68033016c02c81a50031006e0eb8278803301b4024801b003200740a485150552095a00ec04b07921fdc25a801d0926012402d805900360064023805d00be052428a878f06f2067c258820b0f52028c614846d184d0126026850d096a0124025805b00b2017402f806d0f1e067c07d84d10f9501b631f801c809b00740258623063a012c00e804d0cde24aa024c2fb0096007402d805900ba017c024863f0f1d012603680cf008e01242df81370969033e25a8049008e033c09e828100b6006c2f880db01ee298c15b8a8302fe13fc155819d0176301a067c04b003a1f343f3863d1cf61f7a036c04b003a01b407f80cf0fbe18f43f340cf896a011c02482e7019d03fe025801d00b6016402e805f09e61e3a036c4bb0096007425a805b00b2006c023804900ba017c06d80f70712320c268806d0b7e13943c787870efe1de407f84af0eed01b625a805b003603dc1c4805f00b201742688c830096007424f84d709b2196c3e682e700da1e3c3c38779171a1dda036c4b5008e0124036404b860612d4024805b00b205ac0d2906f003a006c00c8047060a0bfc0a484ff03de0b9c09e804b033e01b46038c9b061608a422e817e8097012c023804901f632740c28c0883df12d400d80190292016c02c81a5084e067c07d416b83de05ac25a805b00b2069404141ef860615fc00e84b5060a0bfc3bb877b0efe38cc10082431cba1e120b5c05b00b206947d4801d008e01240b585bf0c861e220b5c01b00320bfc0a440fb8096011c02484e0807b15fc0b5401d897e1a6425f82fb0f92011c17e87a505fe20ac2ea804519061fd459a86a10e96016c02c804b007a01243c680a3098e1c843a18e1d003a206c2458615059a08b45fa833303de03ec79681a51831007600d8019098215f400e829302960bc225fcd990fc612d425f813d0f1912fe26884f91b321e94026866f103615d43f184f7105617443c6882b0f4a1f8c25a830901b61eec1718701098a12fc24f88010b9e202227cc4d1096a36643f187a50f1a04f418e84f7a0de15fc181881b0b221f24291880e89eb020c2df44f38c7a1e22272c047009216fc3c044e1995e30640c58cdc89a3080c2c187bc81b7178c06d44c1809a012c297851c89171e9440d81c90f910eae24583aa81b7012c02480da884f06543e081c90f350ac62c1842681b70ac406d44b5896a36643b844b5896a18fc3ba44bb809a012c2be8fa2896b41bc3b6805b00b2006c00c804700920c0c3aa8305010a15d40e482ff0e9a1d640a48201048606942df84b50ec21a9c26787651aae1d7a25ac04b009203f41178e8f193907de0728b57029106266108189030e2ff2083c3db206e04b47488df503ee041c3ec855703c112a62978fe0894708f40984327864e390a24dc57f0591081672f86e11b0a1cd20d5c2051d02160c75590350356086a24cc64305dd0d1e1a38ec10c0d109e3cb82b515920ec41b4871a85df109c4d6862f084e26b424c82ef029a269c4cb88d710ce04f421389ad033e129c00384791b45109e24d89a70c4617342bf830311ae26347109001134612b4177899701fa176c1218201094604ec7e5899f0af6028c1d7822f0d0626ac0e38331084d128e17789970402090c0cc873501461afc4cf8a4d0e5e39e42f289aa8937188c17789970936268c24385cd078a267c182830311ae0dcc49d898d02863284707449b8c4617346f688d709360bbc4cb8e1b059f050c1ec8243002e189c167449b897a12e44cf83c5134512566978c43030a334a23ec39103c111e61868cec864f0c9c1f9446b80d61d8a234c0c51ef506062df834b03010f2e6768d0102d205b46338baf0696077c2df40e98796338c680834b01d107860f084291ca103a60c480e888c30d4c5ac445b9d0619d4734815104d5114624f812b102111362c08f0c88930ef405742b98bc60f3415c414181fa05020e8ca090945050611f86f28017050400581d10b3a169437c851f0aa2152436244439baa40d221fc877117a228c44c86df116910ae2ac846b1b19109e2f28520802f176c00b41e183c22852211cec51b02369220fc73702150ca61ed8328883737745b844178af61022205c5830c3e164415a82f906fe0c0480e43218bc20c82204c6191bc10f5e4448d9917fe28b447f819f07ae289c24e813f082e27ac0a68409061a33aa1ebc8ff081636645168889133a0ba40cf83d7145e0bfc4f58643145617741828fa90e5e258c24f900314450f5e6cc83d688173664516840b11fe22246cc8bff145a0c0c4e282ff13d60b9c7238e230e761cf47748a28882f366451682ff081510562438644881718fc51743d78c7e28b2115c5e103c907d61828084836708042eb81c9200d0216019885d0c7e366442d404f9b5e2c4c7724033860620b4019884b1092090c3a8900910a6013c42c8d9910b6394c172884707f60334384404f9b3206ca019c82d1092214407e804f10b200cc72880850367190c42d408590b2212442885db1096090c24d8cc105ee37744268847010a214c3d582a51599) (q (ReplayFast.packedGroup 6 0x19631f891a80c70cac6cb850880af02e45c3402b80560192023c5db051501062f38c910bce1874267804106a623da020c6430043366447c401f95de186c310861f000a188430f861d0c7e0292000cff50001001656c80b2800311342348047000208cc69e4001808e010422686bb000a09c467d827519e207a4577834b018e0ee40008281046602b401081db1ea230fa000cca9077a34241dc8d05081e031c1d18bad19d602f408a801f0002341c1a8813305a6342a023c041089a1aec002827119f609d4678825919d62bbc1a58ca9022a33d41428057077a0ee46848b511a0a103c082842d0cf9007e5d68ceb017a0354654400580822eb467580bd089a2bbc1a58ca9008e007c6eb80f719f604cc6838063000a33d414280d500af2bbc0574005889a0104023801f1bae33ec03180f70266341c0378ceb15de0d2c65480050466023a002c021175a02f41d1805703a60a0400240d58746001600283b91a09018e0f68cf8808f3de40208ceb09c63422020c4590d760c2c22c86bb00c604dc02380410c15018e22c804117e1011e22c80410d762fc42d681370c6e178426c84d5078611fa020c459176e2a6435d844d07e209ac1fc83f306d6035408b844f00c609bc18a834d0082101c2108b51020219dc33d86930dae3dfc19b838707462fb2020c459089a1aec1fc844f153209ac031826f069a0c5409987d903ba0fc41f9836b0082011c2ee826517522c1c23d881084cb0e1c5d88a3880c70d9c212806304c909be699815517b5095e1df823104ae09ba22cc4690899113e696815517b10dae5cf815519790b4e1b582d2816702cc490444d83e211341868b87166e05845c8444d98ca2eb421cc0eb012605cc5c3830d03e106c60d88516884f03346fe83d4883703247ad440d857a0c4a205c42903c90fee097804a87e70e44733439b81960d841cd844d081a0c921d7c1291db90df60a28a8507fd0dee264812a80270ebc07e84c3066a004a035c3e30f6201ac21d435f8852178c7ac41e78c8615fc0718591060621d42ed835f03ce0dec2f2852f060a22bc042822d09de1cf410080fd0d2e120c14588a91e7a071c29086fb1f590dee1af81e7060621d412188b306f622a4205822d036602121bdc61309420f642438e630c5a1bd422f435f8b8e17141778ee9115d079e18188750e62367482381f481c7038c1af88a081c7079c4528d9911460dec17080e314de3e7c735437b90fe079c4528305010a08046cc88a30d0e227c2b485c5045a17741818871048615fc7298e17113a123c23083d683cf36640f3437386e612f40a186d10b4216542cd85a30a9d0d7e3218d9911450cfe52d864314b90a2625c8466807710e42dd803a80bf3ea402f84cd067e283202fc3050bba0a244f9833f141a017c5ac428980660d7c144830313810d7e7d485dd0c3a0d4e26581f2851317747d4861d11f2281407e85db13f6134c72f81b50dc6182452683dd0546128c144433f9f52185c3438a130bba187418188f913820cfc4fd83c5079228144f983d91b061bd471286570d6626642208e6a867f11641d181f285ef0f3c07d41ef8e0a1c720dac5230a661f5c0ca408d811a2d62019c1b503de00cc4a98085118206d419f895f088a0c0c4a08cc11bba106c34a895483df190c4ae4033867e257c0f7895d036a17c401985e719220bdc0034033867e00cc4af433f8c8206d20f7c643036b256c6cc895d036a18fc4af41b586a625441e281b4828f0f6c0a341b5867e25541a9895112a6177446081b50792181c4a784411b061bd471286b3060625020dac68712ae0cfc4aa895307b20d4c4a886170a4614cc0ca85d70792253c6c186f5036a24e432b8941079e07ba0dac33f12aa360c37b86a50d0e255c250835f1b3225742e28dbb1f720b840da888c86bf0cfc4aa8d830dea1a1c4ab84ef118212842ee823d048a1eac242894086a70e8c19f85dd0c3a3ea40f9c4d307b6112c033876303e6197c035843b1cd20d7a19fc14f1f5213344a888c11736254c2ee861d0606250407e81a1083e0fbc59d8195068e0cd465c84e9032a0d1c19a8cd5197211b47d8862a829f1774187866b1db9051e1c8814e80b7051c02d415d82ba34aa199cb4b105203ac0c0432782ee201a126c24d0fc102a62c680a880b30c9c0e58058864f161c4de431d89d6025218dc3690b210ae62f7837c852736644494107867e041a12bc55b018e022a116cd991086026431f884483ef178415c80668133095c11684cf1072133441d849f1b32210c04c81f7106a36ec32185c5052621020fbc3c9045902666cc884305c2026441782e503ed02661168099079220d204ccd991086026432188410bba19a204cc257045a133441d84cf10723664421849f15b61bdc70e83031062148c3218841060a0b040428099059a2cec41f405f8afe017c1a942b987b61d8c04e866c85271a1c41e422d9b32210c11682570c3a177414983db0ec6019c035809d12150a4e3e2852310720a4c41f88370afe177412b84d30fae20d417f846085271774590866f167614cc32f80671ebe00a418285fe84af3ea46cc8af6845b190c42041f785fe20ca00cc01903ed082e00c832683df006415c41d780320fea0e5c01907e5026e00c809a81e30064078407b803201ea0ddc019089d069600c8c22833b006455741858032) (ReplayFast.packedGroup 6 0x2c42c0808a808f011c18680410e1a024c04cc2fb1f4a005c73d8e85064602e412883cf09b203c40e5809a81270adc38682fb0bc6005c6cc814d1cf6115405c860901260f4c24e409382a2024c0d280ec8127178c05e844b039a13544088b51105208b202fc05f01762f2a02fcc33017e2dd2023ce7b056e3e7c189404182a20b04023805f0bc6010202fc2c1008e0c4c00b822506123ecc0774047844a0bac02387170051011e73682eb002e0894299830900730b040a885e3048a00e420f824e8083091400d8e688073178c22d4029802e0c2200ec243040215d40e482cd101e1bcc388818b2091005e0a783030bba32441828151020a010400b84cd201200a401c83d7008e00744a1896901fa0cd420f83471972067c042401d81fe010402380a3003a08040828303002e402401c83d700521774648849f0d0e366402f89cb139217142b480931c2e08f40d04093860600e40828d99190a21b202fd047036603f43618e23147628dc342873b0e7a13a40cb4047820a0c0c1828017201200e41eb8029003a177464884cd008225844e180ff0366289201cc03901fe00a400e8303060a005c80485dd192213340208105093e15fc0a88d990b221c2405a8c130a4609b40868047040203dc36086c31c3a192c43780090922067c1858ef509d9011e4b6896f128a021407e848f001204f4598819f16ba326a01cc0ff007200a61818305002e40242ee8c91099a04142bf85331fe22cec1ad834107aa00a43d640398082007401c856b09de011c1b78305002e40242ee8c91093e15fc6cc805f12ee261458f831080bf010400e80390ad613bc023836f0c32005c2bf86870bba1714247862d0e721cc434e8d9d071a024c02f8fe903fe08742c8870916c2068202fc01d00820c0c18289491cde021201cc01d06060c1400b9009008215fc3438d9901fe00e42b685911592148c2478543008e25cc3eb897e808f0dbc30c82011cbe15ec5a0403993be26048289046803b0bfc00b90090bba3244266857f0d0e00e400e89ff13ee06d42c8401d807203fc00e403985fe0c140198303002e40242ee8c91099a010408289b313d20f5c3e2853301320654387871103920cd4373864d1cf9007617f8d9900be0c140198303002e40242ee8c91099a010408281510342107c11e83ef1676065400e8b270f66181c7d88f0d0616123c39e8ccf0e7211b41fb86e50712397c43e401d8a46205404c86f30e1e03f43738e5f13e9005e08282ff002e03fc00e803913da1a1c17f8a07060626e46cc805f060a00cc5938099091e191a01cc0ff05fe366400b805f0bba324424f83030d0e011c01c89bb03b617146dd89b6807303fc17f8d99002e017c023801d060a00cc384803920961ce470e8b270133148c2999068808f041400b80ff05fe366402f868713de15a42e2830313660c14019857f0b222b24291887b032a123436c82cc803b0c2c00e40398bba324424f8687132a076c2e38dbb13fd005e07f8016803b0b1c2bf8038802f005c6cc810501d9005e17f8d99002e011c00e81db14c100760238017008204142ee8c91093e0bfc0a180991afe1b0c37c846303b6007204cc2ff060a36640ed8976808f010408285dd1922127c18183050132050c0238da720b639544a14099802e041418182ff0d0e0c141f581db139e297c4b882430b8a396a023c56d06e20eaa00bcd99060a1a1c18185dd1922127c08280410132011c2d28243022a005c396894c822b011c12185991b320c1434383030bba324424f8105008202642b6862d1b761cc44a38d9d0d1a21ca023c041020a1774648849f06060bfc343830502a2111c00b83eb008e25e42e28e1703fe07ac0f94047888e08045518e170d7e171424289d6802f0c0c1828d9912f6276c07e85dd1922127c6cc8201208e06cc02386bf038e104c59d801714e1026604c89cb12d6389c51a40998132250c80589c6813302644b389650b8a005a04cc0fd040206cc59980470cc228ca020c1050bba324424f830305fe1a1c1828d9901fe045408b815f0082090c0ed81ad0132241446181671201076e2ee8c9102a2133c0f941ad922e246446381678b8a380204ccd990d0e0bfc2ee8c91093e041407f811702be01041828303022a02644688921208e0f64374881281333664182868705fe17746488303020a03fc08a849f022e057c020824302ce171448e88650131059e2b68e171b760804464404191d623e4478804111e6198c477415f9b320c1434382ff0bba32441818115099a40240d0823d07de2cec0af803311d6065447688ef03de1a220afc61902be059c48188c3120223f42ec81c90402411c2b483a482cf18642b681670b26171449288cb0e8e24320b3c56d0a8e385c3708201119a231438e88c682bf24a448288d112221e742b5836f082d045e0828d9902be08b208ac49f0bba239c45f88df11ba238c100848f0b8a15b439e8e170e62169411e86311026068447040ff822a15fc17083130073164401c80cb01fd04562ee82c70cd504162ee857f0b2214fc29e81a507a60406024866a81ef384c70a82d1048204f442f406b8c3e01aa01dc5ef007502d630e80b480730b0401c40d59c5a0dd2031c07300c5016e096835e809b013402d400b894a002a05ec133072902e62298455009502ce19f8641035902b620c863f02cd)))) (q (q (ReplayFast.packedGroup 6 0x366405942759b32299203bcd9900ed09ce6cc843e84e3366445c426f9b324272136cd99186101566cc805484d736644c842659b322622131cd991335095e6cc85cc84a336642e5424f9b321fca126cd99142d091e6cc8fdc848b36643d742419b3224f211ecd99123108ce6cc8a4484573664488421b9b322682108cd9911a1083e6cc88e683ff366452c41fb9b32299a0fccd99126507ce6cc899883df366445541e99b3221da0f3cd99110907766cc88b483b7366444c41d39b3224820e5cd99141907066cc8936837f366449741b59b3229ea0d9cd9913cd06b66cc8986834b366453f41a39b32262a0cbcd99144106566cc8a7c830f366452e41859b3228fa0becd99131d05ee6cc88d882f336644d2416f9b3226a20b6cd99120905a66cc892882c73664458411f9b32127208cc157049a2b12089c119199a044c64341198232047a08bc2f51d1a045c2ad82f504e64204148821e822f0bd40df8e8d02c604bc08b859082c70abc840402b9b320294002863d0055057e6cc8fc882b305645708163151505660ac816f150d0286050862b0fa5007e716801e81f30bac0264001800203e2027c497009d05762c181af1d01054e2c180fb0b21053e6cc84b3095a29aa057c4ef0b81027e12b80ae80fb046c14683cf013d00762648ea6803700740a781430afe006c32182cb02a6124c0ae88e50d1a04f43608e231c3a1cec39e807d202216444f1852302be419c4ec415fa002059c4e98727139905760a98493003a053c0a1857f0c86411c3608e231c3a1cec39e815d124e40442c88e731259057600e81530926411c711873b0e7a1b0c33f8243029e050c32182010596188c729819f027a1a040bd817d02ba057c0b38a51148640440d98a5482cf1cbc26685e50175057e0a68a4b0fe610e20aec3c52012292a0a9c01d029e050c00d8643059621d40f3822d0486402472988a8803b053c0a1857f0036190c11282cb0c460b841738629165a21d43e286590a4608b400e88b302a617947a888a90e5e0cc48008897114215ec05185db01fa1a0a0a9c2cb022a0dcc07183c5112d053e00b8142829740bc5294143a132006e18181430c8618fc10082250c46006c02a8a730d36121c4ac8b3282870c0c0a186430c7e0894311801b00aa052c0a9815d147a09a46ba85c5029d05763118303044a18fc0a1801b00aa052c14e85cb095a190c45d86430c7e0b9c0cf83c92006296a0a9c569029f3ba453c414b8c8618fc10086230b9a0b9435a856d147a0f2452d881904d1050e31f8643092600cc18188ba827313c483e41339b3222f2090c143096d045625c85db0c260b3c3128114822f0da4066804a822b090c1ec854d05120f6480b4105835e0302028c2951d1a014207fc41d057103de15b8dfa81db098c09840bf819a06f41bf8f2481770c141e28fcb01e22dbc832858a817311e4680407d8c8618fc4ee801713c101e60b48096809b0bf46d182ff017201f4026824705f6014405d80bf04f20c3c55c82f116de3e842368078817f3ecc12380bb1bfe02e417f804d1572223c02240bb9b460bfc05c804d01760f3c1e483cd017e02f47d98e44817b0afc15e804a81770bf469e80b905fe135417d80511b4601f412380bd05be02ec066830f1c62391413b836903f60fea05ec0b905fe368c02680bd01da0afc18781a5017d03b67228fb3075902f6725840c81730bfc03e80bd019a031c1e782f305fa03b4134898901720152076c08304d102f605e80ed1dba1032076c0bd048e081c16f82fb0ea60134025836106b60f3421b84d708da38aa05ec2bf01ea03ba03ec0bd05863914097807c817b0b0405e40bf893a2ae205ec0bd019a01f205ec04d01f6183a04ec52d06ae0d446ae404d848e01346c78367048e013413c813904fa07e402580cb019a1f64310845702f2102c1948da300f309a440b8054809b0d9c1238621026602741fb80bd0096069406680cb079e068c1fc80f302f20e8419483391df602fc16f83e91b460bf41b180791b3601340908f27206501e60e880ed17be35bc69c816d00f102fe2b28211041e061205ecfb3081902767d9807c80e70324192406d8bc2019c115844b06ca0274293406385fa074a012c0bd205603241038621004a0bc416f85af072e02fc04f802300c601cc7da81c1065e149a031d02b017e02f4103802505be16bc1788621072e01b434c8ed11f6a032404f80230b76071407b806306f903de7a48526817f02f4103802505be16bc1788621072e16ec1cf902a804b392c815820704360c3c80a80bd083603bc05f802501ce0cb40e240bfa056032404083ed029502f67bb902a80f335446af8bdf00f22dbc62340979f9a293c5f18187012d02ee2df8054807b187401e40b9833e413c05940b5824e0f2c0c0815302b902c609b865281373ecc61583ac80af0c3402b40999f3e1012027c3dd0c3e1044027409385fa01040424047808e36644344047808e18fc43540479b3221a400b8498807314847d6851a80670c0400dc047159200e40498ac9003618fc17d803305ca2b2401c8fa5002e234c4c185690e1a02142498e0b0e6218c46ce8415013225f2049c0171b3224f431f893e807339b401c401b82a20adc2f18d99012624f4743824505ea006a049cd99002e262c17d8033130a234425983810e7e36147a780848117) (q (ReplayFast.packedGroup 6 0x67c30f80d10b7e077c40e84df031a33a45ac86dd17d9034624f80d101fb086483183850f21034624f800b033e187c068870b031e043c67483dd08f9034624f807f8f7e418a032c041001601fc1568f3303be0e2202ac00b033e338c24f90630aca0d1410f4041802a010403280458082005413840418082064c071800b078a0c14042812103de355c0ed404181c6402400ec01504d1006e30f80be802b038c2f081008017002c0da803300a9002e00581b3002e002e005801500aa0104474801d159224c427888db0c2608b400d82e9092623ec35082fd05da0aa4022843311a603f479d81c9142230bc6a38227092e241c2b68def1ee10076020800b003a0bb447d801b8016005402a801b02a2234c2c18c6f056a0a443df8442803b01540058041003a23ec103862111d20bf456481d911a624c40e481b7004a0c4c02280cb01a201241b0850481a3188410381b7008a00540058923090e11446a88fa101a106de0f584d6803b002c00a801b02a2234c637903d056a1efc6ea801c8083002c0da805500820544469858305ea3a0410a903c817f080c17c80bf0f2d06d600b81b385fe005432188f700360c144674015801600520ccc7d5140206da0cac61d056505ee1f2828a82db066c18e41699b0217841d48606828709940a180ac81df3a2c077830882bf038c17d810c801718cc02a863f001505561c480e282732c3c57981551539035e4a5801b137d00ae0158af2819f005c26c40bb861a0b7a057c465100902a60da8641032901de06680ce8073367c4124015802a0702010c6210c3e0544716802b15cd00762b29026801700742258ac9037e0544019800b002a08f4010816d0792057403b4021802a070425583810e7e37ac3a186e51b061c740e980fd06fe0aa41e0400b8072096400e80150382112c11e85d309560bb411680210016327c0e982110406187c1c5829105f231bc2c18bed1fc900e60bd81b3003b197c01c8c0b041e183c160817b047e00540e082a3037e08b4054823d09560e043a08a4d1016057c00e8071021a02bc1e684d8815f0d6c17e830b00420b8c1ef40a980ce00e629e801d803a39ec107401d802a070432f81bf0ae20a0400e860f0a461d8c11e803907021d0c70e87270a260b3407e815f049a090c116888b03a6080c1c54039847a005425581c0803b0a0400a81c10cbe06fc15182c1058e01240bd823f0072148c7328211015200743a08a4d0575007616380150382197c0df85710ba218d424f8151063e091400e875a8153148c00a81c10cbe06fc2b8823d015214c417b8288815300540e085710e863874393851301fa071c054403980ce08f4024865f037e00540e083d3079e12ac0b689af01f900561818015060a084200ac0bb047a083c17f8021048600e40e9801509a6005c0fc80d702d202bc1e4816c81af40441128015007202ec269823d03a606fc0af857507921e840b685231b060a0c28940bb8072074c17f8021002a133c07e8303041e0c141088201045a30e416a40159f5207e417f80210072074c2cb8e3d06060c1411e81bf041e084400a824301fa0f240b681390bea17dc732403985fe02ec6c084cb047a133407e857f16b204ec24b82c900420c0c182820f042608446ef86370d82387434481bf1e7a00e205dc22d0332035c2bf9001047a005c0fc8083088a38f407881bf01760d241ac80fc81af035c2f28edd182602ee26680ba81af005c0b6872f01ad06662bf90010332005c7d74199833232440ddc017010506662ee85e5010602ec0b680d781fa035c0cc816881af15fc0fc8303060a083c10890110b2206fc29180d71dd205ea0ccc56b09de07e41b783870332008402a8303060a083c108857b0c9e102438182e1207614043e2419985fe015207ec22b01fa18fc48940fd8456190c00b890e816f26d462a80b681c703f4071416396fe3e1c08ac11519d6309c0c78d38822b2e145cb40fd833203f408a88bb0c8604ca08ac0fd033204cc0c9822d02c622b408a803304ed058e07e819902c600cc43c4163850203f40b181bb061106660cc80fd032608b413b82690c7e0a5c0b1802903de06ee10185830f2e0e3c16c901c833303f40cc415d8406057208bc1170b850666019826882c7177c08040fd845a064c090830303d2090c18280850402058c0f7824701fa1c7a0b1c193010a08040f48243045a18640b381db098615ec0518013045e06640ee81c7027612a45ac81630f260a4a090c1f50036064a080c151032600cc08080290b0604840718e6d0375048609081e7008d048663780170266054412c822d024207bc0d0879719020a42014c033005106ee033853d0a7e14cc15a829107620c6428c8049037640d422487188203064c00d80850b0616440c9801b010a160c019853d0a660ec408080fa83cf39a40d9cf9f0e11064e0d988830326005c44341b38c86079a0c9c63f03cd03f636186850df21afc71286b31e3e139c07e84ad032505fe0fd81b312ea18fc0bf41b383f6006c50182ff04a105fe1828a6880bb092c124805d062e05fa0d6c1b3036a07e40d6801303fd0a56256819f01550a462c18203074e1ffa009c1c90aea004a146caf307950a2e19e89d0841b0e7c08f418983121252048c20d01210a266cc87b484d3366413440ad9b3202b2002cd99000909de6cc89148167) (ReplayFast.packedGroup 6 0x50c140801706fe0f241e380770f464054089805f005e069400885170076053c62b402f896619046ac82ab1ac5005e0a180ad04ca005c05984b3200500b66fe814d02ce03346c083d48057010401080290002053400582ef04ae190c181816702fa09040f98681043500860048001029a38b405f4017802e068a00dc46d1f3e30d200bc187103e065a004c0170002053402080210036002461583128037006c0008e2d029a008423b8475002e0db431c8e2d056a040a00dc0010fc203940698021002e01041898f990b22006c00340218002005c1898f871c5a002c010809f100d0086020800b033e000400b83131f0e30ac716809f012e05dc0b981631f422e6200dc14d1c5a0a6c30084710231005e000801701be03542bf85831c5a053418483dd0721005e1858001002e04445d98a6c802f0004716809f0016005c664802d0bf617cc2f8814d003601040158f010e4611cc15a8097005e120c2208825004207b411d86a31c0a0b8409d819f0c82190c547874f00620a9c12d8035060602b4132868d1b020fd436086c3030a062470e864b040a0d346a684ed016602a4083814e806b0c242cb8167084500c60058281054a1374184859702f100b60008e2d029a006c00b809f0082002c0158f010e4611cc15a8825004233241558281033e13741848fa90b2e05fa015c01b000238b404f88250042002c00b8cc9171605340208095076a0aac140819f09be2fc465f8473050a0ad42178d16802f0004716814d08ee0ad423a846d0042006c04f88251fb6010400b800301aa0d542c8831b04aa03940188a6d17a2048c0f6803f0e9e00ac02981b9026d00ae2fe834f0556037414083b70682401418440178c72005a010c0011c5a027c0058a57003600047ed8b8b029a38b4020800b08da11dc01c837717920ad45d98f0101b20954043812500e201bc06a8075043a1bf42be81cf038a00b41a18ad309f6013c71d8f4903c62dac2fd809c80370004716814d042e1f8407382190036000c31c80410522005a00dc1051f42414a00bc3090066001a000c01b002e01540008041001600840158217006a010c0618114806b0084005819507923aac0e88127066500861ce811e802f000424f8035042e010409b8005802e054411a83a70b1e019a000c001000a0084020801b000207c402a8b93023e0e641e481d10c3a324418181e11949008600d802100ae127c020800100aa07c404f861d049e0742010c01b0002002c2df8005893e0082000c04100363ccc0058005000200dc26d8056806f010400d8f330016001400081590d7616fc020813703ee005c59140059e66006c0028041001600dc02d801b00ae127c02a824e80b7006c02d8057011e127c02a830503a1016e00d80411e6600140058037816e16fc24f813700ca005c0454021806a010409b85f10036015c412806500161a2c02d8a63061600dc5418b470e1601fc0308021002e04da030c81d03160ecc1dd83b706aa028466d825f0faa066411b86b7034e06a41128061023a38a41ae407f806a0104019813680b7010400d81f1006a04dc032809900fe0a3c02d82608133047c23580cf099a022e01982b1061101fe020801b03e200d40328137073232941f0406580ae00d400d8041001616a42d9861f02b2049c00f813713ca047c225843108763ccc62740578036010404f861d0c3e04e41de84d6806b006c00280410016019457f8d2b006a0e247998449016d00d60058041003600140328d2b000e2bfc01a8057016d0196020819f0015015e18982b708d635f201ac1df1d560ef45a2402b80360014020800b0d76055c0b28f3303be02da00dc005061a006c005802b031e06441d78ca280570014186801b0056002c607818d075e2fea00dc01b0336001405c802b00360104002800b061a31040c58cd11e6604a47ba8bd68057006c0208057006a027c30e861f005500d601a801b013e158430e861f04ea0f240e84057818a3e6c00d8041061e00140a8860f03be03ec097830d02b6137c5eb40359f3e00d400280410b6616b41cb80990736015a01acedd025e0ffa00dc041000e006c01440218ec6136200dc30d00820c1400280210406006c0db400580820b8400280070066005c0a883091d02160c10183a6800b019401a82e11c9600147408203035640f47fa9039038a0c048088c7e800b002c020806504d612c401a826d1d3a028c60b8161000a2de406483ec80cb010400586dd000a01fc24484a7049e342201ac04105c2002c03280d10c3a005c3e28305079a0f3c041831303fa022c01a85be81a3010403282e1001609bc25980d1000e00cc1848313079e0b1c0a940d185c20104074800a80cb0104170800b04d6034413784c700ca03a602a80050519019602082e101a2135c30f808300ca15942ac83a71cb10346005857f002e0c0c3e283051a7a0c4c18d814b03fa00d427a407f80fe32640b7407f85d20b8c0e54005801604f409f800505d2264a032c0330781015630f8b590dba019407e861f001601fc0c080eb05c2010402a8b9280cb027c020800b016a0194258826a80cb002c05a82ad030603a202ac065001612c4256849f00821b748318791061a01542ac842b200205fc321823280ab002c25884b300aa04f44fe4065893e0104005819f0c3e019406880eb00fe0602068c49f0016))) (q (ReplayFast.packedGroup 6 0x7a00bc0030001001e00e8137002e001a00fc5630aca00ea00dc151001d005e026800e802b009c04b4011822e00b2007c00f002200641848583002a40ec74082150c3e007a00ac00f00220c2400c800107a60f4405e83131ef609e42da815c801f004c0418fb30002004c0418137061e003c13c85bb005d004e007801680230004157908106020032001c02900060c3c7cf877d040e02ea001cdfd1c96004416e830d061e0bf417f801301de009411c81450c16178426a84d90776000a008c01100271dcc82a4011861a3e3400d80248013004c02280130052002400782a905fa0bec5648085004209ca004c2070c42002417f81b68013004c0148fa90266081c310801905fa087c17d800900fa00440ed40138c7e004c09082ff002709a4009801501262b2445b80230a7614fc00c8bcf0d41008e00a8a1b006621e40e490331c62054400988ad0706002c44d87b900ce2292009c269004209a400a8093008e00cc43c88a50026148c29988b705fa002c0a080848027229400981a1114a00cc43c80150126008c3078f9f00320c4a011c033058e35f43018edd004601241b083cd194a033c615801c8047002c25683cf018e033c0b680ab0039004e00a800b006621e42d7825318fa181c16282c706ce012c17e8063079e021459d889b002622da010c3e30c3e07dc2f087630896125c035801506f601b200bc14d0039003e0058305002e18dc6c085e50bce0bfc2ee85e90b5e00040718167003a374421e8021001e0c2c6098f59076a05fc0d6829501ad003e00b85af0bba179417f80010c6e007401085e70afe0c4c15f80f1000236041ee80c11eb2008c13e8401001e1642011c00101e605aa010c30d061e3ecc13c40178c3a0f7400b81310d0e00a400080db0496082c01e4017802e0f7413d80db0042008c01588f50cba3d942408b5901c600d41fb8030806b09ec07184011f3e06ea015c02100560f74648846d1f3e0ff2015c3dd04f600ac06d80231922187426580e304aa020c0de8608805700841ee802b0805008e010861d07ba04c413d80ed04ce100c011802b88da3242011c30f0afe187432e833b02a9008630e83dd0262036c13d8021053200ac0118f6509020fd4071803501da0c3c5378082806b0f7424088f500631f94213808280470f7430e8131004209ec0118fdb0b1100ae26587b107ea3e3a011c61d07ba04c4010827b0afe18ec800802b00460cbc0718dfd0f66020a015c3dd0c3a04c4125827b0291008602e808d09350076020803700020074018803900420d2c0158043006a00fc00c8050807f047c00083db0eae079419c820d072601740488308806b00ac020811f007e00e40108037000200d4018801d0696077c5c9881103a20f6c3ab81e5086a01740448220808700e46484041807e00740188021006a0d2c015800b06660ffc72487670606204201fc037003a00c40108035069600ac5f880e318e6047a01cc021006200741a5802b1d7e047c1cc8ca4804300dc0008031003a04b40f08021053e042a01bc01905f600dc0189029040e0b7a01bc12b005100d61d78030803b00ac31085b3000200bc0058aab00161874310802b003a3aac0e8813915e6064c052863f048d0076005861d0c4200d4587819f003900d630e802b00161fc41e4801f823e010c00f402f9dba3e7c07a8401005e0ffa018c037006a000401580391dba3e7c07a8135006209e201dc2b5001900e618680378032002c01b85630b7e3fd410f40378016027c2df40358c42002c00c80350b7e077c815403580320092018c6f10a4e00be1cc811e8057418c1bf87bf005500b617d800080570de40058c131dba16fc016815f07c600ac646807b021100ae1bc8c1300163b742df802d02be187c1a583e703c200aa016c61f06960de46098edd0aca15641d38b9303e211bc016810d015e0c1c0ea8000805b0de430f8c13005a051c18f402d8aca156430f83a706f2304c76e834b071202c41bc8c130ab2187c6d28591039a3db4773842900f60782015c61f00160de46098edd0b7e0d2c2ac815f02d2323c134402985f603e40158019062640bc3108029093e40ac17f820700fa0fb40e8402b803200a424f8024805303e4014800b05f6188400c82ff05fa001c012902b03be02d43508eed005a00ac6148d1f1a2e08a4132402d9766317c56a402b801600ac03c880680571d4c62f8a1880530bfc1344027864e2dfa00cc2f50031008607f81e080330bb4000400d8002045c17a8fb30032003413f82790b6a08542bf830880333ecc00082f50cb2045c7258dfd043e088c2b18209038603343d18f9f017a00a40ce8279004e3f6c2d7830919221f142a0805907aa05ec5ac84d2802f0bfc00040118016021418480f90c7e011c15181e90baa1c8411f8741149a0a1c0e381c903ba2cec134400985da00941894001808200040a680091c9637f40108029000e004400b826302ce38f43e28f9f0a8203346d783d4802f0084020801104da00241878029000e000477f9055001618cc2598309002e09ac0518c3d17de0974015401780820024187830d004200a400380011dfe37f472590551fb60534716837f07920f1c03b838302361e843d19015036200640538ca505410046004830d00820c3c0108029000e000477f8dfd1c9641540cd8b8b029a002c016830904ca) (q (ReplayFast.packedGroup 3 0x12005c0070022001400583090002034c070400b8016020c003802080170014003814d00220c242c1800b0102032c0b8400b800e000400f8011000e0c24112800d00020964005830b14da00546648a57104a003c2f88236802b004400383090b0600147168230801b0044002875300d210f4003800103ae003a003c029000a0b5c02682dd05b638b400583ad0136027c10f80f7000e00540db83210469001e7d08005800a005c002800705e20032003c01b000a001c2c18019043e06bc039401b8c42006a002c01d0106001c00c8005043d007e537800e800f007c00385650ab605d4010c7090001007e2b2855b02ea) (ReplayFast.packedGroup 1 0x90002000c17f80068007000c000c001000a06ec009400580160006000800f0ee6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21601 : (runProg 6 (evenMask 217) (s21601,get4 s21601 0) p21601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h79 h86 h95 h96 h104 h106 h112 h120 h122
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s21601 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1038 53),Z5554,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6912,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3087⟩,⟨⟨(R u65 Z206 65),(R Z4821 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1341,Z5958,Z1341,Z1341⟩,⟨Z2347,(R Z7114 u88 88),Z2347,Z2347⟩,Z3462⟩,⟨⟨Z515,(R Z4996 u79 79),Z515,Z515⟩,⟨(R u96 (R u95 Z1584 95) 96),Z6318,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2582,Z7359,Z2582,Z2582⟩,Z3763⟩,⟨⟨Z707,Z5301,Z707,Z707⟩,⟨(R u117 Z1913 117),Z6734,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 (R u117 Z2835 117) 120),(R Z4080 u79 79)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5586,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨Z2221,Z6938,Z2221,Z2221⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z281,(R Z4873 u78 78),Z281,Z281⟩,⟨Z1391,Z6034,Z1391,Z1391⟩,⟨(R u48 Z2402 48),Z7177,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3546⟩,⟨⟨(R u4 Z563 4),(R Z5034 u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1734 u42 42),Z6412,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2665,(R Z7432 u88 88),Z2665,Z2665⟩,Z3833⟩,⟨⟨(R u48 Z771 48),Z5371,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1975 u118 118),Z6764,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z2926 57),Z4232⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4748 u78 78) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1242 57),Z5717,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z6998,Z2242,Z2242⟩,(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨(R u4 Z351 4),(R Z4923 u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1433 96),Z6156,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2418,Z7202,Z2418,Z2418⟩,Z3594⟩,⟨⟨Z609,Z5208,Z609,Z609⟩,⟨Z1813,Z6552,Z1813,Z1813⟩,⟨Z2716,(R Z7510 u88 88),Z2716,Z2716⟩,Z3883⟩,⟨⟨(R u86 Z903 86),Z5429,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2016,Z6790,Z2016,Z2016⟩,(R u57 Z2948 57),Z4316⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4790 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1305,Z5794,Z1305,Z1305⟩,⟨Z2318,Z7058,Z2318,Z2318⟩,Z3376⟩,⟨⟨(R u65 Z427 65),(R Z4958 u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,Z6236,Z1500,Z1500⟩,⟨(R u48 Z2461 48),Z7296,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3682⟩,⟨⟨Z660,Z5247,Z660,Z660⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6678,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2749 117),Z7692,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4016 u78 78)⟩,⟨⟨(R u4 Z976 4),Z5498,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6879,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z3028 121),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5561,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2194,Z6919,Z2194,Z2194⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u65 Z213 65),(R Z4840 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1364 u31 31),Z5970,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u48 Z2352 48),Z7133,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3470⟩,⟨⟨(R Z540 u79 79),(R Z5003 u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u95 (R Z1605 u79 79) 95),Z6334,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R Z2610 u122 122),Z7392,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3786⟩,⟨⟨Z714,Z5311,Z714,Z714⟩,⟨Z1929,Z6738,Z1929,Z1929⟩,(R u117 Z2845 117),(R Z4112 u79 79)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4730,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1135,Z5674,Z1135,Z1135⟩,⟨Z2225,Z6943,Z2225,Z2225⟩,(R u64 Z3173 64)⟩,⟨⟨Z317,(R Z4880 u78 78),Z317,Z317⟩,⟨Z1418,Z6042,Z1418,Z1418⟩,⟨(R u48 Z2406 48),Z7184,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3574⟩,⟨⟨(R u68 Z577 68),(R Z5045 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u106 Z1749 106),Z6442,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2674,Z7449,Z2674,Z2674⟩,Z3854⟩,⟨⟨(R u1 Z814 1),Z5395,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1998 u40 40),Z6769,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u121 Z2935 121),Z4252⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4769 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1270 121),Z5726,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2270 106),Z7037,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3335⟩,⟨⟨(R u68 Z371 68),(R Z4929 u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1444,Z6176,Z1444,Z1444⟩,⟨Z2438,Z7245,Z2438,Z2438⟩,Z3620⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5217,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1817,Z6610,Z1817,Z1817⟩,⟨(R u53 Z2728 53),(R Z7576 u88 88),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3890⟩,⟨⟨Z935,Z5448,Z935,Z935⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6818 u88 88),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u57 Z2955 57),Z4364⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4797 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1319,Z5815,Z1319,Z1319⟩,⟨Z2322,Z7066,Z2322,Z2322⟩,Z3386⟩,⟨⟨Z436,(R Z4965 u79 79),Z436,Z436⟩,⟨Z1519,Z6262,Z1519,Z1519⟩,⟨(R u64 (R u48 Z2470 48) 64),Z7302,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,Z3719⟩,⟨⟨Z664,Z5253,Z664,Z664⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6694,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2758 53),Z7751,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4027 u78 78)⟩,⟨⟨(R u4 Z984 4),Z5521,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 Z2126 121),Z6891,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3038 121),Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),Z5572,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2210,Z6924,Z2210,Z2210⟩,Z3105⟩,⟨⟨Z225,(R Z4846 u78 78),Z225,Z225⟩,⟨(R u95 Z1372 95),Z5990,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u48 Z2363 48),Z7150,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3493⟩,⟨⟨Z546,(R Z5010 u79 79),Z546,Z546⟩,⟨(R u96 Z1644 96),Z6342,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2634,Z7407,Z2634,Z2634⟩,Z3792⟩,⟨⟨Z723,Z5329,Z723,Z723⟩,⟨(R u104 Z1954 104),Z6744,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R Z4120 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4736 u78 78) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u95 Z1169 95),Z5681,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2233,Z6964,Z2233,Z2233⟩,(R (R (R Z3206 u118 118) u122 122) u128 128)⟩,⟨⟨(R Z332 u79 79),(R Z4892 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1424,Z6070,Z1424,Z1424⟩,⟨(R u48 Z2410 48),(R Z7190 u88 88),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3579⟩,⟨⟨(R u68 Z586 68),(R Z5050 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1765,(R Z6482 u88 88),Z1765,Z1765⟩,⟨Z2694,Z7469,Z2694,Z2694⟩,Z3873⟩,⟨⟨(R u65 Z849 65),Z5417,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z2004 104),Z6777,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u121 Z2939 121),Z4290⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4775 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1277 121),Z5740,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2278,Z7045,Z2278,Z2278⟩,Z3351⟩,⟨⟨(R u1 Z389 1),(R Z4935 u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u31 31),Z6202,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2448 u112 112),Z7254,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3641⟩,⟨⟨(R Z651 u79 79),Z5224,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1828 4),Z6622,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2735 53),Z7627,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z3984 u78 78)⟩,⟨⟨Z961,Z5476,Z961,Z961⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6835,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u57 Z3010 57),Z4380⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4804 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1326,Z5830,Z1326,Z1326⟩,⟨Z2328,Z7072,Z2328,Z2328⟩,Z3417⟩,⟨⟨(R Z466 u42 42),(R Z4971 u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u86 Z1531 86),Z6282,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7316,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3733⟩,⟨⟨Z668,Z5277,Z668,Z668⟩,⟨(R u53 Z1879 53),Z6716,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),Z7824,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4044 u78 78)⟩,⟨⟨(R u4 Z990 4),Z5527,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2166 106),Z6901,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3052,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4702,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1119 86),Z5579,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2216,Z6933,Z2216,Z2216⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z254 u22 22),(R Z4857 u78 78),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1377,Z6016,Z1377,Z1377⟩,⟨(R u106 Z2380 106),Z7168,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3538⟩,⟨⟨(R u4 Z555 4),(R Z5027 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1698 65),Z6386,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,(R Z7423 u88 88),Z2660,Z2660⟩,Z3806⟩,⟨⟨(R Z731 u31 31),Z5338,(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u104 Z1961 104),Z6749,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u57 Z2918 57),Z4198⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4742 u78 78) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5697,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2238,(R Z6980 u88 88),Z2238,Z2238⟩,(R u95 Z3257 95)⟩,⟨⟨(R u4 Z339 4),(R Z4901 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1429,Z6110,Z1429,Z1429⟩,⟨Z2414,Z7195,Z2414,Z2414⟩,Z3586⟩,⟨⟨(R u68 Z592 68),Z5194,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1789,Z6518,Z1789,Z1789⟩,⟨Z2701,Z7483,Z2701,Z2701⟩,Z3877⟩,⟨⟨(R Z890 u22 22),Z5423,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u104 Z2010 104),Z6783,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u121 Z2943 121),Z4306⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4781 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1288,Z5750,Z1288,Z1288⟩,⟨Z2295,Z7053,Z2295,Z2295⟩,Z3357⟩,⟨⟨(R u65 Z418 65),(R Z4950 u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1479,Z6222,Z1479,Z1479⟩,⟨(R (R Z2452 u79 79) u112 112),Z7287,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3647⟩,⟨⟨Z656,Z5230,Z656,Z656⟩,⟨(R u68 Z1848 68),Z6644,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),(R Z7649 u88 88),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3996 u78 78)⟩,⟨⟨Z968,Z5485,Z968,Z968⟩,⟨(R u57 Z2095 57),Z6859,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3014 57),Z4398⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4812 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1337 u122 122),Z5861,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2342,Z7078,Z2342,Z2342⟩,Z3425⟩,⟨⟨Z493,(R Z4977 u79 79),Z493,Z493⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z6302 u88 88),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7339 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3739⟩,⟨⟨Z672,Z5286,Z672,Z672⟩,⟨(R u117 Z1905 117),Z6728,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2821 53),(R Z4060 u79 79)⟩,⟨⟨(R u68 Z1010 68),Z5537,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2177 106),Z6906,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u64 Z3069 64),Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5556,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6913,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,Z3088⟩,⟨⟨(R u65 Z207 65),(R Z4823 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1344,Z5962,Z1344,Z1344⟩,⟨Z2348,Z7123,Z2348,Z2348⟩,Z3464⟩,⟨⟨Z517,(R Z4997 u79 79),Z517,Z517⟩,⟨(R u96 (R u95 Z1586 95) 96),Z6322,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2602,Z7373,Z2602,Z2602⟩,Z3775⟩,⟨⟨Z709,Z5302,Z709,Z709⟩,⟨(R u117 Z1914 117),Z6735,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 (R u117 Z2836 117) 120),(R Z4098 u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z5654,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2222,Z6939,Z2222,Z2222⟩,Z3158⟩,⟨⟨Z301,(R Z4874 u78 78),Z301,Z301⟩,⟨Z1394,Z6036,Z1394,Z1394⟩,⟨(R u48 Z2403 48),Z7178,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3547⟩,⟨⟨(R u4 Z564 4),(R Z5035 u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1738 u42 42),Z6418,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2666,Z7439,Z2666,Z2666⟩,Z3835⟩,⟨⟨(R Z779 u32 32),Z5387,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1977,Z6766,Z1977,Z1977⟩,(R u57 Z2927 57),Z4246⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4749 u78 78) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1248 57),Z5722,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u48 Z2247 48),Z7013,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨(R u68 Z361 68),(R Z4925 u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1436,Z6170,Z1436,Z1436⟩,⟨Z2419,(R Z7235 u88 88),Z2419,Z2419⟩,Z3595⟩,⟨⟨Z615,Z5210,Z615,Z615⟩,⟨Z1814,Z6556,Z1814,Z1814⟩,⟨(R u53 Z2722 53),Z7520,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3884⟩,⟨⟨(R u86 Z908 86),Z5443,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2018,Z6791,Z2018,Z2018⟩,(R u57 Z2950 57),Z4346⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4793 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1315,Z5795,Z1315,Z1315⟩,⟨Z2319,Z7063,Z2319,Z2319⟩,Z3378⟩,⟨⟨(R u65 Z428 65),(R Z4960 u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1506,(R Z6246 u88 88),Z1506,Z1506⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7297,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3683⟩,⟨⟨Z661,Z5249,Z661,Z661⟩,⟨(R u68 Z1859 68),Z6682,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),Z7694,(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4018 u78 78)⟩,⟨⟨(R u4 Z978 4),Z5500,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2121 121),Z6884,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3029 121),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4648,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1064 117),Z5563,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2196,(R Z6920 u88 88),Z2196,Z2196⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u65 Z214 65),(R Z4841 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1367 u31 31),Z5972,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2356,Z7134,Z2356,Z2356⟩,Z3472⟩,⟨⟨(R Z541 u79 79),(R Z5004 u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u95 Z1633 95) 96),Z6336,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7393,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3787⟩,⟨⟨Z716,Z5312,Z716,Z716⟩,⟨Z1942,Z6740,Z1942,Z1942⟩,(R u117 Z2846 117),(R Z4114 u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1139,Z5677,Z1139,Z1139⟩,⟨Z2226,Z6946,Z2226,Z2226⟩,(R u64 Z3174 64)⟩,⟨⟨Z323,(R Z4881 u78 78),Z323,Z323⟩,⟨(R Z1419 u32 32),Z6044,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u48 Z2407 48),Z7185,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3575⟩,⟨⟨(R u68 Z580 68),(R Z5046 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u106 Z1752 106),(R Z6450 u88 88),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2689 u56 56),Z7450,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3861⟩,⟨⟨(R u65 Z840 65),Z5409,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2001 u40 40),Z6774,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u121 Z2936 121),Z4254⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4770 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1271 121),Z5729,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2271 106),Z7038,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3337⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4931 u79 79),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1447,Z6184,Z1447,Z1447⟩,⟨Z2439,Z7250,Z2439,Z2439⟩,Z3632⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5219,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1818,Z6614,Z1818,Z1818⟩,⟨(R u53 Z2729 53),Z7586,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3966⟩,⟨⟨Z938,Z5452,Z938,Z938⟩,⟨(R u104 Z2060 104),(R Z6819 u88 88),(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z2999,Z4368⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4798 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1320,Z5816,Z1320,Z1320⟩,⟨Z2323,Z7069,Z2323,Z2323⟩,Z3388⟩,⟨⟨Z440,(R Z4967 u79 79),Z440,Z440⟩,⟨(R u96 Z1527 96),Z6273,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7303,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3721⟩,⟨⟨Z665,Z5256,Z665,Z665⟩,⟨(R u68 Z1864 68),Z6702,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z7760,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4028 u78 78)⟩,⟨⟨(R u4 Z986 4),Z5523,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2128 121),Z6894,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3039 121),Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1107 86),Z5575,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2212,Z6925,Z2212,Z2212⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z228,(R Z4847 u78 78),Z228,Z228⟩,⟨(R u95 Z1373 95),Z5998,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u48 Z2364 48),Z7154,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3498⟩,⟨⟨(R u4 Z548 4),(R Z5011 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z6354 u88 88),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2635,Z7418,Z2635,Z2635⟩,Z3799⟩,⟨⟨(R Z728 u31 31),Z5332,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z1955,Z6745,Z1955,Z1955⟩,(R u57 Z2914 57),Z4190⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4737 u78 78) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u95 Z1172 95),Z5682,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2234,(R Z6972 u88 88),Z2234,Z2234⟩,Z3211⟩,⟨⟨(R Z333 u79 79),(R Z4895 u78 78),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u96 Z1425 96),Z6086,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u48 Z2411 48),Z7191,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3581⟩,⟨⟨(R u68 Z587 68),(R Z5054 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1771,(R Z6484 u88 88),Z1771,Z1771⟩,⟨(R u120 Z2697 120),Z7470,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3874⟩,⟨⟨(R u65 Z851 65),Z5419,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z2005 104),Z6780,(R u104 Z2005 104),(R u104 Z2005 104)⟩,(R u121 Z2940 121),Z4292⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4776 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1279 121),Z5742,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2282 106),Z7046,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3352⟩,⟨⟨(R u1 Z392 1),(R Z4936 u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1472,Z6206,Z1472,Z1472⟩,⟨(R (R Z2449 u79 79) u112 112),Z7269,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3642⟩,⟨⟨Z653,Z5226,Z653,Z653⟩,⟨(R u4 Z1833 4),Z6634,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z7639 u88 88),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z3990 u78 78)⟩,⟨⟨Z964,Z5478,Z964,Z964⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6843,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u57 Z3011 57),Z4388⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4805 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1328,Z5836,Z1328,Z1328⟩,⟨Z2330,Z7074,Z2330,Z2330⟩,Z3418⟩,⟨⟨(R u106 Z476 106),(R Z4973 u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1533,Z6284,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7327,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3735⟩,⟨⟨Z669,Z5279,Z669,Z669⟩,⟨(R u53 Z1885 53),(R Z6719 u88 88),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z7843,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u68 Z999 68),Z5530,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2169 106),Z6902,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u64 Z3059 64),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4704,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5580,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2217,(R Z6934 u88 88),Z2217,Z2217⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u86 Z257 86),(R Z4858 u78 78),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u95 Z1379 95),Z6018,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u106 Z2391 106),Z7173,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3540⟩,⟨⟨(R u4 Z557 4),(R Z5028 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1700 65),(R Z6402 u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,(R Z7429 u88 88),Z2661,Z2661⟩,Z3808⟩,⟨⟨Z758,Z5339,Z758,Z758⟩,⟨(R u104 Z1963 104),(R Z6752 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z2920 57),Z4200⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4743 u78 78) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),Z5700,(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2239,Z6985,Z2239,Z2239⟩,(R Z3258 u128 128)⟩,⟨⟨(R u4 Z340 4),(R Z4902 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1430,(R Z6122 u88 88),Z1430,Z1430⟩,⟨Z2415,Z7197,Z2415,Z2415⟩,Z3589⟩,⟨⟨Z599,Z5205,Z599,Z599⟩,⟨Z1803,Z6524,Z1803,Z1803⟩,⟨(R u120 Z2703 120),Z7484,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3879⟩,⟨⟨(R u86 Z895 86),Z5425,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u104 Z2011 104),Z6786,(R u104 Z2011 104),(R u104 Z2011 104)⟩,(R u121 Z2944 121),Z4308⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4782 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1291,Z5751,Z1291,Z1291⟩,⟨Z2299,Z7055,Z2299,Z2299⟩,Z3359⟩,⟨⟨(R u65 Z421 65),(R Z4951 u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1485 95),Z6224,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z7293,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,Z3651⟩,⟨⟨Z657,Z5232,Z657,Z657⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6646,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2745 117),(R Z7660 u88 88),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4002 u78 78)⟩,⟨⟨Z969,Z5486,Z969,Z969⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6865,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z3015 57),Z4400⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4814 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1338 u122 122),Z5866,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2344,Z7079,Z2344,Z2344⟩,Z3427⟩,⟨⟨Z499,(R Z4978 u79 79),Z499,Z499⟩,⟨(R u96 (R u95 Z1580 95) 96),Z6306,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2560,Z7349,Z2560,Z2560⟩,Z3741⟩,⟨⟨Z675,Z5290,Z675,Z675⟩,⟨(R u117 Z1907 117),Z6731,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2822 53),(R Z4064 u79 79)⟩,⟨⟨(R u68 Z1012 68),Z5540,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2180 106),Z6907,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u64 Z3070 64),Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4626,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5557,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R (R u106 Z2188 106) u122 122),Z6914,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,Z3098⟩,⟨⟨(R u65 Z208 65),(R Z4824 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1349,Z5966,Z1349,Z1349⟩,⟨(R u48 Z2350 48),Z7124,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3465⟩,⟨⟨Z518,(R Z5000 u79 79),Z518,Z518⟩,⟨(R u96 (R u95 Z1588 95) 96),Z6330,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7379,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3780⟩,⟨⟨Z710,Z5305,Z710,Z710⟩,⟨(R u117 Z1917 117),(R Z6736 u88 88),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2843 117),(R Z4100 u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,Z5658,Z1129,Z1129⟩,⟨Z2223,Z6941,Z2223,Z2223⟩,(R u64 Z3170 64)⟩,⟨⟨Z302,(R Z4875 u78 78),Z302,Z302⟩,⟨Z1398,Z6038,Z1398,Z1398⟩,⟨(R u48 Z2404 48),Z7180,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3548⟩,⟨⟨(R u4 Z566 4),(R Z5042 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u106 Z1743 106),Z6434,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2668,Z7440,Z2668,Z2668⟩,Z3837⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z5388,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1990,(R Z6767 u88 88),Z1990,Z1990⟩,(R u57 Z2928 57),Z4248⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4750 u78 78) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1265 121),Z5723,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u48 Z2248 48),Z7028,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨(R u68 Z365 68),(R Z4926 u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1438 96),Z6172,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2420,(R Z7236 u88 88),Z2420,Z2420⟩,Z3596⟩,⟨⟨Z644,Z5211,Z644,Z644⟩,⟨Z1815,Z6560,Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R Z7567 u88 88),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3885⟩,⟨⟨Z914,Z5445,Z914,Z914⟩,⟨Z2022,Z6798,Z2022,Z2022⟩,(R u57 Z2951 57),Z4348⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4794 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1316,Z5809,Z1316,Z1316⟩,⟨Z2320,Z7064,Z2320,Z2320⟩,Z3382⟩,⟨⟨(R u65 Z430 65),(R Z4963 u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1507,Z6254,Z1507,Z1507⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7299,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z3684⟩,⟨⟨Z662,Z5250,Z662,Z662⟩,⟨(R u68 Z1860 68),Z6690,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z7695,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4020 u78 78)⟩,⟨⟨(R u4 Z980 4),Z5501,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2123 121),Z6885,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3036 121),Z4418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4674,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),Z5564,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2198,Z6921,Z2198,Z2198⟩,(R Z3102 u122 122)⟩,⟨⟨(R u65 Z218 65),(R Z4843 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u95 Z1368 95),Z5978,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2358,Z7145,Z2358,Z2358⟩,Z3489⟩,⟨⟨(R Z544 u79 79),(R Z5006 u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z6338,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2613,Z7398,Z2613,Z2613⟩,Z3789⟩,⟨⟨Z718,Z5324,Z718,Z718⟩,⟨(R Z1948 u40 40),Z6741,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u117 Z2848 117),(R Z4116 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4734 u78 78) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1154 u31 31),Z5678,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2228,Z6952,Z2228,Z2228⟩,Z3183⟩,⟨⟨(R Z328 u79 79),(R Z4882 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1420 u32 32),Z6052,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u48 Z2408 48),Z7188,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3577⟩,⟨⟨(R u68 Z581 68),(R Z5048 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u106 Z1755 106),(R Z6462 u88 88),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2692 u56 56),Z7464,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3866⟩,⟨⟨(R u65 Z843 65),Z5415,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2002 u40 40),Z6775,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u121 Z2937 121),Z4258⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4772 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1274 121),Z5730,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2272 106),Z7042,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3339⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4932 u79 79),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R Z1469 u31 31),Z6189,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2441,Z7252,Z2441,Z2441⟩,Z3633⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5220,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u4 Z1822 4),Z6618,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2731 53),Z7593,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R Z3976 u78 78) u79 79)⟩,⟨⟨Z942,Z5461,Z942,Z942⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z6824 u88 88),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u57 Z3002 57),Z4376⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4801 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1322,Z5826,Z1322,Z1322⟩,⟨Z2325,(R Z7070 u88 88),Z2325,Z2325⟩,Z3413⟩,⟨⟨Z461,(R Z4968 u79 79),Z461,Z461⟩,⟨(R u96 (R u86 Z1528 86) 96),Z6278,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R u48 (R Z2476 u40 40) 48),Z7304,(R u48 (R Z2476 u40 40) 48),(R u48 (R Z2476 u40 40) 48)⟩,Z3722⟩,⟨⟨Z666,Z5259,Z666,Z666⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z7761,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u4 Z987 4),Z5524,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2163 106),Z6897,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z3040 121),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1108 86),Z5576,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2214,Z6928,Z2214,Z2214⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z249 u22 22),(R Z4854 u78 78),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u95 Z1374 95),Z6002,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2368,Z7163,Z2368,Z2368⟩,Z3501⟩,⟨⟨(R u4 Z551 4),(R Z5021 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u1 Z1663 1),Z6358,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z7419,Z2639,Z2639⟩,Z3801⟩,⟨⟨(R Z729 u31 31),Z5334,(R Z729 u31 31),(R Z729 u31 31)⟩,⟨Z1957,Z6746,Z1957,Z1957⟩,(R u57 Z2916 57),Z4194⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4739 u78 78) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1178 u88 88),Z5685,(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2236,(R Z6977 u88 88),Z2236,Z2236⟩,(R Z3237 u31 31)⟩,⟨⟨Z334,(R Z4896 u78 78),Z334,Z334⟩,⟨(R u96 Z1426 96),Z6092,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2412,Z7192,Z2412,Z2412⟩,Z3583⟩,⟨⟨(R u68 Z589 68),(R Z5055 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1782,(R Z6486 u88 88),Z1782,Z1782⟩,⟨(R u120 Z2698 120),Z7479,(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3875⟩,⟨⟨Z864,Z5420,Z864,Z864⟩,⟨(R u104 Z2007 104),(R Z6781 u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u121 Z2941 121),Z4294⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4778 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1280 121),Z5744,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2284 106),Z7049,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3353⟩,⟨⟨(R u1 Z398 1),(R Z4938 u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1473 u31 31),Z6214,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R (R Z2450 u79 79) u112 112),Z7274,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3644⟩,⟨⟨Z654,Z5227,Z654,Z654⟩,⟨(R u4 Z1834 4),Z6638,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R Z7641 u88 88),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R Z3992 u78 78)⟩,⟨⟨Z966,Z5479,Z966,Z966⟩,⟨(R (R u104 Z2078 104) u112 112),Z6844,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R u57 Z3012 57),Z4390⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4810 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1331,Z5837,Z1331,Z1331⟩,⟨Z2334,Z7075,Z2334,Z2334⟩,Z3422⟩,⟨⟨(R u106 Z482 106),(R Z4974 u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 (R u86 Z1537 86) 96),Z6294,(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7328,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3737⟩,⟨⟨Z670,Z5282,Z670,Z670⟩,⟨(R u117 Z1900 117),Z6721,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2819 53),(R Z4048 u78 78)⟩,⟨⟨(R u68 Z1004 68),Z5533,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2173 106),Z6904,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u64 Z3063 64),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5584,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2219,Z6935,Z2219,Z2219⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u86 Z264 86),(R Z4868 u78 78),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u95 Z1384 95),Z6020,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2398 u78 78) u112 112),Z7175,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3543⟩,⟨⟨(R u4 Z560 4),(R Z5030 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1706,(R Z6404 u88 88),Z1706,Z1706⟩,⟨Z2662,(R Z7430 u88 88),Z2662,Z2662⟩,Z3823⟩,⟨⟨Z760,Z5354,Z760,Z760⟩,⟨(R u104 Z1965 104),Z6756,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u57 Z2921 57),Z4206⟩⟩,⟨⟨⟨Z88,(R (R Z4745 u78 78) u79 79),Z88,Z88⟩,⟨Z1235,Z5706,Z1235,Z1235⟩,⟨Z2240,Z6989,Z2240,Z2240⟩,(R u64 Z3265 64)⟩,⟨⟨(R u4 Z345 4),(R Z4903 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1431 96),Z6138,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2416,Z7198,Z2416,Z2416⟩,Z3591⟩,⟨⟨Z602,Z5206,Z602,Z602⟩,⟨Z1805,Z6538,Z1805,Z1805⟩,⟨(R u120 Z2709 120),Z7491,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3881⟩,⟨⟨Z899,Z5426,Z899,Z899⟩,⟨(R u104 Z2012 104),Z6788,(R u104 Z2012 104),(R u104 Z2012 104)⟩,(R (R u121 Z2945 121) u122 122),Z4310⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4783 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1300,Z5752,Z1300,Z1300⟩,⟨Z2306,(R Z7056 u88 88),Z2306,Z2306⟩,Z3373⟩,⟨⟨(R u65 Z422 65),(R Z4952 u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 Z1487 95),Z6226,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u48 Z2458 48),Z7294,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3672⟩,⟨⟨Z658,Z5233,Z658,Z658⟩,⟨(R u68 Z1853 68),Z6674,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R Z7668 u88 88),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4004 u78 78)⟩,⟨⟨Z970,Z5496,Z970,Z970⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6874,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z3026 121),Z4402⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4815 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1339 u122 122),Z5868,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2345,Z7080,Z2345,Z2345⟩,Z3428⟩,⟨⟨Z512,(R Z4991 u79 79),Z512,Z512⟩,⟨(R u96 (R u95 Z1581 95) 96),Z6310,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2576,Z7357,Z2576,Z2576⟩,Z3756⟩,⟨⟨Z676,Z5291,Z676,Z676⟩,⟨(R u117 Z1909 117),Z6732,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 (R u117 Z2833 117) 120),(R Z4066 u79 79)⟩,⟨⟨(R u68 Z1016 68),Z5541,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6909,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u64 Z3071 64),Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4642,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5560,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2189,Z6917,Z2189,Z2189⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u65 Z212 65),(R Z4825 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1363 u31 31),Z5968,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u48 Z2351 48),Z7132,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3467⟩,⟨⟨Z535,(R Z5001 u79 79),Z535,Z535⟩,⟨(R u95 Z1592 95),Z6332,(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7388,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3784⟩,⟨⟨Z712,Z5310,Z712,Z712⟩,⟨Z1924,Z6737,Z1924,Z1924⟩,(R u117 Z2844 117),(R Z4104 u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4728,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,Z5672,Z1132,Z1132⟩,⟨Z2224,Z6942,Z2224,Z2224⟩,(R u64 Z3171 64)⟩,⟨⟨Z303,(R Z4877 u78 78),Z303,Z303⟩,⟨(R Z1415 u32 32),Z6040,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u48 Z2405 48),Z7181,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3550⟩,⟨⟨(R u68 Z574 68),(R Z5044 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u106 Z1746 106),Z6440,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2669,Z7441,Z2669,Z2669⟩,Z3840⟩,⟨⟨Z811,Z5394,Z811,Z811⟩,⟨Z1995,Z6768,Z1995,Z1995⟩,(R u57 Z2929 57),Z4250⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4768 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1268 121),Z5724,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u48 Z2259 48),Z7031,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3331⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4928 u79 79),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u96 Z1439 96),Z6174,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2421,Z7243,Z2421,Z2421⟩,Z3613⟩,⟨⟨Z645,Z5214,Z645,Z645⟩,⟨Z1816,Z6602,Z1816,Z1816⟩,⟨(R u53 Z2725 53),(R Z7568 u88 88),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3886⟩,⟨⟨Z917,Z5446,Z917,Z917⟩,⟨Z2029,Z6813,Z2029,Z2029⟩,(R u57 Z2953 57),Z4362⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4796 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1317,Z5814,Z1317,Z1317⟩,⟨Z2321,Z7065,Z2321,Z2321⟩,Z3385⟩,⟨⟨(R u65 Z431 65),(R Z4964 u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1510,Z6256,Z1510,Z1510⟩,⟨(R u48 Z2467 48),Z7300,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3686⟩,⟨⟨Z663,Z5252,Z663,Z663⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6692,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R (R u117 Z2752 117) u118 118),Z7749,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,(R Z4026 u78 78)⟩,⟨⟨(R u4 Z982 4),Z5506,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2125 121),Z6886,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3037 121),Z4420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4676,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),Z5565,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2207,Z6922,Z2207,Z2207⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u65 Z219 65),(R Z4844 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1370,(R Z5982 u88 88),Z1370,Z1370⟩,⟨(R u48 Z2362 48),Z7148,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3491⟩,⟨⟨(R Z545 u79 79),(R Z5009 u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z6340,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2623,Z7403,Z2623,Z2623⟩,Z3791⟩,⟨⟨Z720,Z5325,Z720,Z720⟩,⟨(R u104 Z1952 104),Z6743,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u120 (R u104 Z2891 104) 120),(R Z4118 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4735 u78 78) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1155 u31 31),Z5679,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2232,Z6961,Z2232,Z2232⟩,(R (R (R Z3205 u118 118) u122 122) u128 128)⟩,⟨⟨(R Z329 u79 79),(R Z4891 u78 78),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1421 96),(R Z6054 u88 88),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u48 Z2409 48),Z7189,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3578⟩,⟨⟨(R u68 Z583 68),(R Z5049 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1761,(R Z6478 u88 88),Z1761,Z1761⟩,⟨(R u120 Z2693 120),Z7465,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3868⟩,⟨⟨(R u65 Z845 65),Z5416,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2003,Z6776,Z2003,Z2003⟩,(R u121 Z2938 121),Z4270⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4773 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1276 121),Z5731,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2276,Z7043,Z2276,Z2276⟩,Z3341⟩,⟨⟨Z387,(R Z4934 u79 79),Z387,Z387⟩,⟨(R Z1470 u31 31),Z6190,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2444,Z7253,Z2444,Z2444⟩,Z3639⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5223,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u4 Z1827 4),Z6620,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2732 53),Z7594,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z958,Z5473,Z958,Z958⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z6825 u88 88),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,(R u57 Z3003 57),Z4378⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4802 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1325,Z5827,Z1325,Z1325⟩,⟨Z2326,Z7071,Z2326,Z2326⟩,Z3415⟩,⟨⟨(R Z462 u42 42),(R Z4970 u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1530 96),Z6280,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7305,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3724⟩,⟨⟨Z667,Z5266,Z667,Z667⟩,⟨(R u53 Z1874 53),Z6715,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,Z7763,Z2806,Z2806⟩,(R Z4040 u78 78)⟩,⟨⟨(R u4 Z989 4),Z5526,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2164 106),Z6898,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z3041 121),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1110 86),Z5578,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2215,Z6929,Z2215,Z2215⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z250,(R Z4856 u78 78),Z250,Z250⟩,⟨Z1375,Z6014,Z1375,Z1375⟩,⟨(R u106 Z2379 106),Z7167,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3503⟩,⟨⟨(R u4 Z554 4),(R Z5023 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1689 65),Z6370,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7420,Z2649,Z2649⟩,Z3803⟩,⟨⟨(R Z730 u31 31),Z5337,(R Z730 u31 31),(R Z730 u31 31)⟩,⟨Z1959,Z6748,Z1959,Z1959⟩,(R u57 Z2917 57),Z4196⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4740 u78 78) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5693,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2237,(R Z6979 u88 88),Z2237,Z2237⟩,(R u95 Z3256 95)⟩,⟨⟨(R u4 Z335 4),(R Z4897 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1427 96),Z6106,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2413,Z7194,Z2413,Z2413⟩,Z3585⟩,⟨⟨(R u68 Z590 68),(R Z5056 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1787,Z6502,Z1787,Z1787⟩,⟨(R u120 Z2699 120),Z7480,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3876⟩,⟨⟨(R Z885 u22 22),Z5422,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 Z2008 104),Z6782,(R u104 Z2008 104),(R u104 Z2008 104)⟩,(R u121 Z2942 121),Z4302⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4779 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1282,Z5745,Z1282,Z1282⟩,⟨(R Z2293 u112 112),Z7050,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3355⟩,⟨⟨(R u65 Z415 65),(R Z4949 u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1476 95),Z6218,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R (R Z2451 u79 79) u112 112),Z7284,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3645⟩,⟨⟨Z655,Z5229,Z655,Z655⟩,⟨(R u4 Z1838 4),Z6642,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R Z7648 u88 88),(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z3994 u78 78)⟩,⟨⟨Z967,Z5482,Z967,Z967⟩,⟨Z2083,Z6845,Z2083,Z2083⟩,(R u57 Z3013 57),Z4392⟩⟩,⟨⟨⟨Z175,(R Z4811 u78 78),Z175,Z175⟩,⟨(R Z1336 u122 122),Z5855,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2336,Z7077,Z2336,Z2336⟩,Z3424⟩,⟨⟨(R Z487 u78 78),(R Z4976 u79 79),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1539 96),Z6298,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7338 u88 88),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3738⟩,⟨⟨Z671,Z5283,Z671,Z671⟩,⟨(R u117 Z1903 117),Z6727,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2820 53),(R Z4056 u79 79)⟩,⟨⟨(R u68 Z1006 68),Z5536,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2175 106),(R Z6905 u88 88),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u64 Z3065 64),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5585,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2220,Z6936,Z2220,Z2220⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z276 u78 78),(R Z4870 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u95 Z1386 95),Z6022,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2401,(R Z7176 u88 88),Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u4 Z561 4),(R Z5033 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1712,Z6408,Z1712,Z1712⟩,⟨Z2663,(R Z7431 u88 88),Z2663,Z2663⟩,Z3830⟩,⟨⟨(R u48 Z762 48),Z5370,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1968,Z6760,Z1968,Z1968⟩,(R u57 Z2922 57),Z4230⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4746 u78 78) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1239 57),Z5707,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z6997,Z2241,Z2241⟩,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨(R u4 Z346 4),(R Z4922 u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1432 96),Z6154,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2417,Z7199,Z2417,Z2417⟩,Z3593⟩,⟨⟨Z603,Z5207,Z603,Z603⟩,⟨Z1808,Z6542,Z1808,Z1808⟩,⟨(R u120 Z2710 120),(R Z7501 u88 88),(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3882⟩,⟨⟨(R u86 Z901 86),Z5428,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u104 Z2013 104),Z6789,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u57 Z2947 57),Z4314⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4784 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1302,Z5790,Z1302,Z1302⟩,⟨Z2316,Z7057,Z2316,Z2316⟩,Z3375⟩,⟨⟨(R u65 Z424 65),(R Z4954 u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,Z6234,Z1498,Z1498⟩,⟨(R u64 (R u48 Z2460 48) 64),(R Z7295 u88 88),(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3675⟩,⟨⟨Z659,Z5234,Z659,Z659⟩,⟨(R u68 Z1854 68),Z6676,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),(R Z7682 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4008 u78 78)⟩,⟨⟨(R u4 Z973 4),Z5497,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6878,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z3027 121),Z4412⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4817 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1340 u122 122),Z5872,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2346,Z7099,Z2346,Z2346⟩,Z3456⟩,⟨⟨Z514,(R Z4993 u79 79),Z514,Z514⟩,⟨(R u96 (R u95 Z1583 95) 96),Z6312,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2581,Z7358,Z2581,Z2581⟩,Z3762⟩,⟨⟨Z706,Z5298,Z706,Z706⟩,⟨(R u117 Z1911 117),Z6733,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u120 (R u117 Z2834 117) 120),(R Z4068 u79 79)⟩,⟨⟨Z1023,Z5553,Z1023,Z1023⟩,⟨(R (R u106 Z2185 106) u122 122),Z6910,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,Z3086,Z4614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21601 ok21601)
