import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s37745 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2072701) (lf 846767996055027750) (lf 90117)) (node (lf 105014166282391) (lf 954857684640038917) (lf 792716003695263766) (lf 105014166282391)) (node (lf 12953526425) (lf 9298140884738121613342) (lf 12953526425) (lf 12953526425)) (node (lf 48933972254741) (lf 8486484171881704013902) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 1253521) (lf 3244321) (lf 1044959920871243838) (lf 1253521)) (node (lf 94569074278532) (lf 864793391962521658) (lf 7010609512704666730528) (lf 94569074278532)) (node (lf 140200551833759) (lf 918834384642424884) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699514015) (lf 792710506875322380) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 10805715085) (lf 3440973) (lf 5903624714399380570126) (lf 10805715085)) (node (lf 97318390292645) (lf 981897977524863054) (lf 8560172059089269456956) (lf 97318390292645)) (node (lf 927851487757353094) (lf 9298023804341949300790) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958125) (lf 882786897469407252) (lf 1958125) (lf 1958125))) (node (node (lf 32437673615379) (lf 3408241) (lf 8191029990041315360788) (lf 32437673615379)) (node (lf 3691421747) (lf 139654083772423) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 1144034164602519610) (lf 1695823) (lf 1695823)) (node (lf 8892402629997261095088) (lf 1044919782925426714) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1138823) (lf 1148555359906676926) (lf 1022421580829409328) (lf 1138823)) (node (lf 8191210140627843072142) (lf 139649520558124) (lf 855766398478565398) (lf 8191210140627843072142)) (node (lf 9224227824150620029098) (lf 1135001672419278892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376071239) (lf 139652204626004) (lf 6376071239) (lf 6376071239))) (node (node (lf 13624254603) (lf 3260711) (lf 124807858028614) (lf 13624254603)) (node (lf 8486322021408760414342) (lf 1135009369739460666) (lf 792723700545093668) (lf 8486322021408760414342)) (node (lf 4362543153) (lf 927847081589604404) (lf 4362543153) (lf 4362543153)) (node (lf 1859747) (lf 999876089734742028) (lf 1859747) (lf 1859747))) (node (node (lf 10403111059) (lf 3424597) (lf 5903651735997144842254) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 116557293060180) (lf 1044939574134636606) (lf 8707709974640019669132)) (node (lf 13490512069) (lf 9298113876334496874550) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 1022405086409916438) (lf 7584194661) (lf 7584194661))) (node (node (lf 102815008776339) (lf 3416479) (lf 828743701471100948) (lf 102815008776339)) (node (lf 93089501971846011145191444) (lf 9297933719155262193694) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131405666967695) (lf 1144026468423663680) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007219) (lf 855771896774901792) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1155205) (lf 3260681) (lf 1130525564072607792) (lf 1155205)) (node (lf 1319065) (lf 8926298164) (lf 7010483408616565243930) (lf 1319065)) (node (lf 106115557187757) (lf 837764095402262572) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608357357961290) (lf 139654889177188) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 13758505101) (lf 3506485) (lf 127550328954968) (lf 13758505101)) (node (lf 11879653541) (lf 105562042564672) (lf 792724800056721446) (lf 11879653541)) (node (lf 869299194036617376) (lf 1135020364117164084) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608413863) (lf 792711606386950158) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 954846693886673028) (lf 3473755) (lf 720654011879129102) (lf 954846693886673028)) (node (lf 16040583311) (lf 1035947770123173978) (lf 1044943972181180486) (lf 16040583311)) (node (lf 13758980235) (lf 7600923351756606799930) (lf 13758980235) (lf 13758980235)) (node (lf 1135039063399170220) (lf 891795196235792406) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 87971266199692) (lf 131950455947269) (lf 6493947550754970746902) (lf 87971266199692)) (node (lf 93696104730988573316399126) (lf 837756398820868126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12396716465226405969936) (lf 1144034165005172800) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7852564565) (lf 1022439171941974048) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 204817) (lf 3195157) (lf 1130512370738184252) (lf 204817)) (node (lf 12013854883) (lf 981884780365135877) (lf 738678305724858400) (lf 12013854883)) (node (lf 12953575611) (lf 8855364991469339918380) (lf 12953575611) (lf 12953575611)) (node (lf 68725718556749) (lf 16845135960) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 7600770206283894702214) (lf 3522875) (lf 8191029985643268849676) (lf 7600770206283894702214)) (node (lf 1532075) (lf 954875280248963148) (lf 1044931877553274928) (lf 1532075)) (node (lf 97926090784102505085681668) (lf 139654083772468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175145191) (lf 1022399588717477908) (lf 16175145191) (lf 16175145191))) (node (node (lf 3825410071) (lf 3457383) (lf 8191201123528620867598) (lf 3825410071)) (node (lf 12953460909) (lf 138547525812324) (lf 12953460909) (lf 12953460909)) (node (lf 100344827885064449117683724) (lf 8043708259921224646714) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856913489) (lf 747682207182929946) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 17044242358287) (lf 1134993976442454046) (lf 720658409657204758) (lf 17044242358287)) (node (lf 7010591510958326464662) (lf 8043699237328807100446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107603027) (lf 9298113888429124780108) (lf 6107603027) (lf 6107603027)) (node (lf 16577798329) (lf 1130507971080994852) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 548871) (lf 8389369917) (lf 891803992328814630) (lf 548871)) (node (lf 122606218076311) (lf 981879285692973100) (lf 828744800714293270) (lf 122606218076311)) (node (lf 33539064487979) (lf 1134993975838277662) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974726246480931749908) (lf 139651801972814) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 1646745) (lf 3359011) (lf 107758784020548) (lf 1646745)) (node (lf 10846928731713944436742) (lf 927843786880041018) (lf 7305766425083811184672) (lf 10846928731713944436742)) (node (lf 35738356260897) (lf 139650190983220) (lf 35738356260897) (lf 35738356260897)) (node (lf 14899871904) (lf 1022418279878557708) (lf 14899871904) (lf 14899871904))) (node (node (lf 14027071633) (lf 3359055) (lf 8191020979543525720078) (lf 14027071633)) (node (lf 103915728511141) (lf 1035941173053407310) (lf 936852082492309564) (lf 103915728511141)) (node (lf 1035941177349128326) (lf 8043699250522946633782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941675) (lf 1022425976996937748) (lf 1941675) (lf 1941675))) (node (node (lf 10404224882845061103626) (lf 3359091) (lf 720657310414012436) (lf 10404224882845061103626)) (node (lf 3959840803) (lf 139654889177095) (lf 3959840803) (lf 3959840803)) (node (lf 52232104501263) (lf 139650459795514) (lf 52232104501263) (lf 52232104501263)) (node (lf 974965) (lf 1130493677161185312) (lf 974965) (lf 974965)))) (node (node (node (lf 1204363) (lf 25770721344) (lf 1130511270421233712) (lf 1204363)) (node (lf 10625612834976808763408) (lf 102263641554996) (lf 882787996511272982) (lf 10625612834976808763408)) (node (lf 9224227823600260169882) (lf 7527091331768779194412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986733127) (lf 1144052858045300820) (lf 7986733127) (lf 7986733127))) (node (node (lf 13624369291) (lf 3440941) (lf 1022439174492110918) (lf 13624369291)) (node (lf 3825541159) (lf 139650460082234) (lf 7674692301558441803812) (lf 3825541159)) (node (lf 106115691421881) (lf 1035933474257109044) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076773038304280644) (lf 666610816820346894) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14161240211) (lf 3408215) (lf 7010456380421731205134) (lf 14161240211)) (node (lf 11879669903) (lf 1080980467727859796) (lf 936856480538820676) (lf 11879669903)) (node (lf 15638012101) (lf 8855419040162426601526) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 747680008159674390) (lf 8389501029) (lf 8389501029))) (node (node (lf 8043618172539877081226) (lf 3539325) (lf 7674692292762348781588) (lf 8043618172539877081226)) (node (lf 93091568025196665124454420) (lf 918821190502875166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191291231262545068174) (lf 8855365002464456196160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 1022424878290599968) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1105927) (lf 3195149) (lf 891813887933464632) (lf 1105927)) (node (lf 12953329809) (lf 138546787024901) (lf 8191075029336124031002) (lf 12953329809)) (node (lf 139100906021037) (lf 1144016571476688940) (lf 139100906021037) (lf 139100906021037)) (node (lf 104576584825607806998102042) (lf 137998105337868) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 43432789811215) (lf 3424567) (lf 6051171644292049518604) (lf 43432789811215)) (node (lf 15637815465) (lf 1080969471201902597) (lf 891803991859052582) (lf 15637815465)) (node (lf 13624713411) (lf 1135023662652096564) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 846754801915494414) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3691241495) (lf 3342685) (lf 7231862345302922264590) (lf 3691241495)) (node (lf 1071961176731369614) (lf 1135026961187028997) (lf 127550328897624) (lf 1071961176731369614)) (node (lf 14698504387) (lf 8486367067296275890234) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 124804636803094) (lf 7449927759) (lf 7449927759))) (node (node (lf 103364831641740) (lf 819742002525945886) (lf 7231817313704694988822) (lf 103364831641740)) (node (lf 105015777091751) (lf 1144016570537164830) (lf 105015777091751) (lf 105015777091751)) (node (lf 16174948559) (lf 9298194946625347829824) (lf 16174948559) (lf 16174948559)) (node (lf 2007253) (lf 747687704741068836) (lf 2007253) (lf 2007253)))) (node (node (node (lf 598041) (lf 3326229) (lf 124807186939964) (lf 598041)) (node (lf 29140078338083) (lf 1035927978913873974) (lf 6789194540624220913696) (lf 29140078338083)) (node (lf 106115691372703) (lf 1144030865128063020) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376087631) (lf 666609717308719116) (lf 6376087631) (lf 6376087631))) (node (node (lf 3288473615) (lf 3359043) (lf 720652912099065868) (lf 3288473615)) (node (lf 1417261) (lf 1035940071326973957) (lf 882806688208945208) (lf 1417261)) (node (lf 7822338331541218279556) (lf 8043618185729653817398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175145129) (lf 1022405086275698708) (lf 16175145129) (lf 16175145129))) (node (node (lf 5972893717) (lf 3228009) (lf 8191210130727875624974) (lf 5972893717)) (node (lf 16174686377) (lf 1080990361923141637) (lf 16174686377) (lf 16174686377)) (node (lf 114912724082829) (lf 9298086856935755857978) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161841) (lf 828747000475746330) (lf 7584161841) (lf 7584161841))) (node (node (lf 52228882915343) (lf 139648581034014) (lf 6936714444521079078934) (lf 52228882915343)) (node (lf 9076653869361651826838) (lf 1144026466141962270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107586627) (lf 1144034165810479180) (lf 6107586627) (lf 6107586627)) (node (lf 16510779576) (lf 891802892817186852) (lf 16510779576) (lf 16510779576))))) (node (node (node (node (lf 286739) (lf 139105000128700) (lf 124805710544934) (lf 286739)) (node (lf 105014031999119) (lf 1035922479140667397) (lf 7305757412386998288406) (lf 105014031999119)) (node (lf 94905178124558541550600218) (lf 1144040759793336350) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 117112082825364) (lf 1144046260572782670) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 1006739467) (lf 3195173) (lf 138001863376964) (lf 1006739467)) (node (lf 10847144912192639614982) (lf 981886982274367546) (lf 891800693055733792) (lf 10847144912192639614982)) (node (lf 35738356162593) (lf 954865381221548084) (lf 35738356162593) (lf 35738356162593)) (node (lf 1704096) (lf 882782499422896140) (lf 1704096) (lf 1704096))) (node (node (lf 1812111379) (lf 3490127) (lf 6789077437138304417806) (lf 1812111379)) (node (lf 130304812916909) (lf 1135020364117164037) (lf 1044938474623008828) (lf 130304812916909)) (node (lf 5973286983) (lf 1144026467752575030) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 81370504986644) (lf 1958059) (lf 1958059))) (node (node (lf 10671579275) (lf 3506547) (lf 7231862348601457147924) (lf 10671579275)) (node (lf 12550824099) (lf 6862963501421172195358) (lf 12550824099) (lf 12550824099)) (node (lf 114912858300615) (lf 9298239979323086733370) (lf 114912858300615) (lf 114912858300615)) (node (lf 974931) (lf 792721501991600160) (lf 974931) (lf 974931)))) (node (node (node (lf 1597587) (lf 3260675) (lf 96763667742768) (lf 1597587)) (node (lf 10625612834976808763408) (lf 112159112134708) (lf 936831192039817238) (lf 10625612834976808763408)) (node (lf 68723839311931) (lf 8486322023603420708908) (lf 68723839311931) (lf 68723839311931)) (node (lf 12618104422856315781142) (lf 9298194960918998990938) (lf 12618104422856315781142) (lf 12618104422856315781142))) (node (node (lf 9887797105876965343236) (lf 3211569) (lf 124808529117264) (lf 9887797105876965343236)) (node (lf 7046766629) (lf 927847085414924352) (lf 855774095328395300) (lf 7046766629)) (node (lf 106115691389089) (lf 927853678659469364) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 693632414584619022) (lf 1892455) (lf 1892455))) (node (node (lf 46732801155093) (lf 3178841) (lf 8191048001141289992206) (lf 46732801155093)) (node (lf 12819243151) (lf 139652204494853) (lf 1044942872669519940) (lf 12819243151)) (node (lf 5302231115) (lf 1135007169977810998) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 828744801452490774) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403094669) (lf 3277185) (lf 8560136008302017871892) (lf 10403094669)) (node (lf 34638441930775) (lf 7084369466302363254814) (lf 34638441930775) (lf 34638441930775)) (node (lf 8781650092016033906830) (lf 954868680830386240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859795) (lf 1022431475360464928) (lf 1859795) (lf 1859795)))) (node (node (node (lf 581639) (lf 3326221) (lf 999900278990553144) (lf 581639)) (node (lf 3422855203) (lf 17046741044) (lf 855768597770256410) (lf 3422855203)) (node (lf 16980091053) (lf 7600977387255553949740) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967331868874) (lf 137999715950628) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 9961593089371192508422) (lf 3211577) (lf 6051198665889813790732) (lf 9961593089371192508422)) (node (lf 3020251147) (lf 1135012668274344000) (lf 828759094633889840) (lf 3020251147)) (node (lf 14161633475) (lf 1135026961187029044) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 891790798189281294) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6715326495144419672198) (lf 3391845) (lf 7010555459613533536270) (lf 6715326495144419672198)) (node (lf 62125695672361) (lf 139652607549530) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132458688581) (lf 7600977394952135344186) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 1130525562327777302) (lf 1974511) (lf 1974511))) (node (node (lf 34636831121435) (lf 864777998799732766) (lf 8191048005539336503318) (lf 34636831121435)) (node (lf 135802102669479) (lf 8043645194133278556190) (lf 135802102669479) (lf 135802102669479)) (node (lf 16174948557) (lf 1144052856703123520) (lf 16174948557) (lf 16174948557)) (node (lf 7986798647) (lf 1130500274499485732) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1187975) (lf 3277079) (lf 999902478013808700) (lf 1187975)) (node (lf 55528894341157) (lf 1135007169977434117) (lf 792721501253402656) (lf 55528894341157)) (node (lf 12819325111) (lf 1144034163662995500) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 693631315072991244) (lf 14967070927) (lf 14967070927))) (node (node (lf 5435957261) (lf 3195205) (lf 7231862344203410636812) (lf 5435957261)) (node (lf 33538393350181) (lf 1135019265344110668) (lf 7674701321951836094524) (lf 33538393350181)) (node (lf 954875284611965060) (lf 9297996782744185028662) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 892971) (lf 792714904921833492) (lf 892971) (lf 892971))) (node (node (lf 10268893333) (lf 3359083) (lf 999877188910809102) (lf 10268893333)) (node (lf 106114751766697) (lf 1135033558995271782) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306155323533) (lf 8486457139288823463994) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074417) (lf 882790196004290586) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52231030431759) (lf 837764097616855084) (lf 6936723451720333836310) (lf 52231030431759)) (node (lf 35737953542169) (lf 9298086841542593069086) (lf 35737953542169) (lf 35737953542169)) (node (lf 14295916691) (lf 1144046260438564940) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 124805576327204) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 140203773386943) (lf 1022418282294476848) (lf 1138821)) (node (lf 7010483411371519295630) (lf 1135001673158066220) (lf 8191201127926667378710) (lf 7010483411371519295630)) (node (lf 105016045559963) (lf 819749693805723692) (lf 105016045559963) (lf 105016045559963)) (node (lf 134154714382484) (lf 8855419056655101018196) (lf 134154714382484) (lf 134154714382484))) (node (node (lf 2885804043) (lf 3326245) (lf 1044959921273897028) (lf 2885804043)) (node (lf 12282290339) (lf 1035930177937129530) (lf 1044923081460252704) (lf 12282290339)) (node (lf 35738221944865) (lf 1080966172666970164) (lf 35738221944865) (lf 35738221944865)) (node (lf 811075) (lf 1022425976460066828) (lf 811075) (lf 811075))) (node (node (lf 10134659219) (lf 3244369) (lf 7305586271203111387150) (lf 10134659219)) (node (lf 6936768500368374268044) (lf 139651802259534) (lf 8191246185913173721150) (lf 6936768500368374268044)) (node (lf 7047028805) (lf 1144027567264219190) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 1044959918052671508) (lf 2056363) (lf 2056363))) (node (node (lf 14698111123) (lf 3187075) (lf 6936723450620822208532) (lf 14698111123)) (node (lf 33538661834773) (lf 7822194193255813709854) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405666967751) (lf 7822338327135587500096) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023669) (lf 1022418281220735008) (lf 2023669) (lf 2023669)))) (node (node (node (lf 106501) (lf 3383707) (lf 124806381666352) (lf 106501)) (node (lf 1319071) (lf 116557292929076) (lf 8560289131788860375062) (lf 1319071)) (node (lf 35738221977645) (lf 7084387488397454164012) (lf 35738221977645) (lf 35738221977645)) (node (lf 1549287205720621080) (lf 1144052858447954010) (lf 1549287205720621080) (lf 1549287205720621080))) (node (node (lf 11610988683) (lf 3375413) (lf 6644531288) (lf 11610988683)) (node (lf 11342766245) (lf 981890277923356677) (lf 891802892078989348) (lf 11342766245)) (node (lf 106115288670369) (lf 1135019264605519924) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 1130491476929937422) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10182981059645284720644) (lf 3293529) (lf 6936696425724523053070) (lf 10182981059645284720644)) (node (lf 12819193999) (lf 119853479051269) (lf 8560226107782356140102) (lf 12819193999)) (node (lf 6107521035) (lf 9298239977124063477814) (lf 6107521035) (lf 6107521035)) (node (lf 16175177901) (lf 1130506870629826582) (lf 16175177901) (lf 16175177901))) (node (node (lf 12684894357) (lf 105562176487429) (lf 936830092528189460) (lf 12684894357)) (node (lf 34638307581975) (lf 1144014371513876510) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843418129) (lf 981890278594658368) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 87967574753312) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1630343) (lf 3260687) (lf 882808887701962812) (lf 1630343)) (node (lf 11208532131) (lf 864791192939266102) (lf 1044919782925369370) (lf 11208532131)) (node (lf 35738356244511) (lf 1144026467081486380) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956382669815962) (lf 138001326563388) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 10671497359) (lf 3391803) (lf 6936651388628737638412) (lf 10671497359)) (node (lf 11611234467) (lf 139650862735424) (lf 7674737344151785357360) (lf 11611234467)) (node (lf 55531042021443) (lf 17046470708) (lf 55531042021443) (lf 55531042021443)) (node (lf 108807456308923179341512744) (lf 124804099932174) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 819742003734659206) (lf 3539301) (lf 8191183109130111352846) (lf 819742003734659206)) (node (lf 11216124826914660876304) (lf 126452897726564) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535388872717) (lf 8486421110491804434490) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 1022405086678351898) (lf 17114718415) (lf 17114718415))) (node (node (lf 52229017165847) (lf 954849991481524254) (lf 6936696430122569564182) (lf 52229017165847)) (node (lf 100617327796375) (lf 9298023791147809767454) (lf 100617327796375) (lf 100617327796375)) (node (lf 16174948497) (lf 8043735291414593568844) (lf 16174948497) (lf 16174948497)) (node (lf 2023607) (lf 1022420480512458788) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1187973) (lf 3490079) (lf 1022424880303865918) (lf 1187973)) (node (lf 95119098552483) (lf 139650191630390) (lf 7010591498306157215776) (lf 95119098552483)) (node (lf 17114325179) (lf 1144040760732860460) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 738667311346778124) (lf 14966972575) (lf 14966972575))) (node (node (lf 9731956877) (lf 3162439) (lf 7305793435686459179020) (lf 9731956877)) (node (lf 90671650296583557193433100) (lf 139651668041804) (lf 7674728343549600366652) (lf 90671650296583557193433100)) (node (lf 6912860231) (lf 7822284278442500816950) (lf 6912860231) (lf 6912860231)) (node (lf 811051) (lf 846758100450377748) (lf 811051) (lf 811051))) (node (node (lf 12416393365) (lf 3506539) (lf 6936651393026784149524) (lf 12416393365)) (node (lf 132503030833297) (lf 139653412872294) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707800064226900869260) (lf 981886980059775034) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 1022431474957811738) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357615247) (lf 864785695515344940) (lf 6936768487716607623190) (lf 88521357615247)) (node (lf 12953526455) (lf 9298113863140357341214) (lf 12953526455) (lf 12953526455)) (node (lf 1744981) (lf 8855392031758801862734) (lf 1744981) (lf 1744981)) (node (lf 2072827) (lf 1044925280483565604) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 286725) (lf 8389566557) (lf 855775195309785126) (lf 286725)) (node (lf 122606352326807) (lf 954857687928700972) (lf 792716003963699222) (lf 122606352326807)) (node (lf 864792845495894168) (lf 1144034162723471390) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 51132995510293) (lf 9298140911126400680014) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 1384593) (lf 3277089) (lf 891820485003231300) (lf 1384593)) (node (lf 94569275629700) (lf 864793392096739386) (lf 846764697050382368) (lf 94569275629700)) (node (lf 17114325151) (lf 981884780365135924) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 1022413881831981068) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 11879456909) (lf 3457357) (lf 6051198666989325418510) (lf 11879456909)) (node (lf 103915728511147) (lf 113256409186309) (lf 891816086218522684) (lf 103915728511147)) (node (lf 8486430125394151096454) (lf 1144019870682710070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 1022424877485293588) (lf 1941731) (lf 1941731))) (node (node (lf 50031738740763) (lf 3441009) (lf 693635712649740308) (lf 50031738740763)) (node (lf 3959857203) (lf 139654083960944) (lf 3959857203) (lf 3959857203)) (node (lf 44535523106831) (lf 1035930175722520634) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367919390896) (lf 1044959918455324698) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1204359) (lf 9408965512754617893054) (lf 1130507971886301232) (lf 1204359)) (node (lf 8191210140077751713934) (lf 100064484048948) (lf 855766398747000854) (lf 8191210140077751713934)) (node (lf 9224227824150620029082) (lf 139649519878188) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986733145) (lf 9298194957620464107604) (lf 7986733145) (lf 7986733145))) (node (node (lf 10403045515) (lf 3309863) (lf 138001997561926) (lf 10403045515)) (node (lf 1384489) (lf 139650459451397) (lf 8560081973902582349860) (lf 1384489)) (node (lf 4362543137) (lf 954868679756480564) (lf 4362543137) (lf 4362543137)) (node (lf 59930430971973) (lf 1022439170599796748) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 12013723795) (lf 3473749) (lf 6493947546356924235790) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 1035944469373550597) (lf 7674737355146901635140) (lf 8707709976289488437388)) (node (lf 14027399367) (lf 1144030865799151670) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 1130491477466808342) (lf 8389533805) (lf 8389533805))) (node (node (lf 102815008776331) (lf 3441021) (lf 7010609506107596963860) (lf 102815008776331)) (node (lf 93091568025198314593337380) (lf 1144008873955655710) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609439695047) (lf 7822347334334842257472) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056439) (lf 1022421579755667488) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1220741) (lf 3293449) (lf 846777891659677752) (lf 1220741)) (node (lf 1319057) (lf 126450682724357) (lf 7231844337501482516506) (lf 1319057)) (node (lf 12953559227) (lf 8486340038001930223660) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608357357961242) (lf 1144046262183395430) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 13758734477) (lf 3522869) (lf 127558583386200) (lf 13758734477)) (node (lf 12416524453) (lf 105562176782400) (lf 8560081975002093977638) (lf 12416524453)) (node (lf 869298094524989600) (lf 139651801792564) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143297191) (lf 1022413881966198798) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1237015) (lf 3490139) (lf 8191075022739054264334) (lf 1237015)) (node (lf 855780697633505422) (lf 1080983764853276677) (lf 114355384025168) (lf 855780697633505422)) (node (lf 13893198019) (lf 7822284280641524072506) (lf 13893198019) (lf 13893198019)) (node (lf 1957999) (lf 1022425977131155478) (lf 1957999) (lf 1957999))) (node (node (lf 103364831690900) (lf 138547391594503) (lf 6789095455934860443670) (lf 103364831690900)) (node (lf 105015777091763) (lf 8486340030305348829214) (lf 105015777091763) (lf 105015777091763)) (node (lf 14027448525) (lf 1035933474257403968) (lf 14027448525) (lf 14027448525)) (node (lf 7852564533) (lf 1130525562998865952) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 335889) (lf 3227925) (lf 936852083230507068) (lf 335889)) (node (lf 12013887651) (lf 981884783251111990) (lf 738678305993293856) (lf 12013887651)) (node (lf 106115691405471) (lf 1144027566593130540) (lf 106115691405471) (lf 106115691405471)) (node (lf 1567303803656110156) (lf 138004279394403) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 1187857) (lf 3350935) (lf 6493947545257412608012) (lf 1187857)) (node (lf 1400971) (lf 981896874993221637) (lf 846777891189915704) (lf 1400971)) (node (lf 97926681115941660810297348) (lf 139654889177140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257865) (lf 693635713119502356) (lf 15638257865) (lf 15638257865))) (node (node (lf 5972893719) (lf 3506535) (lf 8560136005003482988558) (lf 5972893719)) (node (lf 11879686289) (lf 17046470661) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114947084) (lf 927843784531230778) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913457) (lf 792718203456716826) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 34636696870935) (lf 1134993976576671774) (lf 720658409925640214) (lf 34636696870935)) (node (lf 9076653869361651925158) (lf 918821192113684510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 745555) (lf 1144030867275546700) (lf 745555) (lf 745555)) (node (lf 16443580601) (lf 882795693562429476) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 155659) (lf 114852565098911132447113276) (lf 1022425978204897318) (lf 155659)) (node (lf 105014032031887) (lf 981879285827190828) (lf 8191183113528157863958) (lf 105014032031887)) (node (lf 32439015923739) (lf 139648580747294) (lf 32439015923739) (lf 32439015923739)) (node (lf 117112149942421) (lf 9298194954321929224270) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 1646761) (lf 3424547) (lf 124807723810884) (lf 1646761)) (node (lf 10847144904496058220550) (lf 954865384510095418) (lf 7674701306558673305632) (lf 10847144904496058220550)) (node (lf 35738356228145) (lf 864793387331960884) (lf 35738356228145) (lf 35738356228145)) (node (lf 1818784) (lf 846753702403866636) (lf 1818784) (lf 1818784))) (node (node (lf 14027202705) (lf 3408207) (lf 5682272792713718054926) (lf 14027202705)) (node (lf 97318390243469) (lf 1080977167783411717) (lf 936852082760745020) (lf 97318390243469)) (node (lf 1646665) (lf 918834386253217846) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 1022431474555158548) (lf 1958115) (lf 1958115))) (node (node (lf 10404369013426501148690) (lf 3391859) (lf 8191075026037589147668) (lf 10404369013426501148690)) (node (lf 12550856883) (lf 139654889267324) (lf 12550856883) (lf 12550856883)) (node (lf 100949364644900102929465414) (lf 8855473085556978401338) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958563) (lf 747685505717813280) (lf 958563) (lf 958563)))) (node (node (node (lf 1335435) (lf 3162371) (lf 891809489886953520) (lf 1335435)) (node (lf 1297054836638023696) (lf 105557411659781) (lf 891795195497594902) (lf 1297054836638023696)) (node (lf 1548349) (lf 7600878308063751618604) (lf 1548349) (lf 1548349)) (node (lf 6375923735) (lf 1080983764853358682) (lf 6375923735) (lf 6375923735))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 1130525565549002822) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 918839882200645637) (lf 846766895805202468) (lf 7046766631)) (node (lf 106115691421873) (lf 1080969471201902644) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076773038304280612) (lf 1022398488803180558) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 7231817309306648477710) (lf 7748434236364146507923)) (node (lf 12819243175) (lf 1135023662652096517) (lf 936856480807256132) (lf 12819243175)) (node (lf 15638077641) (lf 9298140897932261146678) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 792716004433461270) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805797013) (lf 3383707) (lf 846758099712180244) (lf 10805797013)) (node (lf 93091568025198314593222676) (lf 1080950779504132126) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8781587041621250719886) (lf 9298086860234290741312) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056419) (lf 1130511269347491872) (lf 2056419) (lf 2056419)))) (node (node (node (lf 122887) (lf 3244301) (lf 1022431476971077688) (lf 122887)) (node (lf 1335331) (lf 138547391594548) (lf 792718202986954778) (lf 1335331)) (node (lf 16980091067) (lf 8043645201829859950636) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 137998239555598) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 43432789794827) (lf 3473719) (lf 6493893502061884063756) (lf 43432789794827)) (node (lf 15637881001) (lf 1080969472611582016) (lf 999890383050342438) (lf 15637881001)) (node (lf 14161584323) (lf 139652204494900) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 1022420479036063758) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84022336846697872777953286) (lf 3318163) (lf 8191093037137563779086) (lf 84022336846697872777953286)) (node (lf 1071961176731336846) (lf 1135026961791287386) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14698504331) (lf 8855301948771138011194) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 82470016614422) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302559) (lf 819742002660163614) (lf 7305604289999667413014) (lf 1302559)) (node (lf 105015777091735) (lf 7527136360068471586846) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027448465) (lf 1144040762075037760) (lf 14027448465) (lf 14027448465)) (node (lf 16980549845) (lf 1022408385884373028) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 598057) (lf 3162391) (lf 138001326473276) (lf 598057)) (node (lf 55528894275619) (lf 1080963973643681797) (lf 6936768493214165762080) (lf 55528894275619)) (node (lf 12953575583) (lf 981879283478380588) (lf 12953575583) (lf 12953575583)) (node (lf 6376087583) (lf 1022398488668962828) (lf 6376087583) (lf 6376087583))) (node (node (lf 5435957263) (lf 3424579) (lf 8191075021639542636556) (lf 5435957263)) (node (lf 26941055131661) (lf 1080976068271767557) (lf 891813887463702584) (lf 26941055131661)) (node (lf 918844288368394372) (lf 837769592960401462) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110232232) (lf 1130491477332590612) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3825475609) (lf 3260777) (lf 891790797451083790) (lf 3825475609)) (node (lf 12953460881) (lf 1080990363466727526) (lf 12953460881) (lf 12953460881)) (node (lf 112713566560397) (lf 1144027567532654650) (lf 112713566560397) (lf 112713566560397)) (node (lf 7583965233) (lf 846761398985261082) (lf 7583965233) (lf 7583965233))) (node (node (lf 34636696838159) (lf 94566925893676) (lf 7305649325995941199894) (lf 34636696838159)) (node (lf 9076653868811560468630) (lf 7822347315643144585246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107586579) (lf 1135019264605716556) (lf 6107586579) (lf 6107586579)) (node (lf 135256306679992) (lf 1022425978070679588) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 548883) (lf 139105000063164) (lf 1044926379995193382) (lf 548883)) (node (lf 122606218043535) (lf 1080958476085460997) (lf 7674692293861860409366) (lf 122606218043535)) (node (lf 94905178115550791936065562) (lf 9298239963929923944478) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134154714497172) (lf 1144052857642647630) (lf 134154714497172) (lf 134154714497172))) (node (node (lf 1812045835) (lf 3227941) (lf 999906876060319812) (lf 1812045835)) (node (lf 100616656707747) (lf 981886982408585274) (lf 891800693324169248) (lf 100616656707747)) (node (lf 4362592305) (lf 981886979388424244) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 1022424876948422668) (lf 1859683) (lf 1859683))) (node (node (lf 5570207763) (lf 3539279) (lf 6936651389728249266190) (lf 5570207763)) (node (lf 103915460010125) (lf 1135020364855738446) (lf 999902477678247996) (lf 103915460010125)) (node (lf 7047028807) (lf 927841585507975222) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 124804502618132) (lf 1859787) (lf 1859787))) (node (node (lf 12550660251) (lf 3539315) (lf 7305649324896429572116) (lf 12550660251)) (node (lf 12550824083) (lf 7084324430306089467934) (lf 12550824083) (lf 12550824083)) (node (lf 122609573945547) (lf 1144046259230605370) (lf 122609573945547) (lf 122609573945547)) (node (lf 811059) (lf 1022413883174158368) (lf 811059) (lf 811059)))) (node (node (node (lf 1597603) (lf 3293443) (lf 124806381633584) (lf 1597603)) (node (lf 1297071879269580816) (lf 113258623778868) (lf 82469546819606) (lf 1297071879269580816)) (node (lf 33539064504365) (lf 8855256905078282829868) (lf 33539064504365) (lf 33539064504365)) (node (lf 12618104422855913029654) (lf 1144040763819868250) (lf 12618104422855913029654) (lf 12618104422855913029654))) (node (node (lf 81000834017446539126980612) (lf 3244337) (lf 114355853819984) (lf 81000834017446539126980612)) (node (lf 3825606697) (lf 954868679756480517) (lf 7305793448880598712356) (lf 3825606697)) (node (lf 106115557171377) (lf 954875276826345524) (lf 106115557171377) (lf 106115557171377)) (node (lf 65428391796839) (lf 1022401787338113038) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 10182836929063844724740) (lf 3211609) (lf 6051252710184853962766) (lf 10182836929063844724740)) (node (lf 16040583345) (lf 139652204896340) (lf 1044942872669552708) (lf 16040583345)) (node (lf 6107537483) (lf 139650191360054) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 1022418280549646358) (lf 7315497005) (lf 7315497005))) (node (node (lf 12684845205) (lf 3309953) (lf 7674728321559367811092) (lf 12684845205)) (node (lf 65425170178103) (lf 819742000311353374) (lf 65425170178103) (lf 65425170178103)) (node (lf 1712209) (lf 8855392024062220468288) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 87967574720544) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1171591) (lf 3162383) (lf 1044936275599843384) (lf 1171591)) (node (lf 2886000675) (lf 17046077447) (lf 891797394520850458) (lf 2886000675)) (node (lf 1135012671898730668) (lf 7822338316140471222316) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1126021967331868826) (lf 137999850168358) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 9961593097067841052678) (lf 3227961) (lf 6936642381429482881036) (lf 9961593097067841052678)) (node (lf 3959775267) (lf 139650862153733) (lf 8560118009296671146032) (lf 3959775267)) (node (lf 8338874188302428700867) (lf 139652607197236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498665) (lf 1022425976594284558) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 711652314142883974) (lf 3424613) (lf 792711605917188110) (lf 711652314142883974)) (node (lf 62126769446957) (lf 139652607565914) (lf 62126769446957) (lf 62126769446957)) (node (lf 42336231399437) (lf 7822338323837052616762) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718439) (lf 1044917583902171158) (lf 17114718439) (lf 17114718439))) (node (node (lf 52229017165851) (lf 864777998933950494) (lf 6051252714582900473878) (lf 52229017165851)) (node (lf 135802102669463) (lf 864777996585140254) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027432081) (lf 7822347340931912024140) (lf 14027432081) (lf 14027432081)) (node (lf 974903) (lf 828752498033885220) (lf 974903) (lf 974903)))) (node (node (node (lf 1253511) (lf 3162395) (lf 1044938474623098940) (lf 1253511)) (node (lf 88253503491431971867082756) (lf 1135007170581987382) (lf 792721501521838112) (lf 88253503491431971867082756)) (node (lf 105015911309471) (lf 139649520271404) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114587355) (lf 1022401787203895308) (lf 17114587355) (lf 17114587355))) (node (node (lf 3288604689) (lf 3227973) (lf 792710506137124876) (lf 3288604689)) (node (lf 26941055082509) (lf 139651667558405) (lf 855787289199493180) (lf 26941055082509)) (node (lf 1630279) (lf 1144016572147777590) (lf 1630279) (lf 1630279)) (node (lf 909387) (lf 1022413882368851988) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 3391851) (lf 1044913185855602702) (lf 10805780631)) (node (lf 132503030833321) (lf 139653412601861) (lf 132503030833321) (lf 132503030833321)) (node (lf 130305886822541) (lf 8855392020763685584954) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507191877809) (lf 1022424877887946778) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86441664369572614550798358) (lf 837764097751072812) (lf 7305658333195195957270) (lf 86441664369572614550798358)) (node (lf 94298575369917379513745432) (lf 1144027565653606430) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14698569923) (lf 1144052857508429900) (lf 14698569923) (lf 14698569923)) (node (lf 1024123) (lf 90166598008868) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204357) (lf 1148555360443678942) (lf 846773493613166640) (lf 1204357)) (node (lf 8191075032088930599054) (lf 139649519812613) (lf 8560136009401529499670) (lf 8191075032088930599054)) (node (lf 103916399583387) (lf 837764092583641132) (lf 103916399583387) (lf 103916399583387)) (node (lf 6376071251) (lf 9298140914424935563348) (lf 6376071251) (lf 6376071251))) (node (node (lf 9597722763) (lf 3162407) (lf 1022431477910601798) (lf 9597722763)) (node (lf 15503515811) (lf 1080966172666970117) (lf 6936723459416915230756) (lf 15503515811)) (node (lf 4362575921) (lf 1135009369000722484) (lf 4362575921) (lf 4362575921)) (node (lf 811043) (lf 1022431474018287628) (lf 811043) (lf 811043))) (node (node (lf 10403094675) (lf 3260753) (lf 675618015336906766) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 981901273039798277) (lf 8560181067388035842110) (lf 8707709976289488486564)) (node (lf 5973352521) (lf 8043735279319965663286) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 693636812631130134) (lf 1663147) (lf 1663147))) (node (node (lf 12550627467) (lf 3219847) (lf 792714904452071444) (lf 12550627467)) (node (lf 29140480991253) (lf 774706004037566494) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858267791) (lf 8043699256020504772672) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056437) (lf 846764697520144416) (lf 2056437) (lf 2056437)))) (node (node (node (lf 172037) (lf 3178761) (lf 138000521199664) (lf 172037)) (node (lf 106113677910169) (lf 119852807651333) (lf 6493974574551758274586) (lf 106113677910169)) (node (lf 68723839311925) (lf 7527109346167288709164) (lf 68723839311925) (lf 68723839311925)) (node (lf 1794139) (lf 1135033558256894052) (lf 1794139) (lf 1794139))) (node (node (lf 13758472331) (lf 3391797) (lf 15234465880) (lf 13758472331)) (node (lf 11879653543) (lf 981890280809250880) (lf 90166128214052) (lf 11879653543)) (node (lf 7121298999747529801888) (lf 139651667558452) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 108203214782563847118798918) (lf 738668410858405902) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10268876947) (lf 3359067) (lf 7010483402019495477262) (lf 10268876947)) (node (lf 12819161231) (lf 119855693725786) (lf 108857825886278) (lf 12819161231)) (node (lf 13893214411) (lf 1144046258962169910) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 855766399216762902) (lf 16980484301) (lf 16980484301))) (node (node (lf 12684894349) (lf 113258757996549) (lf 81370035191828) (lf 12684894349)) (node (lf 65425170161703) (lf 7084387480700872769566) (lf 65425170161703) (lf 65425170161703)) (node (lf 12396576851988690042896) (lf 8486484164185122619456) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566565) (lf 124805307924512) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 204805) (lf 3293455) (lf 1022424880169648188) (lf 204805)) (node (lf 11476967587) (lf 864791193073483830) (lf 6936714450018637217824) (lf 11476967587)) (node (lf 35738356211743) (lf 7822347323339725979692) (lf 35738356211743) (lf 35738356211743)) (node (lf 51133398294605) (lf 138001460781118) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 10671480971) (lf 3440955) (lf 7010438364923710062604) (lf 10671480971)) (node (lf 12550774955) (lf 927853678659469317) (lf 891809489148756016) (lf 12550774955)) (node (lf 55530505183301) (lf 1135033558256894004) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282128667113555558440) (lf 78071970103310) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1253401) (lf 3359079) (lf 7010609502809062080526) (lf 1253401)) (node (lf 11216124835161333628944) (lf 131948912345093) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 51132727140365) (lf 8855355991966666555450) (lf 51132727140365) (lf 51132727140365)) (node (lf 2089199) (lf 1130491477735243802) (lf 2089199) (lf 2089199))) (node (node (lf 34636831121423) (lf 981871589245796382) (lf 7010483406417541988374) (lf 34636831121423)) (node (lf 105015642742935) (lf 1144019869072097310) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855378520966094717072) (lf 954875277900152908) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114783975) (lf 1130506871569350692) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1253509) (lf 3522847) (lf 891817186468347966) (lf 1253509)) (node (lf 774711505958748292) (lf 139650190983175) (lf 828750298272432160) (lf 774711505958748292)) (node (lf 140200551866527) (lf 1144046258291081260) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114587295) (lf 1022407284762116108) (lf 17114587295) (lf 17114587295))) (node (node (lf 10805715087) (lf 3227975) (lf 882782498953134092) (lf 10805715087)) (node (lf 90673421238059478307651620) (lf 954876379626373198) (lf 882808886963765308) (lf 90673421238059478307651620)) (node (lf 98531217785703672605851654) (lf 8043645207327418089526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007659) (lf 1022420479438716948) (lf 1007659) (lf 1007659))) (node (node (lf 12416458905) (lf 3539307) (lf 7305586274501646270484) (lf 12416458905)) (node (lf 132504104607889) (lf 1135039055815114757) (lf 132504104607889) (lf 132504104607889)) (node (lf 1062963875027697804) (lf 8486484160886587736122) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132506789224625) (lf 84669039837210) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014166282395) (lf 918828887084204037) (lf 7010555464011580047382) (lf 105014166282395)) (node (lf 12416639145) (lf 1144030864188538910) (lf 12416639145) (lf 12416639145)) (node (lf 48933972369429) (lf 9298113889528636407886) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089211) (lf 1044959919126413348) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 90119) (lf 8389566525) (lf 882796793074057254) (lf 90119)) (node (lf 87421577519247) (lf 954857688062918700) (lf 8191147084731138834454) (lf 87421577519247)) (node (lf 1531963) (lf 1035914782559731742) (lf 1531963) (lf 1531963)) (node (lf 64327135043605) (lf 1144034165944696910) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1646737) (lf 3293473) (lf 1022425980218163268) (lf 1646737)) (node (lf 1368103) (lf 918836587625283642) (lf 8191201133424225517600) (lf 1368103)) (node (lf 9371810785588751548574) (lf 1080963973643681844) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14966988961) (lf 1130500272888872972) (lf 14966988961) (lf 14966988961))) (node (node (lf 14026940557) (lf 3490125) (lf 6936642382528994508814) (lf 14026940557)) (node (lf 103915460059301) (lf 113258758176846) (lf 891816086486958140) (lf 103915460059301)) (node (lf 1035937878814244998) (lf 7600977392753112088630) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 1130511268542185492) (lf 2056429) (lf 2056429))) (node (node (lf 50031738707987) (lf 3457393) (lf 7231844334202947633172) (lf 50031738707987)) (node (lf 3557187619) (lf 139654889177093) (lf 3557187619) (lf 3557187619)) (node (lf 61029271347279) (lf 1080966172667314234) (lf 61029271347279) (lf 61029271347279)) (node (lf 1085498367650955440) (lf 738678306463055904) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1335431) (lf 8389533761) (lf 882802290632196144) (lf 1335431)) (node (lf 1318945) (lf 102258474123269) (lf 8560145016600784257046) (lf 1318945)) (node (lf 9224227824150619963546) (lf 6863008545114027376684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376071191) (lf 1144040763417215060) (lf 6376071191) (lf 6376071191))) (node (node (lf 13624270987) (lf 3326247) (lf 108858295681094) (lf 13624270987)) (node (lf 2751782949) (lf 139650460065850) (lf 6936804524210208047140) (lf 2751782949)) (node (lf 4362477601) (lf 981890277923356724) (lf 4362477601) (lf 4362477601)) (node (lf 59930430971941) (lf 1044912086344032268) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 14161207443) (lf 3490133) (lf 6789095451536813932558) (lf 14161207443)) (node (lf 11879669927) (lf 1035944471588290644) (lf 891820484533469252) (lf 11879669927)) (node (lf 15638012103) (lf 981884781036519478) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 738672808904917014) (lf 7584194637) (lf 7584194637))) (node (node (lf 120409073901723) (lf 3473789) (lf 7231970434992514236436) (lf 120409073901723)) (node (lf 93091568025198314593337364) (lf 837756396002246686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609439694991) (lf 8043708263219759530048) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023651) (lf 1130507970812559392) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1351813) (lf 3326217) (lf 882806688678707256) (lf 1351813)) (node (lf 1581217) (lf 131948911951877) (lf 7305631313796454940698) (lf 1581217)) (node (lf 139101174472891) (lf 8855274919476792344620) (lf 139101174472891) (lf 139101174472891)) (node (lf 104576584825608357357895706) (lf 1144052859253260390) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 7527046280383705464964) (lf 3359031) (lf 122052435230812) (lf 7527046280383705464964)) (node (lf 15637749925) (lf 1035933474257108997) (lf 8560118003799113007142) (lf 15637749925)) (node (lf 97322144410151951708749891) (lf 981901273039798324) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870068535266394310) (lf 1130500273023090702) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2080579607) (lf 3539291) (lf 6936714440123032567822) (lf 2080579607)) (node (lf 1071961176731369638) (lf 1080983766262743130) (lf 1044949469739286608) (lf 1071961176731369638)) (node (lf 14698537163) (lf 8043645209526441345082) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 1022431474689376278) (lf 7584211047) (lf 7584211047))) (node (node (lf 103364831690892) (lf 17046757381) (lf 6936669408524805292054) (lf 103364831690892)) (node (lf 101717107957927) (lf 8855274911780210950174) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595533) (lf 1135012667535949888) (lf 132505178595533) (lf 132505178595533)) (node (lf 7852433461) (lf 1044923081460310048) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 598033) (lf 3277077) (lf 1022431477239513148) (lf 598033)) (node (lf 8338730055520019054755) (lf 981884783385329718) (lf 8191093047033168429088) (lf 8338730055520019054755)) (node (lf 140200686117051) (lf 8043735273822407524396) (lf 140200686117051) (lf 140200686117051)) (node (lf 1567320846287667276) (lf 639588119544446988) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 1140973581) (lf 3440961) (lf 6493974566855176880140) (lf 1140973581)) (node (lf 12550758563) (lf 981896878013235276) (lf 7674701319752812838968) (lf 12550758563)) (node (lf 117111747289283) (lf 7084387493895012302902) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257833) (lf 1022401787740766228) (lf 15638257833) (lf 15638257833))) (node (node (lf 2214797333) (lf 3178857) (lf 7305766415188206534670) (lf 2214797333)) (node (lf 16174686381) (lf 17046741092) (lf 16174686381) (lf 16174686381)) (node (lf 100344827939107644646129676) (lf 8486430117691059191866) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210993) (lf 1022413882771505178) (lf 7584210993) (lf 7584210993))) (node (node (lf 52228882915351) (lf 139648580173829) (lf 8191075027137100775446) (lf 52228882915351)) (node (lf 9076653869361651925142) (lf 8855355976573503766558) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680003) (lf 981896875664425036) (lf 680003) (lf 680003)) (node (lf 16510779624) (lf 1022424878559035428) (lf 16510779624) (lf 16510779624))))) (node (node (node (node (lf 286731) (lf 139105000128748) (lf 1022431475763118118) (lf 286731)) (node (lf 122606218076303) (lf 94564711235589) (lf 7010609507207108591638) (lf 122606218076303)) (node (lf 94905178124558541550665770) (lf 8855473070163815612446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134704470204565) (lf 1144040763014561870) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 7379454317793767374980) (lf 3457315) (lf 107758784053316) (lf 7379454317793767374980)) (node (lf 88859811120682653817520134) (lf 954865384644313146) (lf 882793493800976416) (lf 88859811120682653817520134)) (node (lf 35738356228129) (lf 918836583665713204) (lf 35738356228129) (lf 35738356228129)) (node (lf 14899871904) (lf 1022420478901846028) (lf 14899871904) (lf 14899871904))) (node (node (lf 1204243) (lf 3440975) (lf 5903633721598635327502) (lf 1204243)) (node (lf 130304007577765) (lf 1080977169192976462) (lf 103360267747388) (lf 130304007577765)) (node (lf 4899528773) (lf 8855355989767643299894) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 81370504953876) (lf 2056431) (lf 2056431))) (node (node (lf 10404369013426501148682) (lf 3424627) (lf 6125057704176870785044) (lf 10404369013426501148682)) (node (lf 12282388643) (lf 774706000816341022) (lf 12282388643) (lf 12282388643)) (node (lf 100949364644900102929465358) (lf 9298194943326812946490) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 958547) (lf 1022408385615937568) (lf 958547) (lf 958547)))) (node (node (node (lf 1597579) (lf 3195139) (lf 1022425978875985968) (lf 1597579)) (node (lf 1297071879269629976) (lf 105562042269748) (lf 891795195766030358) (lf 1297071879269629976)) (node (lf 35738222026805) (lf 8043600165833586163756) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986536471) (lf 1135026961187111002) (lf 7986536471) (lf 7986536471))) (node (node (lf 1155085) (lf 3506477) (lf 1044943972181237830) (lf 1155085)) (node (lf 3288670245) (lf 918839886160166976) (lf 846766896073637924) (lf 3288670245)) (node (lf 106115691421857) (lf 1135012667535654964) (lf 106115691421857) (lf 106115691421857)) (node (lf 107598382910851810972958756) (lf 675618016075104270) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1220629) (lf 3473751) (lf 7305604285601620901902) (lf 1220629)) (node (lf 11879637135) (lf 1135023663256404052) (lf 8560226106682844512324) (lf 11879637135)) (node (lf 1044949476249747652) (lf 1144034164334084150) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315693613) (lf 1022413882503069718) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805797005) (lf 3178881) (lf 846758099980615700) (lf 10805797005)) (node (lf 1499191) (lf 1134993975837884446) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297806) (lf 1144027567935307840) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 891800693793931296) (lf 2056403) (lf 2056403)))) (node (node (node (lf 188423) (lf 3260685) (lf 101161714253880) (lf 188423)) (node (lf 2617548835) (lf 138547525812276) (lf 6936804518712649908250) (lf 2617548835)) (node (lf 12953559213) (lf 9298023798844391161900) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 137998642208788) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9961376916589078724614) (lf 3522871) (lf 6936615359831718608908) (lf 9961376916589078724614)) (node (lf 1400875) (lf 1135012667535654917) (lf 6936804530807277813808) (lf 1400875)) (node (lf 13624729795) (lf 119853479051316) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 882783598934523918) (lf 1908841) (lf 1908841))) (node (node (lf 100615985504407) (lf 3514795) (lf 6936723447322287325198) (lf 100615985504407)) (node (lf 1071961176328683662) (lf 1135026961925505114) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8043708269824413548682) (lf 9298023806540972556346) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114734831) (lf 124804636835862) (lf 17114734831) (lf 17114734831))) (node (node (lf 18144022454295) (lf 837756401035460638) (lf 7674539171474529533974) (lf 18144022454295)) (node (lf 135802505339063) (lf 7600923336363444011038) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595473) (lf 9298239982621621616704) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023543) (lf 792723701014855716) (lf 2023543) (lf 2023543)))) (node (node (node (lf 79791760605869320014184452) (lf 3211543) (lf 103360737542204) (lf 79791760605869320014184452)) (node (lf 55528357437477) (lf 1080963973643681799) (lf 7010555469509138186272) (lf 55528357437477)) (node (lf 17114341567) (lf 8855419034664868462636) (lf 17114341567) (lf 17114341567)) (node (lf 52232909873183) (lf 675616916563476492) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 2214731789) (lf 3457347) (lf 6936714439023520940044) (lf 2214731789)) (node (lf 24741897609229) (lf 1135019264605519877) (lf 101161244491832) (lf 24741897609229)) (node (lf 954873085387358340) (lf 8486340043499488362550) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893027) (lf 738671709393289236) (lf 893027) (lf 893027))) (node (node (lf 5972959257) (lf 3309929) (lf 891790797719519246) (lf 5972959257)) (node (lf 16174817457) (lf 1135033558256893957) (lf 16174817457) (lf 16174817457)) (node (lf 130306155323589) (lf 8043735281518988918842) (lf 130306155323589) (lf 130306155323589)) (node (lf 111225344864161882050265136) (lf 1022420479841370138) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 52228882882575) (lf 94567060111404) (lf 738672808166719510) (lf 52228882882575)) (node (lf 1515577) (lf 8043708244528061857822) (lf 1515577) (lf 1515577)) (node (lf 14698586323) (lf 139651667755084) (lf 14698586323) (lf 14698586323)) (node (lf 16510681272) (lf 1022431475628900388) (lf 16510681272) (lf 16510681272))))) (node (node (node (node (lf 548899) (lf 1139548161054703804) (lf 1044959919260631078) (lf 548899)) (node (lf 122608365592727) (lf 1135001672419213317) (lf 846759199223808022) (lf 122608365592727)) (node (lf 94905178124557991190806554) (lf 1144046257351557150) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1098995421161226388) (lf 981901273710936148) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 2885787659) (lf 3260709) (lf 1022439174357893188) (lf 2885787659)) (node (lf 12282306727) (lf 102263641899066) (lf 87967104958496) (lf 12282306727)) (node (lf 4362592289) (lf 102261292744756) (lf 4362592289) (lf 4362592289)) (node (lf 827491) (lf 1130511268005314572) (lf 827491) (lf 827491))) (node (node (lf 1812127763) (lf 3178833) (lf 7010438366023221690382) (lf 1812127763)) (node (lf 130304812884133) (lf 139651801792517) (lf 1044938474623041596) (lf 130304812884133)) (node (lf 5436416069) (lf 8855364996966898057270) (lf 5436416069) (lf 5436416069)) (node (lf 1859755) (lf 999880487781253140) (lf 1859755) (lf 1859755))) (node (node (lf 14698143899) (lf 3252619) (lf 738671708923527188) (lf 14698143899)) (node (lf 837769598262853778) (lf 7527046288075924013086) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858300559) (lf 1144052856300470330) (lf 114912858300559) (lf 114912858300559)) (node (lf 679987) (lf 1130500274231050272) (lf 679987) (lf 679987)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 138000521166896) (lf 7158066364012550996100)) (node (lf 10805829785) (lf 113258757996596) (lf 999881586957320214) (lf 10805829785)) (node (lf 68723570860085) (lf 9297978762848117375020) (lf 68723570860085) (lf 68723570860085)) (node (lf 5973385289) (lf 9298239996915272777818) (lf 5973385289) (lf 5973385289))) (node (node (lf 9887797121270128132100) (lf 3260721) (lf 124808529150032) (lf 9887797121270128132100)) (node (lf 7046832169) (lf 954868683044978752) (lf 882795693092667428) (lf 7046832169)) (node (lf 106115557171361) (lf 981896874993221684) (lf 106115557171361) (lf 106115557171361)) (node (lf 61029942616103) (lf 720654012348891150) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10182981044251920580612) (lf 3227993) (lf 6493974567954688507918) (lf 10182981044251920580612)) (node (lf 16040468623) (lf 139652204494855) (lf 936857580050448454) (lf 16040468623)) (node (lf 6107553867) (lf 8855473083357955145782) (lf 6107553867) (lf 6107553867)) (node (lf 16980517101) (lf 846759199962005526) (lf 16980517101) (lf 16980517101))) (node (node (lf 12684845197) (lf 86870478536709) (lf 882786896999645204) (lf 12684845197)) (node (lf 31339772698647) (lf 8855256897381701435422) (lf 31339772698647) (lf 31339772698647)) (node (lf 62127843434573) (lf 9298113881832055013440) (lf 62127843434573) (lf 62127843434573)) (node (lf 1728691) (lf 124805307891744) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1237127) (lf 3211535) (lf 855787289937690684) (lf 1237127)) (node (lf 3422871587) (lf 17046757428) (lf 891797394789285914) (lf 3422871587)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 1126021967331803290) (lf 138000521257008) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 9961593097067773902854) (lf 3277113) (lf 666609716838957068) (lf 9961593097067773902854)) (node (lf 3959775243) (lf 139650862719040) (lf 846773493143404592) (lf 3959775243)) (node (lf 1613893) (lf 126450683117620) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 1022431474152505358) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 819738705199775878) (lf 3457381) (lf 8191147080333092323342) (lf 819738705199775878)) (node (lf 11215908654132547092496) (lf 126450683117573) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 51132458688525) (lf 8043699252721969889338) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 1044959918186889238) (lf 16040911055) (lf 16040911055))) (node (node (lf 18144022421519) (lf 918821190502694917) (lf 6493974572352735019030) (lf 18144022421519)) (node (lf 105015642841255) (lf 8486367051903113101342) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178579089) (lf 8855365009061525962828) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089207) (lf 1022418281489170468) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1384583) (lf 3277083) (lf 1044959920737026108) (lf 1384583)) (node (lf 88255274378863047984037892) (lf 1135007170716205110) (lf 8191147090228696973344) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 8855473077860397006892) (lf 140200551866551) (lf 140200551866551)) (node (lf 14967070879) (lf 720652912837263372) (lf 14967070879) (lf 14967070879))) (node (node (lf 5436088337) (lf 3293509) (lf 7010609501709550452748) (lf 5436088337)) (node (lf 33538393350157) (lf 139651668025420) (lf 8191210156016643063868) (lf 33538393350157)) (node (lf 5302198343) (lf 7527136373262611120182) (lf 5302198343) (lf 5302198343)) (node (lf 909355) (lf 1130500273425743892) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 3441003) (lf 5682272796012252938260) (lf 12416393367)) (node (lf 106114751766673) (lf 139653412855910) (lf 106114751766673) (lf 106114751766673)) (node (lf 1062963875027697860) (lf 9298113878533520130106) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057856721) (lf 891797395259047962) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86441664369572064459407374) (lf 864785690750451717) (lf 747680007421476886) (lf 86441664369572064459407374)) (node (lf 11511056563710617518104) (lf 8043735266125826129950) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14698569875) (lf 8043735292514105196622) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 124805576359972) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1335429) (lf 1148555360443678910) (lf 1022420481317765168) (lf 1335429)) (node (lf 8191210140627843104918) (lf 139649520541740) (lf 7305766419586253045782) (lf 8191210140627843104918)) (node (lf 105015911276699) (lf 864785690750517292) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973368903) (lf 1144034166347350100) (lf 5973368903) (lf 5973368903))) (node (node (lf 10403029131) (lf 3211559) (lf 1130517868967493702) (lf 10403029131)) (node (lf 127005875298467) (lf 1080966174076698682) (lf 7231871364596804927524) (lf 127005875298467)) (node (lf 4362575905) (lf 139650459451444) (lf 4362575905) (lf 4362575905)) (node (lf 1892579) (lf 76972458442764) (lf 1892579) (lf 1892579))) (node (node (lf 12013707411) (lf 3342673) (lf 675618015605342222) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 981901275925528660) (lf 936853182272372798) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 954863183272247350) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023323630321834) (lf 1022401787874983958) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14698111115) (lf 3375485) (lf 7231952420594004721684) (lf 14698111115)) (node (lf 31339638464533) (lf 8486276979910565527582) (lf 31339638464533) (lf 31339638464533)) (node (lf 131406606508239) (lf 918839883811356736) (lf 131406606508239) (lf 131406606508239)) (node (lf 2007267) (lf 1022420480244023328) (lf 2007267) (lf 2007267)))) (node (node (node (lf 303109) (lf 3211529) (lf 999895880944042032) (lf 303109)) (node (lf 106113677910161) (lf 119855693643828) (lf 6789122479731647971354) (lf 106113677910161)) (node (lf 68723839311917) (lf 7822257251347178405932) (lf 68723839311917) (lf 68723839311917)) (node (lf 52233044189211) (lf 139653412601956) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 112711552835723) (lf 3424565) (lf 124809468690520) (lf 112711552835723)) (node (lf 12416524455) (lf 981890280943468608) (lf 1044925280483475492) (lf 12416524455)) (node (lf 869299194305118368) (lf 981897974504865844) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 108203214782563297027211302) (lf 1022407284896333838) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14295408787) (lf 3391835) (lf 7231844330904412749838) (lf 14295408787)) (node (lf 16040583335) (lf 119855827943514) (lf 1044943972181147718) (lf 16040583335)) (node (lf 13758980291) (lf 1144052856032034870) (lf 13758980291) (lf 13758980291)) (node (lf 16980484269) (lf 882787996981035030) (lf 16980484269) (lf 16980484269))) (node (node (lf 12684796045) (lf 119855827861509) (lf 1044916484390486036) (lf 12684796045)) (node (lf 93696104730989123407855654) (lf 7822257243650597011486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 101553901283135817486237712) (lf 8855419045659984740416) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566549) (lf 137999447457824) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 335877) (lf 3326223) (lf 891816086956720188) (lf 335877)) (node (lf 12013838499) (lf 918834388602028086) (lf 7231862355198526914592) (lf 12013838499)) (node (lf 34638576148511) (lf 927836087949836332) (lf 34638576148511) (lf 34638576148511)) (node (lf 68725718605909) (lf 138001863434308) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 113810124955787) (lf 3473723) (lf 7305586270103599759372) (lf 113810124955787)) (node (lf 11611234443) (lf 927853682484691020) (lf 891809489417191472) (lf 11611234443)) (node (lf 55531042054213) (lf 139653412601908) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960348811304) (lf 124804099964942) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1677910037) (lf 3408231) (lf 846754801177296910) (lf 1677910037)) (node (lf 91882494649641645356941328) (lf 138546787418117) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 51132458639373) (lf 9298077849736501100602) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958095) (lf 738675007928172570) (lf 1958095) (lf 1958095))) (node (node (lf 52229017165839) (lf 1080950781048127518) (lf 7231844335302459260950) (lf 52229017165839)) (node (lf 135802505322647) (lf 7600977379558972555294) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728595) (lf 8486457149184428113996) (lf 1728595) (lf 1728595)) (node (lf 17114783927) (lf 855774095798157348) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1384581) (lf 3178785) (lf 1022431477373730878) (lf 1384581)) (node (lf 774711505958748292) (lf 139650191646774) (lf 828750298540867616) (lf 774711505958748292)) (node (lf 12819292319) (lf 1144052855360946220) (lf 12819292319) (lf 12819292319)) (node (lf 140202699612367) (lf 747674510601535500) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 11879456911) (lf 3342663) (lf 891789697939456012) (lf 11879456911)) (node (lf 90673421238057828838834188) (lf 954876379760590926) (lf 882808887232200764) (lf 90673421238057828838834188)) (node (lf 127007486189767) (lf 864791190724673590) (lf 127007486189767) (lf 127007486189767)) (node (lf 614443) (lf 855765299705135124) (lf 614443) (lf 614443))) (node (node (lf 828750302635278484) (lf 3285391) (lf 675621313871790100) (lf 828750302635278484)) (node (lf 8855301943827363070096) (lf 139654083772421) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1062962225558880396) (lf 8855419042361449857082) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1085498367919587536) (lf 84669039869978) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 122606352326811) (lf 927836086473162757) (lf 7231916392896497319958) (lf 122606352326811)) (node (lf 12416639129) (lf 981871586896986142) (lf 12416639129) (lf 12416639129)) (node (lf 51133264076869) (lf 1144030867409764430) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056411) (lf 792724800526483494) (lf 2056411) (lf 2056411)))))) (node (node (node (node (node (lf 155655) (lf 8389501021) (lf 1022424878693253158) (lf 155655)) (node (lf 105014032031895) (lf 981879282806915077) (lf 6936804516513626652694) (lf 105014032031895)) (node (lf 34638710399003) (lf 1080950779504525342) (lf 34638710399003) (lf 34638710399003)) (node (lf 102762974726248130400632900) (lf 1135020364117344334) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 1384601) (lf 3326241) (lf 1022431477776384068) (lf 1384601)) (node (lf 56628540153895) (lf 927843786745823290) (lf 8560136014899087638560) (lf 56628540153895)) (node (lf 1581121) (lf 1135007169977434164) (lf 1581121) (lf 1581121)) (node (lf 1818832) (lf 828739303894351884) (lf 1818832) (lf 1818832))) (node (node (lf 11879587985) (lf 3539277) (lf 7674512145478718750734) (lf 11879587985)) (node (lf 103915460059277) (lf 1035941170838618117) (lf 8191246184813662093372) (lf 103915460059277)) (node (lf 1035941177416278150) (lf 7822338321638029361206) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941707) (lf 891794096724164628) (lf 1941707) (lf 1941707))) (node (node (lf 50031738707979) (lf 3482023) (lf 720657310145576980) (lf 50031738707979)) (node (lf 3959873587) (lf 139654889250940) (lf 3959873587) (lf 3959873587)) (node (lf 52232238784527) (lf 1135009369001066554) (lf 52232238784527) (lf 52232238784527)) (node (lf 1085497268139327664) (lf 1022407286104293408) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1597575) (lf 25770819696) (lf 1022424879364341808) (lf 1597575)) (node (lf 35736342749201) (lf 102263507337268) (lf 7674728322658879438870) (lf 35736342749201)) (node (lf 9224218816401005428890) (lf 7084369473998944649260) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973270551) (lf 1144046260975435860) (lf 5973270551) (lf 5973270551))) (node (node (lf 11476885643) (lf 3375405) (lf 124807858061382) (lf 11476885643)) (node (lf 3288670247) (lf 139650459451399) (lf 7231970443788607258660) (lf 3288670247)) (node (lf 96716463925156082222497824) (lf 105559827677236) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 57731139018789) (lf 1044959917515800588) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013756563) (lf 3539285) (lf 6936669404126758780942) (lf 12013756563)) (node (lf 12819243179) (lf 1080980466318344197) (lf 8560181070686570725444) (lf 12819243179)) (node (lf 14027399365) (lf 8486484158687564480566) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 1022407285433204758) (lf 7584194605) (lf 7584194605))) (node (node (lf 120409073868939) (lf 3506557) (lf 7305757411287486660628) (lf 120409073868939)) (node (lf 93091568007182266614972436) (lf 864777994169122846) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609439662223) (lf 8486430120989594075200) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023635) (lf 882793494539173920) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1613957) (lf 3178765) (lf 1022424879901212728) (lf 1613957)) (node (lf 12953329817) (lf 131950455947316) (lf 720660608948895770) (lf 12953329817)) (node (lf 12685107373) (lf 9297996777246626889772) (lf 12685107373) (lf 12685107373)) (node (lf 104576584816600607743361050) (lf 1144052859924349040) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1171471) (lf 3408183) (lf 5903597691702104670220) (lf 1171471)) (node (lf 12416589993) (lf 1035933476472012864) (lf 882796792604295206) (lf 12416589993)) (node (lf 13356277955) (lf 116554944118836) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 828740403405979662) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2080563219) (lf 3244381) (lf 7010501416418004992014) (lf 2080563219)) (node (lf 1071953479747289230) (lf 1080983766396960858) (lf 122052099670104) (lf 1071953479747289230)) (node (lf 13893197963) (lf 864793389747929146) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 82470016581654) (lf 7584211023) (lf 7584211023))) (node (node (lf 103364428988556) (lf 86870344499230) (lf 7010456384819777716246) (lf 103364428988556)) (node (lf 101717107957911) (lf 9297996769550045495326) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027448521) (lf 139650862448704) (lf 14027448521) (lf 14027448521)) (node (lf 2072821) (lf 1044959918857977888) (lf 2072821) (lf 2072821)))) (node (node (node (lf 335897) (lf 3293461) (lf 103360737509436) (lf 335897)) (node (lf 1351717) (lf 1035927976698888197) (lf 6936723457217891975200) (lf 1351717)) (node (lf 12953575607) (lf 8855392013067104190508) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 1022395190134030348) (lf 1826911) (lf 1826911))) (node (node (lf 2214731791) (lf 3547567) (lf 7305631306099873546252) (lf 2214731791)) (node (lf 12550758539) (lf 112156897542149) (lf 882806687940509752) (lf 12550758539)) (node (lf 117111747322053) (lf 7822257256844736544822) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175145161) (lf 720657310883774484) (lf 16175145161) (lf 16175145161))) (node (node (lf 3825410069) (lf 3211625) (lf 855762000700489742) (lf 3825410069)) (node (lf 12953460905) (lf 17046757476) (lf 12953460905) (lf 12953460905)) (node (lf 114912724082885) (lf 8855364999165921312826) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161873) (lf 1130500273828397082) (lf 7584161873) (lf 7584161873))) (node (node (lf 34636696870927) (lf 139648581017630) (lf 6789140491931134230550) (lf 34636696870927)) (node (lf 9076626847213796245654) (lf 9298077834343338311710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 679955) (lf 9298140910026889052236) (lf 679955) (lf 679955)) (node (lf 135256306679992) (lf 1130511269615927332) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 548875) (lf 1139548161054703804) (lf 91266109603878) (lf 548875)) (node (lf 122608365592731) (lf 94566926286892) (lf 7231970436092025864214) (lf 122608365592731)) (node (lf 94905178124558541550665754) (lf 9298194927933650157598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134154714497220) (lf 9298239990318203011150) (lf 134154714497220) (lf 134154714497220))) (node (node (lf 1138699) (lf 3178789) (lf 124807723843652) (lf 1138699)) (node (lf 10847144912192706764806) (lf 981886979388424197) (lf 882793494069411872) (lf 10847144912192706764806)) (node (lf 4362592313) (lf 927843783054671924) (lf 4362592313) (lf 4362592313)) (node (lf 14899871904) (lf 1022421578413490188) (lf 14899871904) (lf 14899871904))) (node (node (lf 1543675923) (lf 3457359) (lf 6493929531958414721038) (lf 1543675923)) (node (lf 103915728511117) (lf 1080977169327194190) (lf 999902477678215228) (lf 103915728511117)) (node (lf 5436416071) (lf 9298077847537477845046) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 124804502585364) (lf 1958091) (lf 1958091))) (node (node (lf 10671579283) (lf 3473779) (lf 6493992585651732906004) (lf 10671579283)) (node (lf 12282388627) (lf 6715389548831227346974) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 1144040761672384570) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958515) (lf 1130494776672829472) (lf 958515) (lf 958515)))) (node (node (node (lf 1335443) (lf 3227907) (lf 1022431476434206768) (lf 1335443)) (node (lf 1297071879269629968) (lf 105562176487476) (lf 8191246163922941165590) (lf 1297071879269629968)) (node (lf 35738222026797) (lf 819749696892747820) (lf 35738222026797) (lf 35738222026797)) (node (lf 12618104422856315781190) (lf 139652607279194) (lf 12618104422856315781190) (lf 12618104422856315781190))) (node (node (lf 9887652990688889487364) (lf 3522861) (lf 1044959921408114758) (lf 9887652990688889487364)) (node (lf 3825541157) (lf 927847081589604357) (lf 7231979450987862016036) (lf 3825541157)) (node (lf 106115691389105) (lf 139650862153780) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 1022399588314824718) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 46732801122323) (lf 3490135) (lf 693632414114856974) (lf 46732801122323)) (node (lf 16040468647) (lf 1135023663390621780) (lf 107758314258500) (lf 16040468647)) (node (lf 1663051) (lf 1080963973644058678) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1130500273559961622) (lf 8389501005) (lf 8389501005))) (node (node (lf 12684894363) (lf 3244417) (lf 8191201126827155750932) (lf 12684894363)) (node (lf 34638441930791) (lf 139648580354078) (lf 34638441930791) (lf 34638441930791)) (node (lf 8781650092566125265038) (lf 8043735284817523802176) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056371) (lf 1022425977802244128) (lf 2056371) (lf 2056371)))) (node (node (node (lf 319495) (lf 3293453) (lf 124806918504504) (lf 319495)) (node (lf 2885984291) (lf 17046077445) (lf 7305766421785276301338) (lf 2885984291)) (node (lf 16980123837) (lf 1144019870011621420) (lf 16980123837) (lf 16980123837)) (node (lf 122610245001371) (lf 137999447515168) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81605370651179753903570950) (lf 3178809) (lf 8190993956846249820172) (lf 81605370651179753903570950)) (node (lf 3959791659) (lf 1135012668140126272) (lf 7010591507102250238000) (lf 3959791659)) (node (lf 14161600707) (lf 1080983764853276724) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 1022424877082640398) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 100615985488019) (lf 3375461) (lf 6936768483318561112078) (lf 100615985488019)) (node (lf 1450033) (lf 139652607197189) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 1144019870951145530) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 1022439171270885398) (lf 16175194319) (lf 16175194319))) (node (node (lf 18144022454287) (lf 864777994168942597) (lf 693636812161368086) (lf 18144022454287)) (node (lf 101717107859607) (lf 7822284265248361283614) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432137) (lf 1144046259633258560) (lf 14027432137) (lf 14027432137)) (node (lf 974951) (lf 1022413883442593828) (lf 974951) (lf 974951)))) (node (node (node (lf 1106053) (lf 3227927) (lf 124807186972732) (lf 1106053)) (node (lf 55528894308389) (lf 1080963975187660854) (lf 7305703374689027883040) (lf 55528894308389)) (node (lf 140200686117023) (lf 9298140892434703007788) (lf 140200686117023) (lf 140200686117023)) (node (lf 6375989279) (lf 1022399588180606988) (lf 6375989279) (lf 6375989279))) (node (node (lf 3288473613) (lf 3490115) (lf 7010501415318493364236) (lf 3288473613)) (node (lf 33538124898317) (lf 1135019265209892940) (lf 7231979464182001549372) (lf 33538124898317)) (node (lf 954875284410613892) (lf 8855274924974350483510) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 893003) (lf 747678908648046612) (lf 893003) (lf 893003))) (node (node (lf 5973155865) (lf 3342697) (lf 78071500308494) (lf 5973155865)) (node (lf 16174686353) (lf 1135033558861054054) (lf 16174686353) (lf 16174686353)) (node (lf 114912724033677) (lf 954865382295502906) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192074449) (lf 855768598240018458) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 52231030431767) (lf 837764092583575557) (lf 8191093041535610290198) (lf 52231030431767)) (node (lf 35737953558581) (lf 8855364983772758523934) (lf 35737953558581) (lf 35737953558581)) (node (lf 14295916739) (lf 1144040762880344140) (lf 14295916739) (lf 14295916739)) (node (lf 16376463544) (lf 90166597976100) (lf 16376463544) (lf 16376463544))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310257855) (lf 828759095103651888) (lf 77978150488493595035746308)) (node (lf 122608365592719) (lf 1135001673023848492) (lf 846759199492243478) (lf 122608365592719)) (node (lf 105016045559987) (lf 1144052854421422110) (lf 105016045559987) (lf 105016045559987)) (node (lf 1098995421161226388) (lf 8486484175180238897236) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1812062219) (lf 3309861) (lf 1044942872669610052) (lf 1812062219)) (node (lf 15503532199) (lf 1035930177802911802) (lf 999887084515459104) (lf 15503532199)) (node (lf 4362575929) (lf 1035930175722176564) (lf 4362575929) (lf 4362575929)) (node (lf 843875) (lf 891789698677653516) (lf 843875) (lf 843875))) (node (node (lf 3422740499) (lf 3211601) (lf 7231799294908138962958) (lf 3422740499)) (node (lf 130304812884109) (lf 139651801792519) (lf 891817185998585918) (lf 130304812884109)) (node (lf 5973286981) (lf 9298086854736732602422) (lf 5973286981) (lf 5973286981)) (node (lf 2056395) (lf 1044916484390543380) (lf 2056395) (lf 2056395))) (node (node (lf 12550627475) (lf 3449251) (lf 8560027921910960783380) (lf 12550627475)) (node (lf 33538661834789) (lf 7600833264370896437278) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609573945543) (lf 7600977398250670227520) (lf 122609573945543) (lf 122609573945543)) (node (lf 111830139851395718072385586) (lf 828750299010629664) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1089541) (lf 3514795) (lf 96763667775536) (lf 1089541)) (node (lf 12953329823) (lf 116557158711348) (lf 1044917583902113814) (lf 12953329823)) (node (lf 68723570860077) (lf 1144014372453400620) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973385241) (lf 1144046261378089050) (lf 5973385241) (lf 5973385241))) (node (node (lf 9887797121270329483268) (lf 3309873) (lf 1044959922079203408) (lf 9887797121270329483268)) (node (lf 7046897705) (lf 954868683179196480) (lf 8560172045895129923620) (lf 7046897705)) (node (lf 106115557105825) (lf 112156897542196) (lf 106115557105825) (lf 106115557105825)) (node (lf 65427989127207) (lf 1022405085873045518) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 83418980840614172431630340) (lf 3277145) (lf 6789122473134578204686) (lf 83418980840614172431630340)) (node (lf 12819194023) (lf 139652204912724) (lf 936857580318883910) (lf 12819194023)) (node (lf 6107521091) (lf 1144040761403949110) (lf 6107521091) (lf 6107521091)) (node (lf 16175177933) (lf 1022420479572934678) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805747853) (lf 9060122629) (lf 936830092259754004) (lf 10805747853)) (node (lf 30239992635415) (lf 9297978755151535980574) (lf 30239992635415) (lf 30239992635415)) (node (lf 44535523155985) (lf 1144030866470240320) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056518695862450) (lf 137999447425056) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1368199) (lf 3244303) (lf 1130507972691607612) (lf 1368199)) (node (lf 87650737709102135901454371) (lf 864791188308672517) (lf 84668570075162) (lf 87650737709102135901454371)) (node (lf 35738356244535) (lf 8855355984270085161004) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020317460381850) (lf 138001058127928) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 9731956875) (lf 3359035) (lf 5903633720499123699724) (lf 9731956875)) (node (lf 1417387) (lf 139650862153735) (lf 882802290162434096) (lf 1417387)) (node (lf 55530505150531) (lf 138546787418164) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227497) (lf 78071970070542) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 819742003801809030) (lf 3506533) (lf 6936804512115580141582) (lf 819742003801809030)) (node (lf 11216124835161333661736) (lf 126452763508836) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 51132727140421) (lf 918836585276473402) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958119) (lf 720660609418657818) (lf 1958119) (lf 1958119))) (node (node (lf 34636831121431) (lf 954849991347306526) (lf 6789122477532624715798) (lf 34636831121431)) (node (lf 105015642841239) (lf 8855301933377975222302) (lf 105015642841239) (lf 105015642841239)) (node (lf 16174948553) (lf 1144027568740614220) (lf 16174948553) (lf 16174948553)) (node (lf 2023655) (lf 846766896543399972) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1646727) (lf 3408159) (lf 882809987213590590) (lf 1646727)) (node (lf 88255274414891845003001860) (lf 139650190983173) (lf 6936804522011184791584) (lf 88255274414891845003001860)) (node (lf 12819325087) (lf 9298194935630231552044) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 1022405085738827788) (lf 17114587343) (lf 17114587343))) (node (node (lf 5436219409) (lf 3342661) (lf 846753701934104588) (lf 5436219409)) (node (lf 33538124849165) (lf 139651667558407) (lf 8560145037491505184828) (lf 33538124849165)) (node (lf 5302181955) (lf 7600923349557583544374) (lf 5302181955) (lf 5302181955)) (node (lf 811083) (lf 828743701940862996) (lf 811083) (lf 811083))) (node (node (lf 10805780629) (lf 3457387) (lf 5903633724897170210836) (lf 10805780629)) (node (lf 132504104607917) (lf 139653412601863) (lf 132504104607917) (lf 132504104607917)) (node (lf 936861435992506508) (lf 1144030866067587130) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507057856689) (lf 1022425977399590938) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88521357615255) (lf 864785695381127212) (lf 8191102048734865047574) (lf 88521357615255)) (node (lf 106115288719513) (lf 8855392005370522796062) (lf 106115288719513) (lf 106115288719513)) (node (lf 981901281160872082) (lf 8486457150283939741774) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007675) (lf 999889283874275364) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1597573) (lf 1148555360443547838) (lf 1130506872374657072) (lf 1597573)) (node (lf 8191210140627843104910) (lf 139649519812615) (lf 7674701301061115166742) (lf 8191210140627843104910)) (node (lf 105015911211163) (lf 927836086473228332) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973368855) (lf 1135023662652227668) (lf 5973368855) (lf 5973368855))) (node (node (lf 11476770955) (lf 3227943) (lf 108858295648326) (lf 11476770955)) (node (lf 15503646887) (lf 1135009369605242938) (lf 7231916400593078714404) (lf 15503646887)) (node (lf 35737953509409) (lf 918839882200645684) (lf 35737953509409) (lf 35737953509409)) (node (lf 1859779) (lf 124803965714444) (lf 1859779) (lf 1859779))) (node (node (lf 14161191059) (lf 3375445) (lf 8191029986742780477454) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 981901276059746388) (lf 8191291221909447508030) (lf 8707709976289488486540)) (node (lf 7047159881) (lf 8855392018564662329398) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 720658410395402262) (lf 1941613) (lf 1941613))) (node (node (lf 14698373275) (lf 3391869) (lf 828743701202665492) (lf 14698373275)) (node (lf 33538661720085) (lf 8855211861385427648542) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609573945487) (lf 9298077853035035983936) (lf 122609573945487) (lf 122609573945487)) (node (lf 2007251) (lf 1130506871300915232) (lf 2007251) (lf 2007251)))) (node (node (node (lf 565253) (lf 3227913) (lf 1022439173015715888) (lf 565253)) (node (lf 12953329823) (lf 6711312389) (lf 6936696432321592819738) (lf 12953329823)) (node (lf 68723570810925) (lf 8043618180232095678508) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398278171) (lf 139654083772516) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 11611021453) (lf 3473717) (lf 138003608223832) (lf 11611021453)) (node (lf 15637749927) (lf 105559827677189) (lf 6789194543922755797030) (lf 15637749927)) (node (lf 869299194305052832) (lf 1080977167783411764) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407277777095) (lf 747675610113163278) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14295441557) (lf 3440987) (lf 7305631307199385174030) (lf 14295441557)) (node (lf 16040386703) (lf 1035947767908483077) (lf 999907975236386886) (lf 16040386703)) (node (lf 14698520779) (lf 7527136375461634375738) (lf 14698520779) (lf 14698520779)) (node (lf 15906480301) (lf 1022424877619511318) (lf 15906480301) (lf 15906480301))) (node (node (lf 846764701211852940) (lf 126452897726469) (lf 5903651740395191353366) (lf 846764701211852940)) (node (lf 93696104730989123407855638) (lf 8043618172535514284062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716465226540187664) (lf 9298140903429819285568) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566517) (lf 999887084851019808) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 598021) (lf 3178773) (lf 1022425979681292348) (lf 598021)) (node (lf 11476983971) (lf 927841587856785462) (lf 7305649331493499338784) (lf 11476983971)) (node (lf 106115691405495) (lf 8486430109994477797420) (lf 106115691405495) (lf 106115691405495)) (node (lf 68725718605901) (lf 124807858315334) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 13892837519) (lf 3506491) (lf 675616915825278988) (lf 13892837519)) (node (lf 1400995) (lf 954875276826345477) (lf 96763197980720) (lf 1400995)) (node (lf 55531042086981) (lf 1135039055815114804) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282160193960214593576) (lf 675621314609987604) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2214797335) (lf 3424615) (lf 846754801445732366) (lf 2214797335)) (node (lf 11879686313) (lf 138547391594596) (lf 11879686313) (lf 11879686313)) (node (lf 100344827939109294114947140) (lf 1144026468021010490) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 1022407285701640218) (lf 1974385) (lf 1974385))) (node (node (lf 52231030448159) (lf 1134993975837704197) (lf 7305631311597431685142) (lf 52231030448159)) (node (lf 135801968320663) (lf 7822338308443889827870) (lf 135801968320663) (lf 135801968320663)) (node (lf 696403) (lf 8855392030659290234956) (lf 696403) (lf 696403)) (node (lf 16577781943) (lf 1022421580024102948) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1646725) (lf 3211553) (lf 104460249137214) (lf 1646725)) (node (lf 92370051022980) (lf 864793387331960837) (lf 8191183119025716002848) (lf 92370051022980)) (node (lf 17114325175) (lf 864791188308672564) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612319) (lf 1022408384273760268) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14026940559) (lf 3375437) (lf 891789698207891468) (lf 14026940559)) (node (lf 90673421238059478307602444) (lf 981897974504865797) (lf 8191237177614407335996) (lf 90673421238059478307602444)) (node (lf 127007486173379) (lf 8855301946572114755638) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133264657432618) (lf 1130507970007253012) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1269787) (lf 3375473) (lf 675621314140225556) (lf 1269787)) (node (lf 1466419) (lf 139654083944560) (lf 1466419) (lf 1466419)) (node (lf 1062963875027648652) (lf 9298140900131284402234) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1085498367919587504) (lf 124804905271322) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 88521357582479) (lf 927836090298646572) (lf 7305703369191469744150) (lf 88521357582479)) (node (lf 12953526441) (lf 8855419026968287068190) (lf 12953526441) (lf 12953526441)) (node (lf 51133264076821) (lf 981897975176052814) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056379) (lf 828753597545512998) (lf 2056379) (lf 2056379)))))))
set_option maxRecDepth 524288 in
private def p37745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2212125d47b05961b8402e807302b610041fe87ff08a60d94742817b29260ba40bc807b0ebe4e7ca3981cb04961fec7c784a51b8d092e15093c70676092ca4088b3116e26544a58893110a52247c484a504613e267758f89007609d2a44c0e901e63ae2a40c35706b212940748eb8a73f1c6438683451f4a3bfc15093c701e600ec1258fe106b24e7c13a4fd180da09d47b3c89110793a160bc946b0e1a52043c1405da8f61b9c165946b0e321c343ff806300ce52243c1948d00f601cc0bd840108a60ba4a499491050a0a941538fd120463e5418994731d0a072c1a3822b041621fc7b3899b10920172a48c2cb0dce52340bc817b29020ab4a4884a51f124f1c7c7549188025242a40c7fd0f5a1e6c77a90350c2640ec2ff9480a927524424984951f2952463fd8dc6a91f03fc1a4548d8ff6522e2ec9474a9131ffc259836508a5521e46c88c6a90b0dbca3a54838a22210631c806d108224daa40ce150cbe17446ed547da8fa20faa3fc51b02da18e42e0893528fb265448c547b8f461e6c3f2547980a60d32a3bc995112551d65b28b67011951ce3fd87190e1a1ffc24283fb07fa0f2422983650f061dfc1a386e701fe0232a38c7a30f361fa2a37c5d9011951b632d8e1ea8d71fec720546986da1302a33c2cf086e1042a32c36528c71d441a448158ff22052a30c41111c21922a2fc4cf0a0118661f583e3024205d40a946118c221e7c30c544d8ffa1954329870f2899517626784c70c1d516e0c99365888e4d92a2cc39307224fdaa00c7fb0eb65002470c8e111ce2512a2bc7fb0fb61d4c40e54438fa6510a9eec7fd27b951563fc93dca85350a440e492b932e24aa4b9c7470b6a1bfc4b9858a92232534488545391ce23824b0c98712c111be33d846ea7c71bfc9f188dca8a31fdc1c3845d0819513e9be899ca89b1e9c41153df8fee115c9ef538d8fee11640c1944d081e1bf49c6544d88b24d62a25c443033e250a484c9ab12114fa634b93e8a8930a7c1a3544781fa0382a22c7130f62195aa21c1490781510627c86baa6e7112c3ff9372a87f1cd4407543d8b8a16aaa1dc53b0ae950e6294808ca86f1b343be54358a7e17b432b53fb8ffe4d54213935707220e4c9fd4873933221caa19c8832863210403653558ffe1c6c17282e726a9234e4ca88d292e725cc4d0890aa85f178c318542d8ffe11e441048399072229aa15c7370ef950a63d48420a84f1d443c1497792ee1bfaa12c74d1035508e39c85450a8d50863a88344a7f31ffc3da839107264fe432c499f8ffe267c329541f8ffe067c32a86530e36267e3da8428906b20d44cf541d8e7217442bd49438ffe0b844a1541b85c21c72a0cd3f70e39505e06f85aca813064ca0454158f421ed430954118e7e5042a09c2db088e5046061831e927726ac49d540f8f962042a06c12102b1502e3e58612a7c31ffc1c593e0a8131ffc1c584730845501e2f785f1006950163ff847b1045500e3ff881a8a8f1d3c38e45438a8e150c01a46bd8d2e1af29f8c53b27e1500623c881ca7ff11fc40e4971907225c437f494388c2109241bc83712854ff60618320927b268449e53fb8a964fe62a48034a7ef150429e8034a7eb1a7c3508034a7e72694481c98712054fc639f93aea7df178432d8640a7db110c21053eb932e257a9b0d3610dfd4fa627c86bca7cf25844c3892ca7cb1bfc4a093e3930e25da9f0c47308414f7e1c3840ca7bb1f2c40653db8c82158c9ecc93b135623fa9ebc8f912c94f5649d89ab13394f4e08c8140a7a3122c1f953cf87ea01b446a884192fa21029e6c38f0f6e04941f253cb898e140a9e4c047014215ac06253c7808a0ae412c827ea78b0f2c20153c382ca0444099822d278321840c6c99b10fd062e0c6800b03154efe0768228a77b047c08e87b680bb018c02e8093015d4d463ef9350a777148c2cc85daa7731dac2df53b7808605e404653b58d8214949d2427d84b209f29d9c059099a14ec28053b1a75e1c743fe81a88b47168c2668500a75f1ffc16d871ca74b015c9d253ad80ae0af404653ab8eb612129d4c64f0e394e9e16b873f0a7e1c729d2c2a1006614129d1c0590a4a02329d0c4b3061e0df29cfc8b11123266c448539b80ae4e6a9cec2b900ae0964150539b8542007404648f9933223e29ccc7fb0faa4e3a9cbc5cf01194e5611c867b0d154e4e3f993910c8a103c49d878f1072267440553918fe6235c46f8839106e26744a186430c8a1e34377880aa71f1d6c236881ca71b1e54323538b8ff2113c3e38810a7130ffc200808ca70f0fe423384bca70b14ac0465383a706202c4ce883911ae262420686f90f2d4e0e37686f10f2e10349c0c98d132e236a9bdc46326f54dfe2f693698ffa19c49b4537d9356235a9a9d3530cb14dee3ff82db088210929b3c6950f861cb49b353799276178426f8839123e181a9bbc21d0662086a9bac7f90e7a11449b9c7c7101d4dc63fe853f0cad4dbe39d8812a6db060c20a536b829207ca9b4c5450ca123664d088d8a6cf09c4357536585b610929b1c853133224529b0c9a112e511be3fd846f10414d7e1c38412a6bb0e2c1c882a0a6b71fd42f0865d0c814d663fa8183082120563e58814a6af195c3da8426a6ab195c9a9c5f30bea00d29a8c69d0eae0a7c365534f899a14229a6c7dd10454d2e040808706f9) (ReplayFast.packedGroup 6 0x43c2068ca4b107e2d7a01bd061008e2d7c7f0903520d62dbc8148a7314961f2459687a10f32270c01b804500ba034484e875112be1dfc3be8acf06ca1c34098806d107a266c42490572192137c92e849521a143260208037003201bc0228aef01621714a2390c8a1a30114023914906624aba82bc0430082011423e83eb20ae081419481bf0852114a386c04300de007c022807f22061c342cd8502a13b292c41fc271142e0d9484e40d1a0c22d7c7f0903520d62dbc52587c9165a270c037801f00fe1d443bf877d06ca285c138883f01a216042818853008a011c94e92b70d724aca85fc74d103942ae1fc84690981428e4d588d70819427602080450efe1c4418e506b96de1f24596806f003e011c03f86d109ba4cc428d8511265a4c9c2e48502a0c33f843cc805d0ea21dfc195881d170d415e8998495228d214e2e884df15dd20fe0218041006e0114023885710a626544cc883f108e01b409890d12322137c0585035a05229cc7f08799053e3f9a814cfe100fa01ec1d6879912be100c3f64fe78e961b1a7f0cb871e0b1f543f24e958e9e17243be495f8ea20db43bf47f18fb21f9a386c043008a465c8c986b92319092e4af8997121901763fd824b170e1c3412580430082011ca3d86cd00ba1ff43fd87f10f5a1c5c3ff879b1d2a15e430a87bb0e521a545a88aa515ea2ccc32f843109be202c77a86a89d2b01741258041008a51ec38c8e948e1b092c020804528f6017438c870d1d2b1dec18e85d10ff62bd45c38043008e1b343fd87ad0f363a547824fdb930e2552386c24b0e1a1e0c1b68fda9e0b18545994e958f761ca40218041008a011c34a87f109be19843548e951e0a3f9c4a989971346202c17b839f13d53f6e3fd8ad49f6f012c0684fab932a20fc0364f8f8b7e3d9ea3e806c9e4701b47b382729deb254c4cb89a298ef05d40464c399dd61fa2435c99910d5092e7c7947b0dd21c34125878300ba31dc61c87a30f361fa43488eeb82f64e7a61cc70d0f061eec39486e10d9a1a543fd87f10f5a1c5c3cd805300b216ac61c842b1dd62de43a484f9213a428c3e7944112b626ac4a7899d0d52202c26a85570bfa15d43078ae0876f1d243e8944112ba0edc4c5c9a113161e5a775c7fb163130e63fd87ff06da30e45548431086e0d944fc4c3980aa016483590610c4e3ce2125c05d28f61ba47c787190e1a1dec2ec824b1d8a1e8c3cd87e90f5a4edc30949b3910a30e421a8c1c910b10dc21f8c8a90df08ac7ed886e84971dec374824b0e321c3476287a30f361fa404693b702b605ec0ba88850ba213c2442ceeb1e46043c01d8fb720ae3eaa125c7a30f361fa43bd86e90ebe1744278824b1fc202349db815b02ea3bd43fd88291b6e36844d984df129640a44428f2f81e608ca77ac4a5206a3cbc8148ef5021e424601f90578c023e9409a893310c3266c4304fe18e321c34762424b8e321c34200824a926b18e449a89951dfd3f0e6118fbd886a31227d2c5170c713d6e03680af1ea351ac41e4eff910208ca762c05300ae0d1a63bc7a30f3631dc3f4418d831a212266dcd3d08ae374263bc70d19b61e0ca3d86e91f1e1c6463b84551d8a3bfc1fe948f01193bfe76284550ff61c6438687ff069203fc9c48dd11b2a115c69e4ec58ff62e2a63bc70d19b63e3c38c8c7708023b14125c24b27113b163868b3c9d731f4469e48c9932e232263bd47b0e1a336c3c186e10dd201747c78ec51eb63e94039815b02f605e40ba83fd0b923f847a882a100661ffc3fd828308a63bfc2428c770a063ef47e185d1041e13ac75c4fbd8ffe114c6a68c4d1b5632b427c843320c13d6e3868cdb16793b16a3d870d19b61e0c37086e900ba3e3c38c8ec51f4a04147ad831c9f4b1c64386808d04974eb41254f958f8626364cb898d0f2d3d6e13f802528dd22ee4d088ba9d8b1ff43d687190f3601cc0ad817b02f205d41fe8f5105420964019831b063a06d406184eb0c2e3ae48488dbe9d731fec3ff8fa5067612140e58ec51f6e3e5475c8fbd1f563d6c77594890096025c2ff8517019a18e442b9041932a24d281dc87d204726644294ec5894a3bd481a903b20523b142ff851701ce18e411589351fb726544404fa5a04612947d24f518ff61c6438687ff068e0d14242821701be141c7f090bf1ea2189c8554fc39fb63f0a7f0c7fd0ff638e43348e129fb712948204cdba8f61ba4a42805c98ef1ffc2298c771b9236347ed8cda9dff3e947f08eff20ae12741cf8cac9fb710b47ed548b910208aaa42c7fb0ffe36541b683651ba231f421784530506338c7edc2711fb5520632d8df2a8e7245ca35c99b109142466da8d9f09be196c848539f820e023280fc437086a27aa7cfc431145101767c7870d28e2017416386e90efd3e3e3d1879b0dce1f92125c053068d017602e870d049652343c14e8582120232125c05d0495325621d84311929017602e8e8528e23e260bd86909d0b51ac3ff87fb1b121e8c3cd87e50fd21dec0bd840119b2371c21a901f094a3e7a02ec7a30f3601743f44b3d8bb21e0a449cb3d1676023202ec7fb0e1a51ec16586e700ba522c3c1824b8ff6521202ec05d0e321c343ff875f00f601cc0ad817b080205d422982e906ca524c742824b050a224c7918fa51f6e51cc1a382170c4a3f0a449c0f3094a0d7445b82331296)) (q (ReplayFast.packedGroup 6 0x1642d153b5857e4ed29c7c7fb271d0a8602b82a08a0b0164282450980b21422281c0590a05140602c85008a0f0164283534f80b24d3a40fc7fb103d20763fd881c90431fec410481b8ff6206a411c7fb10454d363fd934c8cab1ff432a46538ffa194a214c7ff085119663fe86588ca31ff432846578ffa195a408c7f910210996350826489a71a7c26946cb8d3a1b2a0a9c05502a5055602a815482b301540ac415780aa055a070c05301c1031602080c48283010c0a0415180aa0542364c69d0d911b1e34e86c68d8b1a74362427b808a09ea141c045050509fe022827e8503011414044eb808e13aa274c04709d113be02384ee89db011c27644f1808e13c2210c7ff0841108e3ff8422884b1ffc21244278ffe109a409c7f91025203e3fc880e901b1fe440652bd80a64af294ec7f325394a263f99288a7ff1ff4a1a4a37808a28da80ac73920294fb63fe9444a73f060c9c89358a7031fec9c0482b9056005a9cdc7fb0faa4e0633b881aa6bb143c7c740a5814a1c72998c5050d3e133c3db532d8f6e04ac993c715264d42460b49090a64f1c4c05593f4a59b4b3493b84a124d54b3625184a525994c7e01880290a991346268854d005217da98cc1c90386027406252bd81fe165495252b785ae03fc0828347273a0c72959c591099a140a957c5930d054a9605280e0a1931a7414f90c8a53b1fd43fb8d7ea5171cb413882faa5131fd471c5243894649ca2e6c3790b99407e1fe901ea3bb1f243f447ef8f9218523f6c7ed0f321fba8c8c1750fd145a63d4913d8f421f92851c7c90bda1eda80fc3fb01192dd63ec86e907f61f9a51bc075004a09fa518d169263e160c98c4a23a51244ec2c1928a93e3015402b83ea93d744f48ee81e12485271e92391e303c2450231fc7c90fc917363a785cd0f0501be3ec83fd029a0f9201bc05d00fa01bc01b89eb12be1b8451b89f10c7d235e27c933e8c7f01744f59399006e407c94e8b6500f201f403d895f0dc201fc9cd806f06da1d4451b86cd2732271c1a282cd0e362a943dd86950e621fcc53c8a5116ea0e043e882710d5646444a989ab132e235c4c489a326be1e5c405817f0c7e177432b8b50938f1eec398875127321fcc22a846b154a0b3c85189c71446514446b89ab133a28c294ec9eb14830db452050a3859e09c41c190a32321407e4f59399202a2872520c3f908ce09142604a3786da1d441708461068a4d749f64a3194821eec3948a31206a28da513c23f098127c6020804508564a6c80f8a27087e27c294dc3770645498e0b393ce907320e446b51e78f3e1fa2518c7f3101619848998a30a31b1a544a788b90d560e8c36690ef87da1f9a560c7bb0e521a543f9894f1172267435783a90c06202a516c69d219127ae56089eb145928f63ea90be93d700dc80a90ef158201744f54a33887a10c44f849eb8fe6289c4f58a5108620b3c3ea9425217e199c22a8483138e19dc3398a33147a14d40c185e328c143be560919714a12b0680a803700ba43bc56089f7087e09c48f38453231a2b528c8c695129e229c35582fb0d9a0d3c3bf518d808a3f643a8807b00f2006c037807d00fe1f549ff90bf231a29642018483273605448c851e7a1de2b548cbc7d52801464695291e9076a4a6a8a3c65f1fe943be01b843b0f7e40543f9805d21de114c8c887d5228e2d928c8d191284a42fc24180430082006c00c86730352071a8c9c3ef0292481a8c8d01516ca10ec3df87f3228f1ca45528a1d228e0e0c13882cf091e124c1d182fb229322fc455c9871155451e5528a1d070609c4167840d11ae26ac45388b905f612841d150ef806e405403d807d00ba0b848a38403232245243d487d521dd4526a008b652802405403d807d080645228c8d01508ee11e45b2801b00f601bc0a8804514f228744f383ef04e205248f3518d8ea21b84363832b159d452653c8a1d142e1b343f6514785c200dc80a875100ba1f649ff838b08e243be2108429033e06bc5b290ef008a28745a8827122662bd432f849524c544ce0208047226543be0208045008e287413890ef255e4ac42ae8af5226717442bf51038a6a4d6a868d1d7226e078491e50c98dc21f5c7f3506b86061c725afc74f0b921e0a567c6e10e961dfa525c475217d243e4c3890e942f09c48644037a1a22d7c80a8751006e01748358a4b159e285c36690c914e61f649ff8b86a1e30e543db50d1a7322e1a864c72d0d2a1f0c21c838107de1aac84ec3a312ab25544c388bea0d7405450b8b5f04e2292a830c7a90fd140d602180470c2140a6167842f27bd4056020804506ca0b5c18e4fe192a6265c4544f518e221e0a5b7d3810f2d00de01b8aef8f3a1e943f2485384e23f62386c2a520290b467a8806c806f011c5af804500ba3f843d087c9165a292c8148a73006e42743a8895f0efe1df45678365142e10e42e88aef09be4a9c0d7845305c211c421440d180da3d4405b403781a21c3401b8fe114961f2459687b916be1a543a8895f0efe1df4567834f06ca285c396843905a20bec454899712a6214c357470da06a2dbc7f08a4b0f922cb40238b5f00860114369826f232e4adc30092bc806f1c3401b50578ea20b84238834c9387111c190470d9fc21f245968b5f01a21c3426f8aef0ea221262e8877c907f1d443bf470d80820114023925d01da) (q (ReplayFast.packedGroup 6 0x10827b3c2e1084d16f67b385bca9c70b94173940692eb05ec046425584aa25d4a6e8d3aa9c314fc32854df899613a2a6ec7db0ea6206aa6dc4612965536639f80c30af5535e3e2898ca9ab239c48c54d39fb61aa2a48c443128525d6a488974a9a31b343f254938bda183a9fdc19f27f525d64ba8d3aa6df14fc0cf865692eb19cc4ba4d15898e1402686c4df0c0e157c5dac903124525d668a86671a521a0c5da87b90f921f1c68f8d391a5e1ca4a68492f925e25d2642c79313252ed612a86831a5232145da4cff84861a42677c6e30fc932163ed85e31a2a14d43338d2f19de34e467f8d1f28aa1f9438f873d10221b346198c850c92060ca494c8592823f6c68687c3190934363558271190933fe333936f12823f6c3f286cd1a1a2032677d45708aa178c68a85352732465c67f8cef030610c4324894528a6103c1c18c84a9a314d49ad865d106e269c4059399232e33fc2188ceea99f04fc0e440d785c6035c1a454cd89d6183aa65c179080534363e08d0ca993091434754c789c223dc03654c58a4a1f92686c71f0e761aa426f8d0ca98705fc4a154c1906e25d29dcc4df277152fe3e387e8a97b05d40a842559a760954a4d54bb84924e22a5cc2cb0dd534d616d842684ab34d45da82551a7529b6225881094d70b1c20142558cce19cc33b8d291a2a1d2434b87cf09f218bc4d086cd0faa095469c89638f8e1f9212ac7490d2e1f3c27c862f13421b345358a6d04aa1f943e48d1e8c5f14d42f1895d12c624f4488892f0c92163c0f0863284ab13e43a485350bc61fd43e786970f7a4d6c4a0893f121e2584495898d0b1e162c4d086bd0c5e032428e82ab04aa18dc41e88a3051152de3cc87a70c2552d61a4834b05be0a82a59c2e1084152c6a548644a95f0e0c20754ad84e24632a55c83d116e0d6a9c1c72b27054ee632d93b912ed52a69ea880aa94f1cc440554a585c2110c21054a3905a21529b7c5350bc225dc3248d0d0306524c9b754a18146511aa4fc0a301c15276383880ca9371d6ca4cc7d51035525e3e5947ca92b113c9b75493889633baa48c6771a75523e1228690a91b0dac1b3808ca9131b343f654858bda1942a3fc46d0eb62082a3ec44f102151ee35494678c0e51964928956a7df14d49f7935aa8c3243c4a054418e762032a14c5e30cbe4ff62998640a7031d649c053ef9282243c2c653db85820a0a9e8c7c70fcd4f3e2f093c58a6a19021b8c37506e202329dcc607124224fa9d0c12102a14e6e16486eaa707137c354536d8e52202a9afc75910354d763ac939a8b531c3c2d45357898e14120a3c16b279d05160a2814726a720ac41849778a6625da8c6c7c323190ede34b83b6a56f01449ae40d18072034294dc7f728c125ce2988972a3cf1fd49ed50a38fe64e0a775c363256d18664f8861894971ff49a9427d808a09f24d5c0f528fd26863e7944093371feca14499985664f424cbc51b277126563ff935693271fdc9b64885887a22124c8c7a723cd263e3fe90a293131fec52549878e724a6a4c2c2c71dd525f63fb946692f705d49e249798e7e4ff24bbc7f527dd25ae08193a088231fdc20846a98d2a1aa2099c03b02651aee34b86ba84eb00f413a4277807a09da139c03d04e5138601f84e089c700fc27140b3807202ca05ac039016902be01c80ae816300e405840b7807202da0a5c04d029504de01d8136819b012c06640cf8096033a06ac04b01a9034e02580d28517013c145428d809e0a32144c04f05110a460278290827300ec09c428f809e0a3a09ac03b026925a63fb935e89f7014427d495193422542476c9ab11d922264d58888908726ac421495b9356256a462c9ab1189005e4be8016914325f4450489592fa2252426c97d109925364be896a916b25f445a485992fa216248dc97d123520be4ca882e91f726544b448f3932a23ca44fc995113d218e4ca886291cf265447d48cd91ce2332461c8e7118522be47388ae90f7239c43d488b929a222a497c94d125d24964a68924920b25344824879929a21e24b7c98712ed13164c384c484af261c12b4953930e2612446c997111921164cb8844917b265c45e4921932e24824a4c99712a5238e471894891ef238c47b496d91c625ba48ec8e3123923f647188fc9297252c4b648b7929622da451c94b1145225e4a58896905b266c41648f1933623c2415c9991055226e4cc889a8f2f264c3cb497593221e5a477c98f0f2d23b64c487968dff25ec37f48eb92f21bfa474c9750dfd131647684c4911b23ac262488b91de1312444c8e90989095e4468256908b222c12b48439112095a036c84500d920f6421806c907720f40364831907601b200bc831002d20ce4198016905f20bc00b482d905a005aa2fc4df0e561f042b280ad0642099c357440d8fee103220ac7f70829103e3fb840e88271fdc209480b8fe6202a322c7f50c8919263fa86488c831fd432046438fea190a323c7f50c8d1aae34a86aa8d5b1a5435646af8d2a1aba959c05925654a9602992a48b9b1ce42e64a3d8ff628f285fc7fb217d511e02994469fcf1a747f354138e7e504a899c737226501763fc805ca8b70164a2f53658ffe4d92a22c7ff28b550fe16b9464a86b1fe4a1f54258ff65092a16c75b2859503e3fc940ea7a7010c9e953cb80b24f2aa06c05528194dbe3fc936e8b47) (ReplayFast.packedGroup 6 0x1a84ac3568981ee03a476a5687873e331ab42c2b105563f2a791c24d1e455a0e07680f51d355a063bd94b8acff3c243138ee0ace703b40499672acfb0444848567b92de59e646e8412acef328c65384df193d59d60768093039a59ce0579671831a08aab37c87d10d6052ab36c76b1f9d59ae35090bcacd34df445c56678d4e3ea2b32c051009a3d0ab31c603198d598637e8646acbf1a84b2ec2c504fd51ee39584df28f5596e7d486011f6959662cf958aacaf0de43c15655929620f2b29c1050f05594629384eaac9f0dcc165877eac83010cb20564d8d3a01dc03a86eaac971b9c3be56498f4a1e74b23c52b0fc953163d2879d298942f6161827ea1531f0c35383a2a03340647cc84a11f25406625184a520313d3e85490bd0c4e3d3ab22c3650efd590e1658402ac83046c04e93f4ac7f1a74b1ec089010e1baab1dc94528a6103ab1cc4f9215d58de0ce8199006958d63808709069158ce26384ecac630af415053d382e24f4ab17c7cb288158b613f93c7058a1b1a210c39105ca1082b15c73f064158a63bc87730e39589e02a805304454fe60d28a4b27f1589629f8654a7f30694173842894971ed49fc42e78e360b941738a4aac47178c32456218f0a12e43f6561fa712023437487ecac3b137cafb561b85860a0ab0cc02f04fd585e3a586e10ef958563ec83e4aa2350a432f95109e0b09c4afd47878f923c123c2c7870e021e12424c7371091268634b89a0a86b1f1ca1a561383d644e2b08c17302a5583e3da864d26aa10a2b06c7670b15582e1c087d311d958260ba8156ac0f256c4ce53f98cb2152c9fc4eff9f563bfaaa2c7d92a89580e26a86a8aa8b1ffcaa24359856a03bc057960306b158160778355015e580ea3588b0ac030d4c17d55ff87161082205c6f90816262aafec96f11dd57eeac1838129ed57e67ed8940abef1aa42af95f5920a255aaf9c4f10a521f92af8c673103557be1628282abdb14a427855eb8f4e17bc3f295e98a5213aaa92c90f0b151e3e0c1955a8f131e3c3c487b911925492af3c2cf081950ee2e1943aabcb1b3c35455e3833e4ffaaf0c6e9006e0232ad8d5b109d156360f0958caacb0e7413953b38a0a14049d995648247049409187b6abbf14ec3ae9536abbb0b7c14d95db8eae0d122bfd51b0dd515de2bf87070aed57661c882e5084d575e35c828aabab00cc27555d3800a02c2ae8c89b0511573e01c80f1106157362b684eaab2f565c41d55cb8eea1dbc38e45af893a08ca2d4c5a90b5d5726abe888eab8f138447b8850ab8b56ec09a55c38a4a141aae0c53f290956fe3ad8483104156f6380870f0af554de39f9536ab7723dc43455b98a263eaaadbc7dd103d56d63ef8757053e1b1a2b8c7070e360c6a1f4c5690ae21c7214ac05702e20464046829502a10f861f487a907c156ce4b088eeaafb226c14540f981f255f2ad8c5c30a0156be09387b6ab5b043c09a55ab84ba09faad4c3ad0519569e1e983c70f6d569613a8897912e213aad1d477109602baad0d55d0269567e0888134ab3b01940358091051602cca35889cab37165c280559990da565e430813490cf225c433559591360a32ac9c3b5049a0a32ac6c0912b195646a358854ab1f02447db558d819e2154a3580b0ab17026c07c80e0ab131ecc3d283e6ab0f0b0413f5585858609eaac1c38107de0e8aac0c7d907c550e60239438aaff32b462684331a99308664d842f1841311e21c842d188d55f604d80c4aaf7037c24255798bc6177c70d5577879a0f247f35575822a052aab9c097019d55c615285bcaadf428480886b9218555b61e581568dbf20f44a586deaad704ac01a53578a424d5a60dc24d04e50c2e185827a93673c641cf8ffa910b26cc44284310876306aaa8c2db2aa21e8421355698b0618caaacc38b2ab15496a9283beaacf05cc0ab55658eaa1c7289dc1e12275558e45e83a4aac31c24213555588b65552a8ac7bd2a29557e23c82e128021ea421454a78f7a529aa93c72b2a4d55764268864aab70e0c216840eaab311c41708428aaaf14cc2b2555582921f4caa5499b88f2266aaa9c37f084d258e3ea8962aaa31cf4224880eaa9f0a7c1f554f9830653e2aa6c12102a5552e1f78381077d552616d84470841551e0a483bea9f310c422c94f8aa8b0e2c3db55438716117c210554184e21f0c355553f8dfa1052a52c38b08be5292a72c44129c954f6378880aaa770b5c18f553985ae0d22a9bc2d70e3954d612a95338fba11fc3ad881caa6303b405b552f8306104a9c7c7dd271d54b613883a2aa571f241fc87e8aa53178432154038eb6500aa93c4df0d5d54961f687e8aa47150c38e4797919a1e5aa90c3610985547e37b8640aa171efc398950aaa3b026c01a54ef8eb653baa8dc7d70d9554661b084beaa2f0d8423084beaa2b1cbc4055513888611944cd55118e5e52a2a87c14909f218caa86c17102a1542e21f880aaa131a5c3e8898caa0f11746c95505859e10dca28550381861cfca80c2d706c20c7aa19d433045153fe1c39442925f24bc31854fd8e360c7aa17c1490fa650baa7dc387081d53e69c8840ea9ef230c3cb499b8eb60b844cd54f58dfa1922a79c4e50c1d34d62238d34862b0c5438e54f182e60542a77c46d104553b61678383082553ae21782cf082153a63ae871ca9cf177c30354e585b6)))) (q (q (ReplayFast.packedGroup 6 0x1c944b951e78a66479ab9ec51f2e79539e3de94e6ade70aacb7956bd812e5af2ac6c0e52b19102e37d840a852b010c14a53b98f824ee29e1c03b27855d8639a9760ae9f05d4ba744e18a3e138209cc16702713a1602a8e84ad6b059cb5a42ff81de0bfab5fc0eb2d7d306e1528c1aaceb057cb3a564f8e72593abb5c1650269575e15595d6aacb0abcab24cef8fae33baa8bc4412a2d54ae3ec952a91131a6444448458d36211212bc69b04ad210e34d8842898b1a64262488b8d32222a446c6991119265e07b8996ae871494ba155cd8a56573235fc5250d7d5da629395ccadcf0afcb73568b8e065a2ab56c20d2d5955460bc814093431d244d0444988925542ac7c0e52b1d0c2e160830aaadb05d4ab65503889a540a4b5c2c712d526263ee8988ac671484b1957678e76205268ac5211a294ace29192b280bb1c1402e53cb8a424f2abb2c75d01be0d328acc1d503b24562bb1c3652a755d862288812aebf1f54a12575d91c2104abadc7df0d955d66275802d01895d5e160827a877b262c46383bcaeab146c07b8830aea7253449b57518a46165c283574f87a60552ba6c60b0c1a1edaba5c75d040a527aba4c04d02c63eaaba3c08b010a1d441be5745849a09d2ba1c6c10a055d0607f859f2e7f0834a4f573d856e5cee0b78faa91e717f47d244e182de18e2004c03f11e63eac00484e0a6c74d8c2dd520f8e221c6c2d8406580ca483c28b921482730e7409c418d831a08cab9ac75f0bb55cae252835cae4f009c2765213894a08ca8f8c1cf2d49019603292110a22485286cc4a304653ce61198883116a0d522e2c7010e220c6a034c8b51105019628584c700d217e4274921700ca471479c91790bfe4852032c50b00ca484c26380690bf213a42b790d90126153c058884720465cd49e586b11096227c2e291e900d6485428f91f1243501a60349726ae070414b8140698a16131c90980692e624362034c50b242601a48e285c523d2019403580932e56153c058884b108e227c811973527961ac48f8c6c123e2093414557358b02165c2cd92192e6a444ab53c2c92d4d01a603491791e725caab97c0a9014e1c7279cc50b098e484c79b8f39242a147c90d95cd0d7e046c02c80470ace5cea034d7272e5e484c2638059008e142c79c8f370d7e01a4ae6973b8e3a029cb9cc2df00695cbe909850b0b223452034c50b098e484c35f973921b217148f480471e723cdc017972b0a9e01a42b3856d0e391afe35f85990a0501a602c806900ca5cbc432884d2df602dc88982f3065247e2b9cd213098e142cb98c56f09d517162e29213ae62484a2e2d72b0a16131cae68f391e6e5cec2c885c52e4e0b14b9c86eaae775cac28593cb098e573479c8f370ace5c9cb9cc2c50d7e1c74b9bc25b04fd5cd60f480ceae67408c7db57318a364852b97d59f026a471408680a700695cb6019827aae57142cb94c4c709d55c9e90a851f24355c9639785330cbe157a742c1731d095c8e37e86f5121e25842c587670d755c863ad848310394ebe69a93af2e3f066c0cb93f4a9cf1984a73571d8a62157aa20c7c728815c6e2918502ae335c645f9866918055c66337866b1c095c5e3fd875b10361e9438e434b8e6a51521a1c34b0e220d0ab8ac6771a2d5c4e3e38810a9cb1b843f6445f8716117ca725711871652cab87c69f09d9579639095e4ae1b03eca4f56b7a54a5adc32b570b86da518ab84c7a107c95c1e3d3879f0fc956660879598ab5b0574ad6570582ea0f2c0a857038ade0312b80d6550db55bfe28096c70a0956be09495aeadfb156cb7dc09101ca02c2b7cc24d051159c6b3880b0acb3084cb2c43238a460c8ab7bd431110608aa2d0d58b257a1682b7ac59f01fe0382b79c6b9051d5bc643e822aaddf0b5c18d56ed8baa13aa191c59b0a010c6618c870906455bae120817cadd31f843db56e78d820a82acdc5232b355b962928504acdf59bc11456e3898e148427456e181e2156405856df812602c2b6ec2cb01195a162f68656ab330574acc9684adb70af420156d98122039406756d78246054a1eec87f04550f5e1eb83dd0f6d5b5643f8232ada7043c9e043c3879a0f0c3db49e98bda194a4f3c9e913ce0232b68c759104156e602895b8ad9f0064010808cad9b157405856cb809a0734a1956c9899213aab63c7550d8d5b160b2959ead87027c050871c800f00ec119887f110221847d5800702695b0629484ec84fb0ae413e56bf8b06033ab5ec1e101995aee0f09572ab2f00ecacb56578e72595a2cac5950b43168438e56b9899613baa40d4811c710cd619483350e395ade104954c8ad304142b480a101895ad6088839d02650bfe17980b285f30be437882fead67013c28986b9107a228c14656b1806600bc276808902815abe019827e90df057c08a81cd10de052a952c12502a516962d292a4ad5b169ca4f56ab81e650ca08bc115022e530432353c184564f0409a56a98a42169c68a56a782164e12b52c09701995a8e39e879d08a2203ab50c95112b95a7e248848920395a7605193f4ad171c54b45558980aa015cac4569b80aa04849fa819102a13b560738ed4ad170c84b45831ead333ba40b48fb4ad2f0574b42c10f02951c36b42870d1ff5306e1cf8c1aad2b05b40b28f0ead27219409a5691808a0104190568f81da5a3604980aead17) (q (ReplayFast.packedGroup 6 0x1ed4bfe85490cb15e1ebc197870ca162ae0ce854b0cb162a639c831eafff1a5cbff44238886108ac53c2d706c24bb2c52c72112dd628e277852cb1434df4a97589f8386072404e81a8b13b03ec070589b833e34d2c4cc66121455ff61c697fcb12f562c1a3579185ae5e42c3ec5df30f9625639a880cb127513c4be589191b21e4c9b0588f90221e7c3d0819f084e1c6c32b588d8bbe6032bcad37d2ed947ee0b89794a2a349b48fd81d522a1605e22c9816b0eb1fdc46c9874b1170a7c1a15739a7da5ce432b588991c21922c43c72d2bf917562ea93aca8371d44a0d40b3812203940595885831e04aabbbc7512eed620e34b85352ffd62063fd875b283561fe3fd875b274d4d7e33e935eb0fb1a54c06587b8f3a203ac3cc2cf253561de0cf9354af9719fc23d81a52f95106e20d871cb0eb1e4c4c5478f88b21e3ac39c459081961c60c99558b0df14fc9b893ed2e7317cc2fa97390e394a6e29a818308b219b494d586d8a4e13c2c35c44b2e2161a616b8978b0cf1d4c36244238326108a9dcc5e1277161962fa9370b01719d432987a70f6a08e4c24847d2c4e602c1f1586384b20c72c30c53f0af5617e29f94d8b0bb1a5c3a4853512dd616e10f93d301f206fac27c2b52ded6116330865d1bd15f862bd97e10af960f638987b6afe70e1c3de983caf1f065433a86530f6a589411c98492f5e0874bf9978b27a607040e183132f1e613abdfc6792f7d4dde09693d307524ddcc225859825a0702c2bc7550d8961563de87f330a7177cbf7578daeea5e34bc147938df21e4c206583d8bbe60f2c28c82b108d613e33a978b032a08e401796252f4a087c10e80d902aa1a2404485dab09b188c4c6584b8cd2440ac24c04100860702a94c65d2a515ec632e97b0aad305243e9956903e9551e3e99546af7f170cbdf584788ee1092c22c2670639610e3eb86c4b08311dcbd2580f89be603ac1fc89f051960f63e990a2b0770fbc1d25839851660de4508882b06b1b34ada583382fe556ac18d37d127610c432e938cb05f015c02c86cab05b1c6c18e582b8cba60a633693ceafd71784bf545638a66158aa39d4730b75609e22393fab04b09641f3503ba07608aab38c09301da59c2c11c1110265608601d803f0c11607e0c197ceafdf1a5cbf7581d914620cac0dc38d2f1d60662a286710ca9605e0c191a1302b2384aad5813806200cc878573985c65ce2b8ec5b52e3960463e983bca8cb5194357580f8c12555c09680ad037d60363fb838720521f4c5b7476189be1f0434a85330cb61c947ed890312de4e0c3b0855eb0170a64bc552e988fa4ba2c04c9611341601e3009294b00b115ca7d5803abea555ac00c1950cea194abffc74912e1555e32d9556affb0e3c01a57fb82fe104abfcc6fd08215fde37e8412afeb5d748d057f3847219d40ca821d043e4f4c07c81c0afe3236c32386f713195fbe3e7898ca89b0654a2657ed82360502be2c131074949fe3fb893f128a2634a2986f90829468632d97c48c5f13e431789a0a33b49fc8ce91a0afd714d4323544d8ce651322d6c53b0b595fa6ac581c4afcf0b7c14d8264af535ea40d457e5808a010418c534d8eb611fc9a657e38ce65892bf0c5cf09d95f7e29d857aafbb00c40d457dbab5e06a2beccbc7085e2e82be0c65b2f815f5e939915303aa480abeac5310ac95f4e08180c4afa31ccc4b75285a27247640f69284a5cf0484b8244c98992153293fd1a10bfe180c973520ba282478c0f69296a33f467c90c81dd2225467e0ec81d522c145668ac920aa33b46742fe919ea41749fc8eb81ed226d45668ac920b03ba44428c5c0c3039144068bb918b03da4402be7c5e10cda14d432457cd8cda25da525c1dd221d16b62e185ac85cf0b9c5258426af9710a4388871b10465f263d386588ae715ac2b9871caf831f0426f97c12f8b1784be257c79fb6240ca2f57c58a66191abe1c8ed129d5f06afc86aeaf7f14eca0b57bd899213babddc7d70d8d5ee60e4810326315ede8af928303aa485ab88c4712e215ed626484e8af671c3c32c554f8d9e3912976c29f2bb54ba63ef954ea3434bb48d0860125d15ec62f08646af5f01540298220af5b042c1be499f933e1c6c32a5447868a511c1a657ab805a038235ec74909f218bc35e57a9805a17dabd3c7f50bc2262abd2c67901be087a0d3c38b2ab2069c2f98619053200d2bd1d2df2336180496b57a1871611cc21454178eba505abcfc2e108ee10a2bcec7390f055e6e691845d17f55e660ba8152af2f35dc22b8d22af2b04640a95793870e060c2f18b6f29f55e463a883650e721dfc18d86cd04ce1aaabc7c2df05320992bc6d5b526a21494a2d85a30cad1aae39487bb0d555e2e33a9789af0658dc32986550bea5e1e2a58034af0b0a7413257838be6152432857818a7e030c39f857ca72f174c9cb577f8e720b6c18d567b8fee59eabbec42d0e425de441c976caef71f5440e577984e20b3cb00577785ae1ce438e5775a6a256d4bb9c5250a0158ae2e1853b29b1561e39f962b2b0e0c7aa58c5330cbe52c2bb8c81310221c043cc881ca8df175ca37576f847e11ac25f576d870610ccaf34145809a0512003c165000d5b2e0af96ca822f17ac08b55e18dce5782b69c15f2da55ace15596b2a78305949e055b18a4656c2317c66d0c5d4cc602c933092e7) (ReplayFast.packedGroup 6 0x13e434b88e926c24fac485960d13414bee8d5860325f53c8e0278f22a8571d34a1557b3af66208acc7c1832a5e1e54321598d8bc6060c324598b8c92251443d81f4b31310dc62745038a4a140abb1c7392ec5661e29f8574b30b2484a73570d83f25c32cc1c2fd01de0beacc0cfdb270565fe2d98690897711ac25d4969859e25a2cbec66d32f165ee3a88365325d0bb637e82ecb2f3440c32e94a8b2ef2384c0f59758ba21a42c65c7d3319565ce2f084df0cb61822c01c4df3006549ac9dc6cf134124be3fb838702921f4c497462f8f9e18bac07c10b0bb55e4633594289b1f19849c18ef5101536362f0980e9b17137c9c187672e49360e3bb871c9af7091425e4d718e9a57c26b2c79f0f3219ccc9d95f09ab31cdca0d481f88f619ec40f44818cf61202489cd8f2732244a6a4c74d18871f54af84913978636346a488251b16363c3a687d52be235ec4898d7127023594c258837134e25047ed865d0f7a360c394880b085610f4bc88c4297872f0ccb08d8a9787360c5e189131ae21c846c7964f28821f1c6bd8d59101a1fd44bb85330cb6137cadb873d1282310c481876105db0bb42b25921acaa1b72adbc9772bf2549a5e1cd8f2b6e2f0cb27866b1af55f6e26a860ea70b5cbcbed4ced820e0df264bc1211533028c0d44a97827e1842489ca97153233b46c693850cce363c3398d7b122635244128d8b0f0e1ba43738d830f76325cc908690992f17446ac8c972a21244e9cc8d8e919b23344894c978876325acb8c5d10aed4e166c78a9715321e1c3ea87c90d161a1c3f4817b27095b7629596dc99db65c43e98ced1b1d65c66c1869528aa1cf4621940f0856363cb278d7b0bc61fd4a4b8d49192e1f0c13895fb19db54cc676596fa84a1e6440655b7a72a363a240c4812b6d65b633d975eb2d70fe43ec87e887ef05341fb83e4b2d317b4c00596784c60e52791c2a51e45659604880ccb2c70c2413e59618e6a657e3e3880cb2bb111cc23595b83265e7acacd38309be600ac90c24304820232c3bc60132413c1621c8f04932b61dc4ca4875802e21d40c4584785c2064cc2354598e6e5e7c3d994592835655e0cf9818b1bf542c21f827131be268aa74c2e129d165562f186692789654e26a812d0c2d65463349510b25f1cdcc97594f8c2217bc275594d821e565aca5c53312dd649621a8431195d17161b985c4b1071fd4c41541b8ffe506ab5ec0e92d79629e23398a6aa4f1f04a93442388c6108a9c1c7c127055e161c69784aa831cb4aa050bd84ba42f24cac44b033e109c3d09925132954862269520addf0d84b7744bb846e12ea84ec72d2a8209c484e594988a21cf440a564f8ce6651c406964f0f321c3caf859478ce61c043839945abe21e9c32859438cf65092ca0c6612fe554662269518b27f1d6c237593db1ca3162c9dc70f0ca164e633995be89eb14c42da87470b1a162c06480cb09e964de0ca86750ca95dc6227846d2ee164d622698f6b267178432e951f10161bb4377898d127e4d6ac33c7db30cd5076061941cab7b17442bd85772b7a14f4b608848b2631d44424592f8ba21e0ac96c93f128a2634a2986f90825639639898e4a9c319cca70592b8ce651fac94c43318f9649e40d93ab103d648e0449922976b2ed42b2441588ba1052c92c707101d648e04085dab243157c2d9868ea6bf11749af591fa6fa104ac8ec195043563d639c977705ae40541b28ec50efe1e0cc7a8570b23710b41d1553f91b224f4a9f56458e721d44b2259198e9e16aa9d3c7fd0d3a1d5c9d356038d9a580aa91c74f2a4554fea9f8648b22f0964b2e59158a8a19c432c59138fee0b3c393896eb2231724c87c6790d19643695e943eafe305246005353847e5fc227ac4f526a5642e1b68a2788d6289ac84c2d70ea20d941a2430d8ba20c32c83c751068d641638d8346b207633446e59018e6a257aa4ec6970515195632986550f3e5272c7fc6710d1963f616b8346b1f71c1c387877eb1f3091425f430d8e6e509a180c301061a1c72c7bc3612edd63d6162946eb1e717443c258f186da5dbac77c36d098563b6279858ab1d702ec0c881c4b1bb02ec2a0857aafe311acbd257c982e20552b27d64f1019598601198dca6bf0e1c3fa818331925fc4b30467d8cfa1514be4935eb1d31ce43bf58e7a89e1032c72c4372a0a513ea27880ab19719acc6558e38f3e1c1c32b586582b25034c3258e185b25972c6fc8bd074563760398140b1b70b1c9db58d980aa014c10c5563aac6268a117c185030e08bac6bc2f72aad593e3cf86508b8b0b0c2e2964eb1ab113ca1a422f802e08baa8fc9a3133a263449d951e845f220c116c22d00c208baa5ac343057e52d2c69c17502a963460bf9370acc3598420a58cf850a0ef2212c2e10896064c21258cd8fee0b3cbe8c5312fa1632e22e83870fee17840c198c90c92264e37e86f716de264ac64c45d070e060c93f48eb8e5a23aac63cfe12515615e3ef9856b18b0e0c1d458c3869e0fb426058c181e63bfac5fc2712a8262f64aa83a8acd30e0c1678271082659a41d4542786da509ac47c44b311d4e161658109270962ee49f8640b1731c6c1a458b7a6fa253ac49c4373126529a4d4c1830cba4d6446f9453106e26a440586ef2f6162d61b683428443037c11058b3802e220ac58c739063962be14c83e2b15b))) (q (ReplayFast.packedGroup 6 0x51d41388a54b0f717eccd88af52cd6451c24387150e0661eccf540378e0600dcce859ebb36266dc2fd87031442114c63e99e9110a41d28a3c4870e161c54381914706de0c742298c7d110a40743c184a502123e728a3c48705d2114ccf2843d1fb23a34179836f20392bd62fd87a50f6611c4aac89f115ea5c7c899d01514392bd63d287b308e227c4aac99b10bf6067cb8f91332cd629445c38b6516a22bd41389146ac0f581c4d059e987fa578278ece771f260bcc7c34eb39e3a3acc0ea8f58b3cf1ec438a87b30e061a8434f831d037a02e40da956ab3cb374463e8ce31b2a10bc4298fd8b3c731f46ca842f1ba16786b8f8426b3bf0abc1598fceb3bb1c2c3818782b33b14d4cce435d856603cc1ae59dbae3e10a2b76c0470d3e149cb76901eb3a31c2c381877d2c92042c80f5667acce3e1ace4c1b703564c9ace2c211264d61ee1b2831caa9f553c720566d8e0661ea429ce4104e231f22fdd9b30bf51a4e01e82af1dfd17ee429966d104a214ccd8966d0d3a2bbc16599c9297214ac29499db338a01fcb35964d0d9a0fb438996a31c52338c2fd86932116536426f8df28bf71c2c38987b30e0638a467187c10d264ebca6c8d951be610b41c1938312b2230c1d2812d0bf51a4ece88c7c8bf71f0434e8e450e161c4c3d986930e064ebca6c8d951be61fdc1c184df27063c0c4a785fb0f9e23b2cedc7b10f3a183ace2d66d10a65a8c4128e40ad471c0c3ce880cacdb2bbc42999b12cda5a8c6e88dc7195e1f0c39099c50e261ec434e879d297214ac29499db1a9e10d4a6c8da11b1e183c6db59dbb362214cb368ad915aa1c2c38987b30e064ebacecc383086a0e8ab36ccaf2cd667146e3869d189e09c47fd94b905966724295837d2cda3fb2ce7d9cf195d675e7798601204d6756381879d0376203ace9caa5143a29442178353337967461be835304e23f3ace7c2711ff567366f999cb904a3682ce4c69d338f021404186ea8a071a7434f8502b38b1a746e386cf1b95670e0d9813d037a4c9ace0c7a50f660cc419683e2b37f1a841849756b36b0f6c1a4485390a633827efc27118f5214ecd88b7f10a6364c5c1870b0e261ecc381869d07f62bbc3758085275e66c4b3588531b2666cc6e78e3f18f60df41388fcf092611c47ef5563afde236a429d9b119c238fccd98dcf336a0fb4429834f337a31ecb518e472ac65a2cb358b8316fe1c54350869f12f202e46f8803520de197c71b819927d9558e42999b32cd60ff4ab159bd87061f0c1678271251645241d15563b36e558acddc7130f621c0c34f879d0a4e15eccdcc61309dd66de3668aeeaac733841c18e3f0f8625ac16383ed1b9e66d45c18b7f0e261ec4381879d213a31ecb518e470e5266dc046850b2ac614ac29485751be2363c3078e26aac738fc3e1838307da373ccda909d18f65a8c723872916fa2e0438987b10e063a9c7fd826f33763f1ccdc8f192ac60e940d988bf0cae3f6c71b86a90cbe13542be8df0b3771c4c3d881af0cae3e0c71b818304723052cdcc72902ca03b47d5943101a2212c4328d8f015e5dae005976ab36f38fc3e18383336a42741b18c7a90a7214c1f699b31b9e66d471f8b8316fe1c2c3d887150f661a8434f966b19c21f0c1c199b718f60b3c1388fcf074622e49be976d0826115422c849102fe0d141a48c151f0e0f3c06d81b92ad566de71f8ce10f8666cc6e799b517062dfc38987b10e2a1ecc38186a10d3e5a8c18e8e47018606d405c81bd0cae37c401a8e370256053c60a866b2a21214ecd988531b9d66d621784313369214e71f87150e0659ac670831b085a214c63d59b598f65a8c72359b387f266c2b4ec1212d3966c63d2879d0fd166be3d2879d0fcd669e6db88251c4d667e38487110efd5f2e07697a182ca08a2b68c5330a6a365ab12c1932f412cb64128b2caac7558c405544d8dce1ba4046543d8e9e0164029853b2879507e3a987db305d2c3e3a787070b261df209bc6e13085004609b801104ed0b9ea0f944d05ce391c5c18b7f13292c365878b0d00690b9eb68941f289a199c5c18b7f05ce669c6e742e7982a0b9c337937f1c210b9e0cf866716fe2e0c1738e272c4a111c6f88c7b0cc25f2caac8254af97338471387bd07020fbcc6f8e3eada35134a0f8667039611dccd754a3a946033aa26cd93283f507c241944d178a19f43378d668cfb1d6433e999f26d1513623c941fa89a199ca0f544da89a2f14333866f2da2359abd9c1a52f961ea43da97b2b35f364c60a8b8316fe4fe229bc5370c9166b63ec898eb3572ad455b808ca777148c9dd85db0b221c72cd4c3b50519543608c950cb34f067c22182e6a35b4bf48d68601261966969a8945d2ee95fe6bfc939288d3170c343442588ee10921fbc46907ed668e3ad95f0a537178c94d54ff88ba53facd0c6732f1156fe29a995528c2163a340c6812b7d14162918504b07b0e0c3df98e6a7d31f3c9f446598ffa60f432c599f8f4e193440d54d78bc2535accec66d0c89629634a98a48ac71cbc32f8562b3372694ccccfdb2a81665e39587bb0cbe202a475c6950fee0b3c47552818d961b1c266977287230b1413d42e587220b9421452078a7a35628fcd15b25020754906514fa3f207548a75157a2ae075490353e98e924fa2ccac1932921664e2319444b323027401a560d8e92) (q (ReplayFast.packedGroup 6 0x57841d68f3f20f24cc6b4b834903de075c0f190951f523dcc07d96ad340d16be8039a011e7e05742d7803b009e67a441d99f333f24cc484359f981ee03d48138fa9058e67e2998da011e7e4cc42919a07b40e422a998da011e7e1e943d987ab0d3a1e748459331340f189c84259e98a161e943d987ab0d3a1e74845851133d16816d029086b403680483c9a07204e0b1c0ba99f3095e100ad03da0120f205d4cf9870b0e2a0d3c1a3821102ad681628d908ab40703dc249876b06b5680622a87a50e1667fe40e8036b3fb3ef457759f3a00e67cccfdc169211567cecf985af8d42018c15282a705563f948139099337e0c2c2d78e92b3e70eb444e966b2df23f922bcd9f3025a1c4c3d887030f3a07540f681e11f5242547b981af035a5a8c342905b0af2423c309908b0bfe26cc4048de0abc30b1c34e86a105420cac1e7832d075a41e479f8ecf03d65a5a4f6c04f009a401c1e78f3e8b5f416c163887f015a1c0c3ce880f0b5e3ea40bd84b9020e59acb458fe506fa0bdc1cf89ed2bc167e60bd84b9080567de1018156b3eb0fb4cd859f386623b3acf8c1bb20b567be389870333db15d407c59eb95ea0ba405759e9a6624212cf3c2a9076a0a22cf2c19127e966d63858715336a5a02cf0c0e701e63b0ace4c043339151d60219474b3bb0fe48a359b3b36607340e78eaeb3af3cb408c8ef2b39f014c02b834cb36f116c22b8bc8a8f31a7435082bb0541037606e80570e161c5423b947901bb1ecc06e59b39e42078475b592980861a8434f80a3023600d2c73c723316f1ca471f587b859e639ababd37d23195a0634e86a1057e0a82b33c0e72ca60332b2dd6a52ca7408c43e8228ac9b3f0c6ca992919c500de01b99b0ac7f02240458402aad755ac84d549fa93e3ebab1cc2c70e261ec4381879d0af6184c08193b6ab33144c28890c2aad742dc35c900ca93f3e3435c8fc6a8eb670c9e951478d3a1a84b185081a10a1a9c7f540dd81ba5e7a7fdc2c72f593f7eb2d8ee8876f599c7e341a3893612747c940dd8342068c9fa403795de00dc16580dd2c7e0edc2014fd99be220946f94f838f82451a72fd9a71c51209eceb9032876f1a7401b86a105960a843858715076e209c254834490a73bccb3e8f64904f0edcb2f869d01ba52e4295964d0e2a1c0c3ce880f0636209c429901d20ca3f643b589af9c7e3f7c670485390a63f0c7f68fcf0ed6391a413c07f0c3f1c543d999e0876f037434e94b90a5612e4348437b9a7a322421a8cf281bb1a7401b86a105960a8436687030f3a1d7c7fd8fbd076e4204200837b01ba3e0a1dbc0370e161c4c34e805500a601644e28a7d16ce2de42d58b1909f2397c84d900b1da642847a1851b050e03ac30f9749076e26bc3dd8826a10300dc84093af859605ec20150819ff63ef43484ffb8e161c0c3c185d90d3a00dc35082cb05421c543ce8ec5068a3fec20084a91f053fee165803708061a7c373870b325e1ec416587030f06176438a8ec5276e1a7401b86a105420d141a38b5f0f4a1ecc3ce807b232205ecb2f8ffb21024ebc242820b01b655aa9d7c7150f6611dca4f8426a1031c54385834701f21c2c38a83452d4641d6229841903813fee38a870b1d8a1c0ccf3831a9f7b1a7429596809f07203caf04f1985961e9434e879d297230e4cee4d8f915e0bf259ed541316e5db257ac6a12ead26ce749855b210d17ee7c982f11f3900deb518af533662b5456c8037336217ec385870307fa51341b78b3c81bb1c2c38184b30f0500de57a99b1336e17ec7de80371ba2594c4d99074806f66c4cdb85fb0e2a00dc06e965320ea550c7e140dd806e2bd4cd899b71b8e313cb3599ce806f2bd4cd885fb0e161c4c3d9870301ba2b6456a93af006d037638a870306ee594cb35831a806f2bd46a78ad9336266dc2fd87150e0659acc92907501ba3e0c0da803681bb66dc57a8d4f324a41d4cd8966b15b217ec38a870301ba3f1c0dd803681bb66dc7de8f19022205fc83a99b12cd62bd46e387bb0e522b5456c82e9075a05947fd8bdb01ba3d54cf39599029661ec6c7886d1d4e51aca9840dd95ea2b5434e8dcb15b266dc38987150d421a7c0a78035017202ac06e85092c7236b27fdc1d1039a42041e58f549f7b2bd4cd899b70bf63ef4b358ffb2ca6371c657827128ea313ab29c70b0e0612cc3bf5475b3623ef4b358af50bf61c543818ad9037a00de01b831c9f7b2bd4cd899b70bf61c543d990752cd63fec7de81b1084e214cb298dd1324a353a429cfc310a6338a7e1d4751f85594e38a870306ee0c6aa3ac43f086e32727ded9b7336259ac7fd907515ea1c543818ea706420bdc6278c7d1846550c7de49b3acd626cc6714af5a8ea2e2c57a99b10bf61c2c38199e533d2040cb2959e5a8ea66c4671966b15ea121ccdb85fb0e161c0ccf589b333ca41d2cf5d47519c62e2c57a99b72c8206f438a87b320ea109c2168d94a8eb51d457759e58efe61ee18781b52ab2114aa3ad4752e2251d457a81b52ab151d6cd882cb15ea01041f685fb07fa1b9ccf2834f0206407ca3a836514aa2884554987b33796796cd88af5008217ec38587150e061e0c0828ec5203d6746746905b0ab24192c3dc431087a31228a3c7291b1d2bd657a8487336266dc2fd87032cd60fec1fe914730f60ba422999e5087a41d47ec86e733d2) (ReplayFast.packedGroup 6 0x42402580c700aa3a140b99327021a0464735959702ce3a249d682c31cfe39ec1268fb72bae216e451885a81ab3a4c29380c7008e3f9406a90071cde0154993898502323a240b38e6a81ab149cb8785f91d26031c0238e731d46025c06a885710c6401c7378055264e043408c81351cd53a8e0f486851d453f96293970f0f621e748134c1f89e614a47f280e501d2307c7498f6d1d05307e34f852909d6031c60f50078c4e3a7a7f2c69f2d8213cc06387b10f3a401c04880971fca3a4c73990278356184a803c0c709e61a7c29484eb0a9e3edc42a946b01623f947fac7a50d3a1e742e894b90fd13f9634f852909d6307e38587130b563a6c38987150f661a84a6c81ad33aa06ec0db8391084e41947858c1f1fd93db634e8f6c9f7b1444b9d4fa98d3e3ec42938e9309d639dc7b9c54f012203940589733108d3db63bd939a9ebf0f3c8a34c8f8a26227c02587b10f3a5cf43098f992cd63e1c15897491e4254341d683cf2de63e322ddc5bb1f7616ec64781329e9f42ec3138f4c9e7f10dc4054f038bbe1822647c71309e61c2c06385b30b56323c7004ee5818e3802647c7130e2a1ecc0d699d5037606dc213906f1e263b3ca6c86a10502307c7fa45bb8e2613cc38580c70b6616ac09987150f661a842dd997f1c0206b4cea81bb036e109c7b68ee51d9e53641408f5f183f0e7c6478cc1086e307a767c7b10d3e1e74cdc4e018e261c0c34f857b09de13ac03b99bb197b04f4ce449158ebe1baa42ec8091f3916ee3d8871302fe195c04b84f30e16031c2d985ab0a1e03ac023869f0f3a16ec2a784ef09d601dc2948613122a5afc42e891d0b7e380432f87030d3a1e74ce1813d101e67247038cbd1c15380634e8bed1bfe380411c8cbd8d9e3f1a48ac7b10d3e153c277879d09d6184c03b8047122a670c09e99c91f3924563d8871302fe195c38a87b30e061e742158427101e24546b481831c05245632f8d61086a32f22ddc50f01d6025c2dd973312293a4e34f85272e6121667a788590c4218947a14859a14218ac7a445af80aa04842d7481bab2202ba099c1331e061e743d8860f10364f4c79f481b9036216484549b393662bd45fc8dcd8cbe2fd257ac65b0cc230024d9cab717c219745ef481b8d22423c0998f030e261ec438a87b30e0606dc0d581b90472195c2be8f7320b659b4213881b1366202455bcde71aba060c5f3481b8f4a1c2c342881b006d21663138858956b014ca8e48d582324fd2450c161076a679c1fa88a111a927b60af822a90db014cc944859a10a141634e869f0a0916be350869f00826642099c13333ea411a281c2f303f3024c07780ae826700ec4368503204e07e47d4816501e604cc24399dd200e67a41538efe8af31cacafb44b181e6484a17ac091015d04ce0fc8fa90a06409c25296a302ca04cc2d78861025a1ec438a87030f3a423c30b908b0bfe04d455a8db5156e0434404971f27ea59ac82d809d063a114a0fcc503204e04cc25885af28d604240d781ad20b63a4c17a80ef015e023c0488ecf2e8207e484a80e10b364214310908a8a0767f42584133896216bca358f7302663a4c2bc80ef10b25a32099cf7310da12c4099966b1fca67a428182ad0562409c7de909890db013c4f69147200d04cecfd99f1022216bc4308133073e4cc2281c4b10a0615e6cfe90268a073ea40b28f73007603cc7d588570a0647c4767450380763ea40b280f31ee60104258812d0f621ecc350869f00a6026c01a812b2cb242540e984a5286512c62d788910076140c803804f10da15e481382a709623ea40b290870ed668147d588b3094a0d6a258c5790a061c2c38a8345096215e481385af1122140c803886d210e51ac385870315ea3a4ccea81bb20b6423c3c1849b0ed620246e64af5815a2164cf980b690b31a8417482f32b0a3f922bcc5af1122140c803886d28d6216476796ad1d2602442bc8fa9015e0ba457a95e11fc915e642c8ecf2d5a3a4c04885af1122140c803886d009e6814a35803b02ca67ac7f282a51f56220411581db20f2072c2bc81cf1e7e4b9c7b956ad90b23b3c2d788910a06401c436804f340a00ec350830b1fca0a94b5681b51ee6025c0dd8fa902ca073c7d5885701995ab6350830b1fca21641638503200e16bc44888610e161c5482d839f18360ba4b56809d1ee60444099816502ba3ea479f84b912f60d32b56c7130e0615d4be948598b5e2184029966b1fca21647d481652d5a010404d93f5021a67b482d99ef873e04cacf6c7130e060c3ccf656ad8a06401c2d788912cd63f9442c8fa928d63a4cb56905b096667bc174953133e726cc84759ef81fa0b1c198837d147a00da42cc5af1122140c8038fe510b23a4caf0d5e120b65ab617b8c1aabc33a4c2d788910a06401c436946b035e3dcc84789b32dbd21660dd99ef10b2416a436d0870d4203dc07580f101ea409c7678e931f5206ec18599ef20b63f9442cc2e91835140ed0290870a0603dc0759027065a3b3a281c503228e0f3c79f815d079241e44f6803b1f5650c445988712bc2680c8134503a28e0f2483c83cf1e7e1a84436887110b25ab4813832d1d9e07accb280d31d2616042c1830b210a3f9428182b121315ab61569331acd63f92436d147079241e41e78f3f075a1c2c38a95e1266116be385871510da16bc8a383cf0792))))) (q (q (q (ReplayFast.packedGroup 6 0x15c3af8e6b0fce12648588ff121423b64808850f007a160cab8449993563a8c84d42f181ae1ec434f81332d821e74309813d027e14a427580d50e261c0c2bd8f6d05e21264819816d0e1a04cc29487030d3e13ac389857b0d3a16f42e894b88e1b14a47b690330d3a055479693570bab189c81645bd826614a4381869f09d61c4c2bd8f6d01aa3b3cb60813d0a9e089402386a12b1200d404780b128d621fc80c82328933035c09985290e061a7c27587130af61ec4b60879d0c2604f409f849900aa0554cd885290d3a5bb4a5c44998266011c06b85290d3e13ac3d8879d2d82184c09f965f0e061c4c2bd85bd05e203547b68ecf0a9e1a74735935709323fc417980b7109e22dc2ea904f093e0d522eac69d29721d7cb9545bd9eda1a7415199df055a0a9c3758fd50baa3f2a24cc49905e63c9c3138fea8933599406880b70a2251ac7a1887f2cea08cc1158f770932075443681b31d950bc606b81330a521c0c34f84eb0e2615ec3d896c10f3a184c09f869d1d3e0bc473793571da90bc609985291eda3a0cb2f8e7b055a03540b68ecf10a201542de94751d1a12641788f388b7b03540b681330a523db47418ecf0d3a03fc36994391d320b2c02885111d120a5624f8efe81af035409980470f621e7470085271d265c3c309813f027a035c02a870d02aa0a5407180f301da02347338e83058e670214ac133008e380474987b10f3a149cb878613027e04f406b8155075a1c3434f86a100aa00d404784eb0a9e035434e829500ce05b44318ed91d3e59ac1e786d301623fc4808956f10960934c1f42958266011c70087b10f3a149cb878613027e04f406b815500aa1fac14a85bd23f50a5634f8133008e015429384eb0a9e1ec43ce970f0c263a4c06a87a50e161c543d9869d264e03fc369808d1cee0a8c703829507c60b1c1a24e078396381c9e388512dee01447bb96711d31381e3d287b307c659ac4288cbd2ded1fae02a81330a4e5c3c09e813f1d26011c3f5969b338a05423f5c7a50f3a0f2c3f5470d82663804293970f0f621e74309813d0d3e1a8402380d700aa00d427580d5044a031ca3a98eb23f5035e0998e010a4e5c3c3d8879d0c2604f409f869f09d63a4c02387150d42381c06380d7050228dcce1958681af035434e813326ae39dc73596651d263b940998e9310a20354073869f0a4e13ac2a780470e161a7435080912df6212c4238fab20460a8c3868057054200d404680cd0216035c0ea99df07923cca703c69d0266380429393572e1e1ec43ce8613027a04fc705886d1c0d382e0998e930d3a4d5c73b8ee51c0e035407680390d3a04cc29393572cca1a7c275854f1d26011c350805301fe00d4046808f0546382a772ce9f1cde3b563138e989d9f03cc0768e829c1739ac7054e77ab32428428f90ae9cd705b40af8f489c1750c441d888328d608ac0588e6f039a39ca703ced91d5e189c7694e0181aa08943484cbd80a2013c8054c8f9e9e429a62fc08b00ea198a431c16d02d6413a428c03d007239ea3f3c0f51da9198e02387b10e061a7c3ce970f09d6184cc6e813d27e916ee7d18f87065a3e34126810d1dd21ec43d98f2102560ee40da95d11f3a217ccf740d581aa04cc2dd86631d6d1e0616187e68cc71e045778e931cee00e434f852709d6153cb8785f91f7603fc02987b10d3a1e747b68f9301de218c7da861310da3d64b46884b10a2238c331863d1f82167c9e58faf00a2597c7c382ad1f7a3e6460fc2cb276d218e35082e907223c723c0caef0d3e14a427596c100a61e9438587030d3a1e743f494b92c721e0a369c59b279516ee099869f15de14a42758ff50a521c4c3d887030d3e1e74b8784eb0c2606dc2bd40d582661a7c06a85bb0da65b0457746d38266031c3698e011b511b4e099869f0a4e13ac7fa8aee8b771a742c093cb1f5e160c7d8869f0a4e13ac2a78e931cee5bec425970f0f621e743098e930a4e5c3c0238fb50b76189c79045bb827a04fc44f8e7701ca00e406386a100aa670c9fa93272d160644b4d8281191e0eb47c38fc71eda66d47c98f8d055a5be206ac13301aa16ec7d7869d26ad16ee099869f0b76149c749970f09d6153c3698e990bf2031c3d8879d0f023d0c02a8cbd0c251e06b7d884b10c65634ad68f7703563c22369c69f0a4e13ac34e85c3279516f60c799e48b77031c09987b10d3e1e742dd96c11c02184a2ddc0c71c0216ec063870b0e261c543d9869d0f0216ac8578f091dca3b3c2a781ad018606eccea905f084e1b4c2de8e0b122610dc62f46d39c0e317421b8d628b7b00ec28e80eb00961b3c36985bd02d242823c0c7b10f3a184cb1945bb8d3a4d5c84d40d5818e04cc2dd8fa9183e03543c08e01836e38023c0cc1f01aa42dc28984f30e16031c38a8781335e39ac1a69479079e42c4751c6271e8939ae063870b1bef1c541a447819e161c4c38580c70b561e04195956b0d3a3c2c8588da91cd637da6d4c7b10f3a184a3c0d0b70096031c38587030f0240bcb4482b51b5242c40b48e6b1fca565c7a2810d04025c12735c5ff216936a685b824520961da42508da881ab035434f85271ee613aa06ac5272e1e3a4c75380d51d063a8c82381ab1cd5411e3d8879d025a184a7f2c15d32993a8e293970f0bf23a4c0238ea31f6f401c7374ea39ce6025c15a80e90a26) (ReplayFast.packedGroup 6 0x197440589a51fb64d9c0218045232a180495d4659a2662dfc50e8659104a2b52436c73f06391966226865890c71ca43988a0e90bb1cc4c3d481b8122039440d996490b31a544b888a7251521463e0947a90472d945bf99d315a9203eaa08433318d1a861c187c50cc21cbc35047e789be4d9a350c435289e103a32cc3612fc9185ec1889a9133a54f230ac45105ae1cf4b4845fb80ae014c38d870f06991756b7d858328e516ee07f85ba8a4b0afc29286c10dd516f62909728834306841c9979e8b77148c2cd85da8a0b559443396b48913166c68a440783ce5a921dbc1c103860c5c062430b839a057cb37422d8fba4e020d1c5b30d0d052e395961c81af035c06084d50f621ecc350879d0296068c79081b7035a06ec7a68ee10c2e04ac79b860304163abc074822d1e5a3d541858f270d4e5a1a116c1a301d603a47a285af1e59068e0a580d70182135438987150f661c0c3ce822d036e06c40de8f591f76203c7ce842703460edc7d8857501d6155c75b885d1aba101c1988fa2877332d432e8cb2876f035c0a5822d036e1a840d1830b036206f47ce87030f3a203c7dd80c109aa16bc1db83b90a0a20247ac99b30d3a302471d82190656527a1dcc6a10616030426a81b70b5e0edc3d981b10e2a06f42138f9d0e061e74407869d065a1964a4f891319aa10d471d41a3829608b406b81b7037a3e4c0748eb7034659acb2f99ae83473e74381879d101e3eec06084d50e2a0c6c7c380f90bf650ecac5976f03462024626422d8296010406084d50e261ec438a87b30d421a7c3ce861507720c2c24485bb025608b40dd99d50cae109c2de8ed91d563b747658ebd0c020e7c51c8c91198a332401a84370cbe02e405d8c528b7b1ecc0a583b9091216ec38a822d0376109c3d8879d0d420c2ccea80c109aa185407585d50b5e16f48618f0f1fe241a485d86a7073e598a2eac7b10e26195c06084d50e0615d485a8f7903c208e44d945bd8d42052c18587b1018213543ce86150a0a16bcb3f80c109aa180431390af20be3fac8409686845b035c7da8eb701d63ec4282822c8b771a8418587b1018213543ce861501ae06b40da8fb51dd23e1c75b8f9d0c020e7c0758cc71f6216bc1db44898d42052c18580d700c2018c3d887b3041604ac0d683310b750ee606b83b91f263ed407480f71d6e3ec432c822c8773052c3d887b3035a04ac10584891db2189c1dc448981d603a481790330a0a17521dccec31da61414b44420b80821a8434f8ab48297035c0a5820b09120ee41138f208913089c7da43b981ae089c116c6271f5d089e34288588417052c10580f11e8a426c31390b084173edc74c814b8d3a1a7cb728aee81af03b4073814b2d06399c06b8e6f0cb2401c74c40d781da052c10596830b5e3a9c0738e67065a39fc32c8e990d72089c029969d01ad089e060869d008a089c5ab40d7829603b410580e71cce0cb473f96830b5e3a9c32c8e990d721c543d9869d1ce6035c74684271226101c1988e8e844f1a9c73d40d7845a010c06b814b01da082c0738e67065a39fcb4185af1d4e196474c86b901821a74cdf8e7b0d4e0ee410884ab180a089c6e143b99ce61a7474781d101b63012116c0ed029639cc10580e71cce0cb473f96830b5e3a9c32c8e990d7203043d2870b0d3a08b4cdf8e7b0d4e0cc474781d1180a084c4118036845b08940df414b841603d407180c109aa1a84020830b10a21f9ccf68fed00a6026c1969065201a218c1168f790296035c1988f0b20fa0e7c24481d1278508b6350830b1fda030426a87130e0659047858c1b05d215d4062414b81ea21447a2820b01821f9c26a99ed20ca3de40e6814b10d621f4198822d20f9052e07a885104161f9c029804101364fd4086832d201a01840a583b90b79218e07a885101821a84105830b1fda1f9c196900d049a014c020809b27ea043426a99ed00c2223c44a886510da3d1443185bc90db419402080d733de3c2a431c06307725742428c20b0b5e2bba32cc59b0c7b1a7434f971a8b5f14ac7b6422d891208b2105c0f3207203cc060820b0bfa40ca105cecf33c2014c020809b27ea030426a87b10f3a082c09e8616841703cc76799e101ea40bc2d78659041618f232cc1cb03b2562c2cf903e8c7b16bc0a180530082026c9fa870b0f621c543d9863d0cb240fcba082171eca04ac2149021068a1c5438181bd203a4f1c2038fcf063632446b78271187919663158505205918f63d2958b179e167ca778036841703cccf08ecf01ea40bc2d7820b2b16167c2cd903f0c5640b2105c14300a6010404d93f50e261ec43d987030f3a1964810820b042e3d940958657207e18f40de880f203a331421d8e1a8cb35a7c32c81bd1de519660a187b10f6604b4c4245af80a6010404d93f5018213543d287b10f661e74ceb8f2d025a16bcb2c8f650cb240fc0e988512d8a217c430887310fe08b430b90390c7a2fd40c5814f0422346c22b902090a3014c020809b27ea675c09680c109aa209a427c87f24251faea3588612ed602c2386c0ed2d8a5574b6f46638222073c9e045bd866241f224cccbd1ebe5992178c1112b2d04ce165943881af015446a40d58f8662fa060c0d50266011c3d8869d0d3e1e7406b85292d8213ac2fc8613027e153cb2f82f11d26030462f86630dd64e8c02a80530092)) (q (ReplayFast.packedGroup 6 0x3ba600c93ac9dcb00649d14035803200d2046c01901193b8600c938891272684317895d112625443554edd969a2c4c3178b70815302a42a64ed98f764db276ac7f332653b4e3fa94d6801b0ab40064a8782d62a1a0c6c0ed03193b3e07483548fd703b43f5430b822a0c2a2a8c7f30aa127b607689ec9d8b01447de48a185522282761c6692b7d3af621a983c9d6f00f47914eaf82d64362755c7bd32f90bb637882ec9d4f1efcc6f4ea38f7a65e206ac72d01a932d63968cb48aab16d42aa4e9f8ffe53a2407c2cf101d3a6621999bc86bb127c1ae4e938f7e6762747c7311e7d3a2638792809d071f04cb9462f8e9218ba73fc72b32b139ee39598029cef19aca174c1b8866306a739c72b2f812e1e5c396b8954b03fc552407d88e201f240fc7d5103d39be07391f08a6f17a429b469f8d3e481a23dc47b2f65399e07299649c1705e43f64e0786ee1104bbf44f58cde13d2700c66f2ad1363e3fb979299ab1cdcade4cbd8fea547a4d4c7bd135132d62169778822f1fd408b4c778706646a62fc7c32139306e3e19668980b0654c054bc38e4e58023b0c7f50ec12e1e3cf95ea96ff131cad84b658e4a5c72507c5590012212c0588005001e283a04fc1052fa615a41be809f2c512d5e5ab97d917b12d5e5ab8431087a2e425abcbbb086e2e4a25dc361097504961f583e3024a5e625a8c0190e2a676a5a5c1cf22392d163a8942706da1c2476240c98a6216dc064858c967706dc3084b3392ee57e49c14505a73a1b84b22827c828f0934282400382d6051c1fa80032b2a233a596c16d04552ca60ba92a52b4e055a58ec019279a506217fc0192db9003617982ff001a09d257dc04f303a0a2a331c0e70cc50fce0b3839d07e52b5615e817904c2100ca48839495970b0cb0c95509577145401f80f502d620ea55ac1dd04552a962cd80e094270fecac046bb96f61cf4509424b8d76092c2c5497580321e9c3f28991059625d254fc5ed204e27a2548c0192d4e1dec9a5483fa62e459c2c1931c8fe31f24309476581da5b7a2aac5310e8e162a1add6a113410bc671082710f861cb434a82e9166a1fdc1c182cf08660bc4aa0880f317e4274545894f12b2059c1598db726fa22bc209998305fa0444acf959710ca142c45a884d2dbe153c26d84f10fe2113c71485550eca0d6a3f8d2a72bde4c02178c433059e3884138872d0d9a0bc45488db70fe222fc45582fb2ef20d3c7138735107d1fc66db83831c421f0c1d1958307da348c3e387f085e338847148a9f0e5a2cd4178950b0d9a10cc1678271117e3f6c455936705f60bf41a787690aba389cc798de2953f38a436682710f86676454ec3ed0fd90bc621982cf070609c43e1872d134a268c4ce8fdb115622f49be936705f6660ccec83a908261464159816705e12a463668e210f8e1f943eb8e250d9e64047134a8b8f8610cc167880f213a122c59e442f859e10bcc394a87893e073c9df40bd8e7e0b7405e831c950305d42014a798fb2532a0c6c18d2d1d29ce3e386cd0d9e1f943eb8bc294db0c64b9b831e94c724ec9be938c94b300649cb94d894a3006402a8c7694671ef432e94a92f61287600c97b9097d283e01f85590a2a531a504c7011039280e0ed81eb23a927de2f1864693c35db4138975693af1f0ca9649d192ee1f944a086cd3301216639688588e971f348c646ff8c064a822a8c43f0e5e1a54138855526ce1544a8589a511561d2c4b745518aa215746c786fe8aab10fc397894f12b225244b888af13460bf42aa950a8e97154c17e41378e9604da4e6c4432a8527261c08078936719743de872f295225da4d5c4df0cc2218a45bc7c708562042431d50b1dea4d9a411c461088612fa32cc04d1fc917de3eb84458dc21f920f4c461088a52cc3d0947c83cb0e6c304415189be09c495a407f859e10bc206407d85c255641c5829f0fbe5d9430c407ba1524d9a03cc6951f29006681a801880831cbca58401f83d207848f2401da2860794886401ba48244ec8ed401980f601e403e807f00821f549cc9395003266ac4eb8047163a465c545801b16524054501842f059e4e0494d8afa803700640239197003601eca99807f273201f403c99ab0faa1fec00f85f7003a2cb2023c75b188500663ad8c430031010e0c1860480334e54023801902a2010a302d63b0c8505468cb95330f7a05445a28a6315224054504987d167505463de87d50eb6207422a91972a664e040a889cd153a2a1c80a8a3310c665f20a8c65d08620544bf989c882a310c432e87bd0c2d006602387d50eb6207422a9197272a4e644e88abb15962a0400c901503061974c4989f6808f465ca9993952732010c3de804713a22aec52c98cb1501011e41280438cb2006600d8019272a465c0d4807b2a6605443ea87fb0086007c02385f7003a29cc54f8b4b0306632c0a491c90c0a45d200ec01b003a1f1cb5190f08cb3465ca9993950faa1fec00d801d003e27843e396a30bee43c230ac789127d011694798072311010602087c70c2a28740228a6d154901162028b6514a20ba4cb08b7f27162b54411848f2ef901065998a510f8a010c0208b870fe61964174843f16ca1a54138804516a222dc0e39849048a2b5422985df2ab229e446ac7d32bf522de138843f02fe067c5528383059e647c56040458cb209c4398843f0f8a) (q (ReplayFast.packedGroup 6 0x3d54557842b115a22dc55549b78f7a00fc01d873b118323044928f02900f0e8434b880715662ae43de866115561f3c2ef88b714fe28ac3f9873b070653da45bc19f2fc62b4a403c809074222dc58d87bd0cc22b8c1adc03d007e20944038b43169e17449ae942b15fe2ce4366835b0d5d22de4db89ef13f6209445b49fb904a27ec2e8985f1a92286c1678731007200f417e88a912923f545b149fb808e2df24f7caa30faa35c44128a9a93bf1c8c3988a9b283a27ba4dbc825136e22de4e08661116d27065798d4915d526de0cf803f018214fcbf18d5916f926564db8f551449241e58d8825116f2c9c6a48b30915b1cbc8038815a7e6202a35dc72918723b62228c6cd0c5d0e9e34783a108a20e9a356c039007e196c2998725176a3f1a228c6ad08a2510401c803d32be1cf44fd8a0d1cf6281cb278a1a88a31ab4228937514011146a20834b28aa1cf435d8a0d13f611444ab8905160e27f49ae8a1a8d5b00e401e99610d5a20545648ab30e4e503c2158abf08a2256445782fd059e112c53f4815916e658435688150e6600e401e88ad164e2d6ca07890712b222bc17e82cf08962a6a483c03f26ce2912456c039007a0d4c17c88a9115a25244828451160e2c0c9ae8b62902b510401c803d15d622dc1a982f911522b9c4a484508d5b6584a2089df0d5a2bac1a988b7288200e401e803f05f222a44a4881515cd1ab601c803d007e1ccc356865b2aae24044838921115e3f1c3e2971308560be41a98a448d5b5c4c01c803d08561ab450a952712b222bc17c8353168627044ca8a9a942b657c59c994716c51ab62158733007200f416782fd1152229c456894926fa2414a938b3916b62c1c35649dfb2c251043e38039007a26e45648aab0e4e277c55c8811157e10aca938959115e265417e82cf14fd277e3938039007e196caab890112423f1c3e28a2a8b9b1ce42e68fb71d290e9e34783a726ba2e12228c72108a120563e095e4874f2b341d089df102a2c445388b5d0d9e2dec5248b2b142a22fc1d34a158f8200f401f8fdb2a4e1abc576872d31e60d9450a4a498f0e2e121d3c3a714912c8e3ea867328050e9e01e803b07de0e043e283a696230e8440a89df0fb200e401e8b5d0d9e2dec31f8b2b32622bb473d8b491ae22e12583c039007e2ba629887250b6a15824efc6cd102b2c441d0881513be4e545c24815970a526c339862f16911a3e40a868e958b19cc533cc43147f1c3ca42468fa7322d8a1fbc7d907f21fa43d087ed047e42ac1fb8f4d0d1d2846118888792da221a40ac81514221cac7ea8957120a00e401f8a3f0a6215842d9948e947f4e6458a87bb0e563f544ab8925147e2cc43958fd512ae2414521937f169d290e01c803f0a66197c2b24a3f807e00ec3308f0294234e2c5084815a7162054508d399170926fe20083ff1e66249e7b68690904719747e34815a7322bcc9cc88152a06286c21f8a4e902b1ca47ea8959115e00e401e9503048a286c17c82fd069e0b3c4118aa28e7700f401d843531891ab651f8b0307065fecc0c4451807a00fc36786ac87432c1c5b683a127162b121d0cb7314861cec5838b6d08a22cfc5aa89bf132a244c01e803f00760e0c21683a1117e3f6c9b38fed14221c84bb08b688e770fbca998a6688a32c1c5b6873b08a22c8c32d944115d111465838b6d281e290c22887c316a911462158b0716da00f401d845107520e0c225891288a322fc7ed8b55160e2db401f936708a2284239dcb0716da00f401f803b102a244c52183831fd62ba45aa87c30e762c8cca49767142210acc5e93668e77290c5aa87c3160e2db47f58ae90e7620544898383007a00ec2f09821124e230c1d4842b10253fae5218039007e14cc7f58565120225245aa8fed807a00fc3e186ae9fd71cac5aa4815960e2db440a994905b6112c01c803f00763fac57480c321aa43ecb5895869fd72c1c5b6881532922c8c01c803d1cf62d5240acb0716da112c01f8a111486205459185e10f8a60844918fdb26ce2d5240acb0716da00e401f88152ece1c7c5748b550a661594afa93669f8f1784c104ef58752452417e4c399dea3f52583cb0716d22094562939916e52c1e61c8feb1fea30e44048fed1f8e2c1c803830d15d1401e01c803f2fa93fb67fa8fed12013fae562843b148530e67fa8feb137e2dcc3a68c430faa2cfc32f865d15d22c8c39b85d1325e50ac3e499752c960b2461c4fed92923fb27fac72916a93fae7f589a51fb63fb67ea8b549fd7202c3df8a429fcb268c4908f029fab00f401f8fcf8f761aba7e3d35d16e53f067e0843b086232327e0cd3f086a327a168c0ef054e0b440fc40dda66e156487f4019803203727dec0192e3d187e00c861e9e33006478c4fb7803251327d8c01933413ebe00c9458932b00644ca4fa98032548a7d1c01927f13e7600c97fc9f330064bc34f95803262b27c9c0192e713de600c986e9eef0064c1341a78032069a7b9c0192f713db600c93969ecb0064bc44f5f80325e2a7acc01928dd3a1600c8e849eab00649fd4f4f803258da7a6c0192d4d3d2600c961e9e8b0064b074f438032538a79fc01929193cce00c94ba9e5b006498c4f2780324cb21b8c01906e13c8e00c901e9873006461c49858032261278ec01926a9150e00c85429e1700649fb4f098032501a779c01927e9) (ReplayFast.packedGroup 6 0x206c2c6483990722f0a5aac4e500692d3e0c1893b26fa53d49ac44458fae11125a4c68b0d0e2d0e0bd810905fd2cfe2f1866b0c852ce632e952927aa529a595c71b0e2219ccca24b278f421ed430745ab8e261c2c2d5401182ce0e740084b1bae5a57a2588c04d03aa1294b55432f82161dec29585da8603096419780570a5209f41808f0b2d91007e0e7801e9617448c91d81d523812c1e34a83830fee1f3cbe189ee960709c49458fe12a4d2bfe2ef87d32a1d2bb6b91960c95d7666445f4ae784c20a82571c143138e07340ea912e95bf0e0c1c38c8895b74f743839684959b32041c38c8c95931354af480c130252afe02a805707c12ae602b82bf01192ace3e0937923412abe12e828093c30e0c21989e09557172c2e3808c8b631c1c380805300b216c254fc7c10f8a336203dc43300f52a6e97f91af0c024c3a4aac9d712aa4d9a178cccb18d20bc46bb4a8f88ba3442545c7090e02673a53fc27d05060d9c1a24a778e5a52b203dc383167a5db436688dd11b61fb47ed88bd07da01ea538d1d103aa44c236fc6a70a321b7a530cc93070233a252bccf307023272450c24d11410ce619c92bd0e39292645f83a8948b3b84260423d89aa1774307423b847608f47db4a43833e3c742144a3b8a92152c01a42499da624fa123c249048e3d247db85d72c412896639949b1476526c9ca8677144928ae1c394ff030628aa51dc67318d528aea9f88c6852b0acc14a4a2598ba2e6c3ad85e30a6a19b43ea977b280254cc22a8c41185e060c1c381490fa6192430a927e942b0e0c216840c941b1edc30784d50181281ea9289409403020420149fd88b60e043fa85e30292262c4fdc8c72a9527d61c18a8a93df1b3caa049df82fe277a4f2c4df28ce549a4efc81110261e84ab042358ce23d92111c68b0d221724341407d8eae0b84238829f2ab201f4a2380a381460d3200ac6b90dba259447c889b09f60054146421f843e088c11a81548a8711f438d854305325d9203cc38300f1053e14f814e93ab27546d7865f1b31275632e86611b35273e3ef935693831244b0249bd85e65a3a08fd6850cae047c0a0430b81da0c2a4ddc7350e9a1df23b5c56f09d117063b580f70b8126e621395d90f660e4c7d449738d2e13e44b949b7adc21564ae349b5859e644c46e8410932b080c8fd40d38b0e034a483c0e52076399a10dc21d2af6086a0a7c7552eb613fc06f847d069a0b8c16f8f9d006a053c97444458f8e1112411c7d70dc618fa3cac795081d0e6634a839f07325f0c35748078cba14d451997eb0de25d72347c7350ef91196b6180c4874f1fd4ca543a188ca28f202dc68f074e016c40383a115661ef4411891f1276612c557935d15a50e864038995074228ac3df87c915561fcc34b803d00761f3c2f18abf120e253c4ac895b11da230c1c08a570fb247743f283ed0d9a0eac4d0843f155e58ac4fa4995900e1fcc1d08995120223fc49d89b5085628ac3df8435087e29fc4fa82db136e295c9f09791139d26de1c085e32a1126d64ca8903134a197c397880b0f7e28aa4cac72f1485241e01e803f11271ca47e748078742241c36689950dce1ba4403863b11262bcc9ae87d532862b6c31789d491270d6c01e9975048208e404689b5287a224c4dd4995904a00f401d8b5b0e521eec7ea895712b224944618823164e2df446083ed148a10ec1d54907904a241c5ad87290f763f544ab892510462c9c3c38b7c920f64c44038ae70e521eec7ea8957124a208c56f878715e523063e488b78faa1fa2403c8250e5e290c48089491faa23fc49d865f32aa50a43338b6326ba1f54a128b0a8e7704142ed418b8a4e176a02dc8070f920e9c34783a100b6062c9bf94932796017c339873b104a2b4a39dc5ed0fe204fcc0091fb26fe00f439d89b9155e273c56484f906b63edc31f87ed0fb2100c52b82c3029247aa39dc05f0ce61cec52748ad8586100a39dc05f0ce617b43f8813f30021efc456873b070622e49be89e5138a2df4217835b1f6e591450d405f8f92017a456c5ed0fe260048fd937f0f9200fc0608039138a2a8c4f28b151eaa551427c81bd14ee052486e418b83161fc409f8ab9115a20945a148ad937a0d6c7db8787169d0d6e2ec8cfe831726f455c87c90fe60e8434b803d0bba1e9c3e78a3b0f7e10ecafd8a61031604fc4128b4316ea3d6431f869104863eda0c5c3a10c222ce43dd835b170d016e02d8b4f100e1e1c366805b26ba2bfc1d383a1007a26844ae89510d562ce202dc8070f9217e41d3868f07424dfc2f69493279660043f888ad00b613e458a867300bf2a7c345405b80b6017c01c933b21fe18e40db958b037a06c4498929322da4c1492a8873039e10c40c548ad955e273c569866f09f219cc99f4807874e1a3c40388ad120e0e8434783a7100e22b446088b7085610c44ca8a3a916f1ef41d0803f00763f9445b87bd101620943978a3b138214fc4fd89de916f1ef43f98697007e00ec3e785df1e06247c49088ed13460dfca53880b104a1cbc45b8a3a91831ef401e803f007610ec4db88c1075126de1c1843b0f7a1fcc34b803d007e00ec3e785df1e0657ec48f892111da268c1bf950b1016209439789b7151e2a6c6a48aa2936f22dc5308b4313122d3a45bc9c1033e626cbf18a1a915b26e45598ab90f7a28ac4db8a7f32ae)))) (q (q (ReplayFast.packedGroup 6 0x22cb5751c982c605bc8eb51c782d6057c90447af8f461ebc1f2514ba29647bc0ea9264a37f057c1144b558f4e183a18ac73f062a50442be82dd05b22d528d7c5ed0fe1467e3eb8e88a32b2e8c61b845d1891463612a95071829421eaf79086a303144c99a517d871a0f9a067c0e7019d0276082809ca2eb05848f04cc78f7a1eec3df8cc6a2e30fe43f65155829234428a9c2e108c25c2a88bc731222d454614d8346a29f1a543fb83832f864d9a8a4d1e32526189c94a5147870610b4c3a40798fee01e28a1c1411e592eb65e3842d175944fe3e49492a2773edc3f246df85621b7a89cc2d9006944d63e494f2a21f1ff4a114e9b820a11922aec6e7221d151e39c8546843b118c10e4557818215742ab8e9aa2674d9cca983a8a2631d34bce512d820a0fa2895c1e703d6473a894c5130a324c92892c751296a1dfa891d1c3224a075491e437980a601642d4429d853a00d21b7c36906de02321b9c37306f20232868cb0b0942129486851218e0e1c3c3c146178f7a197422c8616a23f0364a9c4be3870e0e0c6414bdd93662f745f191198e523a8a88bc7291449278639689e0a22b3e0c512510fae4e3eda886c33306561b2a872c32706661c7279cd20b21ca48d40ea917094e3007c89f91df03c2491200fc01f225a07548e5401f839e073488c401d803e007453881d91e713e56c558f94a2173e741f24ab581ce2ad2507c0f1141d04963da81248bab143c2ea5107a33e4a1205bc0ef016d007e0bf801e95ab1fd4c2e4ab38cb62aca52bcadf14ad034e07580d2823b047456a44bb889a12ea1f9c2af07e53b3e1538ece8d7b1f3c35e50ff854a564a64bc205192d31760b28c5c96370b1458d476b8a4e1daa5a8c2a52e8919fe3d98b5088f719fc23d4d8d8e56363287dc5ff30ed43e63a898f4834f11c40d3424b8e92092a2eac0f10ba93e4e3fe8f929ef31ff47bc50f192261b3c6c34a03a2a2280c88781d7226943960ec81dd22391fae02887eaa1c7435c17991d2a1c31cfc81d857ca1bb48bc91c86b923ed4366c5c8f92a1ab039c0799152868b1c041a2435f86c60d7c04650cd81ce03b4866508784fa421c1404a3b94765a12865c30701f1431e01d92629fab2214abf45898b124a5a131cfd504c5430e4128abc9fd7483c81f4fe5904a2ac2525ca4b1fd532366468fe49feb14cc5194a4b9fea292c9024589a52616248a0426384c64b3285bd14f24d5238e471886887ab205c1ea50b58c9a5ea2857c7c13119429e4e9882513c52e365d68b8d086e2e9276ac7bd1da93c9e3ce87b30f623c9a759d9b31d6532360798c8ca13b070c0e080c308a50e5639f82d90639098e24e849724d10986130839504c60d1a84dc8190e3942662518efea0fb1d6cbbd502d8f7e54426e6c4a513ab27546da8d9f0cb636fa5a5c2f32ce927ae4f5902d039e073488b4af595ea2fe46e68bde95eb2bd45f08af50cba2f9a585cb0b15c72b8c0e781cd221d2b8e89a81e123a9010e2f18042938f41f45718b4b138d4256372808ca11f125425192cea117075c0ed9112a10f00ccb7f409d813a03122a0c54101551fae026922c87bb1fac1ee47138e061c4c2ba4ef38f661ec4779508582325f22840c43119212dce0268b72a0fb2b8c8e74147a3364a8492592d1028e4b02835c31120d541e63818715064141be9ce8570862b1c1ca7e4305860a0c5258ec38d1639416e167967aa09f1a5434b8e3ca097096c1405047b36e2ee281fc75b068d26d60c189b4a0771c1cc165039972210d45d0503582ca50ca6fbc1c1061e070a67fc3c51bee1eda5b9c05119fd00262ae8008883b00b4bee43d5883a1eda130c26107aa0e5200dcb73003540be2f885ed313d3bce0958ef293db127c4f6502da25607548e44f3983ba442a5b6c04d2059006e00d8b6d224207ac8df49ed81e63ce2007c1d913d90026004902f007e3eac425855d2d9a003ca63502f9096574a816c051009e47ca80ec04d20390aee02b82bb0119409e025911ca043178c9af501fadb255cc871501d8096443280cd6cf0189405602b808ca01b5c843ad938496e72db45b981db03ae442a805c0f101ca441a7f2cfe5226a039487250078b86643a7fac1d503b2455261cc15f18711c5e29387169fd744d48ea81ed24e93f9607680e721953f865c5882515b13b7676e89e29b1f1f4c6c74dc98482090c0464c419b5637243178dbe8e2f041462047058e0a1c5c2bd4fd589364b327e7c757305d31ae0b28c6a814b0b8c05283469f5315bcaf44f338a1e4cf2785c0590a42023274ac175079e05521a2c709068902de17980b699ff012c88c4c8d81d203bc8634c8183ba07548c04c7383aa4382635c16902ba4782067d653019d31760af816d22f93106b679702987307544834c2f840e50325dacbb5185e0ad415392c4985f2ed495f82ab25a52ed615482b705664b0a5cdc3cb31a50fa61f480c48d2705ac3494b7b870610cc40798c318bd2dd689c923f03c247625b9d1c7248207548944b6d96da079c0e881e322192db600d81cf039a445200fc01d003e07340e9911e803b2db400f801c96db44848df81ed249126de04980912241004e84886010016004c4db40dd8b662db406e932496db156c2ab90f896d31c04384834696c71f1c3ea87e90fca0b2c0bd938b2a66100a507c515141d2d761648ee496b7) (q (ReplayFast.packedGroup 6 0x59ac83c431f81ae09140db81ad01723bca009c0d7048a00dc30f87a50f3a1f9478c94c50e06204c38a8475063e004c3d58a45188e4f4c834905f0c4e3cda009cc47002511d606b8245006e1e943ce87e5059659ac06084d50e261eac0bd87a50e161ec438a87030f3a0c6c20180f919fe0d1a20ccb430fd100de57787a50f3a1fa406b81b9006e035c25b879d020e1e940bd913b12d60b2438581af1e4e67fa01bcaef0f4a1e7401b87e88417082c060403781ae12d40bd87150e0659acb2181bb063a657c229867f08ea00da152cefb1f76043c79b420b8bfa180c787412b842a55b206bc7a50f3a1fa406b812b02f239aa06bd1e10d22030426a87a50e061a743ce87e52c9216bc16594b916be176431e8a5109323a3406b965f0416121ccee8f2113d60a94413851484171c5434887a50f3a1f942d7870304160724b2f831d2d4604ac229841913e1082e34887a50f3a1f94b24869d297216bc38185d102561c5404e81b52cbe0c6a095c7a50f3a1fa4348812b02f21e943d5869d0f3a1f94b2482cb29723d64522966082571e943ce87e903821a44082966b0f62030426a87ef0f4a1ecc381869d0f3a1f94b2485af059652e45288b5f0ba204ac31e820b09325a8c7468eb31e264fb457a821911e6214c1e496809d1b428406045d581821354ce890651d1a3b2c2ea905e9cd7046c3d58a450281311e7ea88851843311c61048f381ae39ac75988f2854b3e1c1528f8c8a2b030401f82331dfe22048208fa51fe20a9480840138a2a030483490651d1a004c77d4fbb818241a48488efa9de70b2c3858ef312f65dec01b4fb5950628bc21a8ad09e434784060803f28623bfc49b8fb51fbe3e92429c0c113d6214c8194cff879233fa735ce6b1e4123ce060803f2dee50c47da8fbb126e23ca28ac0c10a2a145c85849f19f7a01d4039840288331e943d98fbd083227c28f0d6952d31475e28a80129e4f1e943d5897b06623c9a7efc0c109aa3f7a892ce1b1bf6388c3178bf8a22307541184fcb8fca2d243f44f219f6a058c79049eb855a0a9c7e5401f803e2c2c88889eb0566448c01f94aa9b0708548fd4771ac6a4492286c7711b05007e4f585170a1a007c948512382d6448a89bcf090c250f361e68484a1371ff49d4441f8ffe107c84d512382c205bc8f05111a246444489b81e123ad44460e781cd2221143e28784fb29aa16fa8e2d1772d8613228abd15724ed45d6b179174a24f47140ea9126a143143428b90a0a38f1cdcc304f338a3a146c79951758f9653326d4d1c9238e45d493d491d8632638418f45739b5215ca124c6950491170648e85c0a3d75eb4045980ea37311dc17094629ea315bcb714ecf8b921a1a459c2a71d9e0a2c44f88b298d71c247a8456b84be618a264c56b0991106e3ff841a98bb31746355177860e0c5c38e50bba68646e4300932a9eff46f49a4860126653c4e0608f131efe59f485d4c6b98d647ac0b19176a54f0bcc13a51c982da472284ac04d0096444a371c6e3212942f685e8426a54b17b4309529ba61e189c90c529792766552500c083140129b639f8a6c8ae715cc308461b8c36613265ec7d319794a4e27f893ea50b09c439682fca5031f142ef9562a4ff0b3c3fb97fe849309249e75151a2a22cf293acdad09f2372a315c6210c564852935c7d3139262ea932cda50b6a366a931c9211d0534de3e787d31a6d495623b81a489ff1f4c4e4429d8fbe615cb6384ff05394946a2e850895db13e45765249861a492434885d30b9e3b8426087ed06ce1baa2bdc5d10e6e15ea924c7d7104626fc8ee41a58cea0692761c6690fea1d2476152458f923c24aa243498eae0d22921c14f1a05454622a8b7a8dcb0b7c8a844fd8eaa13f43719842852f0a5c37297ba87830e1ca7d94870781053e3ef8fcf029d484e3e78dca9d8713e434b85e3278a3b0c91c8941018e0b344b09213069949063e084df0af31d4439c83652c8a1e0c36685b30af148fe9f19028a4234c1c9818625242148f64128d4e85371d5c14d86caa4771ef43df8ca2a23f1d5c88f4fafb20640a22f2c6990bca26324afc95f0c913566b1f87ec8033006423b8d590bf63eba91cc53527ca6552020c7bf008148be2f794f2a25703ac9b195729f47147c42041a5834a589c7d1424b89f2092a4afc7f732590d161b693e913420a14366834512bd29163d2912a84771b9c11d8a44a4270a149f4520f8c3a26324a8c7bb12a25f6c354520b8bbe56ca904c7c5228d481e3e98387131948163a891f786ca5e728f9c0df0eba0d7ca9c50ed8942490a2acd0ed0ab24a9a8f8c7070e1e1df2587cb0f323147be2c192b6a2172afc88551eb98ba31ac8c34015855600527a1c7c92a8a0e2c7a18428a2cf04fc2014f459e8a195a85ad94f281504a609490b4a25f00ec01c90d2a2571e743d987b11419447626395e8a1d743ac8b3922303c24942875d12b225e078c88e4bada1d62eb4218843b1749479629394dea073149cbda4b8da57a1de419a4541a0722e32171c2e30a81477e3e4860ea35b14a455c51a58fc65ba2884c1cf039a444a13cc27904c943ae5d38bd9086a2eea81cd039086610fc5e34c8199024422867cf0929e600d2639d0eb18e6433a5f1d1a5235927b615989ec94c32f8c53051d3abda1fb28e8c5832609469697d85fd0bfe46928e5c4f109de) (ReplayFast.packedGroup 6 0x3d1419384c90ae628e450589f914d218bc4e54a0b963e282c55e843d17c527e652f8be30cba2d5c83089f894bf27643178b2494732ac452f8b0115122bf432e91108af70c342e88cd532ea15ec8908a390faa42fc460846d02f629aa51cc5d10d0e471c39b97df32ea08e4341430d861a64c437386e91b9265d2186c30d0ba250f4cba8687238e08e4502d5330d0515d62558452861b65d4c9886e70dd2174439b944132f60c34a9981ad1b9206dc11c81bb2ab250f462386870aea4ffc3414575804e1b34b60857517c617ec5028a3916422a3422a8b3ca323091cc77516397b611746a7503f83b61244b3350218fa640823c1c6770d151a362e486770d1915ae2cb971a86734a1c8b181d524350a861b282d70ff636343ea9721147a5d7c3a687830672164c81f82a1006600ac2b580c30a993c9e8c88f268b4b085c2d24b4f887e275a091c12302b11e569be818308b21e545a74c55885a1fdc167835310b130ee21891031d462514378945327bd2e5684281c0904f0d4c62c939506a62e549368c2918b21d6c93c8c55104e30ec23c977a904f19ac2f187d30292116c1c381832a7e21dc4638827044e0efa93cc353008e3162936c3532a66316214ed85700b20a72934c44b2e25482e2259434a2a7454ca139139a57a3aca733c6970f9e482c4d0461f8512216c73344a18c3e1284247849324d1128630f9279094249b24fcca8315a210dc4fc49c1938230523d6c74712e11e6e3cd87ad0c250b7616e9138a4ef15b42b3871ca3c347845ed5245b312353a635cc6b068d48467138d93213633828f0c66b1b81475e0bf9352a39b1f54c9343e38f420f8a85ec5410e7222147e08c95286e2cca442c9b317ba42f43788729273e355a2a0c801110a445c85e8540a38b37044d98da0a10310ec84051a5886a10c465250bd8f7a26cc40590bd1339418653f9061122541be21588850e720d946c6833920de63f28d1c43b086a33928bbc43b08b6555483088c71aaa20d4a8a45418a822f7276ac38108763b525d4cbcb17ba10ec5d4514fa40a221289ac6950f8612da3cbc7972aa944b60c99840a23f64946a7843b1939444622b9060a21f10f47515101a40a43e6c868d8c88c726cc3978463087610f4611446392ee25044818c4f1b8e137cc6b95b6843b064c10e844308c64decc2d50f58d9a100c3f650e5904a36ba86cc4310876326285ec93b30563544c188d96a1631eaca6d50a187f2548284dc1830f7a0e0c21a880b1466267437e98a0a11f1f5c4e85079aa420bc2835c99f182d1e2649f87d50f1141a636685b50e8e1db2832c17f2aa5418621897f28c574844315929aa0bf052468050398f9e092a819c6e12c8940461708c80a01b0d0419c4ff18a0a63f27efc3e702fa2ae27ecc1832725004e009909a883f004c20f4fd58026572a286c0130a193ef600991c48837004c20d4fbb802645da7cac01324893d0e0098f429f1b004c8d243d780260f5a5c6c01317193a6e0098e9a9f0f004c88745478026151a7a2c01321c93cde009912c9e4f004cb6b4f21802641aa182c01306092c760098b1c9e33004c80643e980260fa2052c01301490ce600983388603004c180446580261192594c0131651027e009809e9d3f004c74f4f138026569a787c01333593bfe00993ba9df7004c9c24ef3802643e2765c01327e13ace009941a9d1b004cb974e6b80266202700c01330fd363e00995de9b1b004cbbb4ca780265d322cac0130b290cd60098334991f004cad745a1802616821e1c0130785320600996288247004c0914b2f80264eca588c0132a6d2c3e0099544931f004c4c74b0780264ef257fc01327611c76009871c8f6f004c3db4aef8e621cbc62c4a7f84164f9c4d04a458e6e585a4fec45f1a4527c64128cae93db20946e049eb8e121c443be47b38f6630524f2c1751dd127063358e3687ab004c3fd83d4937347ec00d44758e720b6c23a499f8cd638e2220ce0706ee110416d90bd098525d63df87bb194d25ae0a48e01239923ce3e78aec90bb2f6c6e097911b41214e6409100904f116c9b547ef87b663f23d9cbe90b6a2fca3d8d0f523464bbc97991d725e11eae3d090608f3b2fa43ce8bfa8f4b305c60a882517b51e766058f83182d1c567ec8da08e2720946cc470b82be4442381cb0f0b511b967a2899e8dbf1f0c8a7469d8f6a3e520d3c7a7034d19fe1b1911e882b0e1c20a463d8bde44d230fc4a5211d04963d381248993028426443c58eae1b9208ec3c502390a5e3ab82968bab159c81c45af8f8236322d5d63521b1000e02780028aaf057c58843998f860e62168c03905a114568258a7e896f1f4c4fe44b5807a1b7a24cc7c3160d11d63ff89b888330a9c4e0431f8f3e25d20d3c5f5034d0a9622e8d8e844f05ac4f6420b8cde2bfa008c2af0021035e3e089e4802b144c00a40c1838237dc01497d2806f10dc42e401381ae004c02c8055044e035c11c870332be1e7406084d50f4a1f94366801300b2014c02a869d0b561c4c6478037041606ac0db93ed0baa202476e420b81821354389801300aa01643d8879d0c1e323c01b870332be0a941058809165d00de06b87b10f3a030426a860f002606e40dd820b0aae2b82009c01301ae1e943ce84190fc9004e3d2879d0fd21e943ce87e501ae3c6437382cb006e09140098ced063e))) (q (ReplayFast.packedGroup 6 0x1d441a64ed580b2015c58c8b790eaa546a765c05300aa08e4c8e4d9d8fae3f3a538c05900a601545384d97949a286474c8b60965308545944d698faa52fa6acc66d1c7132a608280c49907147cc27453b8a761cfc38e4ba98f8a614a514cba91452349c6418ca89a4f29342168fb4975328a45d48cd5175a2a846238ca91ab238046b48d5d0a6236442da867329ba244c33787cf21e2092a654ca291a112ea651493690f4e4e046844a29a23e349c21d8431195228a46ac8ba89953349c21d8ca9175320945d44ca99a4e10c421d8a2919513566623842b19aa32c47d84d279f6a320c88f4d0d8e8e14c42da858c9a1336546e8842d19bd341688f8d95085a374266fd11f19c532c616c97630ea2562c6584cd58cea32de11c868a937326e40e14cb18e720d94c7e8259063532ae7cf8a4c9953311c7c382d904690f0e1e187e899071f543398d651f952f866458cad324a32b46418ca108c620245d6866d17c2322a641ccad188e58ac7e0865f08c62eb4645866b0c0a31fc116992497c31814a998c7e9753337c86c8caa96af570c3f248058bc214cc68646058306178c1c3845d204220143024371848a1134061918b027e04f41b885cf291d2d560b580f305292c966d084591abd2c8671c899f12ed2bfe22c955a814b02940704a0994122f5c22b8bc49413116c22e8d4a85c7282440640bb81760b8a55cc72f1fe92a363e486130c225c1c099899094c30484a784a5f8f322d5252cc51b02de20f2522c179115928e60af957493f305b428f96f692f319a46e049278a562ae2471d5a12df92216019965c90bb131cacd470f8e1e38543308e2c8e1f197ca3646eb839647ea2a0c8e32b59127624e802b05b6111caec819309361cfc2a08aff1d96504c4bc82590582030c387885d231605040bc96b1011215dc2e887ed233e1baa42ec44705b625e424e870f282600cc16080c3048237247b685772d82111c12297111ab11c3e22382db12f2504c16080c30e1e09046e48f6d09ce15da387c44705b625e4a0982c1231604fc4934541888e0b6c4bc849d0066504c16080c30e7e1c3c52c8241299e5f8224ec44701860b6cac3449b8726065c69a4463a72a32ba1b8c37106291146398910e87731984a8a41e58202079432e83b9093612742288cbb175e3364299866b2f22118c4d989410e7210ac88f82db2f8d11462fc87d90bc21974080874d217e5d7c9ae898908aa199c4428fc127fa250448184510b665c94b3b84df19291146400865d110a2eb42a08739217a1df4b0b8ca908a23282321c5d92cad127624d83b903ca040424e87d5217e5d7c9ae86670c8626cc6589119196d190ebaf86670e9a11e432e805d0a82453c819906e893b197465d8caf175e3224335979108b644443e98149136624fc4a28c9d085610f424b849d119221ec61181f3077e0b6c832449b8772079432e810132da32ec52a8caf04721cbcc888cc30cd23a8c215911f092e126c24e9409032649f493981c3140258fcc6d43b983ca0ee4cb6865d0202190c6d08ded087608e476c9911133a4a5c6eb4643b2da19743de872f0c8626cca8a89a51346240c42e995104726444704485d9242199c29985e109be3a0c303823921f5190e215911f087610fc56c8dc7189e27640c984750cd236b21dcc1e50772190c3ea90bf2ebe199c42e89b30876276423c8d4693b325dc49f89212b6e0e7c741485daebe199c3ea90bf08aa4d7432e87bd0bf2200408089d910ba22144c489f914723aac68287d31da928e63768729096e342a4fccd972232367242ec4791f81190e0f283b9020221745f48d5f1416368421d85e10cba1ef46f686951db212dc4ce8d111276190c0bf955890bb079432e885d13f254544d289a3133a3f6c490893b1472549c1cd8e8294735e4460549f988760e5c8f095b71b8d21760f285330cba04044fc842b223e10ec21f885d189e250439c82db1fb6240ca2f8dc693f319744d99515134619ac49087bd0fe6302c34a84df0c36539a1dcc65d0f7a1fcc080843507060ee44fc91e11416605ca8a8c0b13461a5426f861b3309282e3358be893f319744d991c529f22fa21dcc4050cba04043ea90bf2ebe4d7422a86671109079608081e50faa650c85f89f9077211543de85f90fe6177c5058d9b1a8a32948d283832fe615eca998a389417282c64991112a66320a505c5df08aa1ef42fc87f3087654cc5308a0b222228e42bd8d089473268c4ce97ef26fa5db469390331859282e5df917719d10ee63de85f90fe6200457a89d50cc20ee46aa85df0706379434a87972a6634223cbc7d30f2d27e63ea8479217d07963de87f3020261142ef8de919a63704397843b101626944d18fdb124227e46c08a0b1c665fbc71784df03ca549a505c7bd308a37a4397880b1346248466981370b7a38bc26f89ab0c1231c4096844717c527e61c1911130aa34b48648e328ab3156495449dbae8e0d324eccbe717c22ea45ef4737885206bcaff457b8e5e331c405455d95f22cdc5a98b3316cd0406080823932e904062b9857b32621b9c37485d10e6e1a4434381011b9209040d6943d0d0614fccc396850ab915ce2e885730d21272e5ab89d91d46276a2b9c7d5217e1d34c97857b00ba1cdc9ae8d7132860c34c9886e70dd21b342e88a452882372423681b708aa3b7406181bb1336) (q (ReplayFast.packedGroup 6 0x9c2a68d8d08a500960128245089d0096cb0937501ba01c403a807706fa0094a2085da804b016402b80530cee3faa00ec0730046009c03b84ad166e09ec00e9375089e29540a084ed16ce28dc510827132c22b64510807100ea2e0c1be8353253e1bfc8c7401d81ba00942e88b83171620947f085c3163200742568b370f7a1fcc13d807300e20164011805500ea01dc6ce8b7909f2012432e8b530cea279c5388559033e17fc55480990d9a45c453e8141029245ea04cce6707062952024c4f90f9e037433389c50b6601cc038805900ae0124029805500ea01dc8a4933b22da48b496486350c6e039c0ea943313ce0aac33a824b0a6a2d4a012c0dd003a2e2c2568b37004e01dc2748af90cc2199c01285810ce23b545a9855d16cd009657c807100b201dc58c85db026e2de45b384f909be4c9200ec4ad166e09ec1bc8b8b01ba01cc038805300aa01d403b801d16a63b2c2bf89e716323ce42e1866115f100762568b3704f616c406e807300e201d403b801d0b02170c76a80990cd6009204ccaf90a662e0c3a28697095a2cdc32e87230bbe1ef43f9827b01ba16cc4d989770d7a479c4a0896f08120bbc55495171441007632e85b117061c8c3de87f3138a03742d9805900ae0124029805516321d1c29a866922064fbc4a08589003a4b2c91a933f218a25bc0af80e7045618b427b809904a621fc08b882c8b6303742e48b190afe17ec5a9457f80e601c403a80771d9600744f3437997160374039807100a6015403a80771fc22e0c2e885fb15f22d4c3308ecb1e72279a13dc4ad166e0374039807100b201d403b824504721a144f3827b17163f845c185c90ba204dc58c8af916f219bc33088d684f701c403b996132be51042d885da804b279c1bc97ae803b0094029805500ea3ce400e866f1012441c22681b503662954510827b18e6214c8a5839d05e645642598a4a8ab301640298055252248ac0ea916a895b03742ac8b530fea178c2bf8b8b0bf62e0c3918fe12a56091452a8a7d0d161efc3e984ad0cce1af42e18b190a6a1c0c6ce8b788e071a5c57688ee8d7b178c3fa807100ee2be42ed94290b0224fcbf78ed48bf7178c2d980590b92174409b8b1915f22de433485350cbe13e43a48a070c8115fe02c8057004e01d403b995f069645d4380857f2e0d156606e802700ee17b489f91750ab23f845c185d109d515668d7812d14aa44fc2ac95e327fe2d9c554817f1836540c5104559804e01dc27544ad87022952241c72b10090c9e0e084ad038d037606e8327291e120a2a2c7bf145d120e5c18fe100e201d49ba837d1fc2015c0298b6932bd113e03980710046113ca4a949726ea450a1bcc07300e201d403b846b13cd0c9e06e8379004600840128027064e2c342ac8b130d2209147f24327a0fa0c9c2a2848313b9151619393950d2209145b190a6864f072c1cb949b0ce6199c14485450396008401181a9283e01544898b41030614d42f19623127e2514495887b12d60c9a2accb630d21151683e839700e6008c010807509f211b4a99875b188606a45388b630a1a43d4317450d968e430c5a6439788f217ec5458e6a864f507ca998a688513115483e40dd81ba28f414480dd00a6016458c85fb32310a2606e805700a60a245a2832732c229d490283430bf62a2c7598abf069e2a841f68d96864f658456883270ea248142fd8a8b1d661df450c8aa10d9a40a4c0488dc864f016409b8b70851303741448a3d0fe601cc038805900ea01dc09b8b790d2e1d244f3810104722be4c6c872f032a2d4c32f9239059a3b72144c1cb01ba28f42c08059004e014c02a80770cde04dc7c38b7909f20a24518921d22ca1a0c0ea81e102023e7c511924f107e13a40d581af035a20243d8428980ae014c56c845b08b229f482b8aa881bb03742a28397168a507c2ac8d4932da04043f9875f064e2b1c5618829155a274c55e87490c5e1af439487bb135a197c91c82ab04a6226c7e5902105110c9e0808d49064e14343dd8703087a26ecca88479150926ee23c8a928e0711e490289f28a1b11e454a4327aa6610c4202874d020265b46a48021004e16042a6975f0cce1fec400845500ae014c9028c6b064e445c286878713961c0c52e8ae518762b82381c5310b522994ca08b1e8b53197c7ec45598d2a1a5c5ac40dd80b204dc2a2839700e601c4013807500ee2de45a28ad902022be427c9205144240645b384eb087a1eecca88b531f3e2cdc06e84df264515162a29961171515162a2996116c11516236996115a2658452691970e9a28dc0398071004e01d403b85450d9a26eca15877d154213ac57887391a4e406450c845304e215622a2d961154227d49028a18872f151458c8b05072e2c4c905938b2ec226ec51a8a89156227fc2b9c6cd13e90e5e2a285a916322c142b98add0e0635243dd87f300b204dc5848b012852178ca888941127e3f6cbf787870d9a1aac1cb8a348e072c1457e8d49160226cc4ec8a348abb137c02c80570cba2ccc99286b9258d1516cb08379171616a402980590e061b343a799190a8a65841bc802700ee50f4275871b0aba2be45a98b670f76184459386912a2206ac0dc8427048a47dc62343798cee0de22d4c05900a6199c2d486672ebe2c627e5d19715053e7e013807709d644fa7c3c05700a662d276ec05700a6) (ReplayFast.packedGroup 6 0x1b3450c86670c7616e42db8ce119861d3c3478ce329920792127c6cd19961cac32d84df0a663f6c48195270abe555c15880f10a3a0bdc04a82ed2b46093a17bcccb09be1cac48195570a66196c2af80f10b663f6ca938a19153e293c5298695074e1d843a1858519c216fc7c7868f122e338ca358a21123e248449d89a32f62202c17b968c9443178432d84df1d0605a43034a198e56332c32d84df0a66293c529897716664ee4adb8941127e0ac428f89031242157caab8e8301e205a441d806d112225b412787611f1e2b5436e424f849e0bb41394955859e0e0c26f87e7160625544a7848b2f2927ce2f082cf0706306c20988dd11be3f6c41b93670c06191a091c9f3024527fe26a936693e75434a5b49ddac7e27724f3cd9104c204046ae49dd9402590c2ed8f8893a35fa44e347b79a8a35f44128d7e84c354cc3ad949927321f54b9089d11886199c2a782610f721f243db89dd0cc207944f38ce9177e35148bb8c9293cf26cc4f38c951a8d279e4bb894112063f6c4d989d91b1632624eecd870d2a27723dbc9ad1a8635d4840951084c31f549cc953304c21f949d788b684c3153ca9993990faa5c843ad8c43293219dc4f387fb103a1a443f288b7065e0b2ca6589f3038204a46478a9904c21eda4f9c52b0ff61cec0828775138a11924f3c7d523ba1e1c165916713c7184c5c3861093a3526433b8c430cce1f542a78b6313a247743c38691059614aca6590b493a3657c39e87c7312a1f543fd81230a9e57cc4e88ce9177e35146b089ad1af235f461f814909be16d41a9922723fa278c3f249d1b2be1cf43e3989513a22ef46b78ce71a8644d464849d18faa1fec091854f0cb627445e08d4719d636146b18a25029216d41a992310fca480c4f1c52b301d27766788bc71a9a326c25b8d7e852747ec0ac81570c2200c404484ea84f30a4c13c49d38f325c224e5c7d3070e5f0a4dfc7c128ca181a4c4c7250e423792389cb07191e06fa224c2d706ca11f406f9462874305fc22440239bc60e843fd89891b321d7c3ea87131bc2258c5b18d690f8e1b349ae964f1ba626b4caf82e30d161a443a386690a6a1c7c39e8b290cf616ccc918545104e2f7c17f876d01fe260457180228e270e844c4871287430e846cc8989a732378a1d0c3a11bc265846ef43a19bbe1d441d08c431bc50e8665989bf1a0e0e043df87f30742377434b89ad0bc612dca848bdf11b6272c629995d1aa626246f149cba052354c40f8de2937f54cc6f149bb833e55624c4c9ad0742377434b8431272a54cc5ef8d07054a1eec6ed43a19bbe1f5c2228de11bb61a543dd8de31ae24d74cb689ad1ba62f7c29a8cb3147a1154baf86670f5e354c4c483a11a0e12dc6cc47af83060e0c21a963b2c4517461238690867f11f43ec83e1043258543d7833f0ba126b64d689bf1c3226ec8728e1a937f38744e58c65137e26b46d749cb9c3a54cc4e2c7392c8a1ba437082a093773874a20938b1b5e1f1c4dd8d6d1bb24d746fa995f312a14c470a873d1c3231943a38c55198926fe4df95331a3526fe4dd8d6d059e1fdc81488dd11b623240808dd91c2a1a5470e939526ba2fd46fa94ff2fa20a143a48a2d1c2d26ee8cb8e1c935b4e6470e447388e651124c2c51b0a3e4ce24b5c6e112571f5c31f43718fae208c2ac91dc803b00741b848d7803a2a3243dc01d2321127600e849c85bb007416e4543803a150a23ac01d08e9214e00e8b42907f007489b46e3803a1b8a402c01d24911ec600e8f948477007411d477d803a47ca37fc01d1e851b9600e86e48d7b0074c6d469d803a433a316c01d22750c5600e831486df00741b74373803a0dca1afc01d06bd18ae00e869c8bf7007451d45ab803a16aa2e8c01d1639173600e8dc88b6300745a44589803a290a2bfc01d1555091e00e8246846b007411a4133803a04ca2aec01d0b990fde00e83f68ab300744df431f803a0c7a2a2c01d15210bfe00e82fe8a1b007460f44e9803a3eda256c01d1f6111e600e8f9c889f00747cc4409803a3e4a1cbc01d1ef10df600e8f76834f00740d34379803a3db2177c01d1ec909ee00e8f5e84a700747ac4117803a3d5206ec01d1e9d026600e8f4c811b00747a44077803a50e203ac01d1e7d01ce00e8f2280e300744c24059803a3c7202bc01d1e1100d600e803480ab00740464053803a3b82024d123239249ea013c5c30d05009665481c0804724f4b114021a46a4cfc3139346803b00741cb9399004a01cc011802100aa01d4024842b2a66100c0298027008e29d45508a4d169a0fbc9ca89e30352060c0a491c2804f00949cc8027009210aca998053283e015c5b58a6f148e1a5c3df875b272a277425b8c43168d015e0129399009210aca99882500a7507c5688ac71506296c34b85450eb64e544e982a518862af2024d533273200940398023004201d420193950092011c5a689e314ea2a845688d27149a06a40c183ef249901269cc8027272a0094a0f805900aa01240298ac713a62a0c52d86970a8a18ac15286730a19014e03a80730806014c4128a6e80a7015441289dd2326291a013d395004d01267da843b1955009e6a4804901ba17442e487fb00460084013854d0352404402b805308f20d0a024d55f01ba17442e49399004a1fec03980211a925d7c3428049038a3bcc65440498042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c09a885f113620ac42186b5075e0a3a06bc02507061f0c34a87f505fa035c47642fd83d200944a7899d05fa549c211c2ed0777197c21a857a85fb378c1278257a6ea37ca127c383086a2b0206bc025070607a40a587c30c764df406b8de326ea37cc21a8729308a1034405824f13460ecc45e8e9281af1f340a586950fea14cc39589710d66095c176865b2b6e188c06b42ed84a238a212bc72b0fea1a5429989710e86009449d838302961b343e1865f086a15ec32386bb134a268c0c281871fb622f4a9386af07520e8c59a8e2509ae059c09a86c710be0a1412b882a849f18ec6f18d1126ea37cc394984521362fa410ec6cd2b6a37bc36798831be211246eb41e9829600943e186950fea07a417885e1043a2bdc5798c591abe1cb4138838308660b3c17684232516660c17e82b5070a093c058813110960ea460d889f117e22e40c28fdb26fa23b4357976d09b220bc42183bb0881108e219838304e21cb42f086cd0f8622a44558949117a01e44d286af07520e8c3e6860307da542c9e88df2870b0b3c219838304e21cb42f087c31f5620c4425889b070a04bc21182fd1152229c4a488bd00f24df41d184132eda061c1d984410d5e211426c882a88831adc1474423849e02c21c2c2cf08660e0c138872d0f86306c77a818701610bb62f0851f0a321b4436a89bf1bde37c432e84451be5093e21980930a7227ca10ec1e905e20094299872b09be196c10e81a384e21f9cadb89570cce24140d1855e843b07a4178865b09be1cac299814b004a1f0c50d8a1f043a59341768c7c843b07a4624802502960bc49c587c7189e605ccb08ba318f608e4367868b18f2199c84741e9870a093c22181e9004a1f0c122842318d231f422089d90cce08743358ba28883196c395880b157226944d1817f120624842d74423870a093c122844303d200942208e29087e108a220c2710cb61f9c739895702fe241449285ae884700941388385049e0914221865f0d7626ac4318b3509b64ab494193db2c364b545aa92e2870b00946f18c5904e211046d081e9088637cc32e843f070a108c55792ac870b110ca6181e91be610fc1c2444188823164012843904e2378c3e1865d2a16268c45e958305c23444b12955902fe0e165058b38849f00943e1824f18d249a46db8e2904e210fc32f950b1346267445e893b2b06348c17095592c4a05fc59f8bfa849f00941278c4f135649a46e8424f829600941278a1b143e0d4463e844b13be287c50d865b09be1cac29987c3234239cc5598941127e09bc28f8903124215942af8a2101e220eca3580af012a482c3b089ae86a3196c26f872b0a661f0c21d82ed90162ae44d289a31fb6240c49095270aca5c94510826f012614740788f5a849f00943e189ab04e21f9c21c8e731cf6255c4ac817f015a24944618e832b0604b412795591a79093e22581c682970bb46f1814b0e4200943e1824f129e2674aa08c5926ea37cc32e880b339a10d412295171abd093e17680250296093c6af83510a6a375c2978de30bc21f0c34a87f5070a158eb058d10870b1d7c1c5986b08e23a7caa48740849f0d4429a8dd71bc6178439087c30d2a1fd41c188ed049e37cc32e909b17d21f3c3e98def029e34421a8cde306a2357c1c28441a4d237ca1c2c93b2f6205fca4899ca86a3378c390824f1be619740c48435213631643ce8825326a3682127d3752716093c62c42f78cd66632176c14b004a1f0c34a87f50a660bb42f086ad09be196c73f8b33270621444a78957127624948d08e83012604bc17b866b0c42188c44588ed07060e1443a8b8924d22a9a17bc4df0e423e0c311839885db052c01282511c52197c0c48c690ebe0bb46fe8e5f0cbe178c29987210fea0bdcbc889f723ae2fea17bc7c3127e20dc27f89a71a46202ca5284351aed0bb62f18e290cbe1f0c3fa995132aa10d449f8e5f1aee13fc4fe427383864f4c4e8414b804a1f0c0a58e2700461cac1398e290cbe06241768db70876202c4d28fdb0d56099c011865f1b6e10ec40589a51206389c634836505ae62c405685630b664812176c65f031231a439c82ed086a35dccc9915285db197c0c48c69089a1ce439587c3101626947ed86ab04ce5bba139c14b04a349a49ba82f08297052c6f8802504a200946f9865d0312316431d82731abe079439c865d048a0ddc703844116be099c0bf8dd70d5657e4bf54273804a37cc32e818918b21ca431d843521361e740f2844d31e109466f887352ec263549b98c591abe093e4fa8da08313666ca85414b804a196c3e18b330a66052c2d986670d0d009634a87f51976294c5278ccb0a66137c32d872b153e178450c8667004a39fc9c18851029603c44a789570a3616cc49d892523423a0c51080930222608c42f886510e6246c4269431015e0a8c174826d0506093c2df97cd0b0a06241678970849f0ba4151875f06a21a241228ced254657b494f4025997628643338ccb0bc22a7c395865b09be14cc5278a530d2a1fd4127892312823a0c3038a21234204b4088817f3046217c432889505da157c48089492a4e0ac4310866b0c3622345d78251105608e4139808f0d120ba401242ed999632ec12789412342248c7418a9f1442608c432891b10c2137c2f0865b0c0e147c5278a5305da20ec36b99550b7d0bb62d98ccb1976) (ReplayFast.packedGroup 6 0x197421a880b133a24ec4d188bd07060094135821d01864dd439f840505ae540c11c962b1b5a201c881817f0cce4ddc84e426ba6ea101404a802504d61c84a818caf1ba209be32e909a84d7025472387290cba484212bd62b1c250876a818bda83d31c8440589a3117a2694455838304e20b3c0c48ea7006e32d4cc183a90daa1b5c1d990c682cf33844f88ce2812b0bb40128101012a0bc40129503334d044e23e823903824f4c4e9833e8033064c00c4095804a04046658025012a044c691838124d238a4634843f02ce285c62f8db707da061622190b082cf389c3678e250fae1b349348e5f088644f4a6d4113a4d20c3417089cd1cbd025624e802583d2025406b8d77022600942398bfa804b035c01180951aee49a4714802503d2044c22f8db70876665c0a5c99d12765e42089c0d703d202546bb80250296008c0c38d23070249a4714865f0e5614cc3e18db708760fbcccb89a51346240c45e83a32152099c2b28e5f015a0b6c39c89c281af07a4089802501ae196c2f081670a664dd416d8447030a60a44bb8667051e4dd465b8c16830b137c4a0818512065f1c5b287391c8d059e0f481130936111c16d937501ae196c29985e102961b340128167071634d40bf819b234225040c297c71c261ce414e954f1c8d059e12b80250bc2035c32d87c309be052c0f48113043a18240978fc726ea1cac29980950d9a1a543fa863b04de0a3c70981671a7a1d541c087d70d8a13ccb0584ff0fa6253c47f893f11de549caab91a116421314135809310e90a3e0f4811301ae00942f0865b030a46840bf8d350f521e84a68814a84df009406b865b0bc2052c0f4811326ea1b347228185234205fc8b48d3484af178406b865b004a1f0c26f814b03d2044c10e8609088e0b6c9ba872b0a661a543fa86cf04ae0e641378fdb2f8e549c39c839b1c8e3b4c4d1999684df1f0c34a89a511de15ec1c08d3c84af052c36781e90226111c9ba80d70cb617840128eb90fa2061468c8d3b234205fc23a421d888e0b6c9ba865b09be1cac29985e105d21b343e186950fea248c48f8fdb12065f1c49d95272aae157c38087392342099c13780ad012603c40bf8319015e34d49b2884b06fe1ea41c588fb11da0cac363821d0d9e1f4469d421d8e5614cc32d84df0abe14747228d8b0db9044e0f4937501ae137c395809505d2052c0128aa3154e36541a88d4f089a044c4918fdb1206549caab8267015a362c4c38d928227035c01285e10cb607a49ba80951b2a06148d0817f02962a8c1748aa706a2353c22684df0f86182410e8901120625244d281132a4d087632d82450b5d061626f87c3128224fc41b8fdb1242269ca93860902270e7c2bd40d7812a07a40a580251abe044c06b86a70d46044c3e193751be6061441b89a7101610ec6d08187848a545a0c2d3751be6126c08982db0ffe1b343e181851b4210ec40589a3117a560c688838b08e634d45f4817f033660a45198dd70a5e0a742a38def0d9e37c20c2c11305b61ffc36687c30d2a117ccc98d1117d20e04c148dd7030a37bc3678df106ee63ec2a341858fa65e9c4948be90bc21d5450581490c6613ccc2141138cba095a06bc0951abe17840f4814b004a1f0c34a87f501ae247c490893b134606149ba81131be5061637787290c8e0e846f940d78bc21f0c34a87f526ea37cc39480d70d5e253c4a489a30227202c21d8da108be158a06bd3751be61ca422385e10f86182430382db0ffe1b3434a839f0736202c4d18ed30f9a035c29785351bae151c6f886cf1bde1d5436296e325f9035e9ba8df30e52202c4ce893b1346178434a87f50c36190204ac1e9029600943e1863b01ae1a94089899d012a378c9ba8df3308a10d440540958226267448f88ff0296035c353802504de1a9401e838303d20ba43e1853307760bb42f0865b2aae3a0c51086070abe03c41cf851f02ce20eca35968d015e0254bfa4167a6ea2e22089c14b01ae1a9c012826b0d4a00f40f482e91276044c2998167166a0874176865f086a0eec02093fd134a06140c385e9120620bc2af8565109603c4057421d82ce2cd4012814b03d2035c089853312761a9c13586a5007a0e0c17487c30d2a1fd42f182ed11da197c1dd86290c8e26944448185030e240c417855f0aca212c078968c82cf00940a581e901ae044c299893b0d4e09ac352803d07060ba43e186950fea178432d8977234223b40c2818702ce18a431188890906181c49189211206268caab83bb01e25a345c4985082cf4dd40f44113a6ea0e0c3e186950fea378c2f088ed0d4e1a9431d8df3308a10d484d880b17d2268c490860702261bf43e9821d1a21044e1c187f50c76611421a880b134624ec30d935a81af00941c181e902961b343e186950fea18ec06b86f105fa044c6f185e111da4dd46f99845086a426c4058be9134622f41d183ed09763684ac18d112b6a1f3c6f7411385fa24ec06b82d305aa1bf4378802507061f0c1478b3516620bb432f8435077626944d18fdb117a1abc1d483a309ae059c21181130222191a211c0172d250a3e34a87f50bc2137c32d95b711da188c4df40d7804a035c2f08023051e2674211428f81ae1784011872b0a662cc459a85eb0bd200941c1814b0f861a543fa937d12e20bb432f84351d7a202c20989a3030e22f474983a9056e)) (q (ReplayFast.packedGroup 6 0x22944b6844520e62184a3580610a5257bcb2e82e9006613b4af485f90a9e030c09a8e8b001602d213bc69b0d2a0e7413b42bfa0ce410c1d6869b0d2e002480082a9051a22944b6844520e6226c43e889d28d639640b882bf20b214a49e9860b0c1a0f5c82a83b31f3606ac0db8f6b1d1600e41dd82c9058a406c2818fd687770eb434d869700124004154828d1146013c83380551d0a038c52c9062876701842468f2f0466406c07182c900ed0afe1d6869b0d2e0024800828d113a23c483386990d2a08de28b84e3002317f48364009a78e419c1e79043076617e434a869907b20f7c72c8011194e416428b84e311ea252c222907311e221fc0b883db20aa01847eb82af00123e6c246823701c60eec1144237857e3b94493905d20c6014455d400980c206dc8368e8b0012283c071892720c500461d983db20aa0f3c8219067075a018477c801111a2259c11b9059088a41cc15f8529322e3f5c1ce83f31332123480d8f9b02e6041c02a44458d2e1a5415b851f0db508de1d984d50c21004677c85f920861a544308891002208da220c6990d2a180427143b387660f6c82a83cf20860eb434d8695278e4f4c7eb8ef9073a09dc44888d1091e0fca1d9c3cf0766410a1ddc1cb03a255347b543b385520abc8008237a78e3f5a030c0611f3605b483341f783ee2982030c061208605bc833406180c23be40b4906680c301840ad82371e6a058c8334237836e3a2ca8681cb03fe08dc7648a6b115a406c7eb82f31035018603080670d361a5c1d6906702d2058c0b78ef91e6a410c0d58119078e0f3c1e98f6b20020a3444e946b1cb206dc8368e8b01265b3482c8ca72aa10e860db8e8a8737025c1ccc1ab1ed50e1634d949c86bb66dc8b141eda5ea48340f6915a86a31d1c7094095812a3882034c35d00d23cba19fd72527b25e42186c80d0e7a2892125c6cf04950a7608981010049095e1b282d7316108766828cde83bf48f46ca4113804a510410e8113012a00940ef8d950cba364c2f087f504ae3124a85818913461b3436789132b6a13fc67942579b2a364ca81923c83bf009424e81df0e52095c10e8095004a0c340bf833f18f60a74631433f82fe197439485e10fea09c421f950b031228cc4d289a30d9a1bf429a8fdb11564a2c70889ef06a638346d687572b6a118468c85150702272475383b325610c3604a81df0cba1ca412b821d153e5564186880b134622f419f827106a23464ac194911b590d4610e809503be0cfc54f87290cba0c34755949104e21ca440589a3117a55641a88bb92b062f6a1a8c1890d9a5e7c3d0837f0f5243bc753433f953e1ca432e830d1016268caac85e10fea13fc61b430d885610ec21f8943189d0a7629a8a33087e0a720efc25705c2087404a80251c8e384c0ef849d18fa5894aac817f182e01f4be78e4512823f6c4f741df9a7a02542f08a9f004a1a543fa849d18fa09c40ef8dd10872235217ec5cd0d21095e10e8095153e009412b82fd1a7a1a54bdf81df182e12dc6e842fd84ae087404a85e1004a1fd432e82fd04e210fca8589a513462674455893b2f7e0c3427f8d3b0cd64d6c0ef86fd1786340a186c4ff17710bf63ff8d8f18f60a7641281df189d095e01297112ab2170c0d78690843b044c64e80252882059c0efc4610886091425f84bd06ce04c620083790d21044e04a8025022608740988ce1195e525461182cf0e4232bc2028a9f0d2a18ecb268ce30cba202c4ce893b26fa07a4661875d04ae060c4d4998f0cce077c0f782450b5a491c64b91e284af5efc5d741e98fea14d43d64131843a044c04a85e1153e1a543fa8383026231ec4d78b810e5a10cc16781e91c8e1974405818910c63a9c01b824f134a268c26e82b711da22ac45e83b33306431c1d441e9826208746e79495004904c610e8113004a51040128721080a025454f964d026231f4627865d04de202c1228ba3133a24ecc25900718c504c61c185e10a9e1a543fa813126fa23b4bb6845503d2374412284990fa6391469e983516f507a61c1865d03123a9c0f486cd0d9e0ecc53d95b516ed04c616782710e420e0c4a788a711722b047f6954133060ea45c486d50dae04c41c2421d82260254012821d04ae0a741a982fc853b0254089821d053a338ca208024853b009404a8113043a0a7417ed44118f90a7601280950226095c147d77d04d7123c74c4257843a5104723421d880a2a7c394865d1f86202c4d288ab104a338463d89af07060b3c753803709160bea089c21d004a025454f81130e52095c32e8431101626749be893b13462484061873f047258ac147812d038205fc13597eb0706330a147c65d0bc2182426a868b0afa199c297935a84af025454f81130e52197410e84311016267453188251829044e10e9375012a00946718113182e060c22c955b11be20dcc0f825682274dd47238ce30706101410e84871a120094061873f012a178454f86950fea32dc33382392c56384c0898961327639141478d3d07de13fcb0588db117260141d2817f30b10a3ebba93510a7a58cc2be4113a6ea0094b158e130a6a08e4671838301861cfc04a85e1153e1a543fa894111de588c3e987cf02fe34f472282d70382044c23e95b502f219fc371421d804a4dd410e95031ba10876012821d2a0632ba135d7f71465087604a8a9f0e52) (q (ReplayFast.packedGroup 6 0x72c0ea8ec92b16189c2d3905c80d7000479a813303aa01aa099c0011e6a043c01d804d00c21a6c34c822b10fa20ac048806b81ee3b22008d0630a36000479a8011039a07540eb8f6b1d924154198906d203606c474580390ab6170403540f7801241640008f350c4e5aa482e4011a0c6000479a801101a71894838401181ea002482c80011e6a189c82e96a91a2a3b242c08011204621f4596401180023cd4b5d96d900223daa004d0670d2a1a640048236816b1da436c40098012419a035c0011e6a013403081d503ae3b2482a8331203603cc03682a706764002008c1b11d150026478893300c200447d2400781260454415400180120eec004800703ee3dac088800120b2018483386012b8a0eca003c0090776001c0358f6b041241c41028ec90002416483385171f36018422088f110fe2ad2035c00120b2419c28b8f9b00d63be430084412b765b12035c0092109001e7cd90670012543477c800120b2145c300844111ee21a4b62940d1ed5000600480072ace02d480d80611f36000444184b080030024003950d1df23e6c01d80b520360184833800120ba0a54b049042800300048319067123602d480d8d150b02265a003c0b52036000483180f7001201840e5800703ee081410382091f363b2482a90710922594c0694007839602d480d800120c603dc0308f6b000e41c41018213042a3e6c76490550922596a003cf6b0002418c833851b0396001c82e806b03fe3b242c3912b0a9e16f2035c0010cce1a22003c62120cd00068338527016a406c004806102663e6c079820100d60004a868ef9037e05d482182b3093e09dc2b7829520ba3d442fc80070a3e4474839429581e60144288829484ef149c099820100d60004004950d039106fe004950d00aa4e8408281be80d700ec01c8ef91d1605c4082805480030004839851f016a406c15a81cb02663e6c07982bf20ba131c03083231d92012cb7b400182663e6c05a901b0012396403580012002097c82e8277057e0ab4c8b8fd684ef00f413b88851fad0afe02881cb01e6002403094311106188484290711df2085482a84912f4109de01c8fa91d15097e26386bf2b9a097a000c2a7000101ae0e580b5203604cc7cd80f30012018472c806b0a22417426386bf2b9a097c800838511365bc212fd6e70d82097c959871c840302d480d81331f3603cc030869b0d2e020c04382a30402072c15f90730596249c8219001093e09da15fc1cb054603cc030851f0002400415e9043093e28442224001839603cc030869b0d2e0004764821120aa124413bc28b306e08c2000c04f0d361a5c145889b113e20c442b800101990806043800902ad04ce29380091d0a0424ab3800903ee3dac1518173016a406c34d8697040207fc82a8ec901d2101c42b889f11f60a2c80082bd235a410c2229072816b002434d8697016a149c0858121208604cc7cd81731d0a026415d82a3058241cc8008fd720ce11144b28967113622441468277075e3be482a82012a1904ce83380b50012421477c806120da17fc099854f0ade3a2c076870d07ba3dac0e5940c826702d409090430012421477c822520da17fc0994139855e09dc43381388267018434c86970d16217482e85110c7224e4498894b11f2111427d90730b020cba090c2c707bd03f6222975309c102d60998f9b20c603d400480610d361a648428ef9007603f4764804b016a04340908f6b012e073c15f40b581fa3b240258009210a3be401d81331f36418c833851b01ea02d4821806102b2072ca4580611cb25cf47d59073055e0aa47eb8301200103f600490851df204cc7cd906320ce146c07a80b520860cc482a83cb01fa05621e5c48d007604841968f6b2002074402782a920690afe41596f08267419c0838173016a410c34d869702660aec02a900105460b2483984452afa2592099c1730012148482e862133ee41c205ac00902ea0b1c05a81331e1641cc82e82bf1f3612e454043bba10a3be215fd06301ea05d434c8697057e3b242c187670a1d0afe0048157044a03f61098688816b05d4004836b14d500260308009200202d40ba83cb20aa0afc82c83bb05460aac1539073203601dc08380fd02063e6c7648e8b03b6241a1ddc3bb1df200ec15f9059016a05d40049001009e419c1d680610d361a6434b828d114a226c45188fd07a60b0c1ec901b07be418c28d95cf107a3a2c07180f501d63c2c7cd8ec920ba07fcac5858109f50f7e293810b14a10f6605a83d305860eb434d869700124004146889b10fa0eec77c803b057e41641e59055009e419c030975520c6149c7428a511f36041407f84911d163b240ed97ca87a70eb434d869700124004146889d11220afc82c80b502ea419c34a8fd716a20ba41e9851b0a3e418c83980990596406c38b82f31d150f4e1d6869b0d2e0024800828d0d2a02d41dd88a512da228c77c803b057e41640ba804f00c220f407181330db641ca1ddc2bf20b202d41e983c71cb2329c9e942bf816a00248009067075a1a6c34c86970d2a145c1dd8ef9023255442fc82bf09c50eee8338517001240041d6869b0d2e110415fc8f511460a4205ac0092002419c1d6869b0d2e410c154828d113a23c415f8ef9016a41641d9c517088102d6821800920020aa41d6869b0d2e0a3444e8891057e3be413b8fd720ce) (ReplayFast.packedGroup 6 0x51ac43f80ad1d5e3bda067cf0d0c42033a008ce4d2df60cd4754400f8022003c783808f8b863452040c10900aa0b0c031c0631dd9003e0088e69021a3b9c2b68567001e023c0408ef6811f03b42a7852702223c5c047810b01fe3bc475496fb1e1a51ac0b6884e811f0b2c528808e801f153c43e88470eca5bec7718ea92e8203fc78a95c1001e3b7cba5841b192d044644d80ad1de20ad434d869700c63bb49e3828b1ddd018e34d869500c504362938e690d361a5c34a810901023bdc038885302f63bc478b80551dd20ad41618eef1dda034e17995c904e90206a5b8080819f1a1478a408187da4772031c2f304ea51dc42580b6802339a42fc852700c63bc4008832f1a2a3c5c783808100e2034c786408180a2144c01c8ee701da020477b80ad8242023e78686271dbd02060b582b72131004673480631de239342c080811dce023c2cb85930b3e16747838ea91e4202440088487096612ac77b8efd02d6076c06740118a8a3c5c00888e710ae563a047ce6900c63bc434580818a4e01c403040638bf200e42938e4d01de018c78b82b5015a02040478f07098e3454bb485c90b3616642c88eff1d520c1412d804b2b0a3bdc786816f1f450336048816b093e0774067408f856a03342ed85810ed2023a066c51300a21a5c34a875f0db225b44a6806d126e056c12982c31dee1384786408180c602b478b82b501de00e4040810901fe172c7738ea90096024468a8f070a2604345aa884b10ae3bdc05782e92b0a00bc0668c390396054c76f410d82123b9cadc816d1e1902b678b82b501de1a6c34a8eed05e609d4a3b884b021a03fc056410d8d361a547768275113225b444788f91e2e1a5c2de8f070a26004436c858101ef1d7c0c540ad85ea3aa2047c6970d2a144c00893d70db101ae44888b106a9018eaf484cb0fe10186a5b91dc80170004005808f00d6018c082856f037a393429380ad0e021c1c03040ad837a3934056810d1de102b60de8f0d037a39340888ea901ee02b2088c1050ade03f407c85a10b2a062ccb487511f790436082856f01fa149c18793c91d3632043ae873a81fb1c44183846481ef06f42b7852706262c6c78b95d52b0a034e07e8ef6815b03a402581050ade149c34d86951dda0ab4056827505d25d62056ceed007a15bc4489651098e3c1c0dd85111dce05b441d408f8bf201ae031856f0baa1dac0da91e5005a5c0c1879375089a06ec0de8ef11dce3c4432b8dcc80c706f4780400b8002002c2fc80630ade17543b58f51036a4794016970305d20c3c1899375089a06ec32b806b0bfe27547d984a5206101ae01d869b0d2a42e481b8ff3214a3ee40b4851101e60ab40288fd080c742242ff908c80170004005908900761a6c34c869702d201ac0da8f71022204d442f8861113621fc05680d3210603dc802804f0846023c04b8ecd03762a947d381cb165a018c14540f781a6420c2918169022204d4432894d1cba00ec082869b0d324ed484b851f088a411415e8a511dd24e9479e817b0d8601347d3842301ee023c04b902507d20ca476640f7856a03cc32c40d3822205a401d869b0d320144313862108463cf484980972cb23b32056c169036a3dc4088813510ca253442f889b10d60eb40699005015a411409c84451fc6425c12c839081a71a6c34b8290815b0eb41e783c91e7a41dc0f1969680d71a6c34b869505d20c3c18990251fc60ab409c8275208a223c44a889b10ca56b409a8f3d021a05d474a81552b524012005c001015a16cc37b86ed0d2e1be42b781b501a605a4035800b0baa1dac7a891e5004600b432b85612e0626b447f9375089a111c32f937d02ca2752005c56f0a4e04b43cd800b219603e418b85a10b2a1ceccb484c91b19002e0b48105036a149c34d869503c25c0c174830f062606ec07b81390266002c09a8865112a09d41568f63012e3b02099c13300761a6c34c81bf0846043408781111eae3ac478d8f63173640fc7b741e18ade00b4b2841bf80761a6c34c81331ed204442114133809e01340258ead1d8e279475f40d3800215bc0da81bb01a65c0c07c808f026505967118d7527be4d4469040d380020c4c18782e9037606d47f780d3112a21947d996c51ef504ce0b2803b0d361a6476b81331f6505960888f7a8267012c0b2842281ef3d7475d86631f0903d624f8f2e81a71a6c34a8275055a40c2035c69b0d2a06d40dd8f7d1f720444b628865112a01acb8182e9061e0c4c81b8ff301370ab413a406b80761a6c34c808f0136108c0258eda80c33eecbac40018002419a008c6990d2e144c27d400982161af2000c011001241640008f350c4a189c838885d20b9004683380011e6a00447cd8061021e04541cc8ef880c301ac0088f9b20c6000479a80f51d9207847b5906d00c206ac77c85ff11c606b4745406b80223e6c831806b1df2000479a80d3022a0e62069c0d31d9203d60008f350c4a03dc83840d3a0c600447cd806b1df203d406980390741034e075800920b2000479a804d01a616042c18d1520b903d6035839b1df101ae004905900023cd4026803b021e01ac838862701ee41747648d1501d616040698091012e3a2c0d68f6a81a71a6c34c94a280d700043128f348023418c0008f3501ea004477c80d300d63a2c09981bf0bfe41b20dfc0012da63cd2099c0011e6a)))) (q (q (ReplayFast.packedGroup 6 0x226c43e83b51d02056c0078f9101da3aba007c0390a56042402a82c51f9a06ac0078f6282b705dc7c880ed10de06cc7b140b7819e227444882a90d361a5404c817702b63a747d980b7090e1514174830904ea3fba05bc0cf113621f40b080b682b7033c44d88cf113a22441da82a902c204d605a81650a8902d63bd810b0d361a54174831106060c2413a8e510c4e3fa42638eff0d7e49da036c69b0d2a3a440369045016a409404c815b02e23cf409a900505520ed4067889d1136224446781650a8a0ba418482751fc5059624383f4826b02640b88f3d21121dec31385252105033e1548134816b033c05a41358d361a5ccd440cf819e01b4822816510fa21fc44d946b026905960b580f4826b01b482282b301de1a6c34b89bd2d1a3f8c174827d05164012036c52b036614344298f7101c603fc7d38ecd039e01b48118e6e826712a44bd406d90fa2cb4844406b905a215473740038002002c002800300d640940369088819f06cc7b8406d80da02d60dc8fa680db425c28f82b51d221a5c34a816d03663dc405a9097056a03bc01c896712da51ac03689bd009e3f8c9e3900480d700040058003000a01ac0998e8103723a9415a8e7502da03cc09a80cf1cd904d631286271d42217474b413380163a72035c0010016000c0028a9d026601ac82693d30c1a182c730816480d706e403593d30c1a182c09a8e6302c904d69e9860b0c1a04d472a8164826b4f4c305860d026a05b40b44135a7a6182c306813502d3393c0b2cf13210904d615a80ef019d01ae0dc901720a63e5c077806a819f147c34b86950db623ec44086eb045501ae06782b50a3e1a5c34a84a500d61b6a099c133037200e409a81b302f205940da80ef02d23d4c78f8f1b0a3e0ad40b696732dee0ba4179804f1e4a09f4794416981de00e4026816302d23d5c6418f8082d3058c02680ef00721a6c34c8093000e045443e882d165a05a47e241b59f223d8c79580ed165a05ce003887c82cb05947c88f63039a3caa0b2c5270d2e1a540b28f1f1e36073c0e88ead1e7603fc2548ee90682122436484a51b85059607780390d361a64026816302ca024c0e681151f8a20b40b4c51f056a20ea0b2cf5703aa3ac431384891ee904d601c901720a63cc48e48f9701de0ad428f804d10625bdc00381d903aa3da482897411d8d04ce0dc90311e8e3ecc077815f03663dec090c007039a5bc2088c111135a198471841118cb6197c71140b781da08ca040c49f02d603b434d869505e609d444896d480d7221c119406384220f5ca864051b07208ca024c69b0d2e40c47f78ed7093e0bcc459400380060012007c093009e1a6c34c869721fe0454c0e4003801e014403580031d0e3a747488e9702de111428f894d126e18e42fc8b7e800706e403180490a3e1a2c0b8810b0d2e42141d68081210641247d68527056e128c07682bb00064022040c10b0d2e148c15d805510ba0a8c8228fa7200a128c076800280c74224031909e809306e401c8049213e41247a08fad0a3e472402680ed016d012601c80811f4e3c7c7d98f970092131c026811101ca0c8c75a4081819e020409090891e8e39840678523016204d476b40b181da02440ea822b10fa21fc811946b2db202c42c0854f301d048607680390242131c0998f31027230e476341399cae04d62dd856d0ace0cd2099c111009a012c1918eac8243411479e804d0221020607680390102033c0e58133024239847a38b8d03aa3b5a099c1cb1cae3cc45c681d51d8d0486088804d1e7a172468a408181da033c115808110fa220400388fb1e8e111479841118a3e02da040c0cf0456220447d81b31ed211147bd406b80a2425c85680638372018a003c04d00721a6c34c800680c7131cacd868a80a3003c08580631d4a425c86090530072149c0b7806b00a203b40dc8fc480d70abc1548ff932c6404a028c51100a21a6c34b883d0c4e228c7a98171210a0aec1d6828d2025018e007810b0d361a5c03585270102018c7438e9d056e11144b2889b0c4e39b40b8908505760eb41468e7c80c7033c085803901da018c0288513016e1a6c3138f3102e2421415d83ad2d663ffa031c0ed0072018c067c16b02da4132040c081015a00e4067808f02de04360dc8f96819f033c031c0632099033e289805103723e5c05bc2b72caa1112040c081015b06e473a408181ca0204047c1b91f6502060dc8eb50c4e188478f91fb04263efa035c51300a23a44822908900720adc0b7844512da01b431380ed0c423cf47d389952125003e085869b03661af425982c72996149c2919089075a3a4484b8f71210600e40dc8fa701da05b443796b31e7a0f3c80240059e02003c002986d1e01018e15b80510d2e1a5428997008023127c15980ef0d361a54179806b04e900360eb8230800b003c2938e690a9e004477880051dce042478680811dee0acc0068f17011e3b7c74282c500c5023e3138f07098e5b02006c16f056603bc01c86950a3e11144b3896d28d62244036800d009e01347768eef1dbe0ae40b99014810304242a78e6902f601541518080800b153c002946b10fe3c340b684b0800b03bc01c9531016e5bec05882e91dda3aa4002808f1e2e02b4b0d8ef6815b2d5428984891e0d023e162972d2d81004600785d5011e3c1c0678e691dce03b42b6854f0022) (q (ReplayFast.packedGroup 6 0x2e5e48c0b1746203c5d7400983de07c488940078dc61fb2002d7491231000e0058001000a000c295806d001a001c08c81710132003c0048017202e39540d9850d2e9e3d8c9e980ff194e024c76083c72062073cb21816d090e599a007c00700223a1c086817100723b1c07f8077058a3f4c007806a807300e4077869b0d2e0244057884b28ee227c01e8fd3322e012c7ff403d8d361a5404d403985d20bccaf78fd2802314ac0d9850d10a60b2c07180ff002204cc01c8f6f1ce23ac47bd809102da40fa01cd3d30c16183401c8067055a0a9c01e849103a208a443e90231cde3aecc8b8ebe807b0b2c099803d200500e69e9860b0c1a04640b88039079e421201cc049297a590c0e5844d2bde013c01c8e7d001e3f22027ce65001e3aea024c69b075a3c4c7258e491ca6073c30f403da7a60464ba781b302e204741e78a0d2c8612a472d40398d361a5c145885b2d4900469e9860b0c1a05a2003c52b0d361a64008804d000e005c01e81b30a1a214c7ab80ff1cea024c08a8eb5007220bc42b96bc807b005c34d86970d2a3a1c7cb810902ee249c03b8fff05460b140698fd2802f005c80b8f9702ee026200bc17910a602647c84007802214ac0278009000e005c80b80811fa5005e0d9817901323d8c7e6804905d257ba004ce8100123a1a003c03d044a0134295869b0d3203b402881b302f2143404c80ff1ec62c2c0498007022a005c43e8871237e28e424383ad140101460af852b202e1dec82680b11d8e04e43139048809f1a6c34a80f3009e00f4156805105e6003c13a94771096018c035c1b31ed1018e29581b30a1a03fc0314051809a14ac34d86991d0e06cc2868e7101fe0454732809700d5013e0278e491d0e39e4b2e825d15961f84653404f81e6057c0d9804f05d20484af78f5c809f06cc29580491ed23d74027850d2cba227407f803328d63ac4af4854f0165013e34d86971eba645c7b0804b854e0a2a024c007108e5a3a008c52b1e6239b40d981790a1a214c78d809901fe3c7c7958ead039e003c79295ef05d2206a007c69b0d2a0ab417995a513790036036800d001e00440dc8f1e802305c404c801103723e42008c1710d361a5415980ad0372023c0b2816f009200441798275112e07e2024c52b0d361a5c162965d322e57bc02a80331f160ba407f95e9009e0b4475a854f2b3900460dc8f84801f05ac0078e6d02e20264740849f009202d473e91ad01fe39940089023036639bc73840499136004643e8f2e801f05ac34d8697007203b40078011009205c404c80b71ffa0aa4028902b10ba40f40d98f6303a608ac43e889b009502de0b5849f1e5e21f443f889b28d602d40d98f61031a26f43b282e91f92153c58d40b585660e12028c04f0d361a5c288883d1146012ead49084809305ac79482a900923cac24f82a902d61a6c34b98391e5d0126076869b0d2a0124174804b061209d4792404b8d361a5cae440498d361a5c2a2848700a1004600780ed007205acc8b80490022012c795832b1e76123411988811d8a02dc7a0404bb22e3c94024869b0d2a0bcc13a947710965a3c0d98f1a802303b401c816b0d361a540b88099235a03fc00881b300960bcc13a947710965a3c031c2f51d61012e760804b1ec6073c59696f710fa1444811902b203e131c2c09742802305c48d680ff0132645c7e68ebb0022024472880ed007205ac543903f11023f7476283db04be3fa2024c2af02b63c940b88098801f003c15782a9016a645c7f7400f801e403cc8b80ed0d361a547a38fef02e202648d6903101fe0bcc76b82750122568a007c69b0d2e003c306860b1e8e05c404c9031093e06cc7bd809300920b14af7807705d203fc4598ed6809340c473080491fde018c179841920fd003e9e98f46801b01b400780cf026a03b400681b31ec205cc75740b5855e0acc7e48ffd01030c24af7400d80da033c09a800d02c2645c195815b010203340ec81d501ea127c05a8f2e81eb3d8c81e97411d8103360b099170656056c04080ed045602d643f889103661a6c34a81bb1ec502060768120802306cc7ae400db22e04d400780cf01ea050c1f6800d0022056c05a84c70d825d0c369856b0b0203340408e55140606fc0da40cd9f9a3aec0668ff682b70abc1598fcc816b189c81580811fd1004681880111fdd0036c8b80cf026a003483f848d07620c2c0d98f7a801b03b40a183ed016a223c448800710fe189c0068e5b20f606fc7b7400d82c2123400640b581da073400381d70c4e02d40ad8545065a234c2438881016e1c2c76841d782860fb415786271ca23d740df8fe8839b0584467887d02b60abc7ee848d03ae4efa0adc1610c4e02d42a2848707ea0eb41d88e5b04be41ea09ac00f019e03d40b083ed1f16645c7c282af1f66056c7c8832b1f420ec40e688cf111e04d20e6ce4f0286001c7ab81bf0c4e3eb20dfc4c70d7e097cae68e8d139e442a0add9171f0a1a6c34a82f304ea223c003816481eb1a6c34a810902ee02648d680771ffa0a8c1628fc905e609d4447800703563d82067ce9d001e39f405b86271d2d02de3609356801f0584067889b10fa003c05b81b901ea39d205bc0cf114602dc0ad816483774a9c7ae4165836606e47ab415b8072013434d86990126045441940b7819e226c43e849f02c23cba007c0b7019e) (ReplayFast.packedGroup 6 0x4542eb85d900ba01bc05b97070d161434325864d1faa070c03681c080df044408a9609002a0404011865f135a352403780b1019a007c6db85d70bb2141c02e813b02ba1ba43ba876f1f1a2b9c05288530d16004cc828656802706640cf996700250576c7d8657033e1214bcb93212636189c912413b8bae176400a81010046197c4d6801f1a92658402e832f0ef21dcc03886bd0d1661b409d86571bee15a40e0413b8332067c32780131e8a5e5c84080ad05ba114c97b4115802a0404011865f135a01bc06685d71a9204ec0a18115289641e209dc101065e1fb208ac7ed002a0404011865f135a352403780cd1b6e175c0a181110ea202cc283805d0eea057438d854b13221a2c00998012dea05bc79b81c127a60452066c139019904568688bfa819b1fb40668111802a0404011865f135a01bc08a85d90bae61b403985070fda175c2ec8073180a1d4452087d932c2017408086e9065e1dd427485cd0f561a2c0ae871b0c9e4af401e8347022204ec0b0415d8eea1d447ea80ad08120b7c06e4115802a0404011865f135a352408a41398dce1ba417e4115a40a26ec17840b1802a0404011865f135a352436680b123e21e14077819f06ca0bc2077d7070cad03ae348852d0b9903363c282c70ba203ba058c0150202008c32f89ad00de175c2ec85b30d9a35243f6970700e6007cc008db717f637f47128d23199614c43a4866f09f25554466858a80df19c47674015802a4e64123836d0bf2007c261806f0d161a442e486830fda1b8436684c108aa6584a25844d019a365467180b118f9033600a82470d2217241b685f9003e130c215939900de1fb437086cd1482658408086610f3a34446f78a7f1bad01be00a836d144e007e1ff8138802b0404cb085f9003e01bc1fd83fd04a61a4411c83ad0ebe0d6c27497070f0a47c4066956d079255dc02d8169022a195c19881ad035e067c51480eb17c65b8c8e5815d236246a488291a72332160c00a4169b2c2007c080953302d1033600f87d90202658485f8169003e01bc1fd83fd04a60d6c27489eb0fb218b43d08691020265842fc80cd04721cdc8f897070ebe4da408a96b70cae28a41f5970d035a06bc9e3912f17c65b8c075815d22f2469c31391aa82bb17fc90a915d25564c0c988930902ba0ac48f740eb81d617fc80590d281d74574075930880df033400f87d932c2017408087ed0f56023c374815b0d22172412981b5217e0f9403791fb0d0616245148be321f2114a0dac15b0d221724066801f036a11f450241b58fda1ba40ad869104a6033408085c9065e1dd43b785d9003e1f6437387ab0bf2658402e8675201a04449e9813b07ce058614c83371faa152c2a4803482233f7c3f78e9b20ea3cb2066c01f0d0e1a2c2ec85d700e6050a00fc01f0d0e1a2c2ec85d7063e033432881430d0e175c34585b100e263ea066c1010bf2007c34385d70bb23b3c345975f32c22754066823904821734ab3971909d20a5c3f685071dd261140b0865b022234acbf890dc803f007c2e4869104820d6c27487ed02ef29ac3c24169b08a520200fc5f932c204043af8165003e05a43ea86732802025c4ea89c5188e0794229816113ce000432d870f1a5642bc63741698d0617e4cb081012c7e13c40b4842b022e28a20b4d63f06b61d44cb0805d020205a4374850d0b9a2f8c348816f0eea114c74d819f038105a62fc99612e0e591409a8be308a6067c32b98fb23e215a403881c0826b05e435e97ed0269007e3f686e70dd2173408085f902ca1a443f68775065e05a46a4805d003e05be87c837d0909007e08085f902ca1a442ec87ed0eea0cbc0b48d490dc2570caf686cd0f561d44cb0805d0ebe3a6c0b78589022e067c806842b038232349e9801f21a21e7200fcb73003e05ce5ec8661179505be24284530ee25cfc0e241698fda1ba437099610d0627543ea94010542114c13141658ea26584080867504722754348835b0bae03143f6832f09d2098c250821508ee085c0be81bd08a63fc412b40c58ea2658402e80c501720b2c16382bd333e0d1c10b94208173532c0b281c3038205a405c809f08a603e48dc40b99b1a02e42a64169838607040368751005a00ccb1883b719521c741b299090b4a0d1a0b2c193041a083c3b8943f08a63dca062d961052e04dc37094cb0a025914796802d018a114c0c981c082c3343c6f58cb9226a379a0a1c1430fd9056e3f681458dce050e37485cc8273100412985d0826b63ec32b41338ea2591432184e882430dccc74411d974619ac638411992fe1db208ac69123e206ac32b410d81960512084c5e3145503f629186e70f0903d69cc87ed058e54cc077cf890805035e9ae87d50bee2d5a069c6cb2ee61b1a067c73916be44c434140cd84722bd205bc109063d02d633a95332e222f8c787867105e21ce41b282d72c8a0c6c658965c816757b4c36878481631fdc1c18b3d2eda387c9408e3a815f1a543df83830fee177c476824e815b17cc269409b8e5e14cc2d440978ce62bd2049c5f901ad02463fb9206810b021446b408fa3ba474a040c0c3062901b638480fc80d708e489640678a222612031c2d904f101463948950809f0f4467f404ba8023c62024c7f5247100f63fe85aa8073390414e8e38802f0a746054011979210d460b400f81321fb2006c79907c5))) (q (ReplayFast.packedGroup 6 0x86016801302f6090c27497070472091c00a963f14d65b6cab3878531f628b434285070ca25c64010402d802605ec12184e92e0e08e41238029020217243c291f100e200b4c8c852d065a0cc43f884ef0062584401f402d802605ec12184e90b921e14163970726d24d7411c81011e16477c0168bfb1806024c605402d8026091c0bd824309d217243c289eb0aba08e4026956d2ace0f3c01685a732c2025cb08838f0e6e114cb8382c71e16477c9b4935d005202dc54d81e5133d0136009817b048613a4b8385c90f0a0b1c78591df26d24d7402680b7812a26b201fc03f2c7d0136767804d002605ec12184e90b921e141638f0b0aba65841238029002a169c05b8be3035e43ac2ba847114d502decb0817b012f10ac5359711188d0136009817b048613a4b8385c90f0a0b1c78591df26d215749ae823932c2091c0808ecf0cce2fec5f48bdb1746300c60b843d136500fe3ec87e50f420faa016c9db00e1004e34885d90bae01cc0808029005a1ba43b787750dc2658434580530b92017400981c11d3602dc2e4803f138a1a0a01fc05d1a9205ba009c6910bb2175c0398101005200b43f189e30ede1dd43f0868b0b9201747468c8f007e01340d4812900263e32026c19f0d0642fc20f84d107a900fe34881010bb2175c039802d0dd21b842e499610d16014c02e80b6805b1a442ec85d700e61a2ccb080530b9200a402e8101005a0b1c04b803f009a02de33a80b8809b1a443bc81010ee6658434585d92c8a3cb4229819f0836465c957403f80521a4401687730ef201740808df71d360702016c6910bb2175c039868b005200b4ba0803f0426582201fc0152e0e1fc401d810118ba00fc026929523c6043c84880b3251d013600a8101009a48cc9a492df24ae129415a80f32d9602cc06b404d802a040405b91cf24b2492c252804d0a3e0ad4c6040b7acfa02dc91b93332dc6189c9a040b78a3e02dc90192d72dc6189c96e40b7856a03cc0599229094a5b2a01fd1bb231246f48cd917f2306147c25282b501e65b2a016d99f00521a442ec85d700e65c1c3f8803b016e00b201dc015020200ec01f805b236a5b8c09b40b78d2217642eb868b02ea04ac7749420805b5c1c3f88015020231740169349246e4a648b992e103aa435425282311102410431393412dc63dfc7d29332805b005401682b505620aac9508505258100b600a80c518ba1a2c34881010ebe00b486a80b3016e5d4435899210a3e035e28c932e818b013481340b7a1aa31743f591292862220c05b884109625e8a05bd16f2466155c96f402d98ba4a5480e92732282147c074884122925b8c0224029802a0174080875f02f2035c34885d90bae172417f825300e61af4774970705460b0c3459085333e28b4ba8805b005a04d40a097ed016600a406280e10d06271c072874d02423cdc05b40c582f2035c34885d90bae00b408082ff2e0e01cc09a868b011a172406240e5a69248dc999929922e64b8428b8556805b040406b86910bb2175c0bc8ee90d160bfc35e999f2e0e1f24016860e81af035c0d58101036e4f4c1238179002a1d7ccb0835b047206e427480f10fca55443d08acb006200a427780e11ece04cc6239217009a4ab498a930d21ee4bf48af816301ca12d2070c35b01c2172476785a70f0a0b1c07540f182f20d6c2749707037208e4cb080d7048e1f6407d8176800b4ab49859315261a485c87b80f10b7e0ac400240fb8f5206ac12387d51ece05e427480150bae17243428253026a5c642e280fa81af091c0bc801506961f2406b835b047206e40db81ab09d218b43c397070f0a63ecccf87a90b921a1432b98a9084e5c6407dcc472625035e3e4824702f20b1c08380fb0c59005600a80fd0d21005606b80a5002a17642eb877b0d7a0446b8387f081fb029406b82c706da00543e4810700e205ec316808501f71f648b340d781ae051407d80a501ae091c00a896b0c7e1e1cccf87a90fb252dc0d582390372109c1e6877081f7029406b817b002a1f2408080fb09d218b43c28a5f0bae172427582392f55035e05280150f920404348868b0bb2175c4f181790a1a18b4774999f14be00b6275802d0ea250841a382172de903360b69482816f323405b80cd01ae435c31390e881af033407e89b701ad03f68ea862724e1035e1ac82f321c6189c93040cda1ce497c93789b705e60d6205bcb6d016e27e487e922b25724b6c5a59252816f144cb7b815f02da47d486f91ed2236480435c82f3049a129445940a5802a01be8ee87ed296e1ba4037813f04a501be3f686e702861a4200ac06f0dc21fb403780a5002a02c604b869100e24324b1f4097826e28b402e85d70b92140419284cd1901005603780150202008c04b865f135a02946a486e1026e1e14c7d999f01fa17642e480730a02516cbc1865702ca5d04a31819f0909025e00a9961012e38a2052c01f29c9025e00a996100de1f5c70f8695026e04046a4975f32864e6404b80d7135a54cc6da87b91a4212dc664406f814a1fb409c9961002a01bc71485c9014a01bc00a99610faa3524ca194892249029600a80a5135a6584037801f1b6a04040588d211c521f54baf9943012e387c89a8cc881630054cb0806f2a6638a2052d961002a01bc6a48e2880df040400a80230cbe26b466a80150202008c32f89ad019a) (q (ReplayFast.packedGroup 6 0x5e3468140ddb2be02b406e842b0caa199cc0c81b726ea623c06b82f1153e1c1c38f87350cae17740df869502a207346118ba31892318c1c187f70f2e30dc0e9978d18f1074e3678e66839b1a54c0c8353039a32746b587e7160605bc4a786fb1226582cbc68cf2839b1a543fb8955059e330c4b9980d19ba5e3464441bf9b12302c66c8a251c7e38243fb82cf08b214c43a38973312238f4463978d2aaa03ca0a8cc7b1b26255467040dd9022638c40940adae2610ac056817f036e4dd4c4780d705e24e2ccb0815101ba2e8c5e48955175d05466578d4f189e373c1c182cf01f659e206ed9610f8e06dc21580ad0e5606bc2a79375311e035c17880dd1892364c64e87e706a609c44a7895912922c0c4ad88c5115e260c37a955505f233cc3ec95f302a2244cc9d86cf1ad61db42d998fe82a31f643f3894913061cac67793512b6a421c36681510ab61db206ed961015a05fc0db9375311e035c1788459037e255416794eb01ba20e467041bf88b21fdc34a817f036e4dd4c4780d705e22a7c61183832ab6177c46e88db0f2e3f6c5d48c37270660d463c40ddb2c24dd44d781b7311e035c17884df0d2a05fc54f827129d623742ef8fdb301a4e0caf28c890d9a56d466e40ad836e153c9ba988f01ae0bc49c58dc71b12302c66c8a250fee0e0c167842f11ba236c455890f11921f1ccb0995f1c7e1c1c3848bc304ce2ea4aaa8e3d01e61f7cbc295f301ba08d417780ad1c12199c2798554836f06dc0ddd4411bd906de0db9441197506de9c581b7288236820dbd88f271606dccb094411be22fa4592977d1abd06de9ba944118b1036ec9b84251b024e2c6e08e2f26ea31c466999611c6e5df41a9826a8177064406d80ba836b1154bb641ad8bc619ac4af41398e8e36b2022c139008a4a342ff91848347068c6bc81ad06a606d20d6c1ad036b658471541ad88b251046f2898903465db446e8e2f12a64d744b190691bfd068e9ba8a24833317240744177982e356470941759c6e27b471c417382760952073c7d9078503360a481830212178ca9f828710ee24a40fa81f31cee18cc07380cc82df64ecb5089ee82d3078c209416596de54ba0b1c6730d1505863d394e082bf06e4309415d8a6a178c381415b8d2a1c9c42c88e90ed22524aa0414388b25df2093c7b5071a049c227413b8cd61f4c3f98605100604d2018c031027a13b209cc0450bfa180c8c34137818621b209ac38708ba178c4c982f70bc66322099c1c3038206f4088861082535fa44dc41218a6a13e43348a072c4504560d994b6822313247dd410f944a0a7463840fd89aa1b7a07dc8ab1fb61a54167843326ce550494592850ec6154cc8940f5a7b6586c26140f381e62ecc0778d2f32da34ca079c0ef1a5e34cc0798d310e6a65bc0778d2f1a6603cc698964f1a4a0d2c68e85df286a10ac39a86771a2663549ba937319fa2894c3c8cea81e703bc6978d3302024e6451e975f1a92342c67e84550cce3494078919719d503c6218809a81df34cc9cc8d330ebe33f44128d310f8e4d74a2088b713ba258a054c593015103ae2a19416816f58f43eb91dc80c302dc5eb80b90bf20d6c00280c500c204fc27440e5800a230205bc75f01d61e940728bd126ba2f34334853501d62f6439187f5016e6554077894128ae23cc5ea40b781721e1c46082cb0d9a02dc4a780eb17b21c8c0728bd10cbe200c5e58ba717a602e4354954109aa2e4c30880c302f20de42bb40ef81ca2f449ae8bcd0cd214d405c878711820b2c36687d5016e253c3e480eb17b21c8c3fa9955128223cc5ea875317a61eec35484d50c1e18442f780d30792459a05bc0eb17b21d7c0728bd101de197c5e58ba717b21efc05c87c9245e256c0728bd10fea1e9405b878726ba1f543668bcd0bc626845ea875328ae034c5e983c90d2a582c5d840ef927603ac3af80e517a21e949ae9955179903ae05c962f26ea2e4c05c8ba70f9603945e885e32e2649a45e9842b13c62eec0968499070603545ea86cd125503965ed867317b6299c05c40d78bda503ca0581b315b502e606b8bcb179e2f4c26f80e517b21ef40b98ba713562e4c05c82d70ea21ce402e85790a5e1c7205cc0d717962f3c5e984df01ca2f643d280b9293503a6010869081cb035c5e58bcf17a6137c9ba8b930e662f6cb278bd10cb614cc0d18ba681c30e041de40d7979e51045ec87bd17b6035c5e680e10cce19cc05c8bd109aa19748818837134e03945dd8e8f172603a45eb8723175a3a8a074c0c332e103968cb8bda81c32f6c070934d176103861d6942d2399035e9ae8bda818b00143f640b9979e1ef4339867717a22f3432e984b128224fc41b8fdb1242269c7818bd30e521abc76c839f174d02de08088b70f4901860308bce816b0e34c5740b19c6e0a7471f40978f8e6254ce340939b5a013670988251c2100fe32e865f004500ee330865f135900b617389c0805305e4bf64025804a37b2010c00502b5004e1ae90471761001604980050fb20082002c01302f6090c2748093009a00841fd825323e21e14039850b0fca1e84016823932c2091c014801502021d7c343803b01621a0c01f80ef033e5adc01994a1035a06bc514827f016a4c2c002915f2dc64742049c01302f6090c274975f0d0a03d43c2404d802605ec12184e90052044201fc5093145) (ReplayFast.packedGroup 6 0xd4600583508073002c01c41678016059a1b7c00b0f6d0876005821c86bb002c514435980162f821aac00b18810d2e0058e5e868f002c3d24345801644921a0c00b19b50cd60058c20865b002c623432980162752192c00b15e90c7e005909c8637002cb26431780160dea18ac00b156d0c4600597f0861f002cb8a430d801655e2185c00b25390c1e0059288860b002c6e2430180162e2217cc00b1c810bd60058b8485e7002c62642eb8016367a172c00b1a010b8e0058cf085b3002c69542d180162fc2163c00b19810afe0058bb6857b002c64d42bb8016300215cc00b1c610ade0058bf8856b002c60b42ad8016345a155c00b1a790a9e0058bc68547002c60742a18016353214ac00b1b550a460058c12851f002c6ca428d80163912145c00b1a710a1e0058e0e84ff002c6e842798016384a13bc00b1be509d60058e4684d7002c63e426580163642131c00b1c05097e0058e3884bb002c71a425b801636fa12cc00b08a5095e0058c8684a3002c671424f8016334211bc00b195908c60058be68457002c6f342298016343a112c00b1971085e0058d5c8427002c5d04211801638b2107c00b181108360058cd68413002c6c3420780163482102c00b1c3d080e0058db483f3002c66441bd801637ea066c00b08a617b495281b3037a05e40fc8657019a29ac81d4201915a5b6c13241ff80b20b9437284290a92152c1c980348023002c0088bae83f31ff45228b07019a55420fbc51d0a3e46020f8c00b03be364a0f7c38d3049018e1c6806283d35d04b86869083c70fe4cb5846713a5058e0b181ef03c607a20f7c0151865078e9cc8c3682c730dc0f18c2702c664ac616416382c630cc0f18c270e9a11bc5c782450d1a30ac0f78c25030666744a0896108da515c1a28c3082c7002c0f18c27048a30d439181630f0630b4615875b08da515c7618c3083c7078c00581ef184a30d42188d492ebe30b433381f083df07bc4cd41f1801607c461a41ef801607bc40f8b8f164630b43358c35085607c660c87bf2a22040461441ef9866544c0f4cc270ebe078e0058c33104a30d20f0c75109d20dbc3bf41dd80164914cf141db853245f20ecc19b1a69075e0058c17029234f20e6c3f12f8906fe13e95ef1fcd06ee34a87d302d31f0c7824151858256aa099c7590a7504665cf8bc517560e0caf340fd94120952009c35d002633cc22c8d0281f7177c3e0809081df31ec4f08e3e81af1e6c09940cd9e1e0e3c1c685fa815b02b459e40b788f23c3a056c2710e5a1f0c16784330706237446d8fdb115622f49b3928b3306275c1d485190566431a055c271129222f48994097870661d2045c38308660b3c0b4976c809f1fd409a400bb2be1c0400587c70faa0b8ccb0935d16c65104bb887f90d2235a44b1852b13ba52e407383c901a6133c365401b88c60182005c7f927161f1ca2080d7281e0d2ca2a89e30e021c1c384873d015a1a2c34881a3001602dc0d99269027a06f4045961b009e18fc3ec908514f2020c33c859f00c20f3400d404f8a561f84b2182ff297203fcbc280ab006a015ca2e804f0d95022e06b94410f8e278c9c580ad0d220d2c934940f0366002c34587f923ba1fb44c887d70fb2421429580970bb619e42cf80610116006a05bc179016e382a056c1b9281d002e05681510a66035ca2087c713c6515439e871f0e121c041a5938b0fea068c07e800b061a49a409f8d89019a477431f852b2c860bfca5c80ff2891033616787d70fb238f482780ef0e8a48fa005c0fd0b66002c05681510a66035ca2a873d0e3e1fd434a87c301f603343eb8a5f09aa49a453989130d521d144a78957129225c448289830ac21db41758c48819b03ec06b94550e7a002ca2087c713c604b4a07842b019a49a462440fb80161f0c34a80fd2716035c1a594550e7a0544a2087c713c604b438f87090e0e503c21580ad070604fc0de81b301f604647ed81b707da586c1d288b9037618fc366852b2c860bfc35494b901fe1354bc280ab00ae183a0ddc7f50f9a178c47641b7a3ba1fb4b018a5e823322fc1d283ed07de47743ec8c3681f70e0c3e1827101f6292207ec00b01ae51043e389e3025a515439e940f08560d2c0568c7b1c7e49a40668d930f9a297c2f180fc819b09c43e191dd0c7e0fb43668aeb0755002e06b94550e7a1c7ca0794410f8e278c1a5938b015a49a409f81b903661a2c3488ce1034616cc66c8c23193a1a541a982cf00161b340668cc30cf215fc2cf91fb175e0b2c86840cd8e8e07a408c400b98460d4c5278a53193a336433385f90fda18fc3e687d70fb229e466e8adf1912020c3678457019a19e400541a38a8a3fec3f64151a88232ec0dd80d728aa1cf4a20834b24d237c462c8d5f104e0a3a06bd441015a00949c580ad01ae036e14e8dc681af02b406b8251053a336493498171b11035e056880101ae196c17640d7815a51049c5863b32be658438f873d01ae043c058811306a6109411c8d89059e036c06ec6790d15036e70487470b6a012485991eb206d035e00b80ada6ea4e2ccb080ad01b649a406b80dd1806334c6388d81028638da06ecbfd0346333206bc0ad1b81022e07384848107022c04185da815b4e2c06d9375311e035c1788a9f036e02b4c0c80dd195e353c6278dc70fce1fdc34a84df0bbe253c36f960b2426))))) (q (q (q (ReplayFast.packedGroup 6 0xe0c02087bf117a201c1d18df12fde0e941a582671c8604b43e481530d39087e29a834104ea1d1cb11812112820a3448783b2813f064c2498495090e08e404f41a1800a49f204fc015010f4a0c939836504b100660c9847700326574cca82e10ffe08e4348808728c608641b4809f1729021e11c819308ee657400c979f0f520d6c3a8881d010e495407c81c100721ea43d0813f0c59037e17c826b04e20942043d99532ba021c3a881932f3e1ea4333940524aa00dc23b81a10fe6199c33485e3043e037c68c8c631b5a330c0dd8e08810f611c00c81932f3e49543d49995056e2674b90842b006e021c66c902d1bd90ade49d995d0032064cbcf92550f526654b9087f3006e178ca148da118b232ec6f681bb1a2100363ec800d1e4e0f8215ac4e901890a9e0a283468337108437f819b0f610a8e2ef9898848f1a4459d8576828b03140a282a3002a091c030800504610a8e06280210ef61a42123c0c5000a21ec22182470d22091c002946908aa0ddc10991170dc200549cc86cd0b66172434581990cce0a8c15386fd059e40e45ce42a79d7a2eba151cba5178206245c84231a1da49f425292d08427058415a420f8fa623ba0b0d533232e0afc153820f056e177c9cc806101ca0a440b082310e4a1d6c9ae8c432936066415d83250cce16d4caa91e71282251448794531a1a40a440d420fa6ba4e640b080e50faa18fc4ee88c082c34d743ad816120fa11fc23691970ff61f54107863f1182085c3e48a012c7e143454b82410d220c7c2b68efa841f0394148907d232e11b423f875b0332058415d82a700c20afc3ea85350ff60adc1d0821316221cfc06182d703320e1c3fb820f0f82074c1518e8906564f1c18e43a18e8e1fdc15f82cf20522374c52820e82c30584af840e59a920aec072975f02020adc107866704620e8459943bd856a0ede1db875f03322ebc1a3801d06e22e8c608816f18150ede3af87b317d22ebc3df8baf033214c43af8347048a54ac3e4869117721a2c1c086670d06524ca2591af09aa2f24008812d00060edc45f83a507da47743f687d70d9a40e460843b78a621d1c481890f319a2d6c57442d18e4620545b2419997e6066416883b717de4e6403080a501ca0404a4c8c4317d6199c5ee8bec876f0b44412939900c1066683e82d10e9a20645f7882528fe018204dcb752212449a037c09b011e01bc9ca83c680df0014037409b904a023c04d8101078e319c1db86810902207c6308163188a19a461d409b904a023c052809b078e319c62b83b70d021ef4ca88c60813765b4634819918b1023e05283bd0136011c4128c7b020231640478c69033303143669114811f0054080937f12d61f246318c7924a244fc8d7800509f2023c8fd87d9245a05240b140f18366184204dc487013600dc04d80f1078d0476aac84712e2206cc0cd8125053220fa078c09b023a02940808c592a221efc611409b81360664078919726ba54cc0b1949b0cce20946338c4518763182078d35d013606641de80a501e2316c3de866b2a22040462840f18332026c83e8455077a19b48cb83cb187a03c408080228797066405291171d550f1e4128c7a8137465c46087870b62199c07283c720fa11540cc83bd014a2094622809b18ad0f1e1e183bd03320294412907d0f0e23042d888190d9a039431e87d518c218bc63a80d3144a0f2434a87bb02c60a948cb8c44878719dc23443bd87862e645d180e507790f0e5d18199014a19743de91171016267449d984b26ba2e5a0ccc04703310ef64128b9e876f64e40ccc487104a31b40f280e5135902961db9197077a10ec2438809092e059c0f28ccb0f9225ac0cc800519ba49440528cc2877b0edc2158116877709840f743b7876e209486c43b7890e447c243835d03ca0394840435986b2329207dc69501f50ecec76935087631f3c12543afa3ba0e642ac4377889a1ce41bb8b5f05ae1d44c7b96ef2ec64f1cc4b40fd84aa0a445fb80fd2fe50a0603a84c084fb2ffc32f8be483ef13043f6852b2735019e79981f700ce4d1210bc7872c8647720c5c0ff201a167c2b6818a83df357c0cbc2170faa4e640cb8d5b1aae1eec394935d1ae200546a88d5532aa20dc4d38fc11015065e10b81972732357a0cbc8251a7d054ea0a97e6806f334c005803718e20d9439c8dc100ba59149028acf1b1a1b9c37485c91c6600542e6934f1c0a001487680a589f24baa043c0151db100de12f8dc1010e26944d1899d115622f49be80371b02054c71740379b82097c21d8087134622f401b83af1a59021e12f8825014a38da01bd711088e334c01b800a80fb0b84b12807c806f370463880a5134622f41d88d2d133a4df44d288ab04be38bc0a98037010e36020a9c27108760b3cbb68e9309164a2a052c25f0e6210ec3df80151015021e6e089a513463f6c45e83b11a5a606caac819b032e1ec401a89ad0d3e1f9c6f4403798e21f64141827d0502586c557904b010e284c01781ef08aa00dc6c0962502a500de12f87bf0706029401b43b184be10ec1d7c38107de275c71743ab870260ea1d0c6cd01890e7e08b835c87371efc01b43998d2214ac31f43938fd2214c3f2417584c2356a005c00b02e9077e00581de82ef002c0bb4391801641aa026c00b0099024e0058092870b002c38a437b8016417a1b9c00b2901) (ReplayFast.packedGroup 6 0xeb40c8918d016a1ff4010848506960d1c0f887c926fe44fc09180931a2a0e1c09a87f30fa60524910921d24463cec27b861d09f22024401898d1316236c463945129f653fc1df82d305aa06045be80ee832f65a405a4191816a65a405a80213272389a05ace37016a4e545ff40b59c6e02d48cb8d7c816b00844d687870d9a23041f6907d08aa017c0a487d30f9204d43f98387077e232c4638fdb1c561a5439487bb0d5208f44c5405f80be34a405a80212a5626b205ac05f1a5254cc005405f832265a40c885ed016a1ff409a8255032e373c05281bb054e07c49bf87d91e1e1f2422c860f0f56039c3f28f27071e0e3402f83fb019a14a42fd81e90b9a47e20ddc38b1e1d065e3ee81958ce628fcaf841918042347c092c0212a66389a05ac0b504aa02b63fe80ac816b008405a99691a3d03be1548afa811f177cb0540218042023a058c5c30d2102b6122800d87f2119c006829f0329008609a80ad232e00846be82e7095a19cc01994dd328e19f459585091226359c27c933f0cc2065c29f9716804302b483e8021008e177c0e581350f7a11b423f8dbd04aa08cc66740ad826a00840e587bd015a632ca9a40ada32e02b483e846d1a9502b69ae8135004202b43de9197014a072c6b38eab0dda326425b9534815b029430b408f811e17e4058408f815a177c01081cb026a1fcc670944b033e0df46e781ff011e11c40c88254815b364c67080ef1b9e04940dd8df10bbe00840e5950318f602b4bb64125843e03bc6e78d9319c20e0c01081cb08aa4634092829f0532390c11a825d1c21087e0778dcf048a364c67083830042072c9b48e11043e463412e8e43314e56d463d86cd22a238fa12ec1350f7a1fcc73386cd22e1087e01081cb070604d421a85df037637c49b8817f081e02b646d82651b9e09145c087d304aa0fe405c8e3f089a02b463d40ef9b2633841c18135086a177c01081cb0f7a11640dd8df10466095410f87cd0f9e390c077825d26e205fc207937d1c7e2b049d389ae843f00840e581350f7a177c6c9823304aa11640dd8df10fb2087c077d3692c561e7c077421f8042072c09a87bd0bbe364c1198255070611643ec81bb1be210d4708826f1c86615410f88db0f3e6344207426f9b260e0c22c8135086a09749b8817f081e236c132c0791c7d09762f9977484671164aaa87d3228e231a10fc1350f7a1fcca688e6683770e0c09a84350042072c3de994105461a8412a87cf02fe390cc0c978c8363060c137843507061bc4377841311c25ec207ec2450d1502e626180651af500860d880fd1b9e06c409a80a5017207540dd84550041075611c80dc837703f470880b9026a029466a80370a6a08e40dd81d50cce4d6c2288ea3128a31ec3789453093a364c50a8ce083ab32dc05c41bb826a37c40ea89b281fb4e5405cc5f9017206ec1a39197178a04d4052953301f906ee09a865d17fe011c1a341b1836206ec0fbd399182906ee09a865d0bf206ecc9f8e36836306c4c9f85f9037602c20eac6670d1506ee235978e836306c48cb8c14836304d45e28bab086a06ec0d8825483774e3c60a41b1826a5fcc1448c14834b09c405741a18cd238420cdd9151d12195a0b2c7f70bc605920cac1f70d2104d609a827482fb1a54c4340b58fb2119c1fc80b504f504d609a9533051504d613a8135272a0a4209ac3ad039609d49ae87d5050e095414881353346097209ad07d08aa14d48cb87f502921f4c13281350c2a0bda03ac40100ca0914a5980750d221e843d4964682e314cc29a8dd682bb175c348406588d605c42558245039247ec0ca815d09560914198806502fa0b041b0828280cb0914257819502ba12ac8fd833122ae0abc84a8171090e066c866816b04661a4c440806511a607541fa83b5065645320cdc245095e06540ae84ab23f60cc48ab91d909560914243832b1142499a0bed25b228a07548f44171866206540ae84ab095e0914348800f02e205f40d8809a82e312ac12281710386119c617419586c211b4230831a82bb11840ae846d08aa0d3c1b08ba3175e2f24167976d11ba22ac9458c0a82bb11b4008409f8bfe24d2043c7cf02b900b627e87d700a64772010c09f090e41f4153845b0042004c15581530ffe4404047801502023224a858d11133a24ecbc88037033e07fa010c09f090e41f41538459092612540168015032a00840434195820241f41c58589032a1f2437f819b0366278a0cac037053a38840f28038805b41f424381f107165564aa4858902fe002c08e829d05f2121c1a5800b104a023c0168b38823b5564b8881b30f920474309415384aa20941554113851e5564155409f891e125404f80150472068204fc09f0226054c037c48720fa069400588250bc64d940378167060e556469d8191837638fa0a9d07d090e059c0d2800b060e4d9413585e330e20aac0dd82f8822708e483e809f090e07c422b97a5009a054c1a082390fb241f434586910cce19d42d9800b0a6a044c31f91dd0d9a14ac1fe80732072026406c988b0519044e08982f882a741f411c97a5009a121c4128d3b0fb233843df868b0d2219d400599511be20c7c2e785d300e647743f493d313a5027e0ca809f03260c2c0bf848720fa002c0f88191031e08e4243848f0d161a4433386790b66013429a821f104a178cb118167127e)) (q (ReplayFast.packedGroup 6 0x1d7c056400d8ebe0032010c15d0041039607280208033006401042b5856a008219bc36d004105160a280208447088c01041bf837e00820f0c1e10041020e3af808280171d7c0054015802a0082026c75f0099007e00f802081271d7c04943358ebe0e12192d90700410016002802081d303a40104307a8d20082062c0c500410b9e89c8020816702cc01042e194820082067c0cf00410afe3af89dc85771d7c1b74101820200820f2c1e500410ade3af99228567490401042afa40a0082154c75f06950a9e7ea80208343068401042a3b1d2008214cd79d00410a463af873a85171d7cce342878ebe58f2141c35b004109f66a4802084f717dc01042758a0a0082139d8fb004109be274802084cb5914010425db25e008212ad90b0041094ecba8020848f35c4010423fb222008211ecd8d004108ee4248020846b094c0104233aebe008210fcc81004102360468020841f432401042018ebe4e6a02ec05d004107dea12802083e31b8401041cd8eee00820cac7750041064e3b78020830f1d4401041818e9a00820bac739004105ce3748020826b1b9c010412586ca008208cc5c9004103c62ec802080bf175c010405988560e7a010c0212732017c0e5813500b204640788195024a05ca0a9c18303250466010953300be072c12a802111821e1c16586cd26ba1f543e4907d0ff604d402c813b01e2359c9d591670c5e05d491780850c22244c06985cd066e49dc34840f1a32e008602f81cb026a01640108e27030e03c44018e3f0d2a04646e78ce1030247743ec84b702a5060602f80211c4e061c0788059026a046467087c91b9e197c71f86951be2200c31d8027048612dc69d87d900e60e4c2738246804f072c34880270d15046609a8059030e03c432f8df10042389c0c081191b25060609a8059030e03c432f8df10042389c00e8c7b1c7e200c0c0805f059e33841c1952f11ba3f6c05a81b6830f04d40c38d93086a33820c3cce1026a02946e7843f030e31ea0ddc7c503990426335810880d3127c03441a3886625520d0c36d047506661ae835882eb05d46c940a98c9e02a2044d84506e502160448084803361c400c41338ff604ca093c1270c5501b638c806c832f029419a4195804235ca0c9d39108221bc4bfc41918f9e1c0a0c5c1cb04e505ae39785a882d30e043cb406982d601a20b3c7c913c5048e33587ae81eb1a540b4404b8ff6012a078c1810042389c02f81cb00b218ec09a89c101e209140b3880b2a2226746f8893b003a2cfc0c18d93135e110c07a92ac81e3017c0e580590c7627040108e27030204d46e7818b1b26048c4d289a3133a3f6c45e893b2f2203c46704123826a0604091880a8317060c22c939f0dfa4e4a078c1350f7e017c0e58df11c7e12744d795831126095426a955901e25c420c0d8b70269059e09a81238f7e3382090d16723b904661228443017202d612283af0ab2139c52f405f82ce046402f80930242665405a4121816a046411c805f00b2008409a81210246059c6fc81a1197e1efc21a95111baa11ac402416783aa02d2091c0b500be03746b34121816a08e406e811900be024a08cd395016b017c0cc935d182901be122948f0886172c2e380530171017e03780b5068e04d405a8059180e1eec34a85e3232e2f1483e87f300be03bc23f825481df0e1c107405f804202d45fb87870b02016431d813501de09f431e97730d9a1f54603805f173e030c39f907d1fb6258435589a104ce303416b910d063903be05a813500de0184052805932aa20dc4d38ed9180d02d608c823900de017c65b86670cf61f2434885b3016a174c31e85cf2b3604d463d849d03e2373cc7380ef0f9a1f4c3f480731a7503be09a8e3f0f761a542c080590fe603bc72187d70fd20fb43eb81351c7e1eec34a80590bc61fccbba87571a762b7c3658457319d03be2f1853509f21d24090858b1216102c9b040b580de32dc33d838500b204d46e780a532a21efc0b3406f80be07dcc9f993518f5017e05a80ef00de017c08cc02117ee4e54713406f826a465c60a8477032601ba02fc0b501de1f2402f8749023241f49ca8455178a2eac03d8c068233059c6c98e430fae1f942b98e3e80bf02d402f82e904b2000409a87c900b2178c39885350fe604640b38d930f7e0e0c16795fd12e238fc3e68a76823304d439882e90fe641f422a9395178a046416793e281df01849ca8dce80bf017c09a40b580b204d433480b503ee64fc11f846b332a364c21b880519c240b46f840b580422fdcc9f8e2680bf029421f801a80b3016407780b5289600848cb834a80b306040e580ef016a1ff402f83ad0bda1f245628123235e44fc0c8819503fe045c02c89e9082e111c0af813d027e17ec10081cb0d22068c0c590d11b9d065605a819f01dd064605a944b01dd060605a80ef03020644a258060832303bc0108197332a36ca0c0c487016a03bc010818108f6065c1a54181816a060460a40ef81de011c05a41818faa00840ca8bf681df064460a80ef016a060433880fc830306040108e268303017c0a487d301de0eb40c8918d016a1ff409a87c9235e44fc091812d1a2a364c708838703020efc46388bb19c21efc21a83a483030524243813507da47743f687d70d9a390c27c89a1243a2574414806511b226c48ff9505116a0acc1ab40ef80be) (q (ReplayFast.packedGroup 6 0x6c4a958022828b09140e587fd0019011622e8149243d010e6d0813703de04cc64f8383028a366c0a38cf520fa08b422a866b008a010a0a3c13703de051409d8d9a828b011c6d0413780ea465c6d0412587da551a02ac125088e1ffc11e85712e220b6c02a8275064904c6122801f2a4104ae05487c90bda183c07b8690824f0914850400f84720fdc1fc82e10cf242ac34882b7001d046e4a382d305aa20ba088c0a504a210e413541038ff61d6c58840d7903241f2067ca8f03dd01d62308245088612fc2218075030902f600f8306814f0fb40db407787fe04c2036ca6b001d00be0b991af227e0a0c09f8076805700bc0cf8009005e06ac054802b0d0a19cc122833501260aa42da81af06ba4c248d485ff261500be01580090ce602a4122833501260aa42da802f048a0024342806d037242ec05391b70c064ca2053c5ff0bfa46ca036c11706ba4be498485fd261500bebde96b90cad00ae004868501d1002634582450472002459191cd0fba359403640098d1608e4177802f2c22029c08b868b048a0d7405381170d1602a411c82ef00566274008802f048a09041218009090a049c3ec8f0f3036076c16186872aa201cc11a85270289029e34581af014e194a054c0a90ce21a2a054c67126d2029e3cf87a700d9028622d82aa80db0e4c343405b807e209402d405f8faa1e1c46082bf0596012a02dc0472a6600448cb82e305b24d74156853505ee2514a29878f04ad00c691780c3026e02f4870839505ba139c018883e807f4e548cb803e808b197cb6881ef0246327a01fc03f0486034201fd399014e033c0e081c303021fec01f823b02a2040c06b806d0142087c348403f8466029c06781c3085619dc0e0958b20fa205c333801108aa09f40c087fb0d9a046c12e815f05d23eec1898299022214bc98f805f0c22168c054812b02b20f6c365803f028e08c41aa8045004626b40b58d42808b016c022403f8c220ca401f80450946467201fc9ad007e0d120afc0a7019e09640e1411b838237dc0e6810302021192067c0a70466004483e8d830152046c9cc823320fa029c33b827d0ff6562c19880af038a033c12c411ba732029c83e82330cee060408d958b066207140a8c2a304b1046e119907d1b06029c00880a9802a271a053c0c504661fec13e869104a6107405482a7014e046c11e8ca88267029421a8198823741f411987fb04fa1a44129841d01520a9c05381a902360724236823d04b1041e0f78383159903ce3ed80d281af07046fb97d281a3090415a40cd8cde09e2037c9791b5901a60a4923680b701a48ce405582ea0b9c157404b8eb6380400e87c90e7e012c4604033820e00cc1818055093a00743e4873f0c7e03cc164813320fa23040668333009754cc02594cb0806090406b403380aa016c41180c30e7e0b5c3ab831d2c5a00cc1e2829b165e0c8c382405b8f92030c02d90e110da0e5405e84e505ba019e02b813d0c25016e02a80c30c7e0b14145828700de01dc295857680ab01541a787d70fb20074061873f296e18f452f813f027a139c16e831d115a01bc3f640558f4e041c3e4815f020e030ca5b863d14be04fc09e84e705ba01541af886c80ab52dc52f84e70fb2421409f87c90fae58ac928801d0bf2030c17493c7061222b45b68da900aa0b143f6405580b6153c02a891506f2038c5da806701a221048794107803a0204079c9f104a102063e480c30faa020407983190f0229b2040c0810c7a1f543fd849d0f92030c39f875b020e071c9528efb03f607f441041078186041c3fd873f027e04f416e83210582054402a8ca70b9e15da040c63d0faa1fec24e87c901861cfc0e2871301020b74190958702a200ac4c79395035107ae16b93512b6a1b0433f8b5d2bb50586aa382d881df47e484580ee82bb54ec18c93c716d100260f68009243207ac8b0414597c60aa2077d61323b102be0ca900c80df0b1448a40619a8a19746a14017a72a0046030939900c2084c3f9814502ba2ee400b8c0301de1f4c5fd85df175e512c5e48011181627240d280af13462e8c13383b9089a61a45f44017802e2f2431d8061048a01bc341868a802f051403082450426005c34586670d222ebc21a87bf076e54442e18be882bb0184a95815d002e300a0aec145015a0182079c73f01862472030c061042620940a240a38c3211e405380a281df4dfc1de40e5a72a41f422a83ed11824d7407291970fda22dc8e686cd0f72199c339830b01e626b40ae872302c201846a28db919f6469434a85df2fe624bc07785fd29a50586412815c81e70fb445b87b9232e473422a80f302c208341048225040a07e489a82068413082415e913505c50896c658183061e095cc0a981e841b0b9410198cb054103ce8cb91cd0cce0fb445b87b908aa1c8c412806101e6083465198cb191508361c081f7036219746a38d410fa609220fbcda31a8614d409140f399f231fc8d18eab19ed03963ea83ed11824d740808015048e07dc333834701ca0794663802301e60294a8840f38fea368c2f18ca319f236c4949995481cb0d1c3fa87d503ee199c00a810107da23049ae80e5041a03cc1f796d10bc649ac18240f38cce081c18780f3045260a4adb893f073a498a106c20d044a07e4a448b32868f1f5412383ed118226b40f2815d849e096c1f782d8815b) (ReplayFast.packedGroup 6 0x13e13f8341142a01e446d40438046003c1a880a904be1bd400182ed234225043b082f8801f010c007804f02fe008c1478cd50472037412f800305561f4c2f182510a6609e43349623127e01e603c82f8809f008c00780430472013c03f808901fa1f2434890850cf2184c15b85f102a902260018cd504be14cc11c80fd0d22199c33c85b304f20224075810501fe0714254821881d71a4402980f714be0e6203fc02300db335401c404f80460a3c00782ab070e010c66a825f0472072c001872504fe0d04036807f05da178407180eb043609e42da8669009d03ae66a825f0bc2072c00187250cce19e413c85b5009d038e11c82150d15033e90489fa80ff008c021800f047201fc06e827880ff08e42c0807f19aa097c00186690b6a335412f8533011347743f687d70d9a40e4146406d8046010c007828f068209fc155823900065e9413c85b504a20fbc03f92e5056e01b4250407f940258fcb9a8690809f000c299808912ee479c4a08945121e514c2c6807f1035011634d86991efa08bc7dc400f808611f4001802319aa097c2998239051e1c941288383001e09fc10e804502fe063c02782790cf208840a780eb029a0a342e3877d0d2e416c135404f8a66033c334855528c2588a022c47d19aa097c11c87252f4a09e42da80cf0cd21554486890b12124fac49e897f12ee0bb4022828d32760be2022c47d2b6a4d443668d150eda2a5c1a981eb04d5010e0088023051e000c085804305560114242804f1196231c46c896100ca091422e82512eda09ac226952107fe10040718285067a0cec084815d04be02fc054869100a60bfc13c852330864fa414640e3818209e4063c57f0d21013e122828f055611741c3954729fe0fb4142804f04be02a413c80c111ba0944a90976d04d50306487855509e613e414687572a35013e12287d30a660bdc02789410f16644ca90826a808b000c011804305561f4c008828f08ba0e1c0eb810b008a097c29981090306178c17b804f050a54fccc589410f16231c0639913068609ac1b080e2808b000c011804300220a3c155845d03ae02a400482790b6a049402288cb11ba041a022c1d700220aac22e8009000602a413c85b5024a042c48785551a1a13cc27c80c7051a1d5c02291fb281a0564060803c808b1d5c00180a904f216d4298845d0fee1c940228f3b056e25bcc8982cd04d60d341a4984306c6249a092c6852ace487a083c023051e0aac008845d01c65464135976d04a1038e155801108ba1f4c0eb827f2a960942021c02302160044021845500460a3c001846704fe033414680e3020d042e333800907210336011827f051e000c06680a9020f097c29982f7128a514c3c78250819b4d44279827f051e09e42988555121624f446c82f7020e097a021c02300220a3c0018043019a02b413f40cd8152033413c80cf0aaa242c46c845901c60a34083d78d30660942071c0a904f216d429880d18f9e092c17c40cf89e613e49a8828c8087008c147800304be14cc0c182f7014a09fc22c8042814b008c4a29453051e0944067826b063653b2021c0030046097c299828f05ee2514a29894103061c9402182cf04d60294207821d019f0914a8c40a587060942021cc85074d009622e8042804741f49ca80032a660094130801108aa011c185846d014a033ca4d86670cee205c131874700460c344d682110fa60e1c34a87c101f623b47d78169125e262c486894f0c6e18d446380c92a4e3adca7f4023808e098c3a380030b6a008c1c3907d08aa0394aa388cb121e162c27984f90572619c15f91dc819f4e54001853320fa115400882612a660094021c7d30292010a052c37b04b61f4c2998043809e1e2417b402580b611b417240238a6214cc1314003800609dc83e846d000609dc8cb804703de4e5418a801120fa115411582eb00b60e1c2f1866b0fa6013ca9f87b9118e049445b4003804a010c0f78023033e000caac8d108007010c0f78023004a0df45778cd5002232ec3df8003014a555441288c7106a00544054023804a010c0f78003090e20940f28023003200ba021c0430022009400180a5104a005466a82391bd208fc6eb9955106e269c76c8dec808710140128003014a121c0e58b25104a005401780230f7a177c8888d1119760e0c85187cf041e37ba017c283018a03440178222804b00fc4128003800600449ca8da1004a08e403a81ef05c2005409880bd020e32ec62c8455073500960018011272a368403a81ef19aa37a43f98723197610d43df802519aa37a42f1807503de32ec1c182392a5603f43488d110cce19e43e98dd702e2021c4af8def02fe24ac41186cd052237b40e29151089a3162001c13700864e6465d800305c2000c3df81ef1a220054098993c800707bc1c187bf086a09140a280cf1a22051c00480a90cce45546eb87d30006008c2ef97f3012e231c49494432a8e18c4105828507da17fc6f7952113221f5c0cd8c591bda05fc60d400383de05140a387bf086a1fcc3e492a5025a0914348913f09aa000c09e80cf22aa02a46eb812b01fe042c07185b303960a4c00486671a222bcc57b81ef019605fc57196850bf61da429783c5207237ba065c7d3070653ec1e088db11be22f42f2809110f20e941d485e703e607d4757824d019662ca0a3cd11027637a20a2c1451bd2)))) (q (q (ReplayFast.packedGroup 6 0x17743d3842b189e32bc0218d030702371c34a960b14ed010e0098041002e069c9b740178026465c00b401b8026127402040138096010c00d80a90026013c0ee8c4f00a2010c65780431b96012c054804f189e36b40b78dc680a35e34ada80510d9a371c46e9999195d013e00d8043002601040258caf070600b43df80a91b5a1fcc0278dc71b6e074c9d38dca8027012c004866719aa004402180a91b5a2b5c5698041003600b43f980131a066194242814924463cec404880300ae313cc2f978101861a1468a90db195e48848ed921d02da03b40c68511013e032a02bc04b19aa010c0098485008261940088d03029200b49118809241a0ba412c405182fe53b4657404fa7fe18f40ce80b68097010c00bc0170015010e00d8017008200b439187f3008e41f49ae8455272a3694008866f008626b43de85df0096312c0998ca50706013c3c9840d0dfa064408195331b76467c67d80e5050a6042027c01720fa115402189ad11b636e407d847f19f5012e0258ca48087005c65280431896012e03d8db880871e1c46082cb0faa4d7402580408037005c6a2804703bd005e020802d0fe6005c021801b1a9e013c64593950022178c83e8455078635043c388c10c7a1b341f685b10c5e206448980f3050a0f246a38ce50d2a1f4c070404f802e010c0208d4f0786350483e863b005a1fcc6a180610bc2655449f8d4708fe339427f8c8a8087465c01687230c76013c0378dad008212746278caf087e3a8c6db85e30a6a00b48cb8caf0f7e010424e8c4f1b5a1c8c3f980511b9606441bf838132b6010a028ccaf0f7e01f468180511b8d013e02085c30d0e465c020802d0e4619e4b158c4f0bc6013c65789751b8e010c028c6950fe6582c1c0894f1172029c5a7404fa32e036a021c11d1a05006e01687bf1915005e028804f0086010401687f3002e32849ca907d0f7e0e0c0088455030606c4a578da311b618f4460949b0bc604ecbf7881919ee369c1e480f2802f014402784050e8e14d400b82e904b20004c8988dd00ae41f400d84551369015e144976c802f013c00b80570a6a018c02080331839018e027907d08aa048c016405780a2013c0218405005a1c8c02b80111d56328c83e845503ed015e9ca804e80a31014099802c809f101410e802d0e46010c6d680510552015c00881830082013c01983830f7e1f2429a863b0d0606b4343868b0f9a0e4a02bc041009e371c34a8033070600b43df80431b5a18ec39187f304721a4403785d30b9e178c0438dcb12561f5c36686e323ba2a5c03984d51a06272c35440518c760142027c0430272101462781dd1b5a14d4027405192f23a8a027c2cf005a1fcc657815b1b8d010e02097bf00221014020802d0266010cb158259000201041e1962b070600b40d887bf03061c8c1548c4f0f920b3ca768dc702ca4df4138874a8087010401683c313e101060168003009e465c021865f00ae04cc0208681002241f422a866b02a501060279197005a015c09980430006005c32f8183008219b414481528083328433580408087010c035926500c6013c3fd907d272a00443ea87c90f0e2304028949b057e0f246dd80d701ce17bc069406ba6ba013a011c0232ed9018e027935d009e465c9ca801120fa1154021802d00c626b40fb8ca280c700b402180570652000c3de80631b4a36e426f91a505a1018e016804f232e4e54008805700061c8c2998183026628ca02bc04f232e0eea028c04300063694298866f076236e2027c003008600dc0278c4f00a20044016865f195e052ca854051805a197c6278caf2a1626749be893b087e1efc299995113ee36b40bf823900d65e940da8d4e809f010c001802d0e461fcc027803715a62b5c6a7865f0a6604cc65787bf0706202c4d1899d127601440e585e332a227dcbf78dad02fe372c11c80450122490a028cd4f000614cc17b8010809f013c0218db70f9201443ec838b161e11cc69a81d900ae018c8ee81670c7e16c41fe81ab018e1a0a028cdc70d2a000c0218037005a32bc4ba8d030702657400887f30bc61f4ca609790809f010c00585f901b5010e00180430152011c6db8059005a19843de8dad05a2137c6e340438152011c00486670f92524c68a92a50bda04fc001802d1b5a16d4021890d12164fac0278dcb24ea268436687690c7e1fb43ec840314d6020c96c404f8f9224ac36680511b8d010e6d6855524ea1f5c14b9351024100b613f8237232e00b410187c5008e096c9ca80112a660832016c237008e096c8cb800f005a020421583050d2a1f0c1509395002254cc15282e4805b465c15082370706011c12d82f304b20cb439382cf000200b414a87470a6a59ec0c18016805b465c15082f3059e0cb411b8383008e096c3408011060a060ca978c1b11ba04b47ed89ff0c21008e0e894ec801f008c147800f0dea1bcc1a880a904be00b402182ab009e004411c867926a65e94071821a809f060c17b88e10829010e011800f06a202a412f8745051a1bcc147814f0022060c17b804308ce0292021c023001e1d141468351029e042c008828f04fe1164066402d8046003c1a880a90e8a0a343a1802d029e1f7c14f8011083a042c051845508ce0332016c17f0046003c1a880a904be1d1414686f5051e0aac2f187d30086094427e82970b9a013c34885cb0059) (q (ReplayFast.packedGroup 6 0x2a405686670022014406d81630d2216cc0148003056e14c43308157006646bc095813d03660dac07f85fb16160f143b4804a8053000412286910b661f4c66a8011029200b405480510e8e015403a80a707061efc06687230206173c29f80330ab2177c3f68991012e1b3432b8877118e26043b6817f2a8e089c0f9401b803600a40008077017100a603480110036000403a802d019a1a2c34880b9270e10041ff96090afe02143fe80a101de026c032864d013a42dc0e4876900520ce43e4860f0fc22b22025d03900950286345801103d203e495e8129023e0c9a034c01b000201d401680cd08d63354bb780b906d60d9c0ea84010d22014c1bc852300062874075803b27a6485c9868627260900b6000844d00d2540c001865f0cc2091409380fd017e26b401f8031014202e40698cc701861a2c66a80a9086a1f4c1f6866700225824063802d2a8e48543a385310b6a232c463890f012e18742c540698002049c00083612a0601d405f844d048a63dcc7c80b9002255b420083ff0d161a442bf818b03d20574bdb97d70522032c3b4852b00d102fe000844d048a1a4400e80b908020ffc2bf80be8207000412280b5075e4ffc08a80b881fb01d4000408580020914042868a8163000412280b081f7000412280b1010902664028002802f00041fc8a270fda078c00b814d013103de02c80932a0a015205fc0eb06ea02fc07f815c81871134c7b80c30022049c0a480a08187540c0018661001e0b84076402781861cfc013800081bb037403740f3800a4772009c013021500be009802e81db004c0eb40df8026037a01bc013006d039e009810e8073004c01c409580260252072c0130539038e009821c81c3004c69b40dd80260d0206dc0132329035e009904e81a7004c52b40d180260bc2066c0130635032e0098316818f004cbcd40c180262c5205bc013162d029e0098c48814b004c17c40a380260bd2050c0131a45027e0098dca8127004c644408980263462043c0131ad5021600986828107004c6d64081802633ca03fc0131b0101f60098cd280f7004c696407980263812039c01305d901c600982aa80df004c147406d80260a32035c01304fd019e009827880c7004c13540618026097a02fc01304a1016e0098cc280b3004c64e4057802632ba02ac013184501460098c62809f004c638404d8026313a025c01318f1011e0098d888087004c71740418026371a01fc013199500ce0098c688063004c6bb402d802637f2013c44d2a01004e009803e804b5db40f394ec803709140004013a7320002005c0010032000402a4009826a0312000c01300360024412800f008e00c4009802d032e0964000800b00b60eb43ea9381004a230410b817b027e40bc3f840258026002c02d8387104a004401280270dfa14d4a2881bd058e236c3e98ed28063004c412800b00b60eb40188010805b002c009805b075a20940088e01005a00c610482ba805b040c2978e010016004c02d83ad239a199c0168033004900b6081852f1c02002c0088013005a1e343e18211030662243c7402d8026002c02d81030a5e38042a783ad002200c446388d90f1e00b40134031802610b4005805b07de0e1c008845b075a00c40c1878f0f2a237c45c88370756192432287910bc219942a0954a80630584008402da6ba017a012c05b00220094013c01108b6093c4d683110fa60c3406740098026209400d800b0022004c18082f504a20a3c00787f70a9e00242fc802727fe00dc3c7818311ba237c41b82f90d2a1c840a1826b2c560d4413c81770a6a667429b864912de19942f5811a804f002400d800f0026002c008828f04a208740bf8aff11ba236c7ed88bd05f2050c13587c30e421f241c1800b0022004c0db83ed18ee0e94133812d006202149528071004d002600d8251051e0bb40208013001600440bf8aff11b6010c464828f07061fdc007800b0022004cb158279005a00dc004985f2f0221745d49555051a4d44155404180360944147800b0022004c020804384d6050c17c404185da006c007828f04a2002c00880132c5609e401680370012617c9b886850f3e1e9c2fa831f028205e43f4402db2ee1e3a00dc013104a465c005801b05da04748cb825105560e0400983ef00160044050801b05da00b41be80a900b2578c0cf826b04f2075c0858293000607fc1a9954711962324060890f11ca0cac68684a7039e4702016d197006e0aac128800b0022004c89a82f88037465c128800b0022004c2fc802d04d6044402080a10556006c001803907020fbc39383530f8a0bd4180801101520d4413c810b0b6a551c46588c7121e254c45d85550eda560c1d581bb09ee0ac4134812f09e9006e8cb8251002600b4135811100820aac1c083ef00160044050801b26de1e7c3d39547118a29dc17c4041875a465c2fc84050072067c089402da32e0df400d401784721a42005d395001617e400b806c803717e401c400b803632dc33d8cd503aa00dc29a800a803732dc33d81d50125002e9ca801b002e004c026828d19aa08e400586910cd216cc068401b80361f243eb892b23ba08e4cd286910d160afc05d8757245e00b4acd82df05361e8c93b8a5e805b019c34e401ba72a0aa200bc8250027004c66a80168027006c0099197008200b43f980172bc64dbc08b923b0f3e) (ReplayFast.packedGroup 5 0x8c92e400f80be0034001800700d6068c4dd806e801b000408040078bf200e2000c0fd000e0004030800f001a040c039400d800e01bc00b8063059e033400680df001e0004030805f0e42177c24c806d003622a446d82fb2eda53b41a7845502fe57743ab9371072e17d42f98709006a4bb405d807108ba004200dc00700be005c031800d00de177c24c806d0f861a544a480912a8260d40384017800e009c0074001800e017c006800101ca005c03180fd003a003a00bc007002e03f40374017801a001c2f18001080a1264007837100d900360528007800201d401680cd0e461fcc1228007001a015405387bf0706202c4d289a3121e005c3458cd5015202b4333801101b601440b181490d2200a43e98032802f001c0008075005a0334391800d00aa1efc405899d1276013ccaa8051002e54ac0734017800201d4053816303aa4084008400d800e000403a801b001a005c0ea80d3004a016403f808701021efca8585e30cd232f2012c00100ea003400b80d303aa11ac0e5801b000e00b406687230fe60b3c012880b134a26749be841302fe0b3c0008245006201f403d807900761a54021403b8e8e0004122808f2fa202644d640319276000424385e332aa02dc02d80c101120114b0540258e461e2c3df807d00b61d1c024400d8036001c000824500ea00b40668011010a1a2c34880b10b8e199c2d985cb0006014c4c89471001a009401887b90f7e331c307807d09aa0cfa018d51131ca01ea012c059205a01fa00dc0070002091403a802d019a1c8c3f9868b19aa02a405686670022034c348801b101626944d1899d121e4df407b8025010e02040a487d30066040cc3280311e96023a019c003056e15540ab92331e96483a00dc001048a1a4400d8cc70206012a012c0110f7e542cc7289a5133a0224487937d011600940118d0d23c6619400140078002091400d8075005a00cc01d8cd5015a00443488065020661942e785d3198e15643f689910d9a4dc40bf81b32dd60a04003845501a2035c06987f301c2177c4c688ed11b6253c4be80f72a82011a032c001048a00ec348801b00ea00b4001866101a2012e2f6913f235e149c0d996c90cad00ee0198001048a01d401680cd0096021434880b10b8e172c00180530076197c8ee87ed2a5601f4a5b86cd01a604b406a8042809700cc000807503aa012c001865f00fa01fc03c82cf0e8e1544021404b800201d400b846b00660914402804b0cba01f403f807b0fa60694021404b812a26b2019c001048a00b4025804f0cba197c01980030d221a2c05a83710b9e03ec3f68201144d012e0168001048a006c03a868b19aa))) (q (ReplayFast.packedGroup 4 0x400387bf001a020c005804d087e65440808002801b000408c800902e60bf2003c001001a04c4006800b000e0374037806b00e2017c00780730072335407687d30bbe033a007c001020200043e4800d02ea001c13d818704ca0abc09a8eeb03c204fc0b3400d814a003c00680610856045c066400f8002029402f87c3000e01c406f8063001e01acac188b9118a4df4aaa902900220064037400f814a0034030805f00c6004c00787f7289601ba009c001066e1f0c0038071070217742ef80730f92512c055806f11b625a4167976d02fe514422a96850022061c01e827301b20682007c001066e001c03887d30f860e0434a898d2c16236c45c89d707da091426080b908aa110cbb6806e801b001c03887d300be1f0c1c080630d2a1fd42f1960b01ea253c45c806b2a821b340068a9d13ad003603a80cc800f000400380730fb203ca003c00701520004033800d000602940078531002a0aca007c01700da001c66a80110026018c033800d0006028c052801b00de5294007401b89be1f043a484f90f9e1a5c39985df0a621fdc167927f319a23ac0be894f125a244444583890d5e4e0c319858f019209b4368810c802f000400680030bf2029426f87df000e3354008802b00c6017c06f81bf0fce253c9be800f066e5294059806f019a) (q (ReplayFast.packedGroup 3 0x7c34891dd01e2023409f94b6800f000c00380050012000400a82e1017a007c0498455017210ac22197f300b100261228005800a0004062800901e209ba004c00101d1001612080090d22000408c8253002a0014062832f0461002602b8003800203140008003048a0014080805d05c205cc1838131017200240c98195046a3a6c00580af001a5bac6178326801b00040178011002a09149e981b3138d002e00082548013523c001c003001a00040028015001204040b985cd04620cbc3484003801a000c00080e30106001c3668041002a07c476c9607013d000e001803706fa013400080070d9a00540c480408007) (ReplayFast.packedGroup 0 0x38003007e002400080050042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37745 : (runProg 6 (evenMask 217) (s37745,get4 s37745 0) p37745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [48] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h43 h63 h64 h78 h87 h90 h108 h110 h112 h114 h124
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u107 := (R u43 Z2189 43)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37745 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3158,Z6409,(R u1 Z4 1)⟩,⟨Z737,Z4149,(R Z7233 u108 108),Z737⟩,⟨(R u124 Z1439 124),Z5034,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2151,Z5727,Z2151,Z2151⟩⟩,⟨⟨(R u68 Z168 68),Z3471,Z6594,(R u68 Z168 68)⟩,⟨(R (R Z915 u90 90) u114 114),Z4370,Z7444,(R (R Z915 u90 90) u114 114)⟩,⟨Z1598,(R Z5315 u90 90),Z1598,Z1598⟩,⟨Z2447,Z5981,Z2447,Z2447⟩⟩,⟨⟨(R u68 Z371 68),Z3674,Z6886,(R u68 Z371 68)⟩,⟨Z1103,Z4524,Z7746,Z1103⟩,⟨(R Z1813 u107 107),Z5441,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2737 117),Z6137,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z611,Z3827,Z7050,Z611⟩,⟨(R u57 Z1239 57),(R Z4719 u63 63),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,(R Z5565 u63 63),Z1977,Z1977⟩,⟨Z2908,Z6285,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3261 u128 128),Z6458,(R u65 Z24 65)⟩,⟨Z756,(R Z4188 u63 63),(R Z7260 u108 108),Z756⟩,⟨Z1495,(R Z5086 u90 90),Z1495,Z1495⟩,⟨(R u43 Z2194 43),(R (R Z5778 u63 63) u114 114),(R u43 Z2194 43),(R u43 Z2194 43)⟩⟩,⟨⟨(R u65 Z208 65),Z3503,(R Z6634 u108 108),(R u65 Z208 65)⟩,⟨Z967,Z4416,(R Z7508 u110 110),Z967⟩,⟨(R u64 Z1624 64),(R Z5341 u90 90),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6017,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3710,Z6917,(R u65 Z424 65)⟩,⟨Z1127,(R Z4568 u114 114),(R Z7789 u108 108),Z1127⟩,⟨(R u68 Z1848 68),Z5471,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z6174,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z637,Z3875,(R Z7124 u110 110),Z637⟩,⟨Z1309,Z4919,Z1309,Z1309⟩,⟨Z2013,(R Z5597 u63 63),Z2013,Z2013⟩,⟨(R u121 Z2934 121),Z6313,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3355,Z6484,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u112 (R u78 Z797 78) 112),(R (R Z4290 u90 90) u114 114),Z7298,(R u112 (R u78 Z797 78) 112)⟩,⟨Z1528,(R Z5109 u114 114),Z1528,Z1528⟩,⟨Z2316,(R (R Z5862 u63 63) u114 114),Z2316,Z2316⟩⟩,⟨⟨(R u78 Z269 78),Z3569,(R Z6681 u108 108),(R u78 Z269 78)⟩,⟨(R u68 Z1008 68),(R Z4446 u114 114),(R Z7574 u110 110),(R u68 Z1008 68)⟩,⟨(R Z1657 u128 128),(R Z5371 u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2649,Z6053,Z2649,Z2649⟩⟩,⟨⟨(R Z490 u90 90),Z3738,(R Z6942 u110 110),(R Z490 u90 90)⟩,⟨(R u87 Z1175 87),Z4632,(R Z7828 u110 110),(R u87 Z1175 87)⟩,⟨(R u117 Z1907 117),Z5510,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2805 u114 114),Z6205,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z3958,Z7176,(R (R u78 Z700 78) u110 110)⟩,⟨Z1367,(R Z4973 u114 114),Z1367,Z1367⟩,⟨(R Z2056 u48 48),(R Z5631 u63 63),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2954 57),Z6338,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3413,Z6544,(R u4 Z152 4)⟩,⟨(R u65 Z851 65),Z4337,(R Z7406 u108 108),(R u65 Z851 65)⟩,⟨(R u87 Z1581 87),Z5144,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2365,(R Z5934 u108 108),Z2365,Z2365⟩⟩,⟨⟨Z329,Z3596,Z6761,Z329⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4476,(R Z7683 u110 110),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1734,(R (R Z5414 u63 63) u90 90),Z1734,Z1734⟩,⟨(R u124 Z2697 124),Z6102,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z554 4),Z3789,Z6998,(R u4 Z554 4)⟩,⟨(R u87 Z1210 87),(R Z4688 u114 114),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1947,Z5534,Z1947,Z1947⟩,⟨Z2865,Z6241,Z2865,Z2865⟩⟩,⟨⟨Z716,Z4114,(R Z7197 u108 108),Z716⟩,⟨Z1388,Z4994,Z1388,Z1388⟩,⟨(R u57 Z2089 57),Z5670,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3087 124),Z6368,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3174 64),Z6421,(R u1 Z11 1)⟩,⟨Z744,Z4158,(R Z7243 u108 108),Z744⟩,⟨Z1452,(R Z5045 u114 114),Z1452,Z1452⟩,⟨Z2161,(R (R Z5742 u63 63) u114 114),Z2161,Z2161⟩⟩,⟨⟨(R u68 Z172 68),Z3477,(R Z6609 u108 108),(R u68 Z172 68)⟩,⟨(R Z938 u23 23),Z4380,Z7454,(R Z938 u23 23)⟩,⟨Z1609,(R (R Z5326 u63 63) u90 90),Z1609,Z1609⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),Z5986,(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩⟩,⟨⟨(R u68 Z378 68),Z3680,Z6898,(R u68 Z378 68)⟩,⟨Z1113,Z4536,(R Z7754 u108 108),Z1113⟩,⟨(R Z1817 u107 107),Z5446,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2741 117),Z6142,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3833,(R Z7078 u110 110),(R Z620 u14 14)⟩,⟨(R u57 Z1253 57),(R Z4731 u63 63),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1995,(R (R Z5576 u63 63) u114 114),Z1995,Z1995⟩,⟨(R u57 Z2914 57),Z6296,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 (R (R (R Z3289 u48 48) u60 60) u63 63) 64),Z6464,(R u65 Z28 65)⟩,⟨(R Z779 u14 14),(R Z4260 u90 90),(R Z7268 u110 110),(R Z779 u14 14)⟩,⟨Z1499,Z5090,Z1499,Z1499⟩,⟨(R u43 Z2206 43),(R Z5788 u63 63),(R u43 Z2206 43),(R u43 Z2206 43)⟩⟩,⟨⟨(R u65 Z219 65),Z3530,Z6642,(R u65 Z219 65)⟩,⟨(R u4 Z978 4),(R Z4420 u63 63),Z7525,(R u4 Z978 4)⟩,⟨Z1633,(R Z5347 u90 90),Z1633,Z1633⟩,⟨Z2581,Z6029,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z431 65),Z3718,Z6923,(R u65 Z431 65)⟩,⟨(R u87 Z1158 87),Z4574,(R Z7803 u108 108),(R u87 Z1158 87)⟩,⟨(R u68 Z1860 68),Z5484,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z6181,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z651,Z3879,Z7131,Z651⟩,⟨Z1313,(R Z4940 u90 90),Z1313,Z1313⟩,⟨Z2025,Z5604,Z2025,Z2025⟩,⟨(R u121 Z2938 121),Z6318,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z88,Z3373,Z6505,Z88⟩,⟨(R u112 Z804 112),(R Z4305 u90 90),Z7304,(R u112 Z804 112)⟩,⟨Z1535,(R Z5114 u63 63),Z1535,Z1535⟩,⟨Z2321,Z5874,Z2321,Z2321⟩⟩,⟨⟨Z290,Z3575,Z6717,Z290⟩,⟨(R u68 Z1015 68),Z4453,(R Z7614 u110 110),(R u68 Z1015 68)⟩,⟨(R u65 Z1692 65),(R Z5380 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,Z6061,Z2662,Z2662⟩⟩,⟨⟨(R u43 Z512 43),Z3749,Z6951,(R u43 Z512 43)⟩,⟨(R u87 Z1179 87),Z4641,(R (R Z7844 u108 108) u110 110),(R u87 Z1179 87)⟩,⟨(R u117 Z1914 117),Z5516,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),(R Z6214 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4062,Z7180,(R (R u78 Z704 78) u110 110)⟩,⟨Z1372,(R Z4978 u63 63),Z1372,Z1372⟩,⟨(R u112 Z2064 112),Z5645,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6349,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3420,(R Z6550 u108 108),(R u4 Z156 4)⟩,⟨Z869,Z4352,Z7423,Z869⟩,⟨Z1585,(R Z5156 u63 63),Z1585,Z1585⟩,⟨(R u43 Z2412 43),Z5957,(R u43 Z2412 43),(R u43 Z2412 43)⟩⟩,⟨⟨(R u4 Z340 4),Z3621,(R Z6788 u108 108),(R u4 Z340 4)⟩,⟨Z1076,Z4493,(R Z7708 u110 110),Z1076⟩,⟨Z1760,Z5423,Z1760,Z1760⟩,⟨(R u124 Z2710 124),Z6110,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u4 Z561 4),Z3795,Z7006,(R u4 Z561 4)⟩,⟨(R u87 Z1215 87),Z4693,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1954,Z5540,Z1954,Z1954⟩,⟨(R u64 Z2877 64),Z6249,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z720,(R Z4120 u63 63),Z7205,Z720⟩,⟨Z1392,(R Z5001 u63 63),Z1392,Z1392⟩,⟨(R u57 Z2100 57),(R Z5686 u63 63),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6373,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3207 u110 110) u128 128),(R Z6430 u108 108),(R u1 Z15 1)⟩,⟨Z748,Z4169,Z7250,Z748⟩,⟨Z1471,(R Z5050 u63 63),Z1471,Z1471⟩,⟨(R (R Z2184 u108 108) u110 110),(R Z5749 u63 63),(R (R Z2184 u108 108) u110 110),(R (R Z2184 u108 108) u110 110)⟩⟩,⟨⟨(R u1 Z176 1),Z3489,(R Z6616 u110 110),(R u1 Z176 1)⟩,⟨(R Z943 u23 23),Z4390,(R Z7469 u108 108),(R Z943 u23 23)⟩,⟨Z1614,(R Z5330 u90 90),Z1614,Z1614⟩,⟨(R (R u112 (R (R Z2506 u108 108) u110 110) 112) u128 128),Z5997,(R (R u112 (R (R Z2506 u108 108) u110 110) 112) u128 128),(R (R u112 (R (R Z2506 u108 108) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z3686,Z6906,(R u1 Z392 1)⟩,⟨Z1117,Z4545,(R Z7761 u108 108),Z1117⟩,⟨(R u4 Z1827 4),(R Z5453 u63 63),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z6153 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3840,Z7087,(R u78 Z627 78)⟩,⟨(R u121 Z1279 121),Z4907,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2004,Z5582,Z2004,Z2004⟩,⟨(R u57 Z2921 57),Z6301,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,(R Z6473 u108 108),(R u65 Z32 65)⟩,⟨(R Z783 u48 48),(R Z4266 u90 90),(R Z7279 u110 110),(R Z783 u48 48)⟩,⟨Z1504,Z5097,Z1504,Z1504⟩,⟨(R u43 Z2212 43),Z5830,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R Z250 u14 14),Z3546,(R Z6654 u108 108),(R Z250 u14 14)⟩,⟨(R u4 Z986 4),Z4428,(R Z7535 u110 110),(R u4 Z986 4)⟩,⟨Z1638,(R Z5352 u90 90),Z1638,Z1638⟩,⟨Z2613,Z6037,Z2613,Z2613⟩⟩,⟨⟨Z456,Z3725,Z6929,Z456⟩,⟨(R u87 Z1163 87),(R Z4585 u63 63),(R Z7810 u108 108),(R u87 Z1163 87)⟩,⟨(R u53 Z1874 53),(R Z5497 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z6189,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3890,Z7135,(R u78 Z683 78)⟩,⟨Z1347,Z4953,Z1347,Z1347⟩,⟨Z2029,(R Z5611 u114 114),Z2029,Z2029⟩,⟨(R u121 Z2942 121),Z6326,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3380,Z6521,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u1 Z819 1),(R (R Z4310 u63 63) u90 90),(R Z7366 u110 110),(R u1 Z819 1)⟩,⟨(R u78 Z1546 78),Z5127,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2342 u110 110),Z5898,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨(R Z304 u23 23),Z3582,Z6734,(R Z304 u23 23)⟩,⟨(R u53 Z1033 53),Z4464,(R Z7639 u110 110),(R u53 Z1033 53)⟩,⟨(R u65 Z1703 65),(R Z5395 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z6073,Z2669,Z2669⟩⟩,⟨⟨Z540,Z3776,Z6973,Z540⟩,⟨Z1195,(R Z4646 u63 63),Z1195,Z1195⟩,⟨Z1929,Z5521,Z1929,Z1929⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6224,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z708,Z4070,Z7185,Z708⟩,⟨Z1376,Z4983,Z1376,Z1376⟩,⟨(R u112 Z2070 112),(R Z5652 u63 63),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3014 57),Z6356,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3427,Z6557,(R u68 Z160 68)⟩,⟨Z882,Z4361,(R Z7429 u108 108),Z882⟩,⟨(R u87 Z1590 87),(R Z5171 u63 63),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u112 Z2429 112),Z5965,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3633,Z6798,(R u4 Z347 4)⟩,⟨Z1087,Z4508,Z7735,Z1087⟩,⟨(R Z1764 u114 114),Z5429,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u53 Z2725 53),Z6121,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3801,(R Z7031 u110 110),(R u68 Z574 68)⟩,⟨Z1219,Z4704,Z1219,Z1219⟩,⟨Z1966,Z5546,Z1966,Z1966⟩,⟨Z2892,Z6261,Z2892,Z2892⟩⟩,⟨⟨Z725,Z4134,Z7217,Z725⟩,⟨Z1406,Z5010,Z1406,Z1406⟩,⟨(R u121 Z2119 121),(R Z5704 u63 63),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3105,(R Z6382 u108 108),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3257,Z6450,(R u65 Z20 65)⟩,⟨Z752,Z4184,Z7254,Z752⟩,⟨Z1476,(R Z5073 u90 90),Z1476,Z1476⟩,⟨(R (R Z2188 u108 108) u110 110),Z5764,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩⟩,⟨⟨(R u1 Z187 1),Z3496,Z6622,(R u1 Z187 1)⟩,⟨(R u87 Z954 87),Z4404,(R Z7484 u110 110),(R u87 Z954 87)⟩,⟨Z1620,(R Z5336 u90 90),Z1620,Z1620⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6002,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),Z3691,Z6910,(R u65 Z415 65)⟩,⟨Z1123,(R Z4552 u63 63),Z7779,Z1123⟩,⟨(R u4 Z1834 4),(R Z5463 u63 63),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),Z6162,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z632 78),Z3866,Z7097,(R u78 Z632 78)⟩,⟨Z1294,Z4911,Z1294,Z1294⟩,⟨Z2009,Z5588,Z2009,Z2009⟩,⟨(R u121 Z2930 121),Z6306,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3341,(R Z6478 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u112 (R u78 Z788 78) 112),(R Z4276 u90 90),Z7290,(R u112 (R u78 Z788 78) 112)⟩,⟨Z1511,Z5102,Z1511,Z1511⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5837 u63 63),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩⟩,⟨⟨(R u78 Z262 78),Z3563,(R (R Z6673 u108 108) u110 110),(R u78 Z262 78)⟩,⟨(R u68 Z999 68),Z4437,(R Z7547 u108 108),(R u68 Z999 68)⟩,⟨Z1649,(R Z5361 u90 90),Z1649,Z1649⟩,⟨Z2623,Z6044,Z2623,Z2623⟩⟩,⟨⟨(R Z466 u14 14),Z3730,Z6936,(R Z466 u14 14)⟩,⟨(R u87 Z1169 87),(R Z4625 u114 114),Z7821,(R u87 Z1169 87)⟩,⟨(R u53 Z1891 53),Z5504,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2783 117),Z6196,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3922,(R Z7159 u110 110),(R u78 Z690 78)⟩,⟨Z1358,(R Z4965 u63 63),Z1358,Z1358⟩,⟨Z2046,(R Z5626 u114 114),Z2046,Z2046⟩,⟨Z2946,(R Z6333 u110 110),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3386,Z6537,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u65 Z840 65),Z4318,(R Z7393 u110 110),(R u65 Z840 65)⟩,⟨Z1556,(R Z5137 u63 63),Z1556,Z1556⟩,⟨Z2347,Z5914,Z2347,Z2347⟩⟩,⟨⟨(R u87 Z315 87),Z3591,Z6754,(R u87 Z315 87)⟩,⟨(R u117 Z1056 117),(R Z4468 u63 63),Z7667,(R u117 Z1056 117)⟩,⟨Z1720,(R (R (R Z5407 u63 63) u90 90) u114 114),Z1720,Z1720⟩,⟨Z2689,(R Z6082 u108 108),Z2689,Z2689⟩⟩,⟨⟨(R Z545 u107 107),Z3783,Z6989,(R Z545 u107 107)⟩,⟨(R Z1205 u23 23),(R Z4676 u114 114),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R u117 Z2846 117),Z6234,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z712,Z4084,Z7192,Z712⟩,⟨Z1381,Z4989,Z1381,Z1381⟩,⟨(R u112 Z2076 112),Z5664,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6362,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3465,Z6570,(R u68 Z164 68)⟩,⟨Z891,(R Z4366 u63 63),Z7435,Z891⟩,⟨(R u87 Z1594 87),(R Z5186 u63 63),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u112 Z2436 112),Z5973,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u68 Z361 68),Z3642,Z6856,(R u68 Z361 68)⟩,⟨Z1097,(R Z4512 u63 63),Z7742,Z1097⟩,⟨(R u43 Z1782 43),Z5433,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u53 Z2732 53),Z6129,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3808,Z7043,(R u68 Z586 68)⟩,⟨Z1224,(R Z4708 u63 63),Z1224,Z1224⟩,⟨Z1973,(R Z5560 u114 114),Z1973,Z1973⟩,⟨Z2901,Z6270,Z2901,Z2901⟩⟩,⟨⟨Z733,Z4140,Z7228,Z733⟩,⟨(R u124 Z1427 124),Z5019,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2136,Z5713,Z2136,Z2136⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6393,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3170 64),Z6413,(R u1 Z6 1)⟩,⟨Z738,Z4150,(R Z7234 u110 110),Z738⟩,⟨(R Z1441 u90 90),(R Z5035 u63 63),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2154,Z5730,Z2154,Z2154⟩⟩,⟨⟨(R u68 Z169 68),Z3472,Z6601,(R u68 Z169 68)⟩,⟨(R (R Z916 u90 90) u114 114),Z4372,(R Z7449 u110 110),(R (R Z916 u90 90) u114 114)⟩,⟨(R u87 Z1599 87),(R Z5319 u90 90),(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R Z2453 u107 107),Z5982,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u68 Z372 68),Z3675,Z6887,(R u68 Z372 68)⟩,⟨Z1104,(R Z4529 u114 114),(R Z7749 u108 108),Z1104⟩,⟨Z1814,(R Z5442 u63 63),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z6138,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z615,Z3828,(R Z7064 u110 110),Z615⟩,⟨(R u57 Z1242 57),(R Z4720 u63 63),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1984,(R Z5572 u114 114),Z1984,Z1984⟩,⟨(R Z2909 u128 128),Z6286,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3263,Z6460,(R u65 Z25 65)⟩,⟨Z757,(R Z4254 u90 90),(R Z7261 u110 110),Z757⟩,⟨Z1496,(R (R Z5087 u63 63) u90 90),Z1496,Z1496⟩,⟨(R u43 Z2195 43),Z5781,(R u43 Z2195 43),(R u43 Z2195 43)⟩⟩,⟨⟨(R u65 Z212 65),Z3505,(R Z6636 u108 108),(R u65 Z212 65)⟩,⟨Z970,(R Z4417 u63 63),Z7510,Z970⟩,⟨(R u64 Z1625 64),(R Z5342 u90 90),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2572,Z6018,Z2572,Z2572⟩⟩,⟨⟨(R u65 Z427 65),Z3712,Z6920,(R u65 Z427 65)⟩,⟨Z1128,Z4569,Z7797,Z1128⟩,⟨(R u68 Z1851 68),(R Z5472 u63 63),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),Z6176,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z639,Z3876,Z7128,Z639⟩,⟨Z1310,(R Z4920 u63 63),Z1310,Z1310⟩,⟨Z2014,Z5598,Z2014,Z2014⟩,⟨(R u121 Z2935 121),Z6314,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3357,Z6493,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u112 (R u78 Z799 78) 112),(R Z4293 u90 90),Z7299,(R u112 (R u78 Z799 78) 112)⟩,⟨(R u78 Z1529 78),Z5110,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2318,(R Z5865 u63 63),Z2318,Z2318⟩⟩,⟨⟨(R u78 Z274 78),Z3570,(R Z6682 u108 108),(R u78 Z274 78)⟩,⟨(R u68 Z1010 68),(R Z4448 u114 114),Z7576,(R u68 Z1010 68)⟩,⟨(R Z1658 u128 128),(R (R Z5372 u63 63) u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2658,Z6054,Z2658,Z2658⟩⟩,⟨⟨Z493,Z3739,Z6943,Z493⟩,⟨(R u87 Z1176 87),Z4633,(R (R Z7833 u108 108) u110 110),(R u87 Z1176 87)⟩,⟨(R u117 Z1909 117),Z5511,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2806,Z6206,Z2806,Z2806⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z3967,Z7177,(R (R u78 Z701 78) u110 110)⟩,⟨Z1368,Z4974,Z1368,Z1368⟩,⟨(R u112 Z2058 112),(R Z5638 u114 114),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2955 57),Z6340,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3415,Z6545,(R u4 Z153 4)⟩,⟨(R u65 Z854 65),Z4338,(R Z7407 u110 110),(R u65 Z854 65)⟩,⟨Z1582,(R Z5147 u63 63),Z1582,Z1582⟩,⟨(R (R Z2370 u14 14) u48 48),Z5946,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨Z334,Z3613,Z6767,Z334⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4481,(R Z7693 u110 110),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1736,(R (R Z5417 u63 63) u90 90),Z1736,Z1736⟩,⟨(R u124 Z2700 124),Z6105,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3791,Z6999,(R u4 Z555 4)⟩,⟨(R u87 Z1211 87),(R (R Z4689 u63 63) u114 114),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1948,(R Z5536 u114 114),Z1948,Z1948⟩,⟨Z2866,Z6245,Z2866,Z2866⟩⟩,⟨⟨Z717,Z4116,(R Z7198 u110 110),Z717⟩,⟨Z1389,(R Z4996 u114 114),Z1389,Z1389⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5671 u63 63),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u124 Z3093 124),Z6369,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3183,Z6422,(R u1 Z12 1)⟩,⟨Z745,Z4160,Z7245,Z745⟩,⟨Z1464,(R (R Z5046 u63 63) u114 114),Z1464,Z1464⟩,⟨Z2171,Z5745,Z2171,Z2171⟩⟩,⟨⟨(R u68 Z173 68),Z3481,(R Z6610 u108 108),(R u68 Z173 68)⟩,⟨(R Z940 u23 23),Z4382,Z7455,(R Z940 u23 23)⟩,⟨Z1611,(R Z5327 u90 90),Z1611,Z1611⟩,⟨(R (R u112 (R (R Z2503 u108 108) u110 110) 112) u128 128),Z5989,(R (R u112 (R (R Z2503 u108 108) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u108 108) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u68 Z379 68),Z3682,Z6901,(R u68 Z379 68)⟩,⟨Z1114,Z4537,(R Z7755 u110 110),Z1114⟩,⟨Z1818,(R Z5448 u114 114),Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6146,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z622 u14 14),Z3835,Z7079,(R Z622 u14 14)⟩,⟨(R u121 Z1274 121),(R Z4732 u63 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1998,Z5577,Z1998,Z1998⟩,⟨(R u57 Z2916 57),Z6297,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,Z6465,(R u65 Z29 65)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z4261 u90 90),(R Z7273 u108 108),(R (R Z780 u14 14) u48 48)⟩,⟨Z1500,Z5091,Z1500,Z1500⟩,⟨(R u43 Z2207 43),(R Z5824 u114 114),(R u43 Z2207 43),(R u43 Z2207 43)⟩⟩,⟨⟨Z225,Z3531,Z6644,Z225⟩,⟨(R u4 Z980 4),Z4421,(R Z7526 u108 108),(R u4 Z980 4)⟩,⟨Z1634,(R Z5348 u90 90),Z1634,Z1634⟩,⟨Z2582,Z6030,Z2582,Z2582⟩⟩,⟨⟨Z436,Z3719,Z6924,Z436⟩,⟨(R u87 Z1160 87),Z4581,(R Z7804 u110 110),(R u87 Z1160 87)⟩,⟨(R u68 Z1863 68),Z5486,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),Z6185,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3881,(R Z7132 u108 108),(R u78 Z679 78)⟩,⟨Z1314,(R Z4948 u90 90),Z1314,Z1314⟩,⟨Z2026,Z5606,Z2026,Z2026⟩,⟨(R u121 Z2939 121),Z6320,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3375,Z6510,(R u4 (R u1 Z89 1) 4)⟩,⟨Z811,(R Z4306 u90 90),(R Z7339 u110 110),Z811⟩,⟨(R u78 Z1536 78),Z5119,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2332,Z5878,Z2332,Z2332⟩⟩,⟨⟨Z296,Z3577,Z6719,Z296⟩,⟨(R u68 Z1016 68),Z4454,(R Z7627 u110 110),(R u68 Z1016 68)⟩,⟨(R u65 Z1694 65),(R (R Z5381 u63 63) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,Z6062,Z2665,Z2665⟩⟩,⟨⟨Z514,Z3756,Z6956,Z514⟩,⟨(R u87 Z1180 87),Z4642,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u117 Z1917 117),Z5517,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2833 117),(R Z6217 u110 110),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z705,Z4064,Z7181,Z705⟩,⟨Z1373,Z4979,Z1373,Z1373⟩,⟨(R u112 Z2065 112),(R Z5646 u63 63),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2978 121),Z6350,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3422,(R Z6552 u108 108),(R u4 Z157 4)⟩,⟨Z873,Z4353,Z7424,Z873⟩,⟨(R u87 Z1587 87),(R Z5166 u114 114),(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R u43 Z2414 43),Z5958,(R u43 Z2414 43),(R u43 Z2414 43)⟩⟩,⟨⟨(R u4 Z341 4),Z3625,Z6790,(R u4 Z341 4)⟩,⟨Z1079,Z4497,(R Z7714 u110 110),Z1079⟩,⟨(R Z1761 u114 114),(R Z5425 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2715 u114 114),Z6112,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z563 4),Z3797,(R Z7017 u108 108),(R u4 Z563 4)⟩,⟨(R u87 Z1216 87),Z4696,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1957,(R Z5541 u63 63),Z1957,Z1957⟩,⟨(R u64 Z2879 64),Z6253,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z722,(R Z4126 u90 90),Z7208,Z722⟩,⟨Z1393,Z5002,Z1393,Z1393⟩,⟨(R u57 Z2102 57),(R Z5696 u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6374,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3208 u110 110) u128 128),Z6441,(R u1 Z16 1)⟩,⟨Z749,Z4173,Z7251,Z749⟩,⟨Z1472,Z5052,Z1472,Z1472⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5752 u63 63),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩⟩,⟨⟨(R u1 Z180 1),Z3491,Z6617,(R u1 Z180 1)⟩,⟨Z945,Z4392,(R Z7470 u110 110),Z945⟩,⟨(R u64 Z1615 64),(R Z5332 u90 90),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2507,Z5998,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z396 1),Z3688,Z6907,(R u1 Z396 1)⟩,⟨Z1119,Z4548,(R Z7763 u110 110),Z1119⟩,⟨(R u4 Z1828 4),(R Z5458 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),(R Z6154 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3841,Z7088,(R u78 Z628 78)⟩,⟨(R u121 Z1280 121),Z4908,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2005,(R Z5583 u63 63),Z2005,Z2005⟩,⟨(R u57 Z2927 57),Z6302,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3325,(R Z6474 u108 108),(R u65 Z33 65)⟩,⟨(R (R Z784 u14 14) u48 48),(R Z4270 u90 90),(R (R Z7283 u108 108) u110 110),(R (R Z784 u14 14) u48 48)⟩,⟨Z1505,Z5098,Z1505,Z1505⟩,⟨(R u43 Z2215 43),(R Z5831 u63 63),(R u43 Z2215 43),(R u43 Z2215 43)⟩⟩,⟨⟨Z251,Z3547,(R Z6657 u110 110),Z251⟩,⟨(R u4 Z987 4),Z4429,Z7539,(R u4 Z987 4)⟩,⟨Z1643,(R Z5353 u90 90),Z1643,Z1643⟩,⟨Z2618,Z6038,Z2618,Z2618⟩⟩,⟨⟨(R Z461 u14 14),Z3726,Z6932,(R Z461 u14 14)⟩,⟨(R u87 Z1164 87),(R Z4586 u63 63),(R Z7813 u110 110),(R u87 Z1164 87)⟩,⟨(R u53 Z1879 53),(R (R Z5498 u63 63) u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z6190,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3891,Z7146,(R u78 Z684 78)⟩,⟨Z1348,(R Z4960 u114 114),Z1348,Z1348⟩,⟨Z2030,Z5613,Z2030,Z2030⟩,⟨(R u121 Z2943 121),(R Z6329 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3382,Z6525,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u1 Z823 1),(R (R Z4311 u63 63) u90 90),(R Z7378 u108 108),(R u1 Z823 1)⟩,⟨(R Z1548 u90 90),Z5128,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2344 u110 110),Z5902,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨(R Z306 u23 23),Z3583,Z6738,(R Z306 u23 23)⟩,⟨(R u53 Z1041 53),(R Z4465 u63 63),Z7641,(R u53 Z1041 53)⟩,⟨Z1706,(R (R Z5396 u63 63) u90 90),Z1706,Z1706⟩,⟨Z2670,Z6074,Z2670,Z2670⟩⟩,⟨⟨(R Z541 u107 107),Z3778,(R Z6978 u110 110),(R Z541 u107 107)⟩,⟨Z1197,(R Z4648 u63 63),Z1197,Z1197⟩,⟨Z1931,Z5522,Z1931,Z1931⟩,⟨(R u117 Z2843 117),Z6225,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z709,Z4072,Z7188,Z709⟩,⟨Z1377,(R Z4985 u114 114),Z1377,Z1377⟩,⟨(R u112 Z2071 112),Z5653,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 (R u43 Z3015 43) 57),Z6357,(R u57 (R u43 Z3015 43) 57),(R u57 (R u43 Z3015 43) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3441,Z6561,(R u68 Z161 68)⟩,⟨Z885,Z4362,(R Z7430 u110 110),Z885⟩,⟨Z1591,(R (R Z5182 u63 63) u114 114),Z1591,Z1591⟩,⟨(R u112 Z2430 112),Z5966,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3635,(R Z6824 u108 108),(R u4 Z351 4)⟩,⟨Z1088,(R Z4509 u63 63),(R Z7736 u108 108),Z1088⟩,⟨Z1765,(R Z5430 u63 63),Z1765,Z1765⟩,⟨(R u53 Z2728 53),Z6122,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3803,(R Z7032 u110 110),(R u68 Z577 68)⟩,⟨Z1221,(R Z4705 u63 63),Z1221,Z1221⟩,⟨Z1969,Z5547,Z1969,Z1969⟩,⟨Z2895,Z6262,Z2895,Z2895⟩⟩,⟨⟨Z728,Z4136,Z7220,Z728⟩,⟨Z1415,(R Z5011 u63 63),Z1415,Z1415⟩,⟨(R u121 Z2126 121),(R Z5707 u63 63),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6385 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3258 u128 128),Z6453,(R u65 Z21 65)⟩,⟨Z753,(R Z4185 u63 63),Z7255,Z753⟩,⟨Z1481,(R Z5074 u90 90),Z1481,Z1481⟩,⟨(R u43 Z2190 43),Z5766,(R u43 Z2190 43),(R u43 Z2190 43)⟩⟩,⟨⟨(R u65 Z202 65),Z3498,Z6630,(R u65 Z202 65)⟩,⟨(R u87 Z956 87),Z4405,Z7491,(R u87 Z956 87)⟩,⟨(R u64 Z1621 64),(R Z5338 u90 90),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6006,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z3692,(R Z6912 u108 108),(R u65 Z418 65)⟩,⟨Z1124,Z4557,Z7780,Z1124⟩,⟨(R u4 Z1836 4),Z5465,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z6169,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3868,(R Z7114 u110 110),(R u78 Z633 78)⟩,⟨Z1296,(R Z4915 u114 114),Z1296,Z1296⟩,⟨Z2010,Z5590,Z2010,Z2010⟩,⟨(R u121 Z2931 121),Z6309,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3351,(R Z6480 u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z790,(R Z4281 u90 90),Z7295,Z790⟩,⟨Z1513,Z5103,Z1513,Z1513⟩,⟨Z2295,(R Z5855 u114 114),Z2295,Z2295⟩⟩,⟨⟨(R u78 Z263 78),Z3564,(R (R Z6674 u108 108) u110 110),(R u78 Z263 78)⟩,⟨(R u68 Z1002 68),Z4438,(R (R Z7557 u108 108) u110 110),(R u68 Z1002 68)⟩,⟨Z1653,(R (R Z5362 u63 63) u90 90),Z1653,Z1653⟩,⟨Z2634,Z6045,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z467 78),Z3733,Z6937,(R u78 Z467 78)⟩,⟨(R u87 Z1172 87),(R Z4626 u114 114),(R (R Z7823 u108 108) u110 110),(R u87 Z1172 87)⟩,⟨(R u117 Z1900 117),(R Z5505 u63 63),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z6197,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3930,(R (R Z7163 u108 108) u110 110),(R u78 Z692 78)⟩,⟨Z1359,Z4966,Z1359,Z1359⟩,⟨(R Z2052 u48 48),Z5627,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2951 57),(R Z6334 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3388,Z6538,(R u4 Z149 4)⟩,⟨(R u65 Z843 65),Z4320,Z7401,(R u65 Z843 65)⟩,⟨Z1559,Z5138,Z1559,Z1559⟩,⟨Z2353,Z5918,Z2353,Z2353⟩⟩,⟨⟨(R u87 Z321 87),Z3593,Z6755,(R u87 Z321 87)⟩,⟨(R u117 Z1058 117),Z4469,(R Z7668 u108 108),(R u117 Z1058 117)⟩,⟨Z1724,(R Z5410 u90 90),Z1724,Z1724⟩,⟨(R Z2690 u60 60),(R Z6085 u110 110),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z546,Z3784,Z6992,Z546⟩,⟨(R Z1207 u23 23),(R Z4677 u114 114),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z1939,Z5528,Z1939,Z1939⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6236,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z713,Z4092,Z7193,Z713⟩,⟨Z1384,(R Z4990 u63 63),Z1384,Z1384⟩,⟨Z2079,(R Z5666 u114 114),Z2079,Z2079⟩,⟨(R u121 Z3036 121),Z6364,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3467,Z6573,(R u68 Z165 68)⟩,⟨(R Z911 u90 90),(R Z4367 u63 63),(R Z7439 u108 108),(R Z911 u90 90)⟩,⟨Z1595,(R Z5189 u63 63),Z1595,Z1595⟩,⟨(R u112 Z2437 112),Z5974,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u68 Z365 68),Z3645,(R Z6859 u110 110),(R u68 Z365 68)⟩,⟨Z1098,Z4514,(R Z7743 u108 108),Z1098⟩,⟨Z1788,Z5435,Z1788,Z1788⟩,⟨(R u53 Z2734 53),Z6130,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3809,Z7046,(R u68 Z589 68)⟩,⟨Z1228,Z4713,Z1228,Z1228⟩,⟨(R Z1974 u110 110),Z5561,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2904,(R Z6273 u108 108),Z2904,Z2904⟩⟩,⟨⟨Z734,Z4141,Z7229,Z734⟩,⟨(R u124 Z1429 124),(R Z5020 u63 63),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2140,Z5715,Z2140,Z2140⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6394,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3171 64),Z6417,(R u1 Z8 1)⟩,⟨Z742,Z4152,Z7235,Z742⟩,⟨Z1447,(R Z5042 u114 114),Z1447,Z1447⟩,⟨Z2156,(R Z5731 u63 63),Z2156,Z2156⟩⟩,⟨⟨(R u68 Z170 68),Z3473,Z6602,(R u68 Z170 68)⟩,⟨Z917,Z4376,Z7450,Z917⟩,⟨Z1602,(R Z5323 u90 90),Z1602,Z1602⟩,⟨(R u112 Z2489 112),Z5984,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u68 Z373 68),Z3677,Z6891,(R u68 Z373 68)⟩,⟨Z1107,(R Z4532 u114 114),(R Z7750 u110 110),Z1107⟩,⟨(R Z1815 u107 107),Z5443,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2739 117),Z6140,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z618,Z3829,Z7074,Z618⟩,⟨(R u57 Z1244 57),(R Z4729 u63 63),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1985,(R Z5573 u114 114),Z1985,Z1985⟩,⟨(R Z2910 u128 128),Z6293,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3279 64),Z6461,(R u65 Z26 65)⟩,⟨Z758,(R Z4257 u90 90),Z7263,Z758⟩,⟨Z1497,Z5088,Z1497,Z1497⟩,⟨(R u43 Z2196 43),(R Z5782 u63 63),(R u43 Z2196 43),(R u43 Z2196 43)⟩⟩,⟨⟨(R u65 Z214 65),Z3506,(R Z6637 u110 110),(R u65 Z214 65)⟩,⟨(R u4 Z973 4),(R Z4418 u63 63),Z7512,(R u4 Z973 4)⟩,⟨(R u64 Z1626 64),(R Z5344 u90 90),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2573,Z6021,Z2573,Z2573⟩⟩,⟨⟨(R u65 Z428 65),Z3713,Z6921,(R u65 Z428 65)⟩,⟨(R u87 Z1156 87),Z4572,(R Z7799 u110 110),(R u87 Z1156 87)⟩,⟨(R u68 Z1854 68),(R Z5482 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),Z6177,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z641,Z3877,Z7129,Z641⟩,⟨Z1311,(R Z4938 u90 90),Z1311,Z1311⟩,⟨Z2018,Z5600,Z2018,Z2018⟩,⟨(R u121 Z2936 121),Z6316,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3359,Z6501,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u112 (R u78 Z800 78) 112),(R Z4297 u90 90),Z7300,(R u112 (R u78 Z800 78) 112)⟩,⟨Z1530,Z5111,Z1530,Z1530⟩,⟨Z2319,(R Z5868 u63 63),Z2319,Z2319⟩⟩,⟨⟨Z277,Z3572,(R Z6689 u110 110),Z277⟩,⟨(R u68 Z1012 68),Z4449,Z7586,(R u68 Z1012 68)⟩,⟨Z1680,(R Z5374 u90 90),Z1680,Z1680⟩,⟨Z2660,Z6056,Z2660,Z2660⟩⟩,⟨⟨(R u43 Z500 43),Z3741,Z6949,(R u43 Z500 43)⟩,⟨(R u87 Z1177 87),Z4634,(R Z7835 u108 108),(R u87 Z1177 87)⟩,⟨(R u117 Z1911 117),Z5513,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2807 53),Z6210,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z3970 u63 63),Z7178,(R (R u78 Z702 78) u110 110)⟩,⟨Z1369,Z4975,Z1369,Z1369⟩,⟨Z2059,(R Z5641 u114 114),Z2059,Z2059⟩,⟨(R u57 Z2956 57),Z6341,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3417,Z6546,(R u4 Z154 4)⟩,⟨Z859,Z4340,Z7408,Z859⟩,⟨Z1583,Z5149,Z1583,Z1583⟩,⟨(R (R Z2374 u14 14) u48 48),Z5953,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R u4 Z335 4),Z3616,Z6781,(R u4 Z335 4)⟩,⟨(R u117 Z1067 117),Z4484,Z7699,(R u117 Z1067 117)⟩,⟨Z1743,Z5418,Z1743,Z1743⟩,⟨(R u124 Z2701 124),Z6106,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z557 4),Z3793,Z7002,(R u4 Z557 4)⟩,⟨(R u87 Z1212 87),(R (R Z4690 u63 63) u114 114),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1949,Z5537,Z1949,Z1949⟩,⟨(R u64 Z2868 64),Z6246,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z718,(R Z4117 u63 63),Z7199,Z718⟩,⟨Z1390,Z4998,Z1390,Z1390⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5681 u114 114),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6370,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3205 u110 110) u128 128),Z6426,(R u1 Z13 1)⟩,⟨Z746,(R Z4165 u114 114),Z7248,Z746⟩,⟨Z1469,Z5047,Z1469,Z1469⟩,⟨Z2182,(R Z5746 u63 63),Z2182,Z2182⟩⟩,⟨⟨(R u68 Z174 68),Z3483,(R Z6613 u110 110),(R u68 Z174 68)⟩,⟨Z941,Z4384,(R Z7463 u108 108),Z941⟩,⟨Z1612,(R Z5328 u90 90),Z1612,Z1612⟩,⟨(R (R u112 (R Z2504 u110 110) 112) u128 128),Z5990,(R (R u112 (R Z2504 u110 110) 112) u128 128),(R (R u112 (R Z2504 u110 110) 112) u128 128)⟩⟩,⟨⟨Z387,Z3683,Z6902,Z387⟩,⟨Z1115,Z4538,(R (R Z7759 u108 108) u110 110),Z1115⟩,⟨(R u4 Z1822 4),Z5450,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),(R Z6149 u108 108),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z623 u14 14),Z3837,Z7082,(R Z623 u14 14)⟩,⟨(R u121 Z1276 121),(R Z4905 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2001,Z5579,Z2001,Z2001⟩,⟨(R u57 Z2917 57),Z6298,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,Z6466,(R u65 Z30 65)⟩,⟨(R (R Z781 u14 14) u48 48),(R Z4262 u90 90),(R Z7274 u110 110),(R (R Z781 u14 14) u48 48)⟩,⟨Z1501,Z5094,Z1501,Z1501⟩,⟨(R u43 Z2209 43),(R Z5826 u114 114),(R u43 Z2209 43),(R u43 Z2209 43)⟩⟩,⟨⟨Z228,Z3533,Z6645,Z228⟩,⟨(R u4 Z982 4),Z4424,(R Z7527 u110 110),(R u4 Z982 4)⟩,⟨Z1635,(R Z5350 u90 90),Z1635,Z1635⟩,⟨Z2583,Z6033,Z2583,Z2583⟩⟩,⟨⟨Z440,Z3721,Z6925,Z440⟩,⟨(R u87 Z1161 87),Z4582,Z7806,(R u87 Z1161 87)⟩,⟨(R Z1865 u108 108),(R Z5487 u63 63),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u53 Z2760 53),Z6186,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3887,(R Z7133 u110 110),(R u78 Z680 78)⟩,⟨Z1341,(R Z4950 u90 90),Z1341,Z1341⟩,⟨Z2027,(R Z5607 u63 63),Z2027,Z2027⟩,⟨(R u121 Z2940 121),Z6321,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3376,(R Z6513 u108 108),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u1 Z814 1),(R Z4308 u90 90),Z7343,(R u1 Z814 1)⟩,⟨(R u78 Z1540 78),Z5125,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2334,Z5882,Z2334,Z2334⟩⟩,⟨⟨(R Z302 u23 23),Z3579,Z6721,(R Z302 u23 23)⟩,⟨Z1023,Z4461,Z7633,Z1023⟩,⟨(R u65 Z1698 65),(R (R Z5391 u90 90) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z6069,Z2666,Z2666⟩⟩,⟨⟨Z525,Z3763,Z6961,Z525⟩,⟨(R u87 Z1181 87),Z4644,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1919,Z5519,Z1919,Z1919⟩,⟨(R u117 Z2834 117),(R Z6218 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z706,Z4066,Z7182,Z706⟩,⟨Z1374,Z4980,Z1374,Z1374⟩,⟨Z2066,Z5648,Z2066,Z2066⟩,⟨Z2999,Z6353,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3424,(R Z6553 u110 110),(R u4 Z158 4)⟩,⟨Z877,Z4355,Z7425,Z877⟩,⟨(R u87 Z1588 87),Z5168,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨Z2416,Z5961,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z345 4),Z3627,Z6796,(R u4 Z345 4)⟩,⟨Z1082,Z4505,(R (R Z7723 u108 108) u110 110),Z1082⟩,⟨(R Z1762 u114 114),Z5426,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u53 Z2722 53),Z6113,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3799,(R Z7018 u110 110),(R u4 Z564 4)⟩,⟨(R u87 Z1217 87),Z4701,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1962,Z5543,Z1962,Z1962⟩,⟨Z2882,Z6254,Z2882,Z2882⟩⟩,⟨⟨Z723,(R Z4128 u90 90),(R Z7210 u108 108),Z723⟩,⟨Z1394,Z5004,Z1394,Z1394⟩,⟨(R u121 Z2115 121),(R (R Z5697 u63 63) u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6378,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3209 u110 110),Z6442,(R u1 Z17 1)⟩,⟨Z750,Z4181,(R Z7252 u108 108),Z750⟩,⟨Z1473,(R Z5053 u63 63),Z1473,Z1473⟩,⟨(R Z2186 u108 108),(R Z5762 u114 114),(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨(R u1 Z181 1),Z3493,Z6618,(R u1 Z181 1)⟩,⟨(R u87 Z948 87),(R Z4400 u114 114),(R (R Z7479 u108 108) u110 110),(R u87 Z948 87)⟩,⟨(R u64 Z1616 64),(R (R Z5334 u90 90) u114 114),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6000,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3689,Z6908,(R u1 Z398 1)⟩,⟨Z1120,(R Z4549 u63 63),(R Z7764 u110 110),Z1120⟩,⟨(R u4 Z1831 4),Z5460,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2748 117),Z6157,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z629 78),Z3854,(R Z7091 u110 110),(R u78 Z629 78)⟩,⟨(R Z1282 u90 90),Z4909,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2007,(R Z5586 u63 63),Z2007,Z2007⟩,⟨(R u57 Z2928 57),Z6304,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3331,(R Z6476 u108 108),(R u65 Z34 65)⟩,⟨(R u78 Z785 78),(R Z4272 u90 90),(R Z7287 u110 110),(R u78 Z785 78)⟩,⟨Z1507,Z5100,Z1507,Z1507⟩,⟨(R u43 Z2244 43),Z5833,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R Z253 u14 14),Z3548,(R Z6658 u110 110),(R Z253 u14 14)⟩,⟨(R u4 Z989 4),Z4430,(R Z7542 u110 110),(R u4 Z989 4)⟩,⟨Z1644,(R Z5355 u90 90),Z1644,Z1644⟩,⟨Z2620,Z6041,Z2620,Z2620⟩⟩,⟨⟨(R Z462 u14 14),Z3727,Z6934,(R Z462 u14 14)⟩,⟨(R u87 Z1165 87),(R Z4587 u63 63),(R Z7818 u108 108),(R u87 Z1165 87)⟩,⟨(R u53 Z1885 53),Z5499,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2781 117),Z6193,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3898,(R Z7148 u110 110),(R u78 Z686 78)⟩,⟨Z1349,Z4962,Z1349,Z1349⟩,⟨Z2033,Z5615,Z2033,Z2033⟩,⟨(R u121 Z2944 121),(R Z6330 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3384,Z6533,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u1 Z825 1),(R (R Z4312 u63 63) u90 90),(R Z7379 u110 110),(R u1 Z825 1)⟩,⟨Z1553,Z5130,Z1553,Z1553⟩,⟨(R Z2345 u110 110),Z5906,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨(R Z307 u23 23),Z3585,(R Z6744 u110 110),(R Z307 u23 23)⟩,⟨(R u53 Z1043 53),(R Z4466 u63 63),(R Z7648 u110 110),(R u53 Z1043 53)⟩,⟨Z1712,(R (R Z5403 u90 90) u114 114),Z1712,Z1712⟩,⟨Z2678,Z6078,Z2678,Z2678⟩⟩,⟨⟨(R Z543 u107 107),Z3780,Z6979,(R Z543 u107 107)⟩,⟨(R Z1203 u23 23),(R Z4673 u114 114),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1933,Z5524,Z1933,Z1933⟩,⟨(R u117 Z2844 117),Z6226,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z710,Z4073,Z7190,Z710⟩,⟨Z1378,Z4986,Z1378,Z1378⟩,⟨Z2072,Z5659,Z2072,Z2072⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6358,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3446,Z6562,(R u68 Z162 68)⟩,⟨Z887,Z4364,Z7431,Z887⟩,⟨Z1592,Z5183,Z1592,Z1592⟩,⟨(R u112 Z2431 112),Z5969,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3639,Z6839,(R u4 Z352 4)⟩,⟨Z1090,(R Z4510 u63 63),Z7738,Z1090⟩,⟨(R u43 Z1770 43),Z5431,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u53 Z2729 53),Z6124,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3805,Z7037,(R u68 Z580 68)⟩,⟨Z1222,(R Z4706 u63 63),Z1222,Z1222⟩,⟨(R Z1971 u110 110),Z5549,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2897,Z6265,Z2897,Z2897⟩⟩,⟨⟨Z731,Z4137,(R Z7222 u108 108),Z731⟩,⟨(R Z1419 u60 60),Z5013,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u121 Z2128 121),Z5709,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6386 u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3259 u128 128),Z6454,(R u65 Z22 65)⟩,⟨Z754,(R Z4186 u63 63),Z7258,Z754⟩,⟨Z1485,(R Z5075 u90 90),Z1485,Z1485⟩,⟨(R u43 Z2191 43),(R Z5767 u63 63),(R u43 Z2191 43),(R u43 Z2191 43)⟩⟩,⟨⟨(R u65 Z206 65),Z3500,Z6632,(R u65 Z206 65)⟩,⟨Z958,Z4406,Z7493,Z958⟩,⟨(R u64 Z1622 64),(R (R Z5339 u63 63) u90 90),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6009 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3696,(R Z6913 u110 110),(R u65 Z421 65)⟩,⟨Z1125,Z4558,(R Z7783 u110 110),Z1125⟩,⟨(R u4 Z1837 4),(R Z5467 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2752 117),Z6170,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3873,Z7120,(R u78 Z634 78)⟩,⟨Z1302,Z4916,Z1302,Z1302⟩,⟨Z2011,(R Z5592 u114 114),Z2011,Z2011⟩,⟨(R u121 Z2932 121),Z6310,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3352,Z6481,(R u4 (R u1 Z38 1) 4)⟩,⟨Z792,(R Z4282 u90 90),Z7296,Z792⟩,⟨Z1515,Z5105,Z1515,Z1515⟩,⟨Z2299,(R (R Z5856 u63 63) u114 114),Z2299,Z2299⟩⟩,⟨⟨Z264,Z3566,(R Z6678 u108 108),Z264⟩,⟨(R u68 Z1004 68),Z4440,(R Z7559 u108 108),(R u68 Z1004 68)⟩,⟨(R Z1655 u128 128),(R Z5365 u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2639,Z6046,Z2639,Z2639⟩⟩,⟨⟨(R u78 Z473 78),Z3735,Z6938,(R u78 Z473 78)⟩,⟨(R u87 Z1173 87),(R Z4628 u114 114),(R Z7825 u108 108),(R u87 Z1173 87)⟩,⟨(R u117 Z1903 117),(R Z5508 u63 63),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2788 117),Z6201,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3942,(R Z7168 u110 110),(R u78 Z695 78)⟩,⟨Z1363,Z4969,Z1363,Z1363⟩,⟨Z2053,Z5628,Z2053,Z2053⟩,⟨(R u57 Z2952 57),(R Z6336 u110 110),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3390,Z6541,(R u4 Z150 4)⟩,⟨(R u65 Z845 65),Z4324,Z7403,(R u65 Z845 65)⟩,⟨Z1565,(R Z5142 u114 114),Z1565,Z1565⟩,⟨Z2354,Z5922,Z2354,Z2354⟩⟩,⟨⟨Z322,Z3594,Z6757,Z322⟩,⟨(R u117 Z1059 117),Z4472,(R Z7669 u110 110),(R u117 Z1059 117)⟩,⟨Z1726,(R (R Z5411 u63 63) u90 90),Z1726,Z1726⟩,⟨(R Z2691 u60 60),(R Z6086 u110 110),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z548 4),Z3786,(R Z6996 u108 108),(R u4 Z548 4)⟩,⟨Z1208,(R Z4685 u114 114),Z1208,Z1208⟩,⟨Z1942,Z5530,Z1942,Z1942⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6237,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z714,Z4108,Z7194,Z714⟩,⟨Z1386,Z4991,Z1386,Z1386⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u121 Z3038 121),Z6365,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3469,Z6578,(R u68 Z166 68)⟩,⟨(R Z913 u114 114),(R Z4368 u63 63),(R Z7440 u110 110),(R Z913 u114 114)⟩,⟨(R u87 Z1596 87),(R Z5192 u63 63),(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2441,Z5977,Z2441,Z2441⟩⟩,⟨⟨(R u68 Z366 68),Z3651,(R Z6864 u108 108),(R u68 Z366 68)⟩,⟨Z1101,Z4516,(R Z7744 u110 110),Z1101⟩,⟨Z1797,(R Z5437 u114 114),Z1797,Z1797⟩,⟨(R u53 Z2735 53),Z6133,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z595 u108 108),Z3823,(R Z7048 u108 108),(R Z595 u108 108)⟩,⟨Z1234,(R Z4717 u63 63),Z1234,Z1234⟩,⟨(R Z1975 u110 110),Z5562,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2906 u128 128),(R Z6277 u110 110),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z735,Z4145,Z7230,Z735⟩,⟨(R u124 Z1430 124),(R Z5030 u114 114),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2147,(R Z5716 u63 63),Z2147,Z2147⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6401,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3172 64),Z6418,(R u1 Z9 1)⟩,⟨Z743,Z4157,Z7238,Z743⟩,⟨Z1450,(R Z5043 u114 114),Z1450,Z1450⟩,⟨Z2157,(R Z5741 u114 114),Z2157,Z2157⟩⟩,⟨⟨(R u68 Z171 68),Z3475,Z6606,(R u68 Z171 68)⟩,⟨Z926,Z4378,Z7451,Z926⟩,⟨Z1606,(R Z5325 u90 90),Z1606,Z1606⟩,⟨(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128),Z5985,(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128),(R (R u112 (R (R Z2501 u108 108) u110 110) 112) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z3679,Z6895,(R u68 Z377 68)⟩,⟨Z1110,Z4533,Z7751,Z1110⟩,⟨(R Z1816 u107 107),Z5444,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2740 117),Z6141,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z619,Z3830,(R Z7077 u108 108),Z619⟩,⟨(R u57 Z1248 57),(R Z4730 u63 63),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1986,(R Z5575 u114 114),Z1986,Z1986⟩,⟨(R Z2911 u128 128),Z6294,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 (R (R (R Z3285 u48 48) u60 60) u63 63) 64),Z6462,(R u65 Z27 65)⟩,⟨Z766,(R Z4258 u90 90),Z7266,Z766⟩,⟨Z1498,Z5089,Z1498,Z1498⟩,⟨(R u43 Z2198 43),(R Z5785 u63 63),(R u43 Z2198 43),(R u43 Z2198 43)⟩⟩,⟨⟨(R u65 Z218 65),Z3527,(R Z6638 u110 110),(R u65 Z218 65)⟩,⟨(R u4 Z976 4),(R Z4419 u63 63),Z7523,(R u4 Z976 4)⟩,⟨Z1627,(R (R Z5346 u90 90) u114 114),Z1627,Z1627⟩,⟨Z2576,Z6022,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z430 65),Z3715,Z6922,(R u65 Z430 65)⟩,⟨(R u87 Z1157 87),Z4573,Z7801,(R u87 Z1157 87)⟩,⟨(R u68 Z1857 68),Z5483,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),Z6178,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z645,Z3878,Z7130,Z645⟩,⟨Z1312,(R Z4939 u90 90),Z1312,Z1312⟩,⟨Z2021,Z5603,Z2021,Z2021⟩,⟨(R u121 Z2937 121),Z6317,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3372,Z6502,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u112 Z803 112),(R Z4300 u90 90),(R Z7303 u110 110),(R u112 Z803 112)⟩,⟨(R u78 Z1534 78),Z5113,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2320,(R Z5871 u63 63),Z2320,Z2320⟩⟩,⟨⟨Z281,Z3574,Z6716,Z281⟩,⟨(R u68 Z1013 68),Z4452,(R Z7608 u110 110),(R u68 Z1013 68)⟩,⟨(R u65 Z1689 65),(R (R Z5376 u90 90) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6057,Z2661,Z2661⟩⟩,⟨⟨(R u43 Z506 43),Z3745,Z6950,(R u43 Z506 43)⟩,⟨(R u87 Z1178 87),Z4636,(R (R Z7843 u108 108) u110 110),(R u87 Z1178 87)⟩,⟨(R u117 Z1913 117),(R Z5515 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2809 53),(R Z6213 u108 108),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4058 u90 90),Z7179,(R (R u78 Z703 78) u110 110)⟩,⟨Z1370,Z4977,Z1370,Z1370⟩,⟨(R u112 Z2061 112),(R (R Z5642 u63 63) u114 114),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6342,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3418,(R Z6549 u108 108),(R u4 Z155 4)⟩,⟨Z864,Z4349,Z7413,Z864⟩,⟨(R u87 Z1584 87),Z5153,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2401,Z5954,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z339 4),Z3620,Z6786,(R u4 Z339 4)⟩,⟨(R u117 Z1069 117),(R Z4489 u114 114),(R Z7707 u108 108),(R u117 Z1069 117)⟩,⟨Z1749,Z5421,Z1749,Z1749⟩,⟨(R u124 Z2709 124),Z6109,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u4 Z560 4),Z3794,(R Z7005 u110 110),(R u4 Z560 4)⟩,⟨(R u87 Z1213 87),(R (R Z4692 u63 63) u114 114),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1951,Z5538,Z1951,Z1951⟩,⟨(R u64 Z2876 64),Z6248,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z719,(R Z4118 u63 63),Z7204,Z719⟩,⟨Z1391,Z5000,Z1391,Z1391⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5685,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6372,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3206 u128 128),(R Z6429 u108 108),(R u1 Z14 1)⟩,⟨Z747,(R Z4166 u114 114),Z7249,Z747⟩,⟨Z1470,Z5049,Z1470,Z1470⟩,⟨(R (R Z2183 u108 108) u110 110),Z5748,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩⟩,⟨⟨Z175,Z3488,(R Z6614 u110 110),Z175⟩,⟨(R Z942 u23 23),Z4389,(R Z7464 u110 110),(R Z942 u23 23)⟩,⟨(R u64 Z1613 64),(R Z5329 u90 90),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z5994,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z3684,Z6905,(R u1 Z389 1)⟩,⟨Z1116,Z4540,(R Z7760 u108 108),Z1116⟩,⟨(R u4 Z1825 4),Z5452,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R Z6150 u108 108),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3839,Z7083,(R u78 Z626 78)⟩,⟨(R u121 Z1277 121),Z4906,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2003,(R Z5580 u63 63),Z2003,Z2003⟩,⟨(R u57 Z2918 57),Z6300,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z6470,(R u65 Z31 65)⟩,⟨(R (R Z782 u14 14) u48 48),(R Z4264 u90 90),Z7275,(R (R Z782 u14 14) u48 48)⟩,⟨Z1502,(R Z5096 u114 114),Z1502,Z1502⟩,⟨(R u43 Z2210 43),(R (R Z5827 u63 63) u114 114),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨(R Z249 u14 14),Z3534,Z6646,(R Z249 u14 14)⟩,⟨(R u4 Z984 4),Z4425,Z7531,(R u4 Z984 4)⟩,⟨Z1637,(R (R Z5351 u63 63) u90 90),Z1637,Z1637⟩,⟨Z2585,Z6034,Z2585,Z2585⟩⟩,⟨⟨Z450,Z3722,(R Z6928 u110 110),Z450⟩,⟨(R u87 Z1162 87),Z4584,(R (R Z7808 u108 108) u110 110),(R u87 Z1162 87)⟩,⟨Z1871,(R Z5495 u114 114),Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z6188,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3889,Z7134,(R u78 Z681 78)⟩,⟨Z1346,(R (R Z4951 u63 63) u90 90),Z1346,Z1346⟩,⟨Z2028,Z5609,Z2028,Z2028⟩,⟨(R u121 Z2941 121),Z6322,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3378,(R Z6514 u108 108),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u1 Z817 1),(R (R Z4309 u63 63) u90 90),Z7363,(R u1 Z817 1)⟩,⟨(R u78 Z1542 78),(R Z5126 u63 63),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2336,Z5894,Z2336,Z2336⟩⟩,⟨⟨Z303,Z3581,Z6728,Z303⟩,⟨(R u53 Z1032 53),Z4462,Z7634,(R u53 Z1032 53)⟩,⟨(R u65 Z1700 65),(R Z5393 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z6070,Z2667,Z2667⟩⟩,⟨⟨Z531,Z3775,Z6972,Z531⟩,⟨Z1182,(R Z4645 u63 63),Z1182,Z1182⟩,⟨Z1924,(R Z5520 u63 63),Z1924,Z1924⟩,⟨(R u117 Z2835 117),Z6222,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z707,Z4069,(R Z7184 u110 110),Z707⟩,⟨Z1375,Z4981,Z1375,Z1375⟩,⟨(R u112 Z2067 112),(R Z5649 u63 63),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 (R u43 Z3013 43) 57),Z6354,(R u57 (R u43 Z3013 43) 57),(R u57 (R u43 Z3013 43) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3425,(R Z6554 u110 110),(R u68 Z159 68)⟩,⟨Z879,Z4356,Z7427,Z879⟩,⟨Z1589,Z5170,Z1589,Z1589⟩,⟨(R u43 Z2419 43),Z5962,(R u43 Z2419 43),(R u43 Z2419 43)⟩⟩,⟨⟨(R u4 Z346 4),Z3629,Z6797,(R u4 Z346 4)⟩,⟨Z1084,Z4506,Z7733,Z1084⟩,⟨(R Z1763 u114 114),Z5427,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u53 Z2724 53),Z6117,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3800,(R (R Z7027 u108 108) u110 110),(R u4 Z566 4)⟩,⟨(R u87 Z1218 87),Z4702,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1963,(R Z5545 u114 114),Z1963,Z1963⟩,⟨Z2891,Z6257,Z2891,Z2891⟩⟩,⟨⟨Z724,Z4133,Z7212,Z724⟩,⟨Z1395,Z5008,Z1395,Z1395⟩,⟨(R u121 Z2117 121),(R Z5701 u63 63),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z6381 u108 108),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3256,Z6449,(R u1 Z18 1)⟩,⟨Z751,Z4182,(R Z7253 u110 110),Z751⟩,⟨Z1474,(R Z5056 u63 63),Z1474,Z1474⟩,⟨(R Z2187 u110 110),Z5763,(R Z2187 u110 110),(R Z2187 u110 110)⟩⟩,⟨⟨(R u1 Z186 1),Z3495,Z6621,(R u1 Z186 1)⟩,⟨(R u87 Z950 87),Z4402,(R Z7483 u110 110),(R u87 Z950 87)⟩,⟨(R u64 Z1619 64),(R Z5335 u90 90),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6001,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z401 1),Z3690,Z6909,(R u1 Z401 1)⟩,⟨Z1122,(R Z4551 u63 63),(R Z7778 u110 110),Z1122⟩,⟨(R u4 Z1833 4),Z5462,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2749 117),Z6161,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3861,Z7093,(R u78 Z631 78)⟩,⟨Z1293,Z4910,Z1293,Z1293⟩,⟨Z2008,Z5587,Z2008,Z2008⟩,⟨(R u57 Z2929 57),Z6305,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨Z35,Z3337,(R Z6477 u110 110),Z35⟩,⟨(R u78 Z787 78),(R Z4274 u90 90),(R Z7288 u110 110),(R u78 Z787 78)⟩,⟨Z1509,(R Z5101 u63 63),Z1509,Z1509⟩,⟨(R u43 Z2246 43),(R Z5834 u63 63),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z254 u14 14),Z3550,Z6666,(R Z254 u14 14)⟩,⟨(R u4 Z990 4),Z4432,Z7544,(R u4 Z990 4)⟩,⟨Z1646,(R (R Z5357 u90 90) u114 114),Z1646,Z1646⟩,⟨Z2622,Z6042,Z2622,Z2622⟩⟩,⟨⟨Z464,Z3729,Z6935,Z464⟩,⟨(R u87 Z1166 87),(R Z4588 u63 63),(R Z7819 u110 110),(R u87 Z1166 87)⟩,⟨(R u53 Z1888 53),(R Z5502 u63 63),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2782 117),Z6194,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z3910 u90 90),(R Z7158 u108 108),(R u78 Z689 78)⟩,⟨Z1355,Z4964,Z1355,Z1355⟩,⟨Z2034,(R Z5616 u63 63),Z2034,Z2034⟩,⟨(R u121 Z2945 121),(R Z6332 u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3385,Z6536,(R u68 (R u65 Z117 65) 68)⟩,⟨Z833,Z4317,(R (R Z7388 u108 108) u110 110),Z833⟩,⟨Z1554,Z5134,Z1554,Z1554⟩,⟨(R Z2346 u110 110),Z5910,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u87 Z310 87),Z3589,Z6749,(R u87 Z310 87)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4467 u63 63),(R Z7663 u110 110),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1718,(R (R Z5406 u90 90) u114 114),Z1718,Z1718⟩,⟨Z2679,(R Z6081 u108 108),Z2679,Z2679⟩⟩,⟨⟨(R Z544 u107 107),Z3782,Z6982,(R Z544 u107 107)⟩,⟨(R Z1204 u23 23),(R Z4674 u114 114),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z1935,(R Z5526 u114 114),Z1935,Z1935⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6233,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z711,Z4082,Z7191,Z711⟩,⟨Z1379,Z4987,Z1379,Z1379⟩,⟨(R u112 Z2073 112),(R Z5662 u63 63),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6361,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3462,Z6569,(R u68 Z163 68)⟩,⟨Z888,(R Z4365 u63 63),Z7434,Z888⟩,⟨(R u87 Z1593 87),Z5185,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u112 Z2435 112),Z5970,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u4 Z353 4),Z3641,(R Z6844 u110 110),(R u4 Z353 4)⟩,⟨Z1093,(R Z4511 u63 63),Z7739,Z1093⟩,⟨(R u43 Z1776 43),Z5432,(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u53 Z2731 53),Z6125,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3806,Z7038,(R u68 Z583 68)⟩,⟨Z1223,(R Z4707 u63 63),Z1223,Z1223⟩,⟨(R Z1972 u110 110),(R Z5550 u63 63),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2898,Z6266,Z2898,Z2898⟩⟩,⟨⟨Z732,Z4138,Z7224,Z732⟩,⟨Z1426,Z5017,Z1426,Z1426⟩,⟨(R Z2131 u107 107),Z5712,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6389,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3260 u128 128),Z6456,(R u65 Z23 65)⟩,⟨Z755,(R Z4187 u63 63),Z7259,Z755⟩,⟨Z1487,(R Z5077 u90 90),Z1487,Z1487⟩,⟨(R u43 Z2193 43),(R Z5777 u114 114),(R u43 Z2193 43),(R u43 Z2193 43)⟩⟩,⟨⟨(R u65 Z207 65),Z3501,(R Z6633 u108 108),(R u65 Z207 65)⟩,⟨(R u87 Z961 87),Z4414,Z7504,(R u87 Z961 87)⟩,⟨Z1623,(R Z5340 u90 90),Z1623,Z1623⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6010 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3707,Z6914,(R u65 Z422 65)⟩,⟨Z1126,Z4560,Z7784,Z1126⟩,⟨(R u4 Z1838 4),Z5469,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,Z6173,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z635 78),Z3874,(R Z7123 u108 108),(R u78 Z635 78)⟩,⟨Z1305,Z4917,Z1305,Z1305⟩,⟨Z2012,Z5596,Z2012,Z2012⟩,⟨(R u121 Z2933 121),Z6312,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3353,Z6482,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u112 Z794 112),(R (R Z4289 u90 90) u114 114),Z7297,(R u112 Z794 112)⟩,⟨Z1518,Z5107,Z1518,Z1518⟩,⟨Z2302,(R (R Z5859 u63 63) u114 114),Z2302,Z2302⟩⟩,⟨⟨(R u78 Z268 78),Z3568,(R Z6680 u108 108),(R u78 Z268 78)⟩,⟨(R u68 Z1006 68),(R Z4445 u114 114),Z7567,(R u68 Z1006 68)⟩,⟨(R Z1656 u128 128),(R Z5369 u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2645,Z6049,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z479 78),Z3737,Z6939,(R u78 Z479 78)⟩,⟨(R u87 Z1174 87),Z4629,(R Z7827 u110 110),(R u87 Z1174 87)⟩,⟨(R u117 Z1905 117),Z5509,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2789 117),Z6202,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3954,Z7173,(R u78 Z699 78)⟩,⟨Z1364,Z4971,Z1364,Z1364⟩,⟨(R Z2055 u48 48),Z5630,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2953 57),Z6337,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3412,Z6542,(R u4 Z151 4)⟩,⟨(R u65 Z849 65),Z4328,Z7404,(R u65 Z849 65)⟩,⟨Z1580,Z5143,Z1580,Z1580⟩,⟨Z2356,Z5927,Z2356,Z2356⟩⟩,⟨⟨(R u87 Z327 87),Z3595,(R Z6759 u108 108),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4473,(R (R Z7678 u108 108) u110 110),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1729,(R Z5413 u90 90),Z1729,Z1729⟩,⟨(R Z2692 u60 60),Z6101,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z551 4),Z3787,(R Z6997 u110 110),(R u4 Z551 4)⟩,⟨(R u87 Z1209 87),(R Z4686 u114 114),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1945,(R Z5531 u63 63),Z1945,Z1945⟩,⟨Z2859,Z6238,Z2859,Z2859⟩⟩,⟨⟨Z715,Z4113,Z7195,Z715⟩,⟨Z1387,Z4992,Z1387,Z1387⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5668,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u121 Z3040 121),Z6366,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3470,(R Z6581 u108 108),(R u68 Z167 68)⟩,⟨(R (R Z914 u90 90) u114 114),Z4369,Z7441,(R (R Z914 u90 90) u114 114)⟩,⟨(R u87 Z1597 87),(R Z5314 u90 90),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2443,Z5978,Z2443,Z2443⟩⟩,⟨⟨(R u68 Z367 68),Z3671,(R Z6865 u110 110),(R u68 Z367 68)⟩,⟨Z1102,Z4521,Z7745,Z1102⟩,⟨Z1803,Z5439,Z1803,Z1803⟩,⟨(R u53 Z2736 53),Z6136,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z599,Z3826,(R Z7049 u110 110),Z599⟩,⟨Z1235,(R Z4718 u63 63),Z1235,Z1235⟩,⟨(R Z1976 u110 110),Z5564,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2907 u128 128),(R Z6278 u110 110),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z736,Z4148,Z7231,Z736⟩,⟨(R u124 Z1438 124),Z5032,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2149,(R Z5726 u114 114),Z2149,Z2149⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6405,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37745 ok37745)
