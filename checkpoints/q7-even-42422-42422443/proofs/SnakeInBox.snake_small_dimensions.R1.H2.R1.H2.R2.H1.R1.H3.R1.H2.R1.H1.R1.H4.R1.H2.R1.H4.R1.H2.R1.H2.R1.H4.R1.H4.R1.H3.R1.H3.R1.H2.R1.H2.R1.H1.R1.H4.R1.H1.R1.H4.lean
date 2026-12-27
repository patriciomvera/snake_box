import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s31978 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 1080989263820882020) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768159698950) (lf 1144039658134208596) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 7674728322658879438870) (lf 15503777959) (lf 15503777959))) (node (node (lf 1384593) (lf 3285391) (lf 1384593) (lf 1384593)) (node (lf 16040583345) (lf 15301640268) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297806) (lf 140752723279892) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974511) (lf 1153022670817132582) (lf 1974511) (lf 1974511))) (node (node (lf 1812111379) (lf 837764097751072812) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 8265123224305089069100) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 140749300523056) (lf 122609976533143) (lf 122609976533143)) (lf 2023639)) (node (node (lf 12550627475) (lf 1144016568860000314) (lf 12550627475) (lf 12550627475)) (node (lf 4094074925) (lf 1144016568389828666) (lf 4094074925) (lf 4094074925)) (node (lf 123710025195727) (lf 1153002877996924942) (lf 123710025195727) (lf 123710025195727)) (lf 17248952545))) (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 1515689) (lf 11543347244) (lf 1515689) (lf 1515689)) (node (lf 5973352521) (lf 9372026973210245202010) (lf 5973352521) (lf 5973352521)) (node (lf 893027) (lf 6789194540624220913696) (lf 893027) (lf 893027))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 7583703085) (lf 15435874388) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353737) (lf 1022405086678351898) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952529) (lf 7674701315354766327856) (lf 17248952529) (lf 17248952529))) (node (node (lf 83418980840614172431630340) (lf 1144008872278605868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 98961684267060) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210304249880) (lf 1022425979681292348) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 17248985273)) (node (node (lf 846764701211852940) (lf 138547391594572) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341883) (lf 9298185936127558189114) (lf 8523341883) (lf 8523341883)) (node (lf 6510338129) (lf 1153024868229808142) (lf 6510338129) (lf 6510338129)) (lf 3178765))) (node (node (node (lf 1351813) (lf 3211601) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 119858847760436) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698537163) (lf 1022418279878557708) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 7674701306558673305632) (lf 1958091) (lf 1958091))) (node (node (lf 774698310208405636) (lf 11543830572) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550840499) (lf 125359358771296) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1022439171941974048) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 7969876246530466807864) (lf 2056439) (lf 2056439))) (node (node (lf 963853893275631750) (lf 1135006071070359604) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 8855446060660679245876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967331868826) (lf 1022439174357893188) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2056411)) (node (node (lf 11476983971) (lf 126452897726548) (lf 11476983971) (lf 11476983971)) (node (lf 4094042145) (lf 1008926169741606988) (lf 4094042145) (lf 4094042145)) (node (lf 123709622460577) (lf 7674584206371291693076) (lf 123709622460577) (lf 123709622460577)) (lf 3326229))) (node (node (node (lf 204817) (lf 3195229) (lf 204817) (lf 204817)) (node (lf 103915460010125) (lf 12482871354) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 1022420479036063758) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389500973) (lf 7231916400593078714404) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 14630838362) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 9371756731943835041836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232641372183) (lf 1022421580158320678) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 1153030369009254462) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 1080963975053443126) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 8265123229802647207990) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846489043020) (lf 140754334498910) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 141304358756543)) (node (node (lf 8412526037914533249156) (lf 1008926172224684122) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 9298122896727891165262) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 1153035863748902932) (lf 1859747) (lf 1859747)) (lf 3178789)))) (node (node (node (node (lf 548871) (lf 3211577) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 1144039658604183652) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 9298140915524447191126) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504023721) (lf 8191291199919214952470) (lf 15504023721) (lf 15504023721))) (node (node (lf 1646761) (lf 3457393) (lf 1646761) (lf 1646761)) (node (lf 12819161231) (lf 17046683724) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412365) (lf 1022413882503069718) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718415) (lf 1153025969352065062) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094675) (lf 927836090298646572) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 9371927868729675431980) (lf 34638307581975) (lf 34638307581975)) (node (lf 8191327264458147414166) (lf 1022421581366280248) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114783927)) (node (node (lf 14698373275) (lf 9060384844) (lf 14698373275) (lf 14698373275)) (node (lf 103916399665325) (lf 9298086856935755857978) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862863) (lf 1153006176531857422) (lf 140202833862863) (lf 140202833862863)) (lf 3260675))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 119858310889516) (lf 11611234467) (lf 11611234467)) (node (lf 1646791) (lf 9371981940512506298464) (lf 1646791) (lf 1646791)) (node (lf 909387) (lf 7969786161343779700768) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 16174686377) (lf 119861129461846) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360086160) (lf 1022424877887946778) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818464107209818288) (lf 8191246178216592326704) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147957909) (lf 98964972601396) (lf 12147957909) (lf 12147957909)) (node (lf 105015642742935) (lf 1080962874132234292) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 1022435875286089788) (lf 14564384969) (lf 14564384969)) (lf 2105561)) (node (node (lf 103364428988556) (lf 963883579015348302) (lf 103364428988556) (lf 103364428988556)) (node (lf 140200551866551) (lf 9372080998813587701818) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 8191327224318187470862) (lf 53332689952801) (lf 53332689952801)) (lf 3293453))) (node (node (node (lf 188423) (lf 3424597) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 139650057355316) (lf 97318390292645) (lf 97318390292645)) (node (lf 981897982089117834) (lf 1022425976460066828) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056395) (lf 7305793446681575456800) (lf 2056395) (lf 2056395))) (node (node (lf 9731956875) (lf 12214919222) (lf 9731956875) (lf 9731956875)) (node (lf 12282388643) (lf 131956697071716) (lf 12282388643) (lf 12282388643)) (node (lf 5704933397) (lf 1022413883442593828) (lf 5704933397) (lf 5704933397)) (node (lf 2056419) (lf 7969849227131725791292) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 837769595174993974) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 9371981916323250487348) (lf 12416639129) (lf 12416639129)) (node (lf 6510305365) (lf 1022435875957178438) (lf 6510305365) (lf 6510305365)) (lf 1153060609606975724)) (node (node (lf 1351717) (lf 138547525812308) (lf 1351717) (lf 1351717)) (node (lf 1441185969645944864) (lf 1144034160575987788) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1013431976446263456) (lf 7010591491709087449108) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3277079))) (node (node (node (lf 598041) (lf 3318163) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 119859250413626) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609573945543) (lf 140752723230734) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177901) (lf 7674674287159932289060) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715087) (lf 15301927012) (lf 10805715087) (lf 10805715087)) (node (lf 99517816152213) (lf 9371783753541599313964) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 140752723427366) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 1153040265016705092) (lf 2007221) (lf 2007221))) (node (node (lf 12416393365) (lf 1144014369970962486) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 9371954895824997842998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701915) (lf 7231844329804901122060) (lf 69825498701915) (lf 69825498701915)) (lf 9445881521099733975230)) (node (node (lf 56628540137507) (lf 1080983766262743130) (lf 56628540137507) (lf 56628540137507)) (node (lf 109964384813188) (lf 9371981930616901648462) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678076771388835266596) (lf 7674566193072293806102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162407)))) (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 1135033558995271782) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 8412724223781565628506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1892521) (lf 1153018271965249562) (lf 1892521) (lf 1892521))) (node (node (lf 1812045835) (lf 3391859) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176731369638) (lf 123159127523406) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395921) (lf 1022421579084578838) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792662171728) (lf 7010591507102250238000) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12013723795) (lf 981879285692973100) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 9372080991117006307372) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798001593970114710) (lf 140749837197368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591)) (node (node (lf 12684894363) (lf 119852807847943) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 9298122885732774887482) (lf 16980091067) (lf 16980091067)) (node (lf 140202699579599) (lf 1153011674090078222) (lf 140202699579599) (lf 140202699579599)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 1532075) (lf 138550008840236) (lf 1532075) (lf 1532075)) (node (lf 14564335817) (lf 1022395190134030348) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 7674674284960909033504) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961228892078224) (lf 138552827412566) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728595) (lf 1022418281220735008) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8191327243009885143088) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 98965106884660) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653869361651925142) (lf 8265105214304626065460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008925627905540248) (lf 140754334220348) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1153056760913395896)) (node (node (lf 1297089471455625232) (lf 1080977169192976462) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4228358201) (lf 119852807913548) (lf 4228358201) (lf 4228358201)) (node (lf 53332287299617) (lf 6789077440436839301140) (lf 53332287299617) (lf 53332287299617)) (lf 3244303))) (node (node (node (lf 1237127) (lf 3211609) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 12214501430) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 140752723214348) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 7674737335355692335136) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 1105996) (lf 1187857) (lf 1187857)) (node (lf 6863008549520194945170) (lf 139653412798566) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 1130506871569350692) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 1153029269363392572) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 963870384875814966) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 100061195894838) (lf 1531963) (lf 1531963)) (node (lf 8389353557) (lf 1022435876628267088) (lf 8389353557) (lf 8389353557)) (lf 1139548161054703804)) (node (node (lf 88255274414891845003001860) (lf 1008923973201428566) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 1135030259721961548) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214162190496) (lf 7010609506107596963860) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195163))) (node (node (node (lf 1253511) (lf 3424613) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 131953878499386) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 1022413882368851988) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211047) (lf 8191201135623248773156) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 16912523388) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 1080958476085723180) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 1022420481317765168) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 1153043563685855302) (lf 8523800679) (lf 8523800679))) (node (node (lf 14564139161) (lf 102263641767994) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 9372080996614564446262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 1153011673955860492) (lf 52232909938767) (lf 52232909938767)) (lf 141304359002353)) (node (node (lf 10847144912192639614982) (lf 1026943869269082208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125357748953220) (lf 1144031961552699476) (lf 125357748953220) (lf 125357748953220)) (node (lf 15369543845) (lf 7674638250666331865110) (lf 15369543845) (lf 15369543845)) (lf 3375405)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 1144052852743716988) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 8486529214475047567450) (lf 5436416071) (lf 5436416071)) (node (lf 1974473) (lf 1153035864151556122) (lf 1974473) (lf 1974473))) (node (node (lf 2885804043) (lf 3449251) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176328683662) (lf 14362001492) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553901350691461164236816) (lf 1022435872735952918) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194321) (lf 7010609521500759752752) (lf 16175194321) (lf 16175194321))) (node (node (lf 7748434236364146507923) (lf 1035922481221517356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 7600896326860307644468) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 1022421581634715708) (lf 53332287332425) (lf 53332287332425)) (lf 2023609)) (node (node (lf 10805747853) (lf 126452763508812) (lf 10805747853) (lf 10805747853)) (node (lf 16980091053) (lf 9371927876426256826426) (lf 16980091053) (lf 16980091053)) (node (lf 1144037465621446862) (lf 8191147080333092323342) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3227913))) (node (node (node (lf 303109) (lf 3260743) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 12080218164) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 1022405085738827788) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 7674692299359418548256) (lf 1941707) (lf 1941707))) (node (node (lf 9731940491) (lf 98965106622469) (lf 9731940491) (lf 9731940491)) (node (lf 3959873587) (lf 126458467762266) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1022424878290599968) (lf 14698602707) (lf 14698602707)) (node (lf 2056437) (lf 7674692312553558081592) (lf 2056437) (lf 2056437))) (node (node (lf 118207768879251) (lf 1026919680013271092) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 8855419039062914973748) (lf 1515577) (lf 1515577)) (node (lf 122610245066955) (lf 140754334236734) (lf 122610245066955) (lf 122610245066955)) (lf 1007707)) (node (node (lf 2617548835) (lf 117656804573268) (lf 2617548835) (lf 2617548835)) (node (lf 4228325409) (lf 131948912214092) (lf 4228325409) (lf 4228325409)) (node (lf 141302345490641) (lf 6493992585651732906004) (lf 141302345490641) (lf 141302345490641)) (lf 3195157))) (node (node (node (lf 204807) (lf 3342681) (lf 204807) (lf 204807)) (node (lf 130304007577765) (lf 125356540198966) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1022408384407977998) (lf 1695823) (lf 1695823)) (node (lf 7584194605) (lf 1153035864554209312) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 1106004) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 6862999537914772619308) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 140754334023716) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 8191327249606954909756) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825475609) (lf 1008906381149601846) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550600218) (lf 9298086854736732602422) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402701) (lf 1022439175700070488) (lf 8389402701) (lf 8389402701)) (lf 14093884496544902398014)) (node (node (lf 125905692598437) (lf 1080981567373705302) (lf 125905692598437) (lf 125905692598437)) (node (lf 14161633475) (lf 1135039055815114828) (lf 14161633475) (lf 14161633475)) (node (lf 811043) (lf 1153024868632461332) (lf 811043) (lf 811043)) (lf 3211553))) (node (node (node (lf 1253509) (lf 3457383) (lf 1253509) (lf 1253509)) (node (lf 12819243175) (lf 688204) (lf 12819243175) (lf 12819243175)) (node (lf 131406606491791) (lf 1022424877485293588) (lf 131406606491791) (lf 131406606491791)) (node (lf 7449927759) (lf 1153035864822644772) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027202705) (lf 810742499852582956) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759956) (lf 1008900880974118956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 1022435874480783408) (lf 122609976631495) (lf 122609976631495)) (lf 7986798647)) (node (node (lf 50031738707979) (lf 1035930177802911802) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107771) (lf 1008908577555447866) (lf 8389107771) (lf 8389107771)) (node (lf 12913153249393756520526) (lf 1153024868095590412) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 141304358904033)) (node (node (lf 15503515811) (lf 1135030260460388448) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 1144034160575987796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219110) (lf 7010609507207108591638) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3522861))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 1080989263955099748) (lf 2751782949) (lf 2751782949)) (node (lf 127007486189767) (lf 1144040757645852756) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 7674737329858134196246) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1646737) (lf 3375473) (lf 1646737) (lf 1646737)) (node (lf 16040468623) (lf 15435874380) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 140754333892628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 7010609516003201613862) (lf 17114718439) (lf 17114718439))) (node (node (lf 5570207763) (lf 94566926090284) (lf 5570207763) (lf 5570207763)) (node (lf 34638441930791) (lf 8486484153190006341676) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 140754334122032) (lf 135804653068439) (lf 135804653068439)) (lf 2023607)) (node (node (lf 14698111123) (lf 1144016568994218042) (lf 14698111123) (lf 14698111123)) (node (lf 8389107765) (lf 8043708259921224646714) (lf 8389107765) (lf 8389107765)) (node (lf 140202833862875) (lf 7674521152677973508110) (lf 140202833862875) (lf 140202833862875)) (lf 1157564759124345056))) (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 113261241024556) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 9372081016405773746266) (lf 13490512069) (lf 13490512069)) (node (lf 1007725) (lf 6936768493214165762080) (lf 1007725) (lf 1007725))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 11879686313) (lf 16107044948) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353681) (lf 1022413882771505178) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952497) (lf 1153025970023153712) (lf 17248952497) (lf 17248952497))) (node (node (lf 10182981059645284720644) (lf 1144008872412823596) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015642841255) (lf 981883680853688372) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622509769) (lf 936852083230507068) (lf 123709622509769) (lf 123709622509769)) (lf 2007257)) (node (node (lf 87971266199692) (lf 138547525812300) (lf 87971266199692) (lf 87971266199692)) (node (lf 8523341879) (lf 9371972912422530613306) (lf 8523341879) (lf 8523341879)) (node (lf 6510338081) (lf 1153029266276384782) (lf 6510338081) (lf 6510338081)) (lf 3195149))) (node (node (node (lf 1613957) (lf 3244369) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 123157382692916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 846753702403866636) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 7969849211738563002400) (lf 1958059) (lf 1958059))) (node (node (lf 1215980696489771014) (lf 12080685108) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 12148170915) (lf 131956428636256) (lf 12148170915) (lf 12148170915)) (node (lf 981902380672499858) (lf 140752723378208) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023651) (lf 1153035866164822072) (lf 2023651) (lf 2023651))) (node (node (lf 7896026202252887867526) (lf 1135006071204577332) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 9371954894725486215220) (lf 101717107974297) (lf 101717107974297)) (node (lf 1126021967331803290) (lf 140752723673156) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2056379)) (node (node (lf 12013854883) (lf 131950455947348) (lf 12013854883) (lf 12013854883)) (node (lf 3825606689) (lf 1026940568519524428) (lf 3825606689) (lf 3825606689)) (node (lf 141302345441441) (lf 1153011674492731412) (lf 141302345441441) (lf 141302345441441)) (lf 3162391))) (node (node (node (lf 335889) (lf 3342685) (lf 335889) (lf 335889)) (node (lf 130304812884133) (lf 113262180548666) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300615) (lf 1022424877082640398) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315497005) (lf 1153018272636338212) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 15033475168) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447603) (lf 819749695282135084) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151174) (lf 1022424878693253158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 1153035866567475262) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393367) (lf 1135007170581987382) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 9298140897932261146678) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1152999579327774732) (lf 1826911) (lf 1826911)) (lf 140203773386943)) (node (node (lf 8412526040113556504708) (lf 1008926172358901850) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 9298140911126400680014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1153040261795479572) (lf 1876069) (lf 1876069)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3227961) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 1144039658738401380) (lf 3825541157) (lf 3825541157)) (node (lf 7896134315035445444742) (lf 8412724221582542372950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974503) (lf 1153035863883120662) (lf 1974503) (lf 1974503))) (node (node (lf 7379454317793767374980) (lf 3482023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040583335) (lf 13825114190) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434573) (lf 1022418280549646358) (lf 62127843434573) (lf 62127843434573)) (node (lf 2089199) (lf 1153030367398641702) (lf 2089199) (lf 2089199))) (node (node (lf 12013707411) (lf 94567060373548) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 9298167914032467279916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 1022424879901212728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781975)) (node (node (lf 981886983751221386) (lf 117656804573260) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12685107381) (lf 1008908577555513402) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099727) (lf 6493974567954688507918) (lf 122610245099727) (lf 122610245099727)) (lf 3293443))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 123156845821996) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 9372026976508780085344) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 1153018272367902752) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174686353) (lf 123159664394326) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898670224) (lf 1022407286104293408) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974965) (lf 1153030368069730352) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 98965106819124) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 8265069185507607035956) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 999902478013808700) (lf 14564384921) (lf 14564384921)) (lf 2105529)) (node (node (lf 103364831641740) (lf 981897977524863054) (lf 103364831641740) (lf 103364831641740)) (node (lf 17114325179) (lf 981897974504865868) (lf 17114325179) (lf 17114325179)) (node (lf 6510288977) (lf 1153040261392826382) (lf 6510288977) (lf 6510288977)) (lf 3326221))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 102266795671606) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921925) (lf 1022431474018287628) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056363) (lf 7674728328156437577760) (lf 2056363) (lf 2056363))) (node (node (lf 13892722831) (lf 12483338298) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 138553766936676) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1022418281489170468) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 8191210156016643063868) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 100064484229174) (lf 1677910037) (lf 1677910037)) (node (lf 12416622761) (lf 9372026952319524274228) (lf 12416622761) (lf 12416622761)) (node (lf 6510305357) (lf 1022439174492110918) (lf 6510305357) (lf 6510305357)) (lf 9445872513900345131196)) (node (node (lf 55528894341157) (lf 139646903238740) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 1026943867054456908) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909216) (lf 7231952420594004721684) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3293463))) (node (node (node (lf 598057) (lf 3342687) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967751) (lf 140754333843470) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 1153022670682914852) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 15435874309) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 94563637755948) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 140754334040102) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 8191291226307494019142) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877013) (lf 102263507484730) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 9371972910223507357750) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001999) (lf 7674566187574735667212) (lf 53332690001999) (lf 53332690001999)) (lf 9445881521099197104318)) (node (node (lf 10846928731713944436742) (lf 1080983766396960858) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1026930679425286276) (lf 9372026966613175435342) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 1153011674626949142) (lf 15906676933) (lf 15906676933)) (lf 3211559)))) (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 1144040758115811430) (lf 12416524455) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 8855446081551400173658) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974501) (lf 1153022670011826202) (lf 1974501) (lf 1974501))) (node (node (lf 2885787659) (lf 3424627) (lf 2885787659) (lf 2885787659)) (node (lf 1071953479747289230) (lf 131955220676686) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553310987325458780586000) (lf 1022424877619511318) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1657386792662171696) (lf 7674674293757002055728) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161207443) (lf 981879285827190828) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 819754093865517108) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 140752723574840) (lf 1777753) (lf 1777753)) (lf 17249001689)) (node (node (lf 10403094669) (lf 123154362794060) (lf 10403094669) (lf 10403094669)) (node (lf 12685058221) (lf 8265123232001670463546) (lf 12685058221) (lf 12685058221)) (node (lf 9371954918371161194702) (lf 7674593210272011567118) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400971) (lf 139649520484396) (lf 1400971) (lf 1400971)) (node (lf 1712329) (lf 1022398488668962828) (lf 1712329) (lf 1712329)) (node (lf 1958125) (lf 7969822190140798730272) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 139652339056726) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 846764697520144416) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1153040263674527792) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 963869285364187188) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 9298122882434240004148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1022424880303865918) (lf 1794139) (lf 1794139)) (lf 2056315)) (node (node (lf 15100813465) (lf 1080977169327194190) (lf 15100813465) (lf 15100813465)) (node (lf 4228358193) (lf 123151745450060) (lf 4228358193) (lf 4228358193)) (node (lf 123710025179345) (lf 7674521155976508391444) (lf 123710025179345) (lf 123710025179345)) (lf 3260687))) (node (node (node (lf 1368199) (lf 3227993) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 117659958689846) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 140754333827084) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 1153030366995988512) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 13825515598) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 138554572243056) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 1022424878559035428) (lf 5704818709) (lf 5704818709)) (node (lf 1728691) (lf 1153030368875036732) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 981884783251111990) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 981884780365316150) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389353549) (lf 1022439175163199568) (lf 8389353549) (lf 8389353549)) (lf 2089087)) (node (node (lf 99517413499043) (lf 1008923973335646294) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 1144037459110920268) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 7231970434992514236436) (lf 827491) (lf 827491)) (lf 3244315))) (node (node (node (lf 1384583) (lf 3457381) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 138550948364346) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439695047) (lf 1022418280415428628) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751535) (lf 1153024869706203172) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940557) (lf 16912539772) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 1144008871808434220) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 1022424879364341808) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 8191327260602071187536) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576596) (lf 963872583764852794) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548349) (lf 927843783054819386) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 7231916387398939181068) (lf 69825364451415) (lf 69825364451415)) (lf 141304359002337)) (node (node (lf 11342766243) (lf 1026943869403299936) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 1008926169741606996) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1153018271696814102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391789)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 1384613) (lf 1144052852877934716) (lf 1384613) (lf 1384613)) (node (lf 5973286983) (lf 8855464095949909688410) (lf 5973286983) (lf 5973286983)) (node (lf 1974441) (lf 6936714450018637217824) (lf 1974441) (lf 1974441))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 14630469716) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 1022439171270885398) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 7674692308155511570480) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 1080958477495304236) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 8043618184630142189620) (lf 135802505339063) (lf 135802505339063)) (node (lf 103971162662587912732344344) (lf 882808887701962812) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16577667257)) (node (node (lf 12684894357) (lf 126452897726540) (lf 12684894357) (lf 12684894357)) (node (lf 1135011022429913260) (lf 8412724206189379584058) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1144036915530088654) (lf 1153018271159943182) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3260681))) (node (node (node (lf 565253) (lf 3293511) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 113261777895476) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214723) (lf 1022407284762116108) (lf 5302214723) (lf 5302214723)) (node (lf 1941675) (lf 7969840204539308245024) (lf 1941675) (lf 1941675))) (node (node (lf 95117487743115) (lf 100064618266629) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959840803) (lf 131956025983066) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 1022425977802244128) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 1153024871048380472) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 1035926879268028468) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 9298140896832749518900) (lf 3825655861) (lf 3825655861)) (node (lf 122610245066907) (lf 1022425980218163268) (lf 122610245066907) (lf 122610245066907)) (lf 1007675)) (node (node (lf 11208532131) (lf 119855693643860) (lf 11208532131) (lf 11208532131)) (node (lf 4228259873) (lf 138546787287116) (lf 4228259873) (lf 4228259873)) (node (lf 123710025113761) (lf 6789140490831622602772) (lf 123710025113761) (lf 123710025113761)) (lf 3227925))) (node (node (node (lf 335879) (lf 3359067) (lf 335879) (lf 335879)) (node (lf 103915728511117) (lf 131953610063926) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784583) (lf 1022413881966198798) (lf 52232238784583) (lf 52232238784583)) (node (lf 8389501029) (lf 8191327234213792120864) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 14362386518) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 810742496027377708) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232775721031) (lf 1022418281623388198) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566549) (lf 1153040264479834172) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972959257) (lf 1026920779524898870) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 1144014369366638646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389304397) (lf 140752723837016) (lf 8389304397) (lf 8389304397)) (lf 14093884496544365527102)) (node (node (lf 125906229502117) (lf 1135024762768031830) (lf 125906229502117) (lf 125906229502117)) (node (lf 8338874188302428700867) (lf 1144046255204073548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 1153025968144105492) (lf 1876195) (lf 1876195)) (lf 3244321))) (node (node (node (lf 1384581) (lf 3359083) (lf 1384581) (lf 1384581)) (node (lf 11879637135) (lf 14362001484) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297862) (lf 1022425976996937748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 1153018272770555942) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674638256168252850316) (lf 810742499986800684) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 1135001672419541036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 1022439173015715888) (lf 122609976631447) (lf 122609976631447)) (lf 7986667575)) (node (node (lf 1270064574753816586) (lf 1080966174076698682) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 33539064504365) (lf 1026922976333365306) (lf 33539064504365) (lf 33539064504365)) (node (lf 12913288357932669026390) (lf 1153025967607234572) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 17249050865)) (node (node (lf 127005875298467) (lf 1144037459580928096) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 1080987063388209236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 1153024868766679062) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375413))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 1135032459349426276) (lf 3288670247) (lf 3288670247)) (node (lf 118211393151171) (lf 1144046255204073556) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870067985174806694) (lf 8191246163922941165590) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1384601) (lf 3408241) (lf 1384601) (lf 1384601)) (node (lf 12819194023) (lf 16107044940) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 1022405086409916438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1153024869840420902) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812127763) (lf 94567060308012) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 8855419034664868462636) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 846777891659677752) (lf 135804116066455) (lf 135804116066455)) (lf 17114783975)) (node (node (lf 12550627467) (lf 113258757996620) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 8265069188806141919290) (lf 8389107757) (lf 8389107757)) (node (lf 123710025162959) (lf 8191029986742780477454) (lf 123710025162959) (lf 123710025162959)) (lf 3162371))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 11543412780) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 9371972933313251541088) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 7010555469509138186272) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3441021) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 16912449620) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898670280) (lf 1022418280818081818) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16174948529) (lf 7674728336952530599984) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268876947) (lf 819754097153851444) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841239) (lf 1008905279020564532) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272279) (lf 1022431477239513148) (lf 15101272279) (lf 15101272279)) (lf 2007225)) (node (node (lf 103364831690900) (lf 139646903238732) (lf 103364831690900) (lf 103364831690900)) (node (lf 69823216705591) (lf 9298194943326812946490) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 1153030365788028942) (lf 53332690018385) (lf 53332690018385)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 131953475846196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 1022420478901846028) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 8191210140623480274976) (lf 1859787) (lf 1859787))) (node (node (lf 9961593089371192508422) (lf 12080701492) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 138553498501216) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 140754333990944) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 8191327247407931654200) (lf 2023635) (lf 2023635))) (node (node (lf 963870386017198214) (lf 1144013270325116980) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416639157) (lf 9371972909123995729972) (lf 12416639157) (lf 12416639157)) (node (lf 1126020317460381850) (lf 140754334285892) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2072701)) (node (node (lf 12013887651) (lf 138547391594580) (lf 12013887651) (lf 12013887651)) (node (lf 1441185969646010416) (lf 1080983764853276748) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 141302345375905) (lf 7674638249566820237332) (lf 141302345375905) (lf 141302345375905)) (lf 3211543))) (node (node (node (lf 598033) (lf 3162463) (lf 598033) (lf 598033)) (node (lf 130303739076749) (lf 12482936890) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945547) (lf 1022431474152505358) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175177957) (lf 7010591500505180471332) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 15033491552) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740181) (lf 9371765739143089799212) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151126) (lf 1022425978204897318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072821) (lf 8191327250706466537534) (lf 2072821) (lf 2072821))) (node (node (lf 14563877015) (lf 1135007170716205110) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 9371927874227233570870) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 1153002877862707212) (lf 53332690034775) (lf 53332690034775)) (lf 9445881521099734106334)) (node (node (lf 8412526040113757855876) (lf 1026940570734198874) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115941660810297348) (lf 9298167932724164952142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13134604257418382426180) (lf 7674539171474529533974) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260709)))) (node (node (node (node (lf 286731) (lf 3277113) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 1080990363332509798) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 8855446079352376918102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175128745) (lf 7674566195271317061658) (lf 16175128745) (lf 16175128745))) (node (node (lf 1138699) (lf 3539313) (lf 1138699) (lf 1138699)) (node (lf 16040583311) (lf 117661569302606) (lf 16040583311) (lf 16040583311)) (node (lf 62128917192783) (lf 846759199962005526) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958095) (lf 1153035864956862502) (lf 1958095) (lf 1958095))) (node (node (lf 14161191059) (lf 963864887183458348) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 9371954890327439704108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1022431476971077688) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577781943)) (node (node (lf 10805797013) (lf 119852807847941) (lf 10805797013) (lf 10805797013)) (node (lf 139100906021045) (lf 1026922976333430842) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612375) (lf 7674566188674247294990) (lf 140202699612375) (lf 140202699612375)) (lf 3416479))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 125355869110316) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 9372081021903331885156) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 6936804522011184791584) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 126458199326806) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906933904) (lf 1022408385615937568) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 958515) (lf 8191291214212866113584) (lf 958515) (lf 958515))) (node (node (lf 1237015) (lf 927840488345157684) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1144013269855010868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 140750105632828) (lf 15101272265) (lf 15101272265)) (lf 17248755897)) (node (node (lf 1318945) (lf 1008919575289135182) (lf 1318945) (lf 1318945)) (node (lf 17114325175) (lf 1144027563506122828) (lf 17114325175) (lf 17114325175)) (node (lf 6510288929) (lf 1153043559927758862) (lf 6510288929) (lf 6510288929)) (lf 3162383))) (node (node (node (lf 581639) (lf 3473751) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 12214435894) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1022435872064864268) (lf 44535388921869) (lf 44535388921869)) (node (lf 1663147) (lf 8191237162221244547104) (lf 1663147) (lf 1663147))) (node (node (lf 13892706443) (lf 12483354682) (lf 13892706443) (lf 13892706443)) (node (lf 12550824099) (lf 139653278580836) (lf 12550824099) (lf 12550824099)) (node (lf 5973385285) (lf 846766896543399972) (lf 5973385285) (lf 5973385285)) (node (lf 2056371) (lf 1153025970828460092) (lf 2056371) (lf 2056371))) (node (node (lf 2214797335) (lf 100064618446902) (lf 2214797335) (lf 2214797335)) (node (lf 12416622745) (lf 9372080995515052818484) (lf 12416622745) (lf 12416622745)) (node (lf 8389402715) (lf 140752723689542) (lf 8389402715) (lf 8389402715)) (lf 1153060609606975676)) (node (node (lf 88253503491431971867082756) (lf 139647037456468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 1035951066443415628) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564843680) (lf 7674674278363839266836) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326231))) (node (node (node (lf 79791760605869320014184452) (lf 3375461) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 125356808634426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 1022405086275698708) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 7010609514903689986084) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940559) (lf 15436144742) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447573) (lf 981879282807177260) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1022418282294476848) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 1153035867104346182) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416458905) (lf 102263641702458) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 9371981917422762115126) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 8191075021639542636556) (lf 69825498701911) (lf 69825498701911)) (lf 9408965512754617893054)) (node (node (lf 10847144904496058220550) (lf 1135026961791287386) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026930679425286276) (lf 981902372551442516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 6936723451720333836310) (lf 15906676901) (lf 15906676901)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384615) (lf 1144040758250029158) (lf 1384615) (lf 1384615)) (node (lf 1646665) (lf 9298167939321234718810) (lf 1646665) (lf 1646665)) (node (lf 1876169) (lf 1153024869035114522) (lf 1876169) (lf 1876169))) (node (node (lf 5033271307) (lf 3539315) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176731369614) (lf 138552290541646) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901283135817486237712) (lf 1022425977131155478) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 7969822198936891752496) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 1008900883591462956) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 9371765743541136310324) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 140754334187576) (lf 53332287348821) (lf 53332287348821)) (lf 17249001657)) (node (node (lf 12684845205) (lf 125353251864652) (lf 12684845205) (lf 12684845205)) (node (lf 139100905971885) (lf 8412697184591615311930) (lf 139100905971885) (lf 139100905971885)) (node (lf 1008928926708973774) (lf 1153012773601722382) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178761))) (node (node (node (lf 106501) (lf 3211591) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 100067638165556) (lf 12550758563) (lf 12550758563)) (node (lf 1777865) (lf 1022399588180606988) (lf 1777865) (lf 1777865)) (node (lf 1941731) (lf 1153022670414479392) (lf 1941731) (lf 1941731))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3691421747) (lf 123159932829786) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1022420480244023328) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 1153043562209460272) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777044238889312262) (lf 1008905281503756340) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651826838) (lf 8265123228703135580212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087579) (lf 1022431477373730878) (lf 6376087579) (lf 6376087579)) (lf 1024123)) (node (node (lf 15100813457) (lf 1135020364855738446) (lf 15100813457) (lf 15100813457)) (node (lf 4228358177) (lf 125351037141068) (lf 4228358177) (lf 4228358177)) (node (lf 141302345490649) (lf 6789122476433113088020) (lf 141302345490649) (lf 141302345490649)) (lf 3326223))) (node (node (node (lf 1630343) (lf 3277145) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 119858981978166) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448781) (lf 1022399588314824718) (lf 5436448781) (lf 5436448781)) (node (lf 8389533805) (lf 7969930276531855818784) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 13825531982) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 139654083887216) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852433429) (lf 1022431475628900388) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056518695862450) (lf 7969930291925018607676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410069) (lf 981884783385329718) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 1080963973643862070) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510256205) (lf 140752723771472) (lf 6510256205) (lf 6510256205)) (lf 14093884496544902529118)) (node (node (lf 125906229436579) (lf 1026938371845161046) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 1080989262411497548) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 7674692292762348781588) (lf 843875) (lf 843875)) (lf 3277083))) (node (node (node (lf 1646727) (lf 3359079) (lf 1646727) (lf 1646727)) (node (lf 12819243179) (lf 139650460008506) (lf 12819243179) (lf 12819243179)) (node (lf 122609439694991) (lf 846758100450377748) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211023) (lf 1153025969217847332) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 17046741118) (lf 11879587985) (lf 11879587985)) (node (lf 6936804533563976614036) (lf 9298086849239174463532) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1022425978875985968) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 1153040265822011472) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269787) (lf 981886982274367546) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 102260219150394) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451407) (lf 1153018271025725452) (lf 69825364451407) (lf 69825364451407)) (lf 17249067249)) (node (node (lf 12282306727) (lf 1080987064931844192) (lf 12282306727) (lf 12282306727)) (node (lf 56630151012419) (lf 1026940568519524436) (lf 56630151012419) (lf 56630151012419)) (node (lf 1892455) (lf 6936804516513626652694) (lf 1892455) (lf 1892455)) (lf 3440941)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 98967589650476) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 9371972930014716657754) (lf 5436416069) (lf 5436416069)) (node (lf 1080990369708572840) (lf 7674584212968361459744) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 3288703017) (lf 15033172052) (lf 3288703017) (lf 3288703017)) (node (lf 132506252353743) (lf 140752723296278) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175177937) (lf 8191201142220318539824) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182836929063844724740) (lf 1135001673023848492) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 9371783757939645825076) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691760790363645214744) (lf 1022424880169648188) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2105589)) (node (node (lf 12684894349) (lf 131950321729612) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 8855446063959214129210) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7674674275065304383502) (lf 1843297) (lf 1843297)) (lf 3293449))) (node (node (node (lf 1155205) (lf 3342663) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 12080283700) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214667) (lf 1022408384273760268) (lf 5302214667) (lf 5302214667)) (node (lf 1958115) (lf 8191201133424225517600) (lf 1958115) (lf 1958115))) (node (node (lf 11610988683) (lf 8926167047) (lf 11610988683) (lf 11610988683)) (node (lf 3959840787) (lf 138553095848026) (lf 3959840787) (lf 3959840787)) (node (lf 14430134419) (lf 1022431475360464928) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 7674701319752812838968) (lf 2007251) (lf 2007251))) (node (node (lf 118209782145171) (lf 1035926879402246196) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 9371927873127721943092) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245001371) (lf 1022431477776384068) (lf 122610245001371) (lf 122610245001371)) (lf 2072827)) (node (node (lf 11476967587) (lf 119855827861588) (lf 11476967587) (lf 11476967587)) (node (lf 4094107697) (lf 139646433132620) (lf 4094107697) (lf 4094107697)) (node (lf 141302345490593) (lf 7010501419716539875348) (lf 141302345490593) (lf 141302345490593)) (lf 3277077))) (node (node (node (lf 598023) (lf 3391835) (lf 598023) (lf 598023)) (node (lf 130304812916909) (lf 138550679928886) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523106831) (lf 1022418280012775438) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693645) (lf 1153040262600785952) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473613) (lf 14362402902) (lf 3288473613) (lf 3288473613)) (node (lf 93089501971846011145191444) (lf 810742496564248620) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 52232775720983) (lf 846767996055027750) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 1153043563014766652) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 1035927978779656246) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 8265105215404137693238) (lf 105016045559987) (lf 105016045559987)) (node (lf 1567305452923551820) (lf 140754334449752) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 115457101795695841518534718)) (node (node (lf 6641602578041397330052) (lf 1135024762902249558) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 1144052852273938508) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 7674728321559367811092) (lf 1892579) (lf 1892579)) (lf 3277089))) (node (node (node (lf 1646725) (lf 3391851) (lf 1646725) (lf 1646725)) (node (lf 16040468647) (lf 14630469708) (lf 16040468647) (lf 16040468647)) (node (lf 8191291231262545068174) (lf 1022431474555158548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114734831) (lf 6936804525309719674918) (lf 17114734831) (lf 17114734831))) (node (node (lf 1204243) (lf 819749699107340332) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 1144008871808499756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 140749300326448) (lf 118211661586583) (lf 118211661586583)) (lf 2089207)) (node (node (lf 1270064576834265106) (lf 1135009369605242938) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 68723570860085) (lf 1080966172667117626) (lf 68723570860085) (lf 68723570860085)) (node (lf 12913288357932669026382) (lf 1153029266142167052) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 17249050849)) (node (node (lf 15503646887) (lf 1144037459715145824) (lf 15503646887) (lf 15503646887)) (node (lf 98531217821732469624815622) (lf 1135030259721961556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 7674701301061115166742) (lf 16040911047) (lf 16040911047)) (lf 3424565))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 1135032459483644004) (lf 3825541159) (lf 3825541159)) (node (lf 127007486173379) (lf 1144052852273938516) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892581) (lf 1153030366324899862) (lf 1892581) (lf 1892581))) (node (node (lf 1646745) (lf 3441009) (lf 1646745) (lf 1646745)) (node (lf 12819193999) (lf 16912449612) (lf 12819193999) (lf 12819193999)) (node (lf 1712209) (lf 1022408384944848918) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 7674701309857208188966) (lf 1958119) (lf 1958119))) (node (node (lf 10134659219) (lf 927836090164428844) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 9298140892434703007788) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 1022420481854636088) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783959)) (node (node (lf 14698111115) (lf 8926167116) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 8855364999165921312826) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202833862871) (lf 1153003977508569102) (lf 140202833862871) (lf 140202833862871)) (lf 3195139))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 1417387) (lf 117659287601196) (lf 1417387) (lf 1417387)) (node (lf 14564270279) (lf 9298194964217533874272) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 7674638256163890004000) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3473789) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 17046683732) (lf 16174686381) (lf 16174686381)) (node (lf 1008921229322158224) (lf 846761398985261082) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419117745) (lf 1153029268558086192) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147925139) (lf 837768495663366196) (lf 12147925139) (lf 12147925139)) (node (lf 100617327796375) (lf 1026919677798481972) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509721) (lf 972880880249536572) (lf 123709622509721) (lf 123709622509721)) (lf 16443449529)) (node (node (lf 103364831690892) (lf 113258758045774) (lf 103364831690892) (lf 103364831690892)) (node (lf 12819325111) (lf 9372026955618059157562) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 1153035863346249742) (lf 53332690018337) (lf 53332690018337)) (lf 3260685))) (node (node (node (lf 122887) (lf 3342673) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 138550545711156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504331) (lf 1022424876948422668) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 1153025968949411872) (lf 1859755) (lf 1859755))) (node (node (lf 1216014781417381894) (lf 12214902838) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 12550856883) (lf 139653010145376) (lf 12550856883) (lf 12550856883)) (node (lf 5704933445) (lf 1022408385884373028) (lf 5704933445) (lf 5704933445)) (node (lf 2023603) (lf 7674701321951836094524) (lf 2023603) (lf 2023603))) (node (node (lf 963870385950048390) (lf 1144013270459334708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639145) (lf 9298194940028278063156) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 1022431477910601798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14020088513050675347516)) (node (node (lf 8338730055520019054755) (lf 138546787287047) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969646010400) (lf 1135026961187029068) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1153045214564909264) (lf 1153018271562596372) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3227927))) (node (node (node (lf 335897) (lf 3244383) (lf 335897) (lf 335897)) (node (lf 130304812884109) (lf 117660227125306) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300559) (lf 1022439170734014478) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 7231952429390097743908) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 15301910628) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995733) (lf 837764094328520748) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110882003) (lf 1022431475763118118) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007269) (lf 1153035866970128452) (lf 2007269) (lf 2007269))) (node (node (lf 10805780629) (lf 1144014369836744758) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276699) (lf 9298167919530025418806) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034767) (lf 1153003977374351372) (lf 53332690034767) (lf 53332690034767)) (lf 9445881521099734106302)) (node (node (lf 1368103) (lf 1035947769988956250) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904068) (lf 9371954909019137376334) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13134604257418382426148) (lf 6789122477532624715798) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3309861)))) (node (node (node (node (lf 548875) (lf 3309881) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 1135033558861054054) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 9298167937122211463254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892553) (lf 7674638252865355120666) (lf 1892553) (lf 1892553))) (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 855780697633505422) (lf 119860592590926) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192781) (lf 1022420479572934678) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 6936804530807277813808) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 963864887317676076) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 9298194935630231552044) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 1022435875017654328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577650871)) (node (node (lf 10805797005) (lf 119855693643852) (lf 10805797005) (lf 10805797005)) (node (lf 12685107373) (lf 1144016568389894202) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612367) (lf 1153009475066789902) (lf 140202699612367) (lf 140202699612367)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 131952938975276) (lf 1400995) (lf 1400995)) (node (lf 1646789) (lf 138001326563388) (lf 1646789) (lf 1646789)) (node (lf 614443) (lf 7010591498306157215776) (lf 614443) (lf 614443))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030833297) (lf 131955757547606) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898621072) (lf 1022413883174158368) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974947) (lf 1153035865627951152) (lf 974947) (lf 974947))) (node (node (lf 10256632912558071889926) (lf 98961684070407) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925158) (lf 8043744285419708792884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272217) (lf 140752723607612) (lf 15101272217) (lf 15101272217)) (lf 1777849)) (node (node (lf 6509830161) (lf 1035941173053407310) (lf 6509830161) (lf 6509830161)) (node (lf 139650796044470) (lf 117653516222540) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510223393) (lf 5903633724897170210836) (lf 6510223393) (lf 6510223393)) (lf 3211535))) (node (node (node (lf 1171591) (lf 3178841) (lf 1171591) (lf 1171591)) (node (lf 103915460059301) (lf 113261912113206) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448837) (lf 1022439170599796748) (lf 5436448837) (lf 5436448837)) (node (lf 9224444023323630321834) (lf 1153029267484344352) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 927820697673220230) (lf 1089612) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824083) (lf 138553901154406) (lf 12550824083) (lf 12550824083)) (node (lf 5973385237) (lf 1022420480512458788) (lf 5973385237) (lf 5973385237)) (node (lf 1859795) (lf 7969876248729490063420) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 927841587856785462) (lf 3825410071) (lf 3825410071)) (node (lf 833265998702641304) (lf 9297996782744185028662) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6107603021) (lf 140754334302278) (lf 6107603021) (lf 6107603021)) (lf 1153060609606910140)) (node (node (lf 88255274378863047984037892) (lf 981902375437156438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 1080987063388209228) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397715736690848) (lf 7969822183543728963604) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3162395))) (node (node (node (lf 1187975) (lf 3391845) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 126456320278586) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609573945487) (lf 1022407285298987028) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484269) (lf 7674692301558441803812) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805715085) (lf 16107233392) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 1008900880974053420) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 846773493613166640) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547829) (lf 8191327255104513048646) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 927843786880041018) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 9372026953419035902006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701903) (lf 1153009474932572172) (lf 69825498701903) (lf 69825498701903)) (lf 17249067261)) (node (node (lf 88859811120682653817520134) (lf 1135026961925505114) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125357547602052) (lf 1135024762163740756) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547813) (lf 7674593214670058078230) (lf 16443547813) (lf 16443547813)) (lf 3326247)))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 1135039056419192944) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 9371954915616207143002) (lf 4899528773) (lf 4899528773)) (node (lf 1876137) (lf 1153025968546758682) (lf 1876137) (lf 1876137))) (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176731336846) (lf 139651802185806) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461298454544) (lf 1022431474689376278) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792527724592) (lf 1153022671488221232) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14161240211) (lf 1026915281966759980) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 837768491838160948) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 855787289937690684) (lf 53332287348809) (lf 53332287348809)) (lf 2023641)) (node (node (lf 12684845197) (lf 125353386082380) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 8855419042361449857082) (lf 16980091061) (lf 16980091061)) (node (lf 1144037465621479638) (lf 7674638246268285353998) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211529))) (node (node (node (lf 172037) (lf 3227975) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 102266661453876) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1022401787203895308) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 7010609512704666730528) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270329483268) (lf 1105925) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1022421579755667488) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 7010609525898806263864) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 1008905281637974068) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 8412697181293080428596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825607806998102042) (lf 140752723623998) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1040507)) (node (node (lf 123156108083344) (lf 1144027564110495822) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325425) (lf 126450682986572) (lf 4228325425) (lf 4228325425)) (node (lf 123710025179297) (lf 7674566191972782178324) (lf 123710025179297) (lf 123710025179297)) (lf 3178773))) (node (node (node (lf 139271) (lf 3293529) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 123157516910646) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 1022405085873045518) (lf 5167947789) (lf 5167947789)) (node (lf 7584194637) (lf 8191291205416773091360) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 1089620) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 139654889193596) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974708232082422267924) (lf 140752723410980) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 1153035866433257532) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 1008906381015384118) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665754) (lf 1144014369366573110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402709) (lf 140754334384208) (lf 8389402709) (lf 8389402709)) (lf 14093884496544902529086)) (node (node (lf 99517413531813) (lf 1080981567239487574) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 1144039658134208588) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 7969840197942238478356) (lf 811075) (lf 811075)) (lf 3178785))) (node (node (node (lf 1187973) (lf 3424615) (lf 1187973) (lf 1187973)) (node (lf 11879669903) (lf 13825065036) (lf 11879669903) (lf 11879669903)) (node (lf 122609439662223) (lf 1022420479438716948) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735143) (lf 1153029267752779812) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027071633) (lf 17046757502) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759972) (lf 981879282807242796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1022431476434206768) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 1153043564356943952) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 1026922978548154426) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124077) (lf 981886979388571706) (lf 4094124077) (lf 4094124077)) (node (lf 69825364418639) (lf 1153022669072302092) (lf 69825364418639) (lf 69825364418639)) (lf 17249067233)) (node (node (lf 12282290339) (lf 1135030260326170720) (lf 12282290339) (lf 12282290339)) (node (lf 56630687948871) (lf 1135026961187029076) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400242012121219142) (lf 7674674279463350894614) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 1450153) (lf 102266124582956) (lf 1450153) (lf 1450153)) (node (lf 5973286981) (lf 9371981937213971415130) (lf 5973286981) (lf 5973286981)) (node (lf 909421) (lf 1153011675298037792) (lf 909421) (lf 909421))) (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 62125695672361) (lf 15301640276) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573265) (lf 140754333909014) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057660081) (lf 1153024870511509552) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981044251920580612) (lf 1135001673158066220) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135802102669479) (lf 927840484519936052) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438467608) (lf 891816086956720188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17248985305)) (node (node (lf 12684796045) (lf 131950455947340) (lf 12684796045) (lf 12684796045)) (node (lf 4228341815) (lf 9298167921729048674362) (lf 4228341815) (lf 4228341815)) (node (lf 6510338137) (lf 1153022669206519822) (lf 6510338137) (lf 6510338137)) (lf 3326217))) (node (node (node (lf 1220741) (lf 3178833) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 117659824472116) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893198019) (lf 1022413881831981068) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 1153024869437767712) (lf 2056431) (lf 2056431))) (node (node (lf 11611021453) (lf 11543814188) (lf 11611021453) (lf 11611021453)) (node (lf 12282405043) (lf 139652607492186) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1022435873407041568) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 1153025970560024632) (lf 2007219) (lf 2007219))) (node (node (lf 819738705199775878) (lf 1080962875541815348) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655849) (lf 8412724202890844700724) (lf 3825655849) (lf 3825655849)) (node (lf 1126021967331868874) (lf 1022435875822960708) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2089211)) (node (node (lf 12013838499) (lf 123154362794068) (lf 12013838499) (lf 12013838499)) (node (lf 4094107681) (lf 1008923970718318668) (lf 4094107681) (lf 4094107681)) (node (lf 141302345441489) (lf 7231862348601457147924) (lf 141302345441489) (lf 141302345441489)) (lf 3293461))) (node (node (node (lf 204805) (lf 3490139) (lf 204805) (lf 204805)) (node (lf 130304007577741) (lf 139650191573046) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784527) (lf 846754801915494414) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693613) (lf 1153043561135718432) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957261) (lf 14630821978) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 8043591158634331406380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1022420480646676518) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 1153029269497610302) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 1035927978913873974) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 8486466144289054965814) (lf 105016045559979) (lf 105016045559979)) (node (lf 1567320846489043028) (lf 140752723886174) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 141304358953151)) (node (node (lf 8412490009117514285188) (lf 1144031962157006934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042086981) (lf 1144027563506171982) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859779) (lf 1153029266679037972) (lf 1859779) (lf 1859779)) (lf 3326241))) (node (node (node (lf 1253521) (lf 3457387) (lf 1253521) (lf 1253521)) (node (lf 12819243151) (lf 15033172044) (lf 12819243151) (lf 12819243151)) (node (lf 8781587041621250719886) (lf 1022435872601735188) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 7674674288259443916838) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 837764097616855084) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 9298122878036193493036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 140752723509296) (lf 135804653068487) (lf 135804653068487)) (lf 2023655)) (node (node (lf 1270064576834265098) (lf 1135009369739460666) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 68723570860077) (lf 1135009369000869946) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 1153035863212032012) (lf 123710025195735) (lf 123710025195735)) (lf 141304224686305)) (node (node (lf 8486322021408760414342) (lf 1035953267547095140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768226848774) (lf 1144037459110920276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781927) (lf 1153025968278323222) (lf 16577781927) (lf 16577781927)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p31978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22cc457888b114621e44098fb117122bd45ac822506ee3dca5f2c5630ada15dc2e78be4973f186c30586c10d721cc461186a50ba61d0439986cb0c9218fc1558fe701163cfc1ce827f00a22844286847f0cee1bc45cf8fdf13b9308e39f8a1b0e862ea42f182ab054e022c588834d06ee0e6c0f28b4d17c3072c66844e38dee138c42685f696cf1cfc5b38c070e7e1d04611854f17b92d9e352860b0c362fd42f185d30c321d04324863f0d1e2d9c2ce852f0a4a2e7c5f08c270de61ccc324863f0e86013c02a897f14220e8423f86771fbf1d747ef89b4984f022c06880f101d60fc46ab8c5318d6351401a8455011e107424c80b1181f21045f1c89d0f452f864ee8fe0973f158c5cf85730aea27745f0808b01d612025cfc56313de3024045857701d612045f14b678d4a186c30c87410c9218fc5b38c1513de3fe42b1856f0ada2f8c60484810a5603ac0454b678e5e182c30d8bf50ba6186439986cd0d821d0c8008b9f184e19dc37890070a5605946078bfd0ae612dc36f83a10eba22cc458888b113221e444985f90d6a079c15c833316cd401e4fc8fe0a00315a47ff8ff98c322fd42f18d610c36401439786a50c161d0439f86cd0e861ae480385932002103c0188fe102d60a9c0ef82fb073634547fc8d30a00f14ac7f0500582de400e07a808aa0031d0439f86490c7e11ec23f80eb011614ac2cb4fff8a9227227fec37706ea247c0ed89429ff703dc0454ff9877e33127fbc5af1aad3fd63f187969fe70a9c1cd4bf58c262b2c3a08bf50aa2156c5e14ff180860fc23cdc79b023e22043de4fef8a423dae0368f6b10a92fd63a08bf50aa62ed27f5cfeb0f313fb64298feb912e210a7f4c2af01153f9e325863f1e92022c7f2c04f053128265048a0b01153f8e076808a9fc30aac0454f079e0e0f127efc8b31f8e3ec27eec17101153f6e112837f06b13f661538fd78d020a527eac4b907ae102a7e9c337065e043c0b181409fa33ecc2a2864f098212fc116822900653c361c78f0c9f1f1cfc3458f8e9f9f1cfc38286830ecd3f3607a81b6909722644254fcb81f2022a7e4c82510353f1e44588789ee71cec1d28f729f8b22ac40887578e6e1d5c35883549f8712ac44f4fc18d260a6c1484fbf8e760e7c7b94fbd81f212bc04482b09f770fdc6a64f758baa3dd27dcc6f10cee1d527dbc1fd05253ed607580ce9f67191436785449f630fdc2fb4f8d885e022a167c743046a0dbc78182cd059e3e32780c7d70f9f226c3e742379ed601b211ac7430c9a08d411b8f009017225c405480f90d2203a3c9c7930fe121fe33987548c6321fc3184faf8cfa1d927ccc66908823e627d6c68105213eae3a686bd0a7d3ea6383876491431cd437987588f1b1e344504fa789161a527d2c793113e1d1a7d1c2310c9d216e456885a8eb71cdc3ad4fa188123bf27cfc67b0eb53c8e3a18f229f3b1bd43ac4f9b821e051a272c51509c9143e38783368a13143c36285089f3319fc3274f97888610fc0194f959eee3e4e39b86f10cee1d5a2fdc5d50bf53e462ee868508121c2c3024f8f87561d9a43dc3ad0ecd217e3c9887b0c611e3e3c7885e90bb228c42e4f8d888e11140194f8b81520f6408b80329f130a843494f8790ee22c27c2c5df0bc200ca7c1c6f30aee1d527c0c8a1114622127bfcf0511053df63398f7b8e6e1d5a7bcc2a10d293dde7b788aa90ef226443b487d90fa18c27bac3f70bf5213643c888b10993dce15c83549ee312cc27147558e6e1d527b7c8ad113d3db6083812a9ed722043cd4f6985961b5408983309ecf0f3c2064f658082083c0dd81e085ff0c641a742f585ea1afc17f4f638f723d8644e87d882ff12e42a0417d82fe002c0be410b821a042c36a4f5f85820da27aec13f0e1e05027adc2bf06613bf63868efc89df139c27786d49eb3045c29d84c29eaf00fc0b4808a9e8718042148f429eab06ec0ef81dd0dde0be27a9c1bb03bd3d4637482f887d7176c2ef83ea9c93392420c84171c953926728841d1c9111ce23983d508153d3e3a1822b0c9d3d061138f409e9b003c00084d307c13d2e01e826501813d0e0298f429e93014c109808a9e8f1a2c1d74f458a7a193a7a1c1ff0062103a7a0c68705253cfe02a842901153cf612d82b09e7706640ce82fc8fc722743f14f37841e3cda79cc16d036d3cde02981bb03fd3cd60078005000201b41fc87951067226c4194f338e7a19ac375874a9e6310cc0454f2f913e1e4c408888f06aa18b435a46218c42189435a83551e5b224c44c88149e3b1d042c08f1c9e5701fc2984f298d1a1212255c8ad10211296252808309553bfe77f85469e23174c370865f1e213c9e16082fc9e4b1cf433783990dca1d2a791c36b06da1afc31d87509e431f1c44b87b090471c3c36a47918f22208a0ebc1d701153c7e3a084b90b163c76220853e9e371d0425c858b0882151a78cc6dd0cc20e1c3a34f138e6e3c62787c7371e261e4c44f8f0f10261e344578f198eb21d6c355861f0e8d3c3e1ab86ad1e1d3c5e4578f159146204a789c737102222ac1ab86b10eb13c460e585e89e1f0d6431287469e1b08ac1b64f0b8c6222bc43ec8a310f93c261e784230dce0fb2783c81f1e0b22b44554f038a8a1b4c1b74f018a8a3bfe25f84c100653bf62ee868703fa181277dc7090ed93be603f80850561) (ReplayFast.packedGroup 6 0x58c3984f958a561432796c52b0a11353e1a3808a9a7301cc01181e09907014402983369037206c4128c8290231cd469c47938f26204249dc5d310da179a493c6d90cb61d1e39a8746917f1bf439948ab9e5a271447886131f2a336445f88ab12ee24e448b82250742214c4ad8f731036209445a8f931233182c4ff48ab91e222fc4e28f9519b21cd4309865b0db21d1c44f88ad1156214c48c892587460e844a4491999b21cd432d86d90e8e227c4568811198a182c66c8d4f12322ecc4bc48ab915623c445f89c51f2a3364796892707360e8449d8ecc917f184c47388f1138a3e541f886131e5a24944298cd90e6a196c36c8747113e22b440888c7117e2ecc4654cd9870a0de447f49258d021cd449c892711f2251432d86d906f21bf443d892519b22eca7cacd5d1e5a230a49dc39d1f26182c49d4f6f8dfa3e3a3ffc7ff0fef222c3fb4f619ce6376416c8eba9e5b271430988e7007e010402188bf039639dc6e184d311ad3c9e2db81b69ac300fc0208c77199e0b646834d5d8716355e01f80410dd23c9a6a7c95b0db2256c4ae865b1989092e125864e9a8b19fc24e86a89a731d1c7b78fc49a2b15cc3aa4ceb807e00f40d54cd99f4a2042668c8a90f220f12662c7351f2a1d1a5fec4d117f9224e27486d4898b1b7c32f85d30e762ecc15c8811102a22b444c886d1126179435a84cb098a31fa629c1cb18a5327e16886d490a71ba44294c83916a3e4a629c65f0ba61b841c082b50676179c5fac2df10e721cc44587fe976708941bb8fbe938b00f402082a7044e09b23fac87111321fd24ddc2b506760c2a4c7c6430d51261e79686b492bf16142e74853807e010415f834505f5204e5d9806c8fbf09dc13f83708f5b01b45d980b68e6719f43b346cd8956207a1f8c3f10e821ccc36689ed0a9e2712366c7410ab61b323ccc88b10e51cce4d0898f0aa21b364c385531375031e02380c68d97225c3cc806c8d83211c0d8881d0fbd164e24b84e39fd601b21f8c5930d721b0430c861b0c7e0fc43548bf51026138c325860b0e661b343478cc50d961cbc3d6808b02d6257c68a863f0d520a9c4294bd180da3fd40e6495f8db2196c2e982fb05f207241b985e70e8e254643888991149214e3a1839b10a51eb668a81591aae038c07880eb18a631ac0478047018a1eb444d87d71fee06c2429c3bf1a611b2e6ab86b90d82192c66280e30e623574210815b0b62125c421883f112e226c42987ad0a42147c26c86cb081e0f3c2668d448d97353c02684df193e058c04580f101d6314c635808f0189164e35c86c10c32186c31f83f10d522fd440984e30c96182c34784591aae331407185930e623574210815b0b621b2c20889511a9e03ac026808b1eae058c641895f193d1b2e6ab8d5d0842116436586c109b2147c4298897108612645e889510a1a03ac613c16301152f467b3844f1a89164e6ab85930a56022c0758c6b12a2117c2768d608b27355c22c87410e7e10444a88d4f01d6116c0458d610a5e164a57fcb330a3d192e802864b0e61257e07f84df0a3e04c44aac84f0f87226c3e1494f8a5e022a325c16d2005138e31f860b0ba61924027805508fe138c397864b12a2253a448c8a311221ad24a8cd571a9e1174635494f8d96014402a86c10a1a26a46ae84df1a9d192e0288c9e89c71924027863f00aa11fc02980510e821cfc36686c10d721cc419984e3193e192c1838d148c97014c67544e38a2625a44aa895f129e19dc2ba864b0a4a254425b83f709c5192e2a6895887e32fd430c83f10d821ae45e887310d4a182c30d85e31a063574325808b1eae05241a6816d02c60d246418cc5193e00dc07f80e100922bfc0ff8f65006233641f682091a8a107c268879b8f3601b260ac1b1161f2c3c3e34bfd97e6047c5fbc8510f7322743dc43f18c322fd45e880f301ee128c1f84bf3883e14821f8c5e31aba33141f88c5297672f8c3cb43f187e2351426684570b5a2eca5e8c6a50e5e2fcc07b8d1517a2340a5c8c54d17212fce39786a50c363454681864b011605bc5e8c3c319892f1e5f9855b17812e462a985511765192e31f804f0c962e4257ac0ff0261204e30d86190d82192c31f86b910261aa457a8731173e2f843a08bbb978e2eec5e8854f17f92eee2a4854b17752f1e60a8bc70aaa2fda611c165027d1e8e7b087a297cb103c2424be18a5e2e96251808a973f013c5c8c05305252bd631f88130d52186c30c864b17220e745cf8af50692022c076829495eb1cfc3a18af517520e7c5b84b9f873a1cfc36686c10e8601440298a1b12fe0cdc1d28964900b22644024b919026186c30c8ba517220d245cf4ba58c7e204c35480ed0c9634e45cf831705252e7e69c873f0e860eba5c8c64b0c7e022c7a4804f05252e263708b679132224c35a4b59912e214a5a7c7d7168f226c3d64b3390a62c3e44b87da95ff1cfc325863f0e8621e61d782909027182c30d8bf50c321b0435c86a516ce1cc46118b9f069a05b40b18349054e1d0c57a85e303ca204c43c4af587420e8c5a748139a7209fc40948798e860e6c5878ba510f22d1a409c5d30e661b2c36086490c7e1d0c57f8b3310262bd257fc6f10cee143457f850a96671bc433b848108fe2bfe2b183f30eba3e1c2fb4af58e860e6c5c88b3315fe21e61ba8be090271bc433b8be50eba)) (q (ReplayFast.packedGroup 6 0xdc2850c2372141428e4aa851ca143215428e508d8e06423284fc10f0281427619d82b50619426e1a29092a13308ac1c78368970f2e1c2448b7ca11b1ba4846509783961b842f350958d621d72849c2bf1ea14246376874a90f71c24345887aa11f1b94398508d868a1cc2845c2bf068a0bda844c22704dd421e1138294a10b089c327508381b602da840c1cb05bd41fe34583ab0ed917a61ef85e8a0bf0e2c160905ea0fb1c2c36a50578d0a415a83dc09b006541e637f8604a0ef057c09f44e58966139283ac2b906ad41ce0b281449003200435a507180fe12ba819c38f2065098e131864ea0df058409f506d8f721e52835c1db20d319b42f942cf83120b3a833c66f20cb0e643a8506386ee08941ac506186c20eba82fc23106dd138e2718494a0bb0e44791505b84563d7a82cc16d0115415e204847aa0ab0f4c1f450538e0a1a0c3b250518cc20e143a3504f9e2e1d62826cf770e8d412e0df81dca0930f3c20550478e8e3f0c1ab5045836a1742729ce591ca611746c75043821e3d72820c6e9069d40fe1f0883100d940f633586eb0e9140ee1c883aea0731b9421a8730a06f043c0b1813ea06b088430e503384560dba818cef9205f08741a7502d8f2e1fb40f5502b852a0a5c11781fea05308c41b44f558cba3d52813c7870f5d409609987c30f11408e1c8874ca043028c7da501f8146033a80ec6390e91406e34590038dfa1d927fec68b1f511dae345876a9ff31a247d44fdb843e022a7e9c6890b121d927e8c21703c93ec610f861c9f57043c09f4f9d81d2022a7cac57f1eb312e429f4f5587be179279ec6fd1e071a243b2447d8c8211f277fc3cf081d24ee370893a97cb10fc7ca4593809a164a3d6c0350f592f863a08fd095eb0a947fc48ad803e2f92451c4a117c122766418fd291371d0477f462380823d52310c6230c41226637b8fb0912f1d047d5489586f23ff2447c7431e05222e2ea900290f71cfc43d47df8e861f7a444c04915e9220639d8fda85ff058c17f48758e6e3e72438c4e71eb121be0788f3c86b31cec1ac45e58ba6179208ec037023917de2ea85f6839f00e40e741d1807207420e6c03903990f8e01d83e287c300ec1f043e580760f92059c035016502d601a80b4815f00d405740b1806a02c205bc035016d04ce0248132826301240984135809204d2097c049025d048601b81208187011c06140c5808e03120f6c04b03d907be02581ee83d7012c0f541f1809607c2091c03702450f9e01d83e6823f00dc08f43fb809a0fea1fec04d07f90fe602683f88803013420043ff809a0ffa3acc7370eb11fce45187f290d7228c437479d915a1e72422c8ad10e900564408014905b220441647e591021f923d3c8810f4d1ece44087b2907322044224837910220e2415c89710551f1e44b87c68f77225c3dd4825912e20da400c82510011fe641287f88c63222c3184869911622223fec8990ff9212644c884890cb2264438481d903a21aa431c81d10c520c640e883090b3207442c4847903a211a41ec81d10791fb643487ec8fcf21a43f34787913a1e1a430c89d10c120a644e88288fa322743e8478591361e123f4c89b10c91e7e44d87e88d6b225435a479d911e1ad2036c79f00d91e5e3ce806c8f2b1e5c03647898f2a01b200ac78900291e2e3c580148f0f1e1c00a5019916a1d7280bc6710bf317542fc4f9f8e6e3e7a1aac73b06a90d5e39d835686b71cec1ad475d8e6e1d7229bc7390a6d179e2e985e68bd3174c2f44ff780aa3fda231c05508c53fd60278ff49847014461148bf8e7e22fa399c73f0e653ed60278fb487e31cf41f84fd580aa3f52786c7431e193f661138fd89f5f1cfc7d74fa98e7e3ea27aec0511eb93db601f8f6c9ecf01547b34f9b80a23e6a7c1c67b1f0505fe3a0817e9ebf1d0c7af447380aa11ca7a9c20f1ea53d0e10a8f429e9703cc7a541ff80a607fa207c055081d104e02a8412881b0154206440b80aa102a208c05508211da639f87688ecf1cfc3b3476b8e7e1daa3b2c73f0ec91db639f876c9df71cfc77d41df8082077a2a1c7410a8515063a0854086e31d0c1b845478e82151a29fc7410a7d15163a085448e9b1cf43a641c78bc2071a1edc5df07b518162ee8604828301440a0414380a2050a0a3c051028d05160288144819f013c06740c1807a0302095c03f025504fe028813e83bb01040ee41e5808207920f0c04103c1078e02081e287d3010c1f443ef80860fba1f6c04307d90da63a1836886d71d0c1b5436d8e860db21b7c74306dd3c6639a8f188be7176c2f947518e7a1d423a7c73d0e9d1d2e39e874a8e931cf43a45001809e400269cc0411a71271633489c49f671d047d943eb80860faa784c0431e1135c611f823b1ae11e163c28014a02b16dc29845938832164a052c0a50c9d404e20785df07ae1b52808ce3f1dae16c476d500f8c8e403a5fec15700762ff2807c64501563e12806ce3f1d760f0c74f500b88ca129c2c18448a01300bc0138448a00f06ac0d2809d0181400e33b85f8a00303b42338ff49ff3089c07680f305263cdc136446388c63fde1ea840c9feb02940674feb8cbe072c1214fe7958a15a455e4fdf9fbe3f8602a85089a9f0d246a74be58056110c5f24fdf8e02142428583d708193e561ea84451f2a166a7e2c5d1129f14b44a74fa582ca) (ReplayFast.packedGroup 6 0x31e262cc04b008e31628e3c427238d47a63e48130a3cf1a9481a51e582022ff28f1c631102e0d6a8f0c15109ba477e09889550a35477605787a38f4606c28d9c5db0bc246ca8edcd0d1a16114c62051d9829a04c28ebc82d0f91475602680491929474e36186cf0bba177c286850b08d210328e1d1d3238632fa8e9c5af0b5a35428e8c5db0bc2086c0f051cf9a8613446ad51cd88de43b28e5c2af0d5147262ed85dd206a3ec46ac51c78bba177c276840ea38b356c6aa85b11985470e2d58cbca35b00fc8d651c1885646e28dfc8af1e2a0d5a8dec5db0bba46ee03a80730c3946e607984aea36f03cc25351b58aee2a428d9c21903c135666618d13078633fa64dcd4b1ab2137c64d51b184420d3a8d6c109013a3e128d5c5db0bba467604380850c39428e21986a501f212b27b5c6eb0ea1271e0c3818300651b361cf8bb30d9a0f22497c34f0602428c099405d809201746c346039ed6146a090c6330c760a5202ec6030dd2180c02e87231b5501767b68d810096365402e831d1b3e180c49784d10242368a497c04b1b2a24bc16c8d91117b1b9c7b241218c0601347848da480bb180c0268da500ba3c246d1405da36236048d6804d1b4a467427a8dab0a0236b426c86030096365426888bd00ba24bc09091ab0bc63d946c882d90e4a367a090c0510b4e16946c78da702c203dc0458f49041e367c16c8d9080bb134426c8009000e016402e82d30dda04844e387bd0f8220b442c83e10ab2146a8d8c6030dd23db28d7c3cf07d946b602684291b4946ae004805900ba146c1f291a9905a21528cec04b1b2a01347a18da48c07012c6ca804d1b4a31ac634919d02ca13d421391a9028600bc8a58603081d46a6028832b064e180480951a3888212028ced19d1b1e012c6ca804d1b4a468c300804b1b2a01346d28c6b18d241bc017802d022207fc8d38089081d468e8ce8d8f02c2012c6ca804d1b4a31ac634832906560c9c18e8f69234e05028cec04d1b4a31ac63491a3233a469e27e85050da9468e0258d95234601346d283270386469630081fea347084410991a19b360f0c6cf519f8fb21ee408e519d809636540268da51e860cac18e8730a337084c0ff510f9eba443c09f4f6d82be3db28ccc1bb03b91a7e10d85f28d371a7c34d864ea32f1bd47bd51958f661f52848c667071a42428c9c703066146468268754a31f072c40048998baa22628c6c1610281462e8288f811f1146261508cfea30f389c72083b71c61461645388690d21460e25c8506a303102438585069a2b1bcc68a517f9f9222d47bd517d8afe05fa8bdc44108f545e61d18f7aa2ef19c47c451759ef618ac1aa42438542090a8b9c2c706d13e2632c8f88a2e319f47d44801a1be0ad4400516fa0aa0fa41e78506a2db160c3b2516b843607928b4c42f1fe1459e36683c4a2cb0afc36a5163844a0d528b0c29b0d25457e0ed866d04d521ae4358884a2bb05bc8adc0f7036d08b6162812705f1074e139826f03a608b401951598e060d147ad51578dba0df43a351559efe1d52585c16b0a612c1e8a881650282308c2758325229d2bde5858b0715ee153457d4b078a92155c58348ab8c3622ac0454b0b95f22c042a88b0aa2a7129425780ed090945460888113229f1c8c38b86d4a29b0b640e6514b8226044436a47b5907a1ed28a4c6870521451e0b284f50281451607f8120a0f341e430e46c181c61b042495143882e0f3408f912907c145063ed81b0a27f1f0c097513d806a037c3c4513b8bd60fb289cc433095e44de34e86990c9d44d6177812a890720f43e6447d88fa120a88cd1190fc144ce1f088310f5544c607c84aea25f02240428530a25b44a408f512b88521042894c8310f81449e3d08b470185449632a86dd07061d1a891c2bf21b9448631c864d04d5447e337911d8dda1d4219ac20b007201240a78236865b0cd4363832ca23700941f451198f3e07b286ac0e721a9445e08a86d4a22b03fc08f5113837e07822f7c5ef03c1444619083150da9443e19386d48f531f9c3d4510da152047a885c5f107d94426080811ea20f11a4280840aa1f70b6487d51058f8a440e3dc811ea203002c05850ff81fe43f608f87b70f86222287dc06900d607443df8122a1f3074487bc1ef0f3e1f823dfc7e70f7d43d618381b903dd3bfe1e78eff0c0e0fb2878c08f21e11ebe5f187aea1e704748588130a1e3031487887ae8fa704140bd81310f8e1f4a878cbe3016143be0bd87cf0f4143b604d80e7019d1d5e78284ab0ead43ae36886c3066543a639d90e70c62205c4598756a1cf1abc35990e59ef6438e78b8354a1c3085c0f050df856a0cec16f50dd8e060cba86dc0f51e7143660a690c9020a1ec43e381309f1b010c7c650d78be23fc286ac09b0181434e25c850aa1a3130c36a495192a21792867c6b106a94336082812ea197035c06a8e26a193025c0624d8b81c603646c54dbf806e00ec01c8dbea18f133c08f50c586320512861c6610db61d1a860c81d0f9942fe08c80329dff108c77f50bd8372073285dc25703bd2b661c2837907062b6285cc743058e208a1b6c22b06d9429616390a49f3b3e7414a50b782c2051285ac68503f61812859c11d21631ee43e250af8ffa0b82856c3ab04623e3c3638370a15719742f450a98f4e1ef2853c2b706ea0d5a852c3a70462))) (q (q (ReplayFast.packedGroup 6 0x4c328cbc673232d4bc60aa92f0a5db10ac9764ffb80a23fea91dc1552475492606c9248a4970364925523d82a248f2059c0d9016547e610191f8a603054c08f50f181a643c28a6c20b22993bfe2178efea5e7059498052cd84364bca2f5c4330bd544ee219913a88d710a4235525b871a4b322f7c21b0bdd49360af9268a41316cc92651a5842a46928d7c5c124b542f610190bca26b18d4904512382d244d2883c3452245226633c8898a197109488350b58e1a42d285dc2172175431606c90ca9b1703946c5506b82c64312445c6f1111522260a5888890e30f4c438486f843a21ba02ec04700b9412621191ae87d710b41f546ef8dde41aa31bc4232091118e212846287e318dc1f84f6788463d9a7a9c0411ea545fe1d2917f1ee54c3611283a506a93c2e2ea8f0b1f254b9688b80a903150b1616292e4a61741348cb4bf782ae2fda984c2a721113ebe37e8faea1cb12ac1aa461f8c3e189487253078e1a18127eec21d1fb94c161f6802b01814c0e10b81dca60313dc0a148039122200c18552db8b564b6a97fc42101ca1e2297ec68d21d9073e0dc81cea5f70fe400780c4a5f303b4237901ea5ef149428452f58d1a11fa86bc42f21ad4bce2f881e0a18f04040ab90c6801300ec41586cb00120f82001c6430c9a1212000c001000605ea978c2d902454bbe2699222a5db010c079808b004a0fb22f5c5eb1fe14bae3808510a5d303cc0604f31843e3cc2973c0a9014e193a2fec0f7095d11ae2fe846b08194b961618032a5c700c40ef52e1879e486a96fc46f25bb03b42534ffb82c23fea96dc41d099a113c8d4d1a907c13ebe3ba8faea5b340cc7a792d7830a06047c252d5854241447c08694a5a71af43628730a5a3177c2ee86cf0d86141c94ac425081915c65598a970ae22afa14bd0c9020a4a52147c2970c860a3a967c6e50e993dae3358f6aa59b3d7c37692cb8c761d4283ac8af1e2a41d2784c5430a8a12e42cc42cd9f0a3c241e786d5059a00ca814c2c720514b26074901e9ddf12e42c6853e9b5336a4779845d1ddd47f607f91fca58f10741e6845b24d544560a59114a58b3d7491786d4a58714040a052c182c60c6409f52bfa51611f295ec3e925160f4423d52bb97c64a0288bc117222d4ae622a92b7811e034c058425184a2193a95ac3cd24fd4ace22d927ea563168429a8578a55f06e40f552ad8076107411b50d9812e03540a690d90fa6159c93d52ab88b24322954c42701154a9e1fd845921d9492604b9248a54b1c6c393810aa5471e8c05852a1884a11b4205529f88ee43b294ec23725371f740d8427381da09ca233c46721d91c4e38f871322954056213816f09da405294cc42d07d1204e04880df10264a1a139c46d019d09a6134863b04e54a5e24183fca52b3c84097447182de11c2881c51d220621428d4d1a90a35467e8cf81b0a52710bc1f452918852103a947c021003210ac7fd48bd8dd222f2061c08f01854a3601783cb028213641fc528b879e108c1f45289885a14c2943c0df08a602c2942c0df250711540585281812202c2936c15324d949fe20c83f8a4fb14d455a527b829a305409852798442022a93bc16f01d206da8fec14b220a47f2109c213069d49d631c8484a4e7023c06980c4a4e3452c0a048bf8eea22fa937c427081549b607f9222a4d713841fc5269820e050218dc31b06221b52933c21b1e7d49965f1882924c923de47b88f50115499622b83e1001e02c2931c0190042022a930c017003e022a92fc41908b6124a92ec4570161496e218925981ee129a92bc3d107d949561138ef885e304ac17282f10da9494e0a99108a4a3027c050864ea49f13c4921524d886205942788530a497117c062510b885e442a8ccc20f2331492622e80c4a48f020404480c100560fa23cdc0370f35491601b815708421e6a059c08f08a602ca8e5c6692395490e0b2909e88e300f4077808a88cf119c238864ea4831f4c0bd80610faa1e9c058511f8d121db27fcc68d08f52f1e1d082250ead2eee2c88ff897631bd41d1833b1e0e3dea1cac395223d2e461e983ee85070a0c5dd8bc70aae15645d8428397222eea13bc2770506193a91fc1012287134c8a1523d89be04c23d4c0f30142030205ac0b50f5242f291dc10105b2047291cc5ad099e2cce0d88b330a3548de0b284f1028148d60a68105182a04ba919c1012463055c2678bf7823e2fdc28d522f89f6044c0a0522d88ea3fd2915c10f184548a623b840a9e57020c7955227840606e40e8522588ee407a87fc14b21fd488e0d88f63023d4886211847720913cc607c8f30a43f10cc254521d8076107c11b521b88560fa290cc097018533c690b8cf10786341a90bc3bf078233b290ac0a31f09484e06a90d8a413191c9045211868a46ca907c05100a643aa906d20d14ea0e7c52f520d87420e8c5254c73946e0e845244c6f98de332c68382db18e5482e06a8c64a0cb19bc35d9064a41309c4870826ea40f31b40ab8cbea40b09fc807520388a6037c05b520185ae055408e51ff829647f607f812ea3f709fc63151f985b642f28fbc15b02a631fa8fac041007a09c28f9c091015d43862ed85e121c131de1838b1298df47cc63b82d518dd47ce16b82d9199d47c601d803919a52f460dc8bd0a3db47b43ca51ef81b6038c62551ed8f72048a8f5c0370076) (ReplayFast.packedGroup 6 0x421639e9084a81f1274a0754198b0a171a40ccf2124311e3e1138681054e0a423aecfc9116a20643c784b70ae61d74314c6290a6d505e3468290a82b19341495119837244640e854138812144280ec5410a861af480e54118cf615dc3ae540f8b0217329e0c2b9074a4f02263c4c9098e377a12cc2270525092612482590c9d503610d8ba4a81704249a654098ce6501e33d8a92a80b057c0a1504d8c3e4132842c68d210941f62ee907ca7f34fe43a453fd80424ff2748c58f08823a447815403825602140f054018d7a4ffe31c8544a61719cc98553fd80e204aa9fdc21d1ead42be85788a4a0fb12e483e53f98d7a14fa9fbc22522fd40ae147821520554fd60b18142a7e74fbc78d53f188824c5a791c3911e454fbe3858409230248ac28853ed8ce634529f5cf5306654fa63fa8feaa17312e485c511d872e44729f3c64d05294f96255886ca7c71bb41cb874aa7c33c5498853df8ece1da43448594a7bb19a41365327a64a4c9c29f53db83ee3ed29ecc66904dd17ee33b85faa7af15cc55553d586fe430a9e9c1a5035602740c553d181d2033a9e7c6bb0bb63d4c17b4b2b96562c929e6c0d724314dce1649372a79703540d84f0f87423c3a777ceef0c823ea25a0c64d088a111c8fa803296572d042458b2aa79343042bc53c7978e1fc23b8c6670ee21d229e2cfc31101372e021803f1b954d6e215847a8d673c54359887c9e470624791935b0ec21d3435e86bf03120dbc326854485fb010401f82fca23f163c88f53c389564c42785c6771e154ef639b93bca783187c98c4f798cb23de29bdcfb326f615128dad1b515554efe3398655209945d640a9174a77b188c35a8b671f9245d645891748c4718b431153bb844e0e6a063cb47018d4ee65638ab50aea2a427d1c6811f454ede76d8ed109a2376298bc681262d4ed639f868b1f453c0e2c78f02a767062411a4fa98b1a3ea21b2c3650c9d4ec62598620a6f712fc260937b0c9d4ebe2158ff0a6ff03fc0a5937e9ebf0e347af53ad872240a29d5c16f036d0d0e15f812906860be2842c66f20ca42129d4c42d1fe14e9e00a8130a74b010c02085f29ebf0eac7af5087844e421c7da90ed037609b29d1c18920bd4e8609e84bd02313cbe3dd88428c430de439a839f05721bec3108f2f0e8d4e7e32286d4a6d30b1436a52698dd20afc1a2915905f604a4934531589664da2239d31508e64c92359c62d0d660d529cec4410a854e6e2a78a88a7331e143d05397957e154c5445395a1be0f140e4829b04d9434e292870121a54e4e01e803f03454cde3bb933715114e46373869ea71f154455f53378ab64cda84cc2c7074e42629c6cfc320a14e2e02980550c094e26326826c981f303c2495387871e0b3a9c2c1bb06654e0e0c4917ca7032d3c0d852a38122036c951537fa16604ba8cfc10102a6467a7b1cf6303610f8e421882b07c54da62ea93688f171fb43c54fd585923f529bec4410b02150a9bdc233045e00ca9bcc73b05722ecc37d8986a1171ba48454015802a1f229bbc4490c9d4dd625c86d4a30715fc8c15373859600ca9b8c67526d54dbe34684410c9d4db638681fd06654dae2458690a2cf0ddc8b39310a6d31bdc5b34dcf821204aa6e5cdcf1b954d6611393588d9b0a8436653598bb619b4377935926c54d9e97291170c9e08cc0c5533ba676062a9b2c041007a09a277dc68b075a3bea226c44d0d294d8e94986eea6c300bc0c5535f94e60ddc518535d81e20302760c3d10891373e26784d31d81372e6e584cd1b9d416e1c4905a9f4f19d47d3535b8a82150c369864d06dd3a4636285469c5f3adc74883c11c5d4d661e8864ea6af0f441f75355885a0fb2965d2cb06dd40a61d39028a6a70a84519533d8d3e4cf41f4535187a20fa29a7c06d108e124a99bc77d266d4d360b5812aa69719042a353399ea60a4414c821726714d26329917710d6425a422c84511054d1e0b28140a68b07f48a44e33843e0ac2714ce33076e0ee47144e9585620a52719ce95077638ca9a1c0f905614d061ec84c29f6b0a447da82989fcb014c7f2533f83ee0a4a99ec42f0d3d091632c8244a67700ac26147398e7212d4448533981d60ac234fc5f30d3e077299bc77715ad4cd61d19196a66719a4354533183fa4c5419b832f005e4cbe0b181409ebf08c47af4ffd8b0e3ff2996c6f51e0a12ac7bd862b1f7d3f5611781f7038d11ce77e84291faa11cc2a246b1924e227c2558f050db2196c82383590d6218ac7bd532b8cb61b642f35329a64a271c2a0854309824c9e2238032a64b12fc222853ea6470b0481953218cfe1604240531f8cd208ac13551e38e76478a98dc3750ca64c6c3c99310976319cc1c082a117614c763bb86fd0ecd4c6e0e5822504853f0634381fd1f814c661bc8747113e12ac1d086f51f7e18ac82650e5913e18ac8725317844e19a432753159dfa4c4e214840a912f1d3c31c8896a09b41347bd4ba589422e92988c2b706f6458a455c61911552f961ec8be49e171cdc78552e58c924b92985c65526154bbe0a992eea353107c8d4523982b648e2881c157220502d610180b485e305a4178522382a6488a809c055202545fe37a917ea5ab195496a4bc786ee2f1a86cc10521b149ee082927aa4cb036c932530f8b4649b2873c14d0361188e31390e6841f083c311530d8572)) (q (ReplayFast.packedGroup 6 0x52dc8aec5c122b952e636186bb0d421cc2a5bc5e50d4a1a846ac54b5961a15345844fe98bb6178402082171fd2077aa59c5dd0bbe13d420741d798520a0a0e9c5570ab22ef205dcf850c6a177c0e980bb03ad33466688926a9634b5c1b750eb8d861b44198827921d552bea53900ea957191c31a839b26a70a9c136521786f6333a616cc2d03962c428e4c6f70bf141e621a9078985317842ef94aa97d319c433a8be88bcb176c2ee85e5206a1cbc3958433085e356c6a18d55099a52b25efc6350d761d22407c6350d7606743a845e58d861aec8d58bdf17f217943988435101e06dc8e44c0399ae33fc11e8c50901f17742ef86c30d761cc42929291101e18f432286cf1ab216dc29f847b0ae2357a407c6c30d761cc421a85c1239117965ef85e50efa18d435d875120ca1ca48d58ad518064d4c4074c03a0ca176c2ee8b0d184a30a49a4839716852fe62ed85dd17e3020c040861c901f33e42d685ab195e456c67b45e58f0617945f885dd0bb62b5499b8afd1802300c36c86918ce2462a2f2c78317e20c0456a8bdf17f2203c33887830bb62f7c56a933718024cdc32a86470c6a1b6490b8865265617940e4826b06e651a445388690d2252b62278bbca42f191c36886350d7622944938373077a485c135826f196247440cc82f897f31e0c2ee93371805203e3c1880f17e34cdc603480f8ce233b42ee85db0e5233e432386350caa1a4c443888510ca21dc3c68bf10866187410d826b06e651a435585f70836203a5f8c6710caa1a4c442878d110e2194676872919f233dc210880f82ba16742ed9337224a148442b880f0682082c9958c0097bf17742ed8ad50d8618f432286bb043e3ec4a538083086610a421a82b108fe1cc48328783266e2ef46038c0317be122c6a38c6508c20fdc2a98d5317e215fc5fc54ab938e3ecaa54c5db1599529e36186d104fe09ec1974cf199e232d465883bd195d52962ed85e104aa528e10b81de8f27089415b83c307721e4c7f547ff856e1b8411281cb1fd61ffc16f54a18bb6177c1f7549f8e6210d47d85215821e48527cec63d0c8e3e72a4ec6c30bb6177435d821529371cc4a4cc4350c3907d60fa8292a92f4cdc3c153078d0a10249834fe388623f8a2fdcfb91f0e17ea70fce1f1ade08f471554959d5e39e411e8d7e9deb16bc2d68ef490474dcc411516d8dfa1ddc8b654938c32186c04552758c6649d2a48cda708c23bb2778cef71de211746d652eb80aa014425c92eaa91f01d4298548d8e0e12e4a43548b80ea01c42985489865a0b42382c6830e0a4e2a933c04124cd26ee37a83a31375521e02880550a215216557856d1585520e926909aa04f409c062548188aa117c878547f82a21f4aa3ec3c107763b32a3dc30703dd41de0839076a55301549544f0d83123c329f7c4b927dd51e60b1909ea8ef22bc78a947587424c42a39cb590a41200e15a86e30676200a3aec6f30eb942d685a88b2a8e31094207546f8d5a1d1a33cc6f70cf14da637487410c8a111c9b4539f8e824e7c2a3546d89661bcc9de546b8d8a14ec3b250e383f64c1a7bdc6d926312046112837f074220447bd86ad21c53dee7bd86ab1021465e1d29196a8d319543a354678cce4f8a1eac60507aa4c4aa32c21b03bd216e333874a8c533c1442d84b70ae618a468a4f75847a30e233cc6791ee9518e04e8032a6eb1d049ba50e58742413630f904d21ca1d1aa30c6e9008200fc17d4ecf9bae134c767545980962f42440c37f11023f0c49353098cd24c22990c63308f5433e1bc83a119892e0e2b78b828197032c23e50b58f323d52859c44126413dde7bb875aa12b504c2049057216a04f47cb462b8eb61d6431590ce8ef31de4a2c4f7381fe052c85946318e6e19ec21b8631102e22cc84a8354930f1cdc15c89871ee51ac61d086b0a8bf19cc3ad545d81f212a2a2dc6f527814f169e293d4a8b319f48b6545785722242a2ac427081d514e220858f0a7d514607a82b0a89f42a488a544d8146062aa25c45d1c1549e62199278a8931df481e54478cce51163bd943ca8871bcc43f5441838a0b428a9c42b22a545e637a91788edb1bf43b64bd184062f42a1fc145027e1c048a5543d8dca1d225a7c0d521ce2d3c90c543b9d66371c2688ea69d7f0eec75f518f8702463a9d9d3b3111d040e08184c9244550e64348816a86f03fc3cd538da71a2ecaa14c4b70c4144661019118a79f1b449e74fa38e863e8a2f4c6df0bd14dbe3a0936ea643127499054118de6504283ec74120f942ae36f90aa8bf71bc42fd50d38afe434a7aac6df1ea9425e32f9096911f0e440c4836f0d7e50a4447492f82a224ba166c0550599478e21b91e297eb197c84b81cb17e950d60a9879aa86715442ad8bc4a86310c4253542f84360bd23b4c7651e8e1da2a13c087284d478e33a91e28ddb0e5c376542d8ee640f2a15c66b2749377e2668dde8f271e4c1aa54298c721d42a13c07f0951509633a848d0d21508e3388690a843025c3e951718ef245c2879c14b21e550363349317044e27141538b9f0d52503489051718b0e45c2879c0ff21e53e9e32b8fa6a8271c2ca09541f86ea0b7aa0ec67f08fd477e24786570d29032606480aa83d319cc348401583d200528b0c15123bd457e8b0915ea83711042c085468ddb1bb43a653a782a24e9a58fc48f163d) (q (ReplayFast.packedGroup 6 0x9fc83b8d0919c20c1c6484a1584e21b44a3086bb05f204247c280bb0bba0bdc79b80a3017618f432392d7075e0a62509c2f705f23cdc83b89fc94130cec0e58cca93fb323c1838cde93f7021c044834e93bf13342698c7e939717742f0919a934b25141c28379199d26066238c4d09a230ca3d6c4570f59131610e934284e302ec2ed85dd04421cbc39589fb098a46f48d5903517f23e34219834f1302269417782710da21aec79d85d084e3191c31a8271056235546a18c511806114c57949a58e56088426291ab0bb6177481a8433237a2fe47c6872f11023554a568d429303088405d84c523560d3c2ed85dd206a10cc8de8bf91f1a1cac39782ed130221bc4d24981898a46f45fc822123563e3405d834f05da0bac169872b0bb6177481a8433082a1cbc2f081ff19ae26046aa8cff23d603946ad8ce91902055c1509458930313148de8bf9044246ac7c6872f0e56220460248aba3ca328a37cc6470da252c2262c72b0e5e131467686f90d8618f432286cf0bba01440278055142a11fc28689b71f76277a37cc6f90bb6178426282a70bba02ec11081ff0e5634bc39785df07de22044e58afd18022d6ca498c53069a2cb237cc4c50c3208841558f56898b176c30c872b13f618f411086350d52128c3238b9f1eae1cbc05d85dd13fa2e941a788ab1412259c50989c51242272c84886f9098a26024fec6190e5627ec31e82210c6a1aa42518647173e3d5c2ee80bb0bc207fc14882931a8a1b0c35d8079069a3e940b691d113fa2d0c1d786470da2407c1b74b438c8e18f414990d50c7a191c1488bdf161b0e6c1b081a293fb191c31e8b9f0c6a33624fdc72b0bba02ec2f0822103fe1b0c32385db0c6a1aec65289fb13fa30945b48d291a5e524c1a68fa523a22d0c6298b0d054e336666c826a9a5f18f4323863505560a4c07686a89a5332945fc822118561cac6948b0d05624622694cca513fa27ec83281d699db176c2ee8cec994b1cac39785dd0176178411081ff0c7a191c2ed8ca505220a640758f39238a33b621991e6994b191c31e85dd0176178411081ff194a33b4352829301da3ce430c872b0e5e34a48e98d5b1986169c6af846f0b3134a60b19263258133b6652872b0e5e471486d8cec994b1cac39785dd0bb640d45fc84331e724712325c72b04421b0c2ed85dd0d7640d43258cec8bcb425c9f29310817702ec2f286bb0ef618d43a44c598bb61784a514347988e115469e4331995e08ec65a40bb817617941988ca50e5618641a2834702d204ac93180f118b1344e01e86470da246b41b78ad9017a049c7c24ca5a9423292676c63d0c6a1cac3544ccf8c7a19143688635163a251c96c8ae0994b0cc405d85e50c7a18d430c872f0e56333c65286a8999f179430c8349044203c447b4ca581760cc401e80f31a9e22044e64c5981760cc401e85e50c7a191c31a86a901e62e7c6a74bbd988a34742298d2495b30de41c28ae8934b35546288d43134a22068e78c808663220405d85e50bb618d49088347068a0d2456c8bbd04720e6c62c8385199e18641988a090396251a5dec5e501762204908834515b2191c31a93530176179431a892306612b663238635194a0aac136839b16222b645de4ca584720e6c62c8385177b1cac69748818d861b441d38c83110126962298bbc86630d2439588aa826f248c49092d6817f328c65283c3194102ee05d8331134a33c436886bb0bca483c5ee82fb19da065c689803d185217842ef8d2919b202fc05e8033026e524a694cd5916221e04a5a4d13847242941cd4ced81761b4435d85e5241e0cc44d28bdd05f6191c31a826d146633b46898cc918e20b645244bdd99e2191c31a803f033e30a41368bdd16222c242a98af297bb35646768d13187e1a8467b845517ba4e3c5de4d1387863dd46554cd98d9e191c36886350bc2177c136819f017a065c85f49a5866217944d28cd90d46330a66cccd9077e1a8c68949a58bca0a9c05d920f0da21aec4d2839b28c20bec0ca8127033e52ba4d2d20f1103429496b8a19134a156c4e543318176179419882a7110234a40c890a49a531b4435d839b03360bea440c5e50662220415382790176191c36886bb05ee45cc62c8ad919b31a8c6974c598bb62c448e58b4c91031aec05d86d10bca0cc4361832f241e43ac0b08fcd0552220417b80f506020a9ca53902919b2022c5d28c5915b22c441bb8ba898b3105462c8ccf1a0e337c6308d25086a00e410581b903d60364694879f02ba1e22440c6d10d7606740cd82fb074e52aa198d20f0bca485c2f28781241e1b0c3688881066205840db8083010201dc7ce48818bca1e04a5b86350176191c135920f073a22045a24cd99432251466c8d60968b191436785450505220635d86d105ee176c0ba818d18de2b845a28945169a220496b8b1ca96f02ec32386d10c6a1aeca5b819d0336064413682fb06e20e6aa5bc6470da218d435d819d033609b417d83a70735485e36186bb242e05bc39852178c7a18d435480f7115533b66768ccb047a31028e5cba9185a485a05dc5db0bc24744a3280bb07261aec1a140bb8bca1b0c35d91cb0e621a8c2ed85e128ca18648e88041241e1b441c982f9024e02ea8e5d4b70bca010490786c30c7a176c31a85e10d76186430d94650e52472c354808b1f4a43aaa5bc5e52972) (ReplayFast.packedGroup 6 0xbec5a58d1d226a090447d88f9138e2b7c56e854f15b509be5b58cb916da259c08d86470bb618d42f0896916de078c0c8826e96df259c368811b0d760be45a5cb6b16952db65b5818f19712dae4b38d0b07720f0c6998cf304f207ac6714b6988b20fe25adc08f015d2d5e136839a969b17146a14b4b832232e25a4c455016d23d608088f496870b6c08e4b1584b64352588cd3d0bb6178407280d901be038c6798c63188e32e40ce90bb21aa3474669823923f12b962d98530942b136444447df882a1b0c36886c90bba1aec69f841b23a61f7a061c0d30185282607181b093fb13642ee85df09ba138469f94551a75259e3958d4283d7350c0f5814902b2057465c8d3f0b863f320f5c96713fa2824103804b0bb6178450a8c59217608e462380350f2a1e245f1879f03d600340574a158096334c8f881b9205927f64fe8301060e41dc6494a098bb6177420a89451a8527f619c896918f2334c16c815523d6012c4b38d4313fa2f4411c898293fb176c2ee841512892696a598d3a92d31b4435d94a505f24382403c79f100e0d024b3c20700ca01844b38cd3037225a467989a513fa32e43cf836903d6324c180830315ca05846998107021e3f3463c8ca90b3a051426c923b0f82216428f8d3f04fe170463180d91a7927f63f0896719a627f463180d301b2311c69e8a0914292b96180830720de324a50ac9a5197203446a185c50d4e3be40db4a098472096c85e82d51a3927f64d28cb9100e259c6698061040e09fc699830307620d0468e82d9033631e24d2c3b901aa47ec699496792ce33cc4b4c0e101ba0ef465c8c47033a34724b3c3390da2176c2f086bb294a42ec8708d1d188e0be41df80df1972350c69e81670b8a3f324a2c21f0d46187247ac153023921e61e18cf28fbf404c69d4691848242f21b4c207060e07aa138c6350d761d420ebc0d501c2316a09bcc89020e31c205dc0bb1242075c1ce863d0c8e0a643ef81370d2209c4368836911ea29241b8833b242a322c1848cda8fbf18f43238fe4826f09c4368946103ae0e7405d863d0c8e176c2ee85e10fbe3cdc148829918b20a9c15182a52176013c82d91ab1e623e3434881d704e20e7c09b8b810762476a09bc5db174604dc5d486d90cb61774537829b054e2e9c33886931f0251a23efc2710da21aec17d869103ae0e7405d863d0c8e1f7c0298ad9052a284c1b883688fbf09c436886bb05f61a440eb839d0c7a191c1488299009e284c3ef8369873e29d209bd06510f20da41cb8a490bc241942ed81e310f2251432386d103ae0e741b8869104e252a45048136928b1a4413885db1746282457443698d22075c1ce82710c8e1b442ed85e106d22e8c574894503c6282458e49458c7a191c36886bb279e0bdc62c829090f3075c1cf86918176297a0ebc0bb03ae1a4435d85db16d609c4361873107d6350c5ab83df16b51a4605d85dd03ae2db42ed8b6b12ce0dcc43c8b710cb6249c45388690d220a6c3518a1516dd1a4632386350176176c0eb8b6b10f22dc44b38373124e229c3cc932b03921a4413686450d9e065c2a289448d2302ec2ed81d716d621e45b8896706e6249c45387992656072436c85dd16da25a413886d10d762b944c18691212e2dbc58a82fb03362f7243cc9670176075c2ed8b6b0bc2419457294651306269443c8cc8934b41940eb80bb15ca0a843bd8b6e93071a8c4a349678176075c4b389690c6a1aec3a88b71185225165b2855316ad21e60e583971629075e43c8945134a27f40eb8b11054e529413886d10d760e6c17d8195033e049ca3085db1a6e260c9024b1184e2286636185db0bba1aeca4f41d793fa21e40eb8a190f020e3c4a34ad98bba178410881fe943321e40eb8ad90676286256cc5db10f225144fe81d70f060a9ca52829b06e609c41e28ccb10422864566878d124e30b20ebc1d7266e27f414d894510f20dcc2ed8b11165a301c56c8c00962321e44fe8b110726251a588c78103af21e44fe894504e21b442ed87831fe60a9c4c1946103ad260e5058a1b1306248c579c6d927192b6619d8cd093fb02ec4fe83af134b269443c8a19871629224d2c9a505a6474443c82710bb60e3c19d8ccb1466072c5664a13807e17842ef80a3021200ca4fec63d0c8e248414849a5867609c405d83af1a11251643c839704e225146848879017640ea4a3cbf91c65251643c85dd128a0cec5a449458c6a1aec3a4906506760e444a249218bba178410a81fe90f321e44908d18928b2c745708bb30ef6205c5a5886922ed24861388d071242251c4a28d610df1251605d8271134a341c49089450df126963688d070bba1aec509494781760eba490c05100a627f243cc2710bb621e4490802100e234e44a3812b18dd248643c89a520ca24844a28ae106ee1be458e492187020dd449086f915d126964d28a19169a0dd437c8ba8934b0e0c4d24a158ce21a4a43cc0bb0bba1aec13886d105ee3cdc31e86470bb6178443c807500e6013c0ef8293054e3ec243cc2710da21aec17c94610c8e18d450a836f10f21d141bc8ad91a264c24137822d201e2e3c13f94971a6d21e63688647142a0dbc05d85dd0d7609c417b8f370c7a2bcc5d4906518b221e2579ca150d7618d41bb875104e21b44a3086bb045a3e1405d85dd05ee3cdc17c86470c6a2c4405e900f04de))))) (q (q (q (ReplayFast.packedGroup 6 0x2bbc5e78b2517964d245e64c7982b2343a631d3812431316e071920a98b3026c05181a8988f04148b049458bb617744a24c2d85a63db2612c27f196d2d0e65b8cab04f632b407e8c6d0d9e1b4464281190612065c89f8cb50f6e2d0a602c2211ead300e2368f6697bb16dc9d54b6b88b215bc9dc4ad9829650da509c53509c21f4a4fec161036d272e2ed85dd0d4a3ec2490c31d1395001ea50800691f72d1c92448798cb61b6466247df9e4222223d1c5bd1aa900460088d5308ba352a1a3cc9b068e136c26e8c94868f35242708c9884df058484f41eb80a2043c43c401188be11846a34007800e31e40088ca916d6063465c4011802223ec1a3801111f609bc0f58c631a8214d4367864502ea151431e8d3d0902117c54741eb91f600440f58d41068f16d46a141eb8f4634f40f58347192627f4027800718f2284c65488fb0b3a49ec56c8cb8868f1e8c69e804f000e31e400888fb0b3a00fc08389671f0a3504046809b188e0d1c06f80b10f56211c92f8d3b084e52ca3d1c01111f609be2df8d42802323ec2ce8d3f15b232e40ad87a3002232a41378c930fbe04144908ba982621f345a5c8590a3d09be0038c79175223ec3d1803f00a2041c7c2809b18c62d2c56c8cb901aa004465488fb0b3a34fc0ad81b10fae2d1c86484590f463504968846104dd2ea60038c7915b200443678cb9188e036c5d48c931eda191431a8545223a2d325d4c01119521e8c56c8cb91a7e23ec2ce892124f5004669f8ad91972056c47d859d000e31e417c81950326318c68e8c4701aa004404791dc969716e46a147a39a7e2b6465c815b11f616740038c791a7a038c5a58ca905f2064c6318c47068e1e8c95b4b4b8c8a1b3c0038c7902ea15145a5819f04e309c45a6cb4d16de2a942a98a9a96df153c2ad8abc969b2a1c53e855114f12d2e47d8ad9197234fc0ad859d188e0d1c9514ad991f6001c63c86450d9e191c3688199031a066c2a28ca91a3a09c41b78ad9068e2a1c6a185bd1a8214d41bc8b7695b32d3447d492189b2137c13748fb800e31e447d810702be24845d48bd1007e30a45a548fb92422ea45e886350d76324c56c88fb175234fc0038c7912422f4456c8b6f197216b426c8195033e32a462380db24f52f4636186cf00a201542864ba98e52350a5b8c54516df18d435d8b6e969718d4095911d050524865a5800718f205ac4904b4b800e31e49268c93007e34fc5a58c291f6601540c68d3b1972137c2d68aaa9243001c63c803f1242523c61449219242165c31a86bb05061dbc3a44b4b800e31e431a86bb169632e45b7c19b11f52d2e69f85ad16232a7456fcab50a9e29fa56cc00718f200fc61449a5809e41ea4b3c107246d24866a08921195214d432286cf0a7e001c63c85db0c6a178435d89a520ca44743a881e30336334c65c85a312cd269632286cf0a7e0a0a4b3cc11166a072c5804921800e31e432286cf0a7e18d435d819511f71d44141440d8b46439a17cc04f142509be69d81cd8bba177ca3840118472090411f8cd318b233ca003c00712ce342c08d820d041633cc4b48cd2800f09bc69e89671a1605540038c9301fe073462382f9023a1ef400887e501ca2c446798ce321d62b6217cc9671a16176c2f082d305b20b5c6698d1d04c2078a0e6c007192603fc1378d3d12ce342c0aa80df0022047416988fa802303fc0248d3d12ce342c0aa80370bba177c3db87bd0f8608dc20a84191a76103c26c813306020c1c4908ce2800f09bc69e89671a16055401b805105f210343de81eb000e318c023879517c6073466982d92476047465480fd002221e62f085df007a518a0e6c26f1a7a07ac01b82f912ce342c0aa800718c6011c3ca8be3081a1ef402885e10bbe01048e882d3023a03f4080803319520274008cc47068e4ada003c40d0f7a01444b38d0b02aa001c6698041242a32a4080811d05a64742003c40d0f7a21e4679826f1a7a07ac17c805112ce342c0aa803705b248ec08e8ca9000e004490a8795007a1f8c623823d039921e602889671a16055408d896919a60b6491d811d195203f490a8079294e04fa0f5c9671a16039406c8cf318c607ac43c440d84de34f43f2840d01ca03645888cf318c621e613d8ce2881b09bc69e82f912ce342c0aa8037046e013469d8429006e09bc69e82f912ce342c0aa8237008e318c0268d3b000e17742ef840d081e52cc23b84d91a7e35042d2923085f310542108419134a34fa137c9671a16055408d86d10d7609bc654810110f20b4c17d811d12d21edc6798b4705f24f3463142f992ce046c36886bb10f20bec4b48cf305f2342c2ed85e101da0f0c65c8d430b8a06dc1c9808503bd21e64b38d0b169632e443c8b4b1972259c6858b6f15be318a5b7c3b904fe34ca56fcb4b197209bc654810112ce342c0aa8adf023a1edc5a38b6d81aa48625a5c9671a1603dc5a581eb19c62b648758161169a06da5a5cb6f19a609bc654810112ce342c0aa8adf023a1ef43d38cf316da311c11e8b4a96db33cc4b38d0b033a2db25b7c26f195204044b38d0b02aa2b7c08e87bd0f4e046c2ed85e112d2078c67982391696311c1308b6d877a34725a5c09101ba02ba56fc9671a1623ee16c91d119a509be4b38d0b16d632e413782d703223472137c96702361b442f085df0d762db4623826f19a6) (ReplayFast.packedGroup 6 0x223a56ec6e720d1239e03c807700f601f447b46cd86ee1b3246fc38d1aad236e1fb8f7091a725dc589897c919f256c5898962918701dc00b858f019d0e261c48d568f3b07f4397832c8a17425c1bd93e8881f142c04585631df6498c46f88f70e6e234c346844111ae3c7c0a088db0ada1bcc25988e3119e2dfc473840f0f3a230a207c01d0ac6103c23d849d0c391e762e98add0e1a07f47aa886d0f3a0acc15b8337074e232a5bfcb130ab623c2469c8d311ae15dc46d84b90ade238c2b18b7f11e214fc31c8b7096ff156c4674b718efa50f25b4c70f0dd20afc9ba4b4387be3c4246fc50b0116237c46b854f119d2c4e375942a95f7206c9884ae78732089c33791f495bb1b8c461c8531185142e2b18efb0a1623da3dfc053009e193432082988a17142c3df880f91ba15dc46a47bf80aa01442b1870f0a2212e43d1c8d50aea2382285c055009e01442b18f290882142c470856925ee2392285c8dd0ae62382209d2b708ba303a198c0ed06610d4e10a84290c021872198c42508da12a209bc7bf2475049e0d181a504ce030208cc1370d9e1b442098127190a06640c781190a16315409380d901ae325c4e58c88824f104c09b80070c8a1b3c32386d10c6a1aec3d181990326067c65087510a8a32d41b78331101e32f406c844f18ae142c0938add16fe0d4c6124add996a0e0c4b4cb230aa22c82407c9cb0663104c3d18193026e06643688647033e0dbc36786450a8a18d435d8751000e32bc06b80e518ae32f42858127101e133465f91d10c6a1aec3a8864704d632ac1988af70b7e330a407ccb50c8e18d48e8826b19560cc456e8afb06fa2b9a3d1c413026e01840328007101e063c63680ff09a6047c3db88330f4632bc06b80e518ae32f464592f91976330487683cd09c22da23d1c1370f4625a2407c413026e1b3c36881190a16203c62b80d901ae30c465e480f8826203c4d2c6cf0c8a15145a6496998ae03644e58cbc8f47178420985db217604dc03086cf0da2142c08c818f04fe2d0a285c03d0bc2177c4d24413882603743d1850b0d9207344b48cf5191233e426f8bae92d3272c28546c98d861b3c364850c8a171e8c285841301ba034c06f813701a2001c36886bb197a325c6328cf71aa209ec6738f391a1a43ac18381b702ce31f44b482fb09a2335416c8b128f471e8c20980df026e32f40b7850b186d1e8e068850b27561e8a58ac16f186d1e8e20980dd026e30c2285c41301ba04dc28587a30b8230c23d1c0df026e32f42e18d548a17104c06f81370d861b3c58a850d0a1616145f787a319792c5620980dd162a2fb45b889cb19f12dc606e813716e230c64e58cae96e3001c2dd834716e12fb658a841301be325c6a38d5109be35445d7c00716e3115c2668bae962b17742ef929088272c54624841316e204dc61c8bed0b8631425f6c6c30d9e17742ef850b25212dc609b8c39000e471c2dd8c4d1896113c4c0c4cd14f11b2621291d2882704dc61c86450d9e104c0c68b7088272c5462485dd0bbe1b246278981039a30c42094981800e0f7458a8c490d92313c8e3898118662fb461a4c3188ee312c06c8c3097db136407f806121f91b2658a8c49186a04dc61c806501a21b0c36785630d924eac28546c9986603fc00383dd0d861b4436485dd0d76404c2138981189a13748814b15986a001c36186cf07e60f3458a8c3301fe2fb42b184e10a2230ec61e8c3f186211840d74c3f89c2001c1e680d1203e11640d74c3d89c2158c00383cd0d861b3c36886bb273e06bc5558567155130ee2708c3301fe001c1e6813718720f740d7845b189617044c090fe97db2c5400383cd186a04dc61c806107ba313c5f68c311946312c0728c3f04f630f461d8ca90b3a16dc4c08c4d089e137c8d44c3b986630d400383dd0da21aec0b6816f12d23104875898118760bec16c8c76995304dc61b8c389947313c09b8c3917da30c458a806508de30d461980ff000e0f748d78981189a137c8814bed81b2035c5f68c4a962b30d409b8c39162a138426f8c4f189a16dc09b8c3902ce30de06881b6962b001c1e68c35162a312c06c8c3105f230dc0828ca3189e116c0d74ca3826e30e40b3806101a2001c96d8f2718992c5658a8c3101ae2fb64e58c3e962b04dc61c8007079a0fcc61a80d10d861b3c36886bb05f230dc08281af08b22c546278511273e001c8d78535189a13345f64b15809e00fc36186cf0b76129c61484310a1a165209bc137162a272c8f74c5ba52e222258ac0e3194604dc62d8b151a4a09fc1da8d349947272c09b41af80c201940d74c8b88da2fbe2ee85df2529272e21989ca835f06bc09841d7879a0fe20d7c7c9106e0fe209bc0e103ae322c0718cf7026e013c01e809b1f0a03f40308007035e134c63891ad19462fbc22c846f08da33ec67a85a30a6a13849e4813097df322c87681d6835f03840eb8c8b01c633dc09b812d0d861b3c0d78a9d21da3c74237846d1536435453c8cfb19ea14442a9906509c22fba09bc6c30d9e1b4435d8c8903d64734651939f19f604dc652c535153504de027803d01363e1409b84d3000d326e8549280993304049114c7f883208da490cc7f1242475264ac1010f3532462ed85dd1921324e1108f8c992352e430e4c8f8842124c7f6851a9917038406d8c3e98ff01340258ce4979b)) (q (ReplayFast.packedGroup 6 0x156c1bc896a80ef2b9c01ec4c7003a214c46b8017007a1b7c36d88cf00ee01e446988df05822b64a308339118d01e600e8077002e214c46783a327ee4cb4339867711062dfc48c8a0080ef0dcc1bb8d5711a500f6263801d10a6005c17e82c10c46249403b8377129200f47c9933511fd00f646b8b13003a0b044bb896b07be197c2e9801710a6252437a8041007e0dcc17a8339056601e401e8043116622c44578799100a23c439c85e9061a25d4120823b025a35cc8698fcd035501de26382fd003a0b0431184cb002e23e403b807b27ee23f44bd407b803a214c374880112c21dec42d407780ee131c17e801d0582188c589807b00fa1a3c30e4077898e0bf400e82c1099601dc01f804100f6182c15889030542241c4008e9f0e560bd2483c623003a005c01f8041118e0ce44ab4903803a182c2fa8853002e23fc9fb896091f3007442980170ce619dc47f88f912c2182c4ae48ff858225ec305897891f3005c37a867b0ce60acc00e82c10c46235c5d9946d277a3f2425a88b510ea158c47f860b11f2275a47fc0170cee19cc00e8a0d11fb1deca3348f98da6214c30589b127e627a2311c4cb003a214c00b896312fa0ddc9fb86730cee285c3058a0e85fb131c265801d0dd2235c00b82fd06e6200437a83a31aba0e5c4be82250c464fdc15c89870cee51b425a8a0f13b641f44f648c787460a84783933490030074429839712c5132e265801d10a6231a265d38d1002132a478c8d7002e1cdc15982c116ce12cc4b94801803a235c9d1855b12d5132e26583850cc20074429801712a60e8c9858cc513d2182c4f344cb8aa2235a263c8d7098e2652264c6f506f24f02263c017003a214c47e86f511ae1cdc03b803f008601f43a28b1311be245c47f85d30dbe0ae4400891b266a22c44578b670e7212cc488890d1e3e240c48384a907be122c2648ddc881f3c1c3ad401d803a131c265865b11ae1b7c2f1855b12520e0c3a388a7113e21a47828903002e01e403b807b00fa089c4e2861d133a19cc99a894b081e2e22465c6730d25131e26588cb11e22b9c47c84cb1002235c00e801700f201dc03d807d0562246c263840f139e23fc1d0945f216a240a263c4cb11ae007436f85d3002e1cdc03c803f008601ec1a788fd0dea0e8c15a833b1efa372c4588729098e2d9a47cc4cb100200742f1807b00fa1872465c8f915ce2502400c9c5288e2472265c01d11ae005c03c807700f601f446581cb1002132c207860b288e24d45078fb911661e6485589a0926b182c03d807900ee01f420788d7002e3c642ad889f1e0a3ee44cc44cb803a232c1c088010396235c36f85d300f201ec1a784cb1296235c020804307be156c73b877b12c5132e46b80170e6e00fc0208043099520064658381003a072c49a823911ae1b7c2e980170e6e01e403b803f0082010c03d807d056224fc207834f12c2132e37a833b100236ec2658e66927f072c1c088d70dbe005c49f89610746437c43a8f050ff524fe46b8381127e430c50b801713ca28347dc9477275a25ea4f2c017212e21b4255947512f6273e11883a7268924fe45389398f32425a49ac23911ae01dc01f8041008601ec34782a1056239842698db8919708e400e807700f6232c4a08939056224fc1508929127e235c03b804300fa0f7c753877d126a12bc2478ea49273232ca2389409197235c2ad8928803b235c00b801d12722c4c3098add128224fc47c86db0ce6462a00ec8cb13ca245c00e8227139e2b9c50249cf802e19cc03c807700f601f48928655114e227c4348f05266a256c2078fb90eb6273c4ff49e591ae2c4c56e89959206156c48e48cb802e232c61288831e0a2654589860715b2283c5d886f117da258a4cac017184a221478a9475119628143728977132a27c43be9022932b232c5028017184a221478a947512ee265444789e4932b152c4ca4c2591962dfc4ca88cb16fe28146188663288a3092618c6510cce2654612c239002e01dc01e804300f60ac4500867305421a5424789f10efa3a9c2298d7496ff005c5898bef15b1232e78c88a710d2232c46b80170ab62fbc4ce48cb9e32227c782801700f201dc03d807d0c262dfc4ad840f0c16232a5f7c6731f112b76020804315b92fb603d807900ee01f420780171f721d5450786730c16285a5d7c7031dfa07f4397914706652e264e7875a96ff0e1400b83a30cc21b74662891895b328143098a1693ef012456c49e18ce63e244e8cf7f2669007600e8916939f0e747e04957872e0bd2473c0492049238e85282c71f4207f4386889c91973ee44ff48c38ba62e2200ec9c51401006e328865b0caa4e94500401988a64ada00bc8e711ae005c00c801b1ede232a00dc6fd0eea006c83f88ca80371a2c4618761119601dc03d82311e1a3a5200cc01700322ebc345916d11c5006603c80770d16005c8b681b70dfa01f443d8fa919d614c400c8b7f13ee255c4e886db2761006603c807b0dca0e5c1a78730802f006400b8bed1ede062c03c8077003616740db939280372fb47b7887b0dfa1cfc00c801d17de27844a989751ffa130c4e7801b096627b436d862097df2fb42a88bee8037006400d86e517be1bb464f4bef9ede21ec37e873f0032006c00e88e311e23ff43728bdf0dda130c64f4bed8eee238c5d7c76f16ff155c478488f8462) (ReplayFast.packedGroup 6 0x3356075808a96e715945b98ac699a7009c1684ccb80a608540454b9d99824cf41f48cca971f41249ad8ff083c706fc0f149db8b3a276a24fc49f0936022a5c3c6390c66013c02a848496e74f5c55a48738dbe179a03cc07910e63c42596c4dd13ad2bf63778b8717391bbe3778b79091a2dca467cb2d15fa233c5c7456599a62afc2b28ab299a715b42b48aa899a3369c0618d7e999f18ec3198fe486171bd41854ccb837e17ca664d1b50ade15b454647a38f4615c2660c02f00620b424edc9db0ad22a3a1c6c2872002193a160c6e905820e34965432d865a1e7410a861c997b39b475b82d91ba108d60c4823506e132ee0fe9106996b441c7a98cb485870b0c0ef4cb983221d32612c445184932de83a919680ff01fc1a74cb5857e0d1417d46978cae123c34b444d8ce6089415083a106ee2f1c3ff90e911061132471c6e3056e51b21d3c68704620e9c0fe90a511c63ed40518298995f1bf43998fcf293532b604390709957086c11082fa9953195c247942291870adc461410d8a8a04340954ca381fe480264fc03501ba08da64bc0e924492ea60a8841b09be147a4ebc1511751189606f92808b170df431241fb89723c6c2c581fb13ad32463b78bba99174a1c2299132991304140bd4c8580a606ec5bf4c7f8bb61b9c36a4a05a14a1bc40c48a0498fb0afc17b4c7782d64a225fac30502692666069938101851ffe112867305424f1c12247fba4a20302283c433095d07ee983821503f61024386868527162fd42839413027a059450b8017090917fe2ff8f368f271b840e587930ffe26641dd93c30ff5091e112824698cb1bf43984c6381e612a262bc42b09513156a1385c8989f08641a74c4d89464112624c6fd0ef100fe1d0803f048d310644c8f871f0530fea0a92f4987b042c9a64c3b8e02460a61cc66f12ad30de183937e986b47e416d87e518671ef40044017802e3f8a618c01725ad1be600b86f88c97005c3254c29802e30a2613c0172925309600b93689803005c9544823802e208a5fac01721292fb600b93b297c3005c9b94bb3802e4c9a5d2c01726f52e2600b938696ff005c99442cf802e0b3a5b5c01717492d9e00b8ffa858b005c1624b41802e3f72166c0170599271e00b89c69627005c8034aff802e3e2a573c0171f892b7600b8d4e929f005c4a74ad9802e4012451c017114508d600b82349507005c5f04a17802e3e5a44dc0171135283e00b8f48941b005c79f4033802e00ca045c0170115281655c8a830a9e2a82500cd79047a39ca054c0a9089127fe33c8f87282127c629287810b8d22462e986e1056a22424f6cf7728d127a600b84311f950766044924703b23fc23d4c04d0f5125ae210896a881b036c206479386ee1e4a47fc3eb11fd279e2198c9093cb196c7bd47ff86f61ffa4edc75316d50f5632083d493af162c9f74009829600224e7c1012401075e20b81d68e73110c39c48e3874e238a4e2c203255d26f616593a086871ba41a1422d8dd208b217bc6e905ed26c62c6948c8bdf1ba42f746b98d721aec35e86b705e126860149086933b1c349984999856e507a4cac6391681090e32c8242930f0e8c996497d8c8a4b924bdc017086a087c802430da49616a49c0400981fe0472002c45300121e940588005001e0c324bcc8bd12ef18048094975a45e443a3d4c0e318fd027e079935d0f520ac404f869a92e7052c07f84e1106e47a24b5c5a50995258e9af8379070a287a4b0ce3f07723aea312c78d1e2a0adc8ab862506a9257637990e4866f0cdc1978113265d256e4a981a292af1b943a8495592aa15347ff4955937a155c4f7495380de007c1cc80c0929718cc31c847e9293511c477494191ca23442aa88d8927f1564468492980aa0144494493b84aa0772494c4b9125124d6335911c92531c0428649259c0a1174704491d80e201bc0db491b8b56395a23cc47908ea193a17dc6e905f51c8627890728e2b1c8438a914a9233058c9179111027e0514281914a8acf11645b593b90ace2afa48bc01724f12446270927a921b035464c490781aa318a41bc7b3106e4bea481c3cd082e0f9238dc42d0e360fa41e982f091ff05ac21685310e364a9417884bb07d123f60b785b70a621c6c95284e705e123e600b92d304424162478c0171e621a9477c48df8aee2aa205ac2410169235e06d928091a719d4434936a915b028c45648cf9802231e15b850b8dc20dec112850b17ea0edc2f2485b90b6391c1db8e3490b70f0c75f43e1883e0f82429c163208250fa400c19102c2043c09f826f014603a481480cf1e3e062a3abc15102611ce611980cd01551bbe247848b1709188e00b8fda8bd3005c79844cb82ae137428f89551111131e00b8051184d0e2618291fe861b00ec229841d207d0bf637e87771fa508ee98881cb095624ea03ece9f1aea0904731407b847a39aa03cc6e1210101de33f849d0b0245ea021c6e50efa1d32020caff036100fe3ab87f0807b0e4400ec6670dca1dec3a5401b8de615b48c8401791ae005c021801d10a600f44e286ef00ee006c4b18a17140a4cd445987991eaa268200dc01d007a0e244e288530dd2235c00b86db003600fc4bd931912c100fe01e801d002e214c1c4892500861bbc46b8079113e3c1499a894912b60de41c9803f00824d9417a829b0672334203cc6db28d2))) (q (q (ReplayFast.packedGroup 6 0x84c149490d9b2e37147078ea509a624323afc75f1c920a84514854f144139266e384d31d4d389e0938df78b062d323afca8b091629e2093c68f225e3cac09382b1275639a2093c7290d1e3cac75b875f0d1237dc03d943d0732068c31c863b024e435423f802b28aa18041494df78e521d7c74882829b173c040bd475f8d1e3cac897875f1c9239a41584c959c4e362c6fb8c950aaa39aa724c7290ebe1a3c252872f1b6b39f46da4db79d262a1c2a68a7c9b6b36ec7574c959c9236dc6da8c949d7b10d42984eb9a34625f42404eb7886212ba053c293014e191c88b4def813a030252bcdef14ae2974750c55714a13a6e665828901f50bd61db8e2285873d4416182f49d0f0b147a84e7f820e5012128cf5105ea1b441284e7d9b3a39442458a909c8330a41414d6b885a4d423b6c1651ad51d7e79593aa84970974125436386c61b4431e939f06c21db21b1c73f0daa1d7c1b1934b0ed9363610f8cd499f7471c67d4d719b1a35c26e6cdcd1c8136c6126825f0c9d36be6d88dae84c7109c208424f849e098a5f4c67317d139be9319261031537d6345829284cb37d475b83091cf9094613282509bcf18e49c44dd5943e0df45184dcd9bce3af41da8eb89b27461c6c983c307763af26e0cdc11b9a375416c8e6e9cd3068c12d81a49b83373416b82d51b8138c632a91850dba51a26e6ce691b9a0b6c75c4e1da1c2085c12a904b0da9379e1dc83bf1d8d36d6718820b1c3936be6f38daf029e36d2728cd9d14fd2caea1c835a963f1a3c595848d163d392e2c6818a9c83390471883b11c713836015936085a3070c19182d09bfb13b43024df79b6e392c7068e511bce48fa6f7cdef1d7a37f41838e869bdf39fc6fb83031bdd39fe18283091cfd3a569ae8d4720d13a4e2a5855915793a060718049029a4ab494d4e6b854228aa6c6ce6b1d720f047494d719c4e35c47184d8b9b1a362a6d8c1531b611d7e39f875f06ba1b526c6c0e51b1939b6540848f158139ae1df83c31d35334e669818a838b1cfc36a93b50c9e09d40e294889ccf1f8c0e849fd81d227f2732d09f1c213986247848d1309029e053818a9caf037c0698da69c8f00dc8f64e35811e492a6f5c0e31bd5322e20e8c8a9bcf05540a9814b1bcd35fe20e83e496b735fc5ad8da69c67480c057808f1b4533560278cd49c1349840604e059c563a7c1df8e969c070c1c1a04d9d891e123453b4d939d260ee47504d838a6a15726bbcd7701c603546c98d9d186e360a700c14d133136c60ac814d1b6137c602780e7011537ae06a8da69b1743146c58d969ae710ac6b94de9836606d40454de58b5e3aba6eece971c560ee47514dd19c563abc2d78d9b1c56371c4868e109ae703cc6b94951924e1b644a84dc38536370a6e5c6872715370e80683c1077a38d26ddcec307863962052c233014a0a4a6c6c0d71b1932564fb8de91bca054c64a4db980aa108c0454db3820a478205bc23d016d35f607f81329aef054c7b181229a7b023c69e4d73a4c24ba26b8c3bd1c7135ae0878142814f029c14941478a02051a50ac7c3142a14c26b3c03b207d35960b792889ac3025c0bd4d5f889e48fa409c41d1025357620e83cd1915355e21385309a9f117492487b503ad352e37482e90da9351e12b935c9a8b3a041028e969a870c649fa4d4185ae0b6c7324d3fa252240a1ffc4df247a120c1ff469f80621a7a5fecbfd09a2002c0098c8a92e7106422d89729a7b513c0574d3b82aa1e6a69bc457130134ce6998455089e35f203dc76f0dca1bf403d87490c661d942db8731044205b43768d3680f71dbc03d816d036e1bb40408d3790f60d3a699cee708ae35fa697cd9b08ba3aaa65ccef108be116c6d2407b80f61dbc37286fd0e622c1e81e93a894031b9465c407b8ede1b9437e807b0ee31d9c319874880f71dbc37286fd0e6205bc3a4903d0e9a19bc7e681b7033a0e5c0cd808101ee079403d8ee71afe39e46f094951d860b6422b8ada80f71dbc81e86e50e9219bc37e873102de06dc040874d072e079407480d10722066c39e8635160e06747e6839d140234cc03d8d350ee208f46e18deb1a6e34ba3b8c76f00f634d46e38ea70ee2055400247718ede1bf437287490c661d943a683730c6a1dc481c8731035a1cf46708c9109de2bf4159822506aa12ac40f8d37047a0f2269bc4d31ced01ee03d8e969a6b082c1068e629a6711545104005883a0012697c9f7222a10743de8da30f4e4ae2500cd671aca35d46bb8d7d041a107426989f680fb01f46b88a009a5310ac2574d1d86fe0894330946f06a9257e292895e9a331ba42ee870d22c9344e2e585c71a1f05b407b89169a1b089c685c5db0cda193a684c54b256d005e02780169087113c20e80df0926210c420882b17c63d3492e4d07883249aa4ebc1050842275a67dc6450c7a11fa67bc45d24921ed41fd4cf58be24b8c8854cf381e633b621584a69667056c59943e3883a0f8c2494ceb81f21a9490f4ce984fa10bc2f88f5324ae0922673c0ff23b133968a5918c99c7137c07f910299c305bc298495d856e0dd436e895c837f176c2f99391005a06fc86847f583963fac3fa90aa99bf0a6c4654cd38052334a66dc1c303fd33665218a6b145617945604cd79c96115c6b54c959be2380c7008db301c2013420b8c9496bf1bd437886f316bd) (ReplayFast.packedGroup 6 0x36d407590211fea15126dace0b1b4e508470c8197032a1f7a668c127175a36bc75f4bad82de3f320f1ccd103c612345d64281850209e43024daf9b5e39642d18ef69b5f16842d78e5e9b271a3c0938431226109d613a82810c9d35f68428ef89ae319cc3388ad099a3123c0f147df9bc233443ef8e0a98b7106462d4cf7883233da6b7c0ed1d6d339e1e6841707f92c3e5878ce699f72d1c0614cf58b5206c2669ca171ff1325641983fc987749cc6cd4bf5911220dc3e44b498fae1f643e18be3220204c24f6cbe311ad276e08291d88acf159c9dc89db152d001606f8004861b038c186471b8ce627b219bc6d3066d0fae1f5871a859b1064166495181be2d2205bc0dd016d196e32d895097cf05345fa444d8cae11325d7c6552849237e2ba88de974b080c87a46b186f21ac24dec14b2289104e67d8d7086bb052c6be4323843633d20e7c203039d0ba62928c3a85cf1a04a0642cd81be104a14ac741174907d63a182cc83c72f9c2458bd2824f1cbc3808127032a078c3a084b91f660b9a0f1c701024e1ca47078b4c824f049c0cb81e302fe0a0c0f187290e0250f431987650d1e049c70f8e0d207a18ec14a819d0a520e446c98323075e07d430e41e3824e067414a872903c63c7c6da41e3824e065c39484f109da139c0938295050606746d7943d207a377470f826722d2252c73e839703c635bc64a4127852a0d7425c8f1f024e150439481911b69049e174835d1e3e12e414a868f0b1a13b43c189bd032215146b58e7d1c3237840808126937b1a3c3c18db486bb0a0c174c729052a0ba2191c63b0c660ebc14989bd06462eba196c3af0e72208a14ac2950d1e1294168cf1f05050a56394852b22b61c04294868f0e7a40f45ef943d0dca46e425784a50c6618ec5f880ed1e3e3834204860509e213bc14a83970346445c66982d106590a561ae82949adf37446dd85af1add387e1cc90d49c1f2f7c39e821285cf1c8c173463f8c7e192424242e7a29e0b9c61e495592aa383a288d05525161442709c42d2579383639e903d287a18cc31a86390c761204242913908122fc26fbc61722d1379e319863b0525377639e943d0c6a453a6bbcea31be60c1474b485b90b63772449c47d112635c6322863d090135be8d083c3120e384a644c097191128262d78a089ad34df47fa854285d30e645838d3314f20ba45104c9b81be326a660ccc11bce4c82683d3e71749335e7be8f7f119533066f3826d0c8611ea5dfcbd3178215cc5df4cb98c6618ec14840fb81f6335a151c2a50546022a657c1890b2d0d9e1b383ae8587085c1614695a2aa1a525fcc6530cb228b2161c2c303c92c7e6b784571c9d295e0cf8dc292fb01f48f9490d99725244778476381b203946cd46ef8e5e370a2f6c43128b90ba61508e488007000c6fa425d81ba037c75741c588b6341a04ec09d0e52406a093cd331d8637847768ee702aa450a07dc455089e35a204ec127013a1ca407d8df7121903ee0ca92ce814f0ba410d9112813b049c39481c50b06162407d825d0e5e1cfc37e809d0316045408b90ed0d1e1c8c8a78e690c7a527405340fb8e5e03ea12ec7291edd03ee3458723038a16dc0d58729038a16dc34780fb1432356207dc1c5024e160c98e83611c1a14b437e873f222e1a3c297858924de17b412e80fb04f2087c83c942d169903ee0e281270b06383429685b3253216dca26852f0b3a493c39480fb199634cc51082a11c3e3a5c7318dc71c920b646bb425d8e7e1bf409381c5263a0d8488b8caf229e160ca2693670c760e4c12e82d11be917b64be821b1cde2fe49b3824f0bda3d4c83c458f82e214c2128c0d501b6358a0e2c68f038a3cac75b41c594ae3cac0938def14ae049c37e87230e7e1a3c21a85312356445c670872f249e1ca47498763032e330429d858f0a7a06248a7825105a21bbc12f81c48ddf35c43778b1f06ea4032660c6fd0e461cfc88b809d1ede062a657c53b2675295e21a8ce10356049c39f868f086a14c48d58f010a76453c394924f0e5e1c8c8978ce114ae163c37e8caf233a3c1c3b1873f222e0e4c1b382d10c0a102c43d8cc0995f049c39f868f086a14c48d58f010a76453c394924f0e5e1c8c8978ce114ae1d8c2c78caf1e0f3be46da4caf8a7a163c39f868f1a1649546da4a578b1e3f3c43d8caf19b640f452b4f018dfa1ca49ef85950d121c8c093873f0d1e10d429891ab222e3384783897d1e024d9ca2693d308fe467431d83531e1a3be41494f0d84ba3d02783c36103553c0639185db0c0e445ca2685951c1a4d9ca2a894a9d7f2a74562855b14fd3a9696782829d271bf473642e385c60e6a736c68b0ecd364e73e8d9294af39f452b4e6b920e366a1bfca47143a0dfc51b4dd19c923742734c73f0e5e087c50c868b1cd5049e73481270b06010c5a64e6b81e214bc296894f1c124984012822704be4dda734cf2b2756049c48681a49c4f15245124e0f932627e42a989e29c0b01cc3114dc39b8638126e2c0f10c45365e2d7929c92a71a2c98e4127824e1bf4394873f12a6160c5a68bdf0425254e093890d82d63af2285ca391cda28842858a6084271b941cb8c3c824f1ca409385830b1216dc2d9852d0a5e389c10981a30ebf03c44a98622842750f4319866f0c765124297859d0dda45a40d190ed0ebe39644868dbb10f6)) (q (ReplayFast.packedGroup 6 0x13142d6818093e741248a944c59cb60f041df875f1d62131476241818b3e393469b8d6c810732b404181a7035606040954083a5d246e4013808292970b3c1a948c38e76230a1a9c2291ed6255c33783531295279653a83771465252e2cb86a10aca27943c989f3129527964f28377070228da4f2ce271451252e1d78e450b5a3b921a9c22911420d4c55989570cde21265338aaf14f6113451344d797e2141a1a9c9570cde3dac1a984d70f2629d451989f306ee27923c9d48310fd135e467851509ae29d45668a490f2628ca26bcac514ee38ea1a9c56d0de6255c33786391ed60d4c4f98759129622c40ba8849034a151448d811b249a12c443f89e506ee29945368ae10a2a1b7c26b49e5875e279471b49f3873a483465a924d22b1252e2b686f30eb222bc78a891b20c629942aa8a60923728942aa8a2090ff0afc1a2908b0e064faa1a9c56d0de6255c33786391ed621fc0ba81a7034a151478490d5249a043436986c51afa32b40b4894b06a60ccc1d7891a90ff21fc57083a1209e27ca570ca6514da0f7c5304ac597462c745748ba703960e041508e1b1fa2388a53bc37506ee2b8243fca7710fe1d64541c3a114e129de45988af0f323c544f98a3714da3c4450f49f38742418c8538a1c8107020c043894782562c4a450c01d045308a475f48118caa19cc408473383c630aa114c283059e08a43c189930e660de4318489394e60dd4523422985060b3c11443b38cee19844084229876629ac449822907660a0c5158ac7158a19841d088110cf62a449ce8175278a2a72449c3b314d6158c11483b3158a28ac5638aab07421f7e45088af0f5f3c543c68d1c845327cc1d982830fbe2dfc11489550f5e29ac56383a119923b2a3d7c229075e1a0415387af26111f7e4f983b30506158c2cc8ac50fbe19a4220867f150605d47878ac68fbf2e2c2ad8b788f5f43b499f434b869a0d2a1d9c283059e0eca3afc94711251a863ef875e87671a841d989630e651a864f986a10f5d27ce1d989628f5f1ebc2d685af1da90ece141874107661a04153822726124c5c890895521da321414943b385061d041d949e58b5a483476443b3a7e216621d8c9e507660ec471049e59c5e0ef471249bf9dea39742d58e58923737342d785ab1c52390a449c8931236396a4c9ca870aaa2a924aac7411f31251e2cf85a30b423952449c5ad0b5e3bca411c0f30ff51f7e2cf85a31c751ebe71d85ab1c711d7e71e85ad1db11cce76d85ad1c7d1c7e06a938121911abe4838da08cbb031c3eb45f381da50c22c6c6390c821aa2295cbdb09122faa277c00708ae113c62544818d0240aa157c67f090909d621892de8387070c13a82ae88ff2344470854f11b10abe1578127288e1202221c72f1ab110fe4df89f307be264a202c45305990abe0e1828304eb250461442139b1a005c35441c3842609d40e1852b0a52239415642a9809e015423e42758886084e10981c30a5614a415482ab1282022a109c213072209d2140c76f1edd09d6093843e8427070c1098281055e1cfc3ba867d0cce3ea43808bbb0e6614ac29482a9055609d40459261004a1122157c21305021dd40e1852b0cfa3ea429482a905562554045428184260abc3b781c30e0214a4345901b0ece13b481e8280855f049c23f42138426511c10981c3054e084c157839b05062da430985f30e3d0abe10981c30a5614a415482ab11ed0ab615482ab01150a8e1cd823b855a0abc045421384761b9409384ef15aa0dcc83383971e3e084a11dc12715460dcc09381c315a614ac29484050db608ec538945b14b623bc5b482a28477049c56a41c38476070c2c6867d0eea3ea4588458d8476110e0938ac2847708ec1c8858c8477070c380858d0ede110c3578733073a29943098667153e29e49f1865d073228f411d8a248d5f110c0938aa28887070c2c6876f1dde1634a238127088516366db81c30b1a3d6432087291f51070e0e194470d5e2a7455287398ab229e238fca65154a29444f28a9e8d5f070ca238ebf0be7155c2f946318ab22982311c55914ed17ce2aa8a868a17154c53c434b8696022a0e1c12703860e4421f41c38e52070a109ca7107422a145228a2f04262a4a0e1c701024e10fc39e86e509de12e49ba8749207a18e49d489411eb215142768183030e0f6c019882303860ebc65c44ef824e120655d8ac30a962a1223fcad30ab22a12221c549157510fe5698aa30aae2b0a202cad30aa2155c6094363950a122454942138ade19ec3318225262218c47e486af2031049e10981270d1e0d8c832894684271ca4109432da56e1ebc06142138d1e049c1b183990e7a1c0410986e50a523be41cb83911b2613643af8d8d0e3e1a34648832d09ce13c427684ef1c3a252c23f82b30c9a110c21f8d6b0be60a047f28be10fbe4834285848f19b10cb634685290e02363423e88931d72120402a84e90812101439c864d0c460cb45f0808119b60a6238fc68f024e0d8c1cc85290e023be43af873d0426364c26c871f09e22c1c6998e510fbd1c7e347812706c60e64294871f1df21d7c6c98daf160e34cc53f471f9df203d4702945085030a047d8436385a2049c34782830972334438f87830e0e16344d883630a5214ac7ac8c2505470a8c1cd4cd18506364c25c8533024e2eb426c8e7d1cb233442788e0b029a) (q (ReplayFast.packedGroup 6 0x46417c8f2b225e0a8a0f5c0bf03d606140ca89a4830b02fc08c81c3030a3cac897948b1c820a8e8329447056106160c280bf03d71914367877d0b6a2f7a0c2c0bf02320bfc0c280bf03860dc40d1852f0a5a363431a943d0bba177c08c94550e5e272c20994a50da20bec00385dd03d6262c2778989130a266c26983f718f507ae61882a2830b02fc0e1852f0a5a363408c81850c8a16cc24285ec830b070c50c8339017e14b42ee83710a5e363431a943d02320a6c1b9863d0c8e1734209856303d63f940c2839d013a2fa420780ba83d730a42cd809d03d50dc6296852f04b6371400f935c85ff522c31a943d1c810be60ca8b4483d713bc5dc943317b1070e05f8729088602fa0c2c0070bb6270c4cf83df1405046629281c2817f02fc0c2811905f2470a05fc0bf030a046417c81eb09de29fa05fc119030a02fc17cc5dd0bb60e2a05fc6bb0d86061439880bf02323ecc4c19065050502fe0c28cf102323ecc3238635190a02fc13682f9072e0a0a17cc11923863ecc2ed85dd050613bc1b840bf8232470c7d98185181a067c17c828305fe387c05f83c3120e31721c5d4b909ad0dc6a238bcc830b1cac08c81850c6a50f400385db087e390217fc8ab000d0be6636800683d7001c2ed843f185218d40cb89570505073632386d107160bfc1b841198da2320c62282f913ce021410d81191b9e065417b411985f2320c4f3821b00e6272c35d86c30e621df462286470da218d46558c31023207ac5ab81aa82330be464189e7042a08042ce81190d92302c0e68bbb173d0be664189cb13aa311432382f90c7a17742f081691b9e0d148cd829293ab275464186cf0efa16e43228bdf8a7e2d325cfcbff18f127563238c83139618d45cf81ab190a09b421985db0bba40d42518bdf188a18f461589d5073530ae6158c3e973f320c21985db0bba40d425189cb0c6a311431e86470582065c13591d113ab2e7c1a5498b800e176c4c589b907be2752630c2ed27f90d1e1a388dc988b26943be8c830b721b3c3228547169926965ef89a497772eec0034bbd800e0f745de8d25188a31841668d2098db32fc63691e5194122ae67c88ab18e131e6003803b253a08dc65f8855189530366068c79197d32162ed85e123a20e4ca324c838ba232063c091bd0efa30e2633c007083a107c6a84c4b899a2fca61fc38b186201cc038834e987330a45a64c2b8d861b44618836119052ffe8fb920697fb001c6ad841f000e356c6aa8c8117fa3142440c00707ba356c4408d5519fe32040ab80e517fe391a612c429082a001c1ee8d5b110235346408ce3193930360ae815b1961004600888df18cd302e0258049190d2ffe1048205198d2fee3468c3e97e301d403784ae97d71c3c16384fb1eb52e9e3e1875689c71174271436386c62e9a5edd0b113792f4e3a08f4493e727cc6a24bcf884a46da5dfcedb0b563b5a35bc6b70d8a4ffc3a44bbb882e107c6a44ba79cfa2b0a093c12701392bf69a1808928b9263e3808525211d236e38086e50e9e070c3984303893a171a132c30304ca37e41838e828a1b1c04969850c860b18ec4c7430384ca0c141818dec8e8705740aa8dd686cb1d0c1b2426784a6099c32741e395fa0e840f147339a8236f416a8dc883c7078c399407f810201fa37bc6f711b5138e20c84e29747221c6544b8f809e01541574845908a3e220dfc6e7037d2de63748b78971b0afc17d4b8ba6ae2e3a5bcc34b0e612d760f391069663227c7828fb9114e21a47e386f10bee116c0f44b258db61b645c646c78d8e1cc258ec447088a1efc0194b019db637ec26e8edc95f3195c46945fb87ee17ea562c681054e4cca55ac3a1237e1d6a53bc9611d99121631e81cd0909273e01b906d139d27ce103820d1cf5264e12880d31b1d06f60de85ee9297083406b8d3a91430f3c88548938d4e34a234fc89306f20e0c51b43639b3a0d8a0dfc69f037d217621590548fe310ac9a8437f8122025c6b1437b86f60dfa3afc09b03ee00ca3aec93f139224fc3acc55513451d46333874e8e7310bc6654719a07a4eba388c229132500ae139802b2541141e07c86a50a0d1a8639287190da90ec66a3825700524c0a17ac3b11c6e0bd4716462fa8fa3a7c1da8ea28c5332248ca90c886f737541bd838714e5165e26d841b0a3d159607f91608a6f3b3c26684cf1ba514ae2698de28587095c16144c58e3a1c4436a41e383c614aa25bc2c908731c0c63f42c78dd24592160c0f31bdd08a62ab87388107020c35d86350ea20a0c6148082830b356c2d68cc2810708a404181850aca0b0461c801d12ae1314328863b058e496c1ce8b731586517c459836f90d22fba163c4c51ed6165c150843920ba0dbc1ce82c719ae1bcc37a8b5c887305d46578b73158619cc1508ab50872302c598838103963a747e88e70887312dc3148d150fe222bc42e85370c5e10e45e58b2507023faa160cc39003a0b042b2cc1717fe153c5e942c1898a15941bb82c102ea165c0d380ad0ffd165e6098bcf0a9e2fea2b2cb9316f2153c5c544c596022be42a78aee86a71bcca3b875885830e848318fc9116a0b042268bbf28bd0b06606875d182506161678083045230e400e8a6b15862b1c0c0ca7f089a28aa041c22906a6252c45089570cde18e43198f6b0b2e1a843af808313e60b040c2856525d2) (ReplayFast.packedGroup 6 0x216a054c7010a1a2f9460280a9034527c63c08525168a186430d860b13e2172c5b38fde968b1274a0c495f8c32182c174895f1fee3e524afd0d312521e0424e895f216605840748c2692531494494847e8e9723642a888e089d313a425c84e70232149423d86390e960a0a590c45525452c2e267851a95df01940d84aeb886a022c110942e88cb046437e8f33043e526413c846495c736541838d8691b7236c9ae46a98d123a44a3594528d071914611467d8a4a0272232d0530d0637f21c6d3d30a7a06920ffc2a7044e1cfc3618775117e3ebc33e86a9071a11946fa81ff006200a42244adf9f4a224a560c0ff09a6047a515cbdb1111280e0288fe093bf2a744ef876f0dfa29ac4f383970732290c5158a0314330e747364a038bca40f456049e78ede4b3a4efcf2315bd275631982ea9397426c84686191615255638086f890ff195c9b846df85422882272c4e50722010c53f86df1037152453c46df89ca223c53e44e594c2139453d887f0966206c1cb873d072a447449a866717aa2bc42e986df26f22d541a18af114f612cc5ea86df0ba64de44aa8b5490ff206c1cb801d1771212e3be86ec89cb29ec37989cb1efa22bc458884b116621a4530881b072e1cdc5f7839515d612cc0218aef0ada1394096893510fe28b457185d30dbe515a40dc9cb14f61bcc40d944716523df445988690dca2fbc8338ada9037272c53d86e506ea238c833944715d6206c5dc931b1769206e575860728ea206c5db49cb87460e8453093ad149926961c880428e8f0e845e443878dba3c641c390ae8cc319843a3483781b2117441b499f82a203fc44484cf2209264e1828292931f49340d0484da34611f434294548def213437b498b8dfa1da24aac7030dd2224c43f48df8e061ba444991588ae7415463f45718ae225542b888df0ae62a321b8c0db166507e625e81f906e1262636190011fb1260e34290572302102487184bd142d25e636e8a3c92eb0e841ba88e2837f1cf433581be8c9708c4325495591be2a3a4a2c28d071924f61998173199524de076901e926715d454a4007800e2f4a490c00717d52466003913686cb001c1b24267800e099a350c0070d4123f60038d4a898b001c26248db800e36c2411c007104522ae0038954858f001c1634893800e49c2125c0070495093e003824e814b001c052438d800e0e32440c00719c921be0038ce88ff7001c3fd4853800e30f2409c00712e91ffe00388528f47001c48c4715800e1c5223cc00708f1027e003809e8493001c124475f800e4442392c00711f91c4e0038b688df3001c9ba46d5800e50fa173c00705cd1b460038fa28d9f001c85c46c9800e4b9a363c00727691b16003936e8d87001c98b46bb800e494213bc00704ed119e00384668d37001c389431b800e0c6a178c00705e1193e00392c48c97001c34d4647800e469a322c007229518f600391508217001c0854635800e3da22f6c0071e9d1786003864e8bbf001c36a45dd8caa07a22edc89f1e0a229c7e38f9311160e745ae45b5879a0ff2277cab10ae62af226bcab9074e2952257c3a114d112261948258890b1b6c9df44438d7e1b1a207ca89081e2a9a209c6f31559103e2ad8ad687ff001c39289188717013c3af43718552334a175c2eb11b50d1e0568992866f03e444942ff86f23c3a0e1c14f03850be61bb87fe85ef1b1419b40a181423b02175c77d131d09d62d98274859b048468342a38d7e2e72138c2791d3501060ad8040847700dc4094213885225e20f5c7111d7d073620d83fe8387081c70141858836338a05fcc950f1102ee2278498802303e42188b40800f02fc0e180070b860042003c645030a001c0378075038602fc2e084af094e2f745c74007800e00460e1818500de01d405f86c30d9e33845ee9486800f001c0c2804f0386104c02a80bf0c7a191436785250b6e14fc80187a30176354c008844f1309070e0c280bf123a070c0c28bd100aa014405f85bd068d070e0c28635287a07ac05f818517a2015402881c30b760d1a0e1c0bf0b3a061402a804f0386066415141c3800e06140e68989089e35520c2c185185209c20c2c1850c6a1ca4a1e8c38830b02fc0c280f70d861aec2198d0f0e6252e42e284ae830b061435d86c303861cc44a280bf010e32047e641c3817e066c0c280bf0e5603d40b68c2710de436c2ce8bfc830b02fc0cd81c3030a1b4464282fa838702fc8e8819b017e191c2ed8635038609b427781cd176a2c845758c53118e06445a890a516e907364ef80068387067405f418598ce02fc2ee85e10c961cac2148921030a0b4c176908d05d6466c440418584421cac05f864b0c8e18d48d9819103360674136943d0736073461240bf817e1ca40c286350d761d2c10981c303d7001c2ed875d087d070e0c281c30bb617840f586d104760bdc85d89cb04260154027859d0547001c1ee8d551a9a314469982cd18d108ee10980bf00424d340e190e103d6272c05f8213009e104c0c28c6f125a08ec49b892b0386272c2448d548477084c0e189cb017e013c209892d0bba24f402a85251f7624ca109c185042618d435d874b1c81084e0e186bb03d6087c4e580bf086a28640c286350e9618f436885dd0bbe1674292852f28aa084c7f4823b1b8a0bdc5de86f906f507ae39780be830b061405f81c303d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16742d98eb3099a02546cd80d503621f6c5ac8bf2812b00342d98eb31c564be42378e1114ae43b46ba400d9c560534024859d1d6a172c2e6800d012a366c07682631d4e00ec1398dc702d6064c0ca80171aea080406d840d08ae4a743ec841717c63aac8418287a4ce01f2139c0a3029a2b043db87c3111213841398eaa84c702546cd846d0b3a098c1438b0f1b8d11b626c84e11d560a361e792a0850f1fc4051814d1a0606c42068d75032e4ba431793a9050e0a346854263812a366c0a6816b0326005c6ba80db081a4a2c75584e10bda2d2204ac14d01aa1a943eb87d9168e2f8c04a8d75011e49cc92e84610127024c7534095829a1a943eb87c301aa064c6e3930f111239242708093a5163aaa000ce2b029a3abc2e68a090fae1f643e18be30f72000470880931b364ae46ba8193032e371c74f80ff001247fc90082d305b60c0474b8e6302e2313a049c14d14121f7441c87d910c22f8c071859d1a0233f45aa826321da35d422a8951169202c4360849909b20254049809d0cea196443e885f0b3622bc44f853303123e0c2ae856127aa29d2131cb55029a28243ee883901c6167422c858108ea124c22a8d75032643546e3908516de49b2000ce2b029a3abc2e6859d02ea2c840008d750a662d3c6cd80e721aa43b4916908516990006715814d001a3abc50487d70f9e167470880e3164235d43ee85cd009232240008d9b009e039c5aa823704022b9a006ce11020a38ac2d98eb50a6a00346ba840d0122362a006c59d1c56384421885b31d6a11b429a800d01e6098c2bd89111d5601544a7457b9c56340c06a895f1b35098e24e85b31d6a3844715859d0c1a098c8768eab1b360354488446d8a6a318c22c857b122218a4755846d1b3515ee082814d01aa366c1988eab09c2284c00781ae801b16cc75a814d0b3a1364293927b13b643643e98b570f961f143e68d9b001a1fb43e8881d02fa15ec1d08ea3051239ec1b482211d2d193e12e80910acb115487780b086e33acc2668ea709fe0dc494585088a0714d4048947e86e313fc6f98eb309b216140fa8eaf0ba210841b8818d1d56384408287570f8a1f245f188371b364f44876808d1aea097494144ff9a06041c0af8f6d0dd213fc83b82bf0c9d13fe0af81070b8e10ac7ae916e86e316ec75784210a0237cc26c859d0846371c0c683711c223a9c27cc4cd188d108e267856486e3108c2dd8eaf084214046f981510092015426c818d1c2204143ab87c3033237a46ba8201227907d62c2857f09b2167468185bb1c560dc4032841b13e23aac6f983cf09fe13e44cf927b08d644ec6e38e110d9204240fa818a86e316ec71583711aea43b42818d9b1b8e035491c43718b7638ac0ad859d01b6295c1b881b11c221f6497c8be31b364adc38c8b6e8a071674681819321da38446cd80d524f6140c6f94b5b885616b45ad8d75032638445b48eab0836137c6238a7b0ab6153c82a9351275e151481e8c0896b716b40ad8a571c224be45ad4a5782b616b406d81b10fb22e3c75387b90fae1f0c8638dc714ae37cc082927b247a13647558b6988d218da281d077020e057c92684fb0a062da25bacd7502b616b406d81b10fb22e3c7538b751c222c84757842b25be39aa5bac19516ea37cc52bd077249a1c3c27d8a56971f107c266926496eb056c6ba80db03621f6c5ac8ba91d561f5c5a38423079e2dd426c86372452116461d4b7582b635d406d81b10fb62d645d48eab0fb22f8c3eb87c316ea1d5a5aeceb30b5a06b475a85cb16ba37cc26e8aab133e14246e38195032635d406d840d00821f5c3ec841f0f862f8c75391d916eb2284005807d015d2d7675985ad1a06043c5ae8dc7032641dc926815f1aea1c3c26c80db0082106c75584fd16d30b1c0954b5d835a172c7598b518b5a2d425adc9991b35285650a87d696af038c06a8eaf002e366a5aac421083210747598eab1d4e11dc276863696a3133c54e4b4581c6036c06a8eaf1aea47346cd4a579a0641dc4fbc2c71ed927c620f841b1d4e3aac1e790ca8d73034407180cf08de3aba18acd0302b605640a681531d663a5c6f98dc720ee041c9268321062a1ae427585de851b03541468d9a8ccb10ac9a88d0301e610ac36187fb0cca4c124afd0010d864352494c071010a021c6f44925829603fc4fb811f04021f046dc885917e63a9a35dc22114191a962d193ca8bdb087c1108e970436398c10a8e7b035a37dc75384571aea14343f287bd14ae371c72492f08a1b435411c81b90a1a45346e3450da1aa067c11c8e9f05aa42f21c6ce5716b6395c7194365924a36120c2c4cf03090d7e03a911a84b31d145a6422b8ab62a6a054d447015104e613c8dc28153186c49486191bd2257c30991710e0214943c08b4513e231342e8808b16f21a9434c80a904563db409c81a516264f4c97c931f1eca0962115c6a50c3618641158b131eae370a115c6990d3a1a9430d861901161c041f8835f045617b49ec8be50d750d7e113869d0d4a182c1f8891904d6118c804838d22461432054c6990d3a18643808b790c36022c30583f106be4eec48c846306ca2f9405486bb8d7611221b2c6a507e20ffc09d83af10b50d7e34c869d0d4a186430d808b0c160fc41c787fb16a224641b2835f03463d5c42d4b518e022de423180a907fe3db409d81a320c2) (ReplayFast.packedGroup 6 0x35a42f68a7c845b003475981230b663ad429a8175012a38ac0008df30b3a340c22c822d1b36025c9e584610fae3aac3e7914701fa05ea116c16501da43b40678027268e308c7ae81a309d627da091c0951c56003475980011be6167475785cd164213c46ba812308b205940a090ed005e49bc6974123812a38ac7578a090fae2d1c2ce8b211aea038c2e68175001a3acc0008df31a0643246cd80e7245a259c97e81a504ce435204ac00d1d66170475785b71d6a00046f9812309ea3aac22d8419009a148c028859d045a14d4708818d04e6371c96480371b361d8c04a8493269e21041008be308e24ae46ba422d801a3acc0008df3024613d426c822c84e7200423e422d8b823abc2db8eb51d56116c20c80011be605942ce81bd8af2219c41292b5251a4a647534123801a3acc2db8eb50b8200046f9816500a209bc70885350246371c080918d028a00b45bf8185800237cc0898eaf1a06193c6ba819d1d3e061452086e90ebe08b20c2c381070628a47928abc824700049268df2801b00046f9800d1b8e49340008df3001a371c091851306e213640c2859d04e6146c20f81bc84e700046f9818d06e2384475a85350b3a2144430855d033235d422b81bd89fe3a9a0c2c0011be600346e38123031a3844289859d249a16ec26c83711d5e10840cc851b1aea214422a825d2575048e0068dc70a2600046f9859d1c56172c2e88b4513e2048c26c83711665048e0008df3001a49346e340938866332a006c513000237cc2ce84cf0246058c0498e2b0b9617445a289f1244648e4080800c8127048c28980011be6014468980011be6048c0b184cf0b3a340c2dd87a31d5e10840c28e11218e040491987b7012613643cf8d7520d646340a2802d06020c7473d804b037a1e6c10185ef1cc506f673d8d030ec632e487689c508f206f473141858b763abc0008df30246133ca3c840b0b0a11b2091c4cf1d2e06148638e11024609ca236d2c90ec5048e09182d703223a7a205c0011be609bc26c8161021e16742dd92c30b0a3abc9648d2f191e025622a809484e7133c28980011be6167471585cb0ba22d144f881b128e61f6a0c2c5130b3a1ee43ec81851c56172c5a281b0830b3a5c0c28d750f7a1f940008df302c203bc139840b08662d9c6658201043639ec731804b05b2489c90e90bd0bc63a9c11c9304881709cc0008df302c23a5c0c28d750b3a1f0442c87bd006e144c6818eaf0b8e108458584d904de46340a28e11005e102c02e823713e634d419488bd065618d2205d29f033a3aac74f804d1abe273c753910b1a6909ce74b81851aea03bc0008df302c216743e088590f7a1f943db879f0f9e046c2898065161613641378e11020209cc75785c70ec64a7c755918d028a06746af802d0602424c75392cd0e72398c4e28e7a84e703bc0008df302c210cc2dd8b6719963ad410d8e7b0a6a398c2868d611b350616267859d0f8221643dc87d910c61ef43f287a70126061403280db01a62c2c7158d9b09b216ec0158eb509b63aaa0c2c433015a00046f9859d036238ac0b085bb01ee2d9c0c28ccb1d6a086c7088e7b0a6a398c6c191f30abe0b6491384570482196a0c2c43302c203dc5b38ccb043639ec73182d9217a064403e40938f8221643de87a70a2600046f9859d1d5e1744210845502c22c2c312800d89b23992000c001001a024c6e3818504ba11b20c2c59d001a061424c8eb30126371c7578e1104e63aac20581991aea024405887a516b22ea2205c45508d909ce2ce800d030a126475985c70126371c13182731d5e108427c8e1084c73abc2108e1109b2137c75581991aea0974048845501621e843d58b47108e098c2498ea708b2133464583cb26250226044820108160f2c6b344998126371c0c28e11020a003475785b71d6a14d4327846d833235d2049c1851c2200347578093099e3acc2db8eb508da3aac22d84e125624304444446d8126046c9458e4881270614708814b020a0034757859d023e1edc3de8b470f4e024c75985c708422fdc26c84df1d56098c753844f0c4a35d4077929f0ec624a44924263a44218dc6cd87632555024e0a581851c22041408f87c110c60034757859d0b6e3ad487f8d8309c2113c0494185830a07d60c68dc6830b003475781f51b36098c0a580ff030907d6131800d1d5e16740c792c91aea11640c6825d1b8e052c07f81f51d56106422a84931e5e047a0fac1f504e74a2c753426383ea3a9c006818d1b8e133c75985b7085a098c964868d2579098e0c68dc7099e3acc2db8eb5001a3abc6cd876312e63aac0fa8ea7031a371c2678eb30b6e00341e7826309b24afc9374263831a371c6cd800d1d5e22243e28be3257202520fac3dd031a39240c68dc701fe052c0068eaf0b3a07d40c788431ae907d622c92c91b36061604a8013a21a4ae2006c59d0b76170475a8eb302a213740068ea7099a107c6d98e1122c2004c8d48457012b063c6ba400d8b763ad42e08eb309ba00344cf8dc6801b003407b81671b7202546018609209102562dd8eb50b823acc26e81511b3606347088535284100362dd8eb50b823acc2ce8eab0836132c6e3818d0b763ad42e08eb3025a142426e8e110a6a1fc42a18aa8800338ac00680010b6602547598ea703ea2da45ad8eab030a371a000c0010ba102560068e2b029a)) (q (ReplayFast.packedGroup 6 0x137c00984d121ae368a009c43301f2131c6c380ff1b1e004c5fb41458836363c0a98347006a017410387950fc605142688da321ae364416c92270bc645a20a2c05d068e363c0a980350f2a20a45f182370f7a4bc43cd8e471b22002c169821b015e08e419181e51b46178c481412d840e0c1c473410389a2031e3978daa811b0b6c00440138b3a16c42838da6801b0bbc8cc4001818e38ac0068df302063acc0a88145025a371c0c28eb504ba137c75584cf000238440c78c971aea08b46cd80131d5d00060638e2b001a37cc0818eb302a205140968dc7099e047c3db87cf168e097426f8eab09b2061475a800104c61654299817b191202349e88d9a84c711dc139425d825a371c0638e2b02063acc006899f1be506160968dc702063acc0638e2b001a37cc26e899e825b00040638e2b02ce04b40c2422d818e38ac07b800d1be6000426f8eab084a11a4253412d818e38ac0c68e1102063acc0068df3090e16ac11689d704c63ad2081c0c71c5605bc000915b04ba031c7158001020604b475785a11d6a115418a84ed065a366c69790f0865b031c715800124ed0c560638e2b04ba000479c80011e55097674b83151d3e031c715816f001a37cc000825d1b8e0b5c651937f186e1ef46bb8e7b0f4e0cb475783571aea0d8607793aa86af4ae41448d9a865b031c715800122b509760638e2b028a3a5c21a800d1be6053c096816f000206640c68d751c22024419685350a963ad429884d902621f145f18d090162366c96f825c865b00040638e2b033235d40c68e11012205140068df3029e05bc3e9817b09b21f5463b87a71d4e4a1c0c24315818e38ac0068df31d2e053c09680c71c5605bc000819b033a456c93b8dc71aea05140c88eaf1b36004c70885490c9d04b60638e2b02de00040968185a2b63aba096c00111ca031c715816f030a3a5c18a8e9f025a03bc0cc8dc705ae2bac521412d800204b218ac0c71c5600040ce812d825a35d20c2c001018e38ac53f8455020735d40778f38818f00040638d7502063abc6f2812d88aa29fa081c3711d6610c408185a31d6a000496f8d9b018e35d419680c71aea0dc4759800108ae07ac5838ea68207040c6e384991c2206542414103818e126470883711d6610c40d6811b0356040c6f981192485040e1b980c71aea036c081831503621f643dc87d70f86126470883711d6600046808cfd025a03fc9368a15025e476400484d502e21bec15a8e971aee1ad41dc83611f920d5c53540c789fe132c0638459093238440c983711d6600040c18185086246da0c2c4591b8e366c06a83711d663abc6f2845f1a5e3ad427691470c6e37cc724926c818f126470881931b8e065c6cd80d506e23acc18a8001018e3ad435285a30fae2a445a380c50016488c7528e49264a3c7c0c2884c818f126470881931b3603541b88eb3062a493c6f980c7030a3abc32e8a08818f371c06a83151d4e2b0406387b689971264708819700023a9224cc4cb093205d41b88eb3062a06b40008d030a1a35d40d181a709f237cc08285431d4e046463b45438122497422b87a125461f3c2a4817a8a1b12641b88eb30a1a40f49d48e49033e4b3a286c00103d513fe00090d51e4a07aa265c3711d66000468184ca89330dc475980011a061264265c0e301b603547578d751b3610c4265449986e23acc24c816b06e23acc0008a9d1bca10c4298811908f113e60b5924d20ee041c7b68f5d09d60b1a265c95f237112666e381012446494c3db8b4706e23acc0008de50b4610c475a92df16da366a1b8c3710907000423cd2cf03d511b608392c086e30dc423c846d01aa366c04d86b888db120c23c846d1c22067c6e385ad1931120e23c819f099e371a23cc46d06e206b40008b75034511b6000819516a2371a1b8ceb50b4e0c541b884d909b63aac23c81b10fb21ee426e8df3249a371c2898b5d1c2211b4929447981c60354757802b1b350dc62898eb50b4e00041b88aaa88db4a2ca1d440b8f9a1f0c42c87d715de147a1b8ceb500022d740bf927d1c210dae24189da85db0c1c172c14d219909ce6cd845908d243243b18eae845b13742d289d683eb0b4c51541bd8122284a0dbc04d0076105c94e4185800233cc8e0867f0cc905160068df3020a03fc0fa8e10812b0464670400d800227f46cd8161000206dc8ad80d101de3abc6ba808f224e4ae2000c0011be600340a28eb302ae371c083815d1d2e056c7158095029204ac891819903361bb4172826925823a7c1b58962828b00340008df31a060514715815902a63a5c6e38107045a00340a28e2b02b23a5c0008df302a6371c0838d431eda0bb43174145812a38442db8eb50a6a1704757800d00d205240008df30b3a051426c84f51d56116c0de4145812a384475a8535001a05240008df30282051407e81130a82061204ac273012a38aa139c315001908b627b812389d60bc204ac00d000237cc0c68801031e371c6cd8d7502ae3acc92785c11d6a5204757400d800237cc0068eb3024638449278eb5012a38ac2ce85cd0146366c9e587d70fd22d1c419810f02ca427c8a384d91d56118493981d70af235d47538533032e2d342f5874e8147043c80080a3248648ac7ca818b275a2d32091c00d1d6600046f981650246167404a8e2b0b663ad4116871f1b36005c076853502ea) (ReplayFast.packedGroup 6 0x3e84391825b002e18fc0a2425b88f6192436a41fb9f22085434281fb04ba1ca4397825b002e49d4175828284bb13ac796425b8d7a13a2065c4351f22085438586852716149c24f80cb011509467c88215140604ec24f89828483366422e8eac847f0e7c8b3422d8dd20b142ef41e597e20aa20eec6e3262906f645e85de83370c6c39840a5814a033a0c2c289015506063b7876a828b1a0c27b907282073afc08194471585040e75f810313be2b1a081c10314d6060475f81338dca419a091c3ad1975040e47281eb17da2c42063c10f20dd02d6323850e813f17c45c888fc812b041c0a192f30245004e0098da1013e066c6c08095060202d204ac0551b4a004c6d0819d1ac606446c480511b0e066c6c0814b037a36b403a91fd099e36ac2db8094813f004c6d081331b3e31ac6c7809f018e31846c0409f80e609440708deb0002096c04f40c780a2361c07f8037029a02d418091fd26fe04bc16981850f9102d60998d9f00aa36940288d8700e201cc1a782d3028a43ca009c10306f2040c06380131b1e02d40c781dd264625b42ad897083bb040c1c280c70026363c05a818f20be2402081c0131b1e02d406386ed031e040c82f897e82070ddc0098d8f016a06646c080511b0e031c37680531b2a009403a8c35123e36440ed8a0707da268c6d183df1391031e0098d8f016a063c0cc8d8106e604cc6cf80531b2a01446c38071004601cc0638c351b22077469c8f250206079444a897e83cb0db48198311189d040e0098d8f016a06646c080531b2a01446c380c7186a3644039802303ba3c941c189431256156c49840c7816a01c4037807300ea08b205ac0c727fa358c0098d8f018e0d7c6d18457031a36241bf81331b3e014c6ca82d305de02d46c840c79ac63604063802500ea0fb46c080511b0e014c6ca81030be23642063c0511b0e014c6ca8d63020636440098d8f00de008c03980c705a6079411c823f03be000430982b0818f01446c380531b2a040c6c880c71a71079602a8da51b46105c0288d870296358c00487b70f7a1f0441987a710b20e340f28dab09be134428e41e580aa36941e6841700a2361c0998d9f235e11640a283f88207090461a40c79b4601446c3814b01fe04cc6cf80551b4a178c081808d9a7e047a009c373035a004c04693fd03550236009808d1b2201cc01181dd04ae0f04000408d802601446c3814d00aa36940298d9500e201cc01c8203018e368c0f293fd1b0230d404682390f7a35cc3d48da683cb014c6ca801300a2361c6b18241186a0972063c0531b2a080c0288d87029a01546d2805d082e031c6b1825104821eb2063c0c71b02004c9fe40c780a636540288d8700e201bc039807504c1004e0298d9500a2361c038806f00e601d40f28d81002609440708001018e3644130cc35045b08e470440c7803e351a009c2d300a2361c0f28d8100121ef441687a70f7200dc0a681ad0266367c02a8da5004a01741168d9104c21e548858da30026178c08189028027014c6ca8205000204cc6cf80551b4a008c03981df217608e46b1838d0026031a130c0551b4a009420b8262845b0b4c0288d8703ca360400487bd0fca00dc0a680551b4a014c6ca807100e6017410181b90d2207443d482371ac6178c6d3841725da368a0f2c1e500a636540998d9f05de364410186ed0459095620c8d96845b01446c3814d00aa3694012807507d21d740db8da283cb04cc6cf82ef1b221ba416980551b4a014c6ca80511b0e01c4037801f004a01cc03a825101c237ac0c9800124361bb46c48da3020a382474a875d087e08e485e87e10f86276c91e84e11b5616cc6d641858266367c0298d950046061439782031b5636442688314830b01546d280511b0e052c0998d9f00ba08dc20d80c68267014c0288d8715c608b412a8133030a3602099c2611ac600d411680551b4a00940998d8f068e09cc20b8da322160fbc6c885e303c909ce116805300a236546c3814f025a04141df8d89032a3682099cd63045a014c0288ae31b2a081c6c3814f00aa3694038805d033606346d08d89037a04146d681330f860ef40008fcd0b7616dc6d38dab084244f2130c199033e0b546c74255804601cc16982731b22077412a826104ae36841de800084ab01cc169802304e636440ee822d00a601445718d95040e361c0a780551b4a01746b182db1b020d7416b87c91b4209540008c9f082e0c569668da285b70b4c9fe42d5877e3682139c22d00a2361c0a782d905aa36046d0819b033e06546c78d6304a236241bf927b13b61f4c3e2854b13d908b611682d300a2361c02a8da509c236b426f8dab09b20ce4038802300e601d429893fd0b6e36046c782d905ae46846c8893b1b41098e8858da2845b08b413180511b0e014c6ca822d04e620340e1427380aa36946d3841900a6014457188bb1b0e13846d684df1b563654103814f00ba1ea411b8d8f0b6e2564248894c84c7369c02a8da500a2014c19c8d8709c236b426f8dab1b2a081c0a7870303860ccc40682bf11721ea46c785b7123909769fe8d80845b01546d280511b0e137c6d5807500e213642708ae51b5907960298d95037201446c38ae303ca36049fe82d3244e1f843cf836883cb0b640c2cf7306b9051626f80c6802710cc100841b028a08141018d9f0002364407c84c71b0e))) (q (q (ReplayFast.packedGroup 6 0x508a001c0131282000c2dc85bb05b6007c47940038026000c02282ea8007000c4a088d908b2004c037807509521dfc16b88f2800723544a08013093a015400180710042014c011812b00a2250400985c50089014e029874b11e501560298941002616e42dd8b4d003f000c00980710042007c3768f2502564ba40d140539282000c9be88d480a3256c0d2400385d6014400182eb0efa014a011c01300de01d4011911c80a7004c029806f00ea172c0c8874f0ea2008a029c5bf0089000e00985bb0b7201c4037807300ea000c73788e1062201c4037802107221bb4792894680a3004ca238bf08007158c0ba8003031223341d082ff11e601447e488b528be2522028d0a720c623141ca88c08007000c1624025a7c22212001c0030eee1dd4009806f00ea12b40f286890ec20092001c941058a004c001806f00ea0bf4254404f9d0a0c1c75d402580a6013c039828f0532089c9a140039892000c009849d0e7e008400f80250892062c3258053009e0eac1474003a15a45c4009849d00061cfc038801f0dfa31247d785bb0b6601440d382e725d10146012802100a21ba41c9873109860b8c3504051803e009422486c30735000ea238f25002601bc0398075056212a402a8053009e1624001404580de01d4a23943d00472e1c2544015829e04b2009c9410482004c00a82db00a223bc027805500a6011479289a30cae008c14d8f4117f60a3c50889b5073a3e4c46988b2804719cc02a804f004626d44868fa70ac6220c78291791f72259477e8a108047008c196405191de01bc00f802500e601d415880c100020a8436f891f207a0fb46994045808a3c9450d404580de01cc158892305420002011c581055100560098241002a008c477901b00a2247402240518b222352022c09d137e040a00ac2410026008c04c88ef009e0154486891d1ca60d1c1918705008a008400f8103091a3bb445b88ed119a0fdc1fa88dd1362392c43d88e11c3223240bc8177002a276a011c02311aa23bc0288055009e02742e8807b11e624342c1874a80a30154028858725ed02661d587bf199e1b1a011c5890551004e13182d5002622fc02a804f04e626dc3df8ccf0da20e844b7401385aa098c347824100aa0094027807500263b8c77084190046376c0dc844f07d23b7a011c09905a6098c1208ee300aa3b8420c804f002603640288dff00460b5434780090f7a20e424b85590929026613182411dc6008c16a868f0c2602620dcc0d9092a20fc4208b4717c6432495b8e17032635ea04ccd391cea014c744820300720154770804f002601446ff804501324ff46ed409981b2052c2c9855909c5008e16a82630d1e0904038805500a601140108025009e014403a8013069e199c9f188bf004604ac69c83ed1b7e0d5c6ff8ee31d123b846ed8e751dbe036420c80ff029606e410183cd0f3601b43ca84e30f0e20f422583df08a202641fd8f0b14150d5e1a788bf0cce015402787bf0da250744b783a1136d0d3e027805504e626d21a3c04f00260154028834685ab098c12082d4868f512c70342d5809e004c02a82d5117e01c4037807300ea23dc3df8ccf0da20e8446642d59dc6117477042638482015402782630ac611f44868faf136e0d1c4d685690ada0b521a3c5631f5e26dc054880e84c70904562824104c6184c1ce83471346265c482866727c600f449585e512d90d1e038806f00ea01cc704802507da0904699426384c601c4037807300ea23dc1208613068e23a436c887b158a23249c688c0868f0eac4664323809e004c02a80531d161174746431b8d02264a011d3e30046009479986eb07324cf2131c263009e0154a0e844108fd098e18d8323288e098a191c31b288e26d4054831b0c16511c4ee8a11073a0c8c4598fc711310cb64f7854f13910c6e18d80a90c160e7419188b31f8e0cb42ad89c1134e31044dc432d94f6266c44c898486473ee47cf89ae863724fc08142738f7e5072120c2411281098e4e4875913f10906120827304c61df43c088ef11e619542b18fb9115e1e3445988691f8e19dc2fa802500e601d43498bef064622649b8832d06364d8c30e431b9216243c2bf831a865b449449543238536449402a8053009e0c8c1968bfb12590cb6012832d26c62422196c29b00aa014c0278bfa864717d48dd431b8db61544828891284c71ddc131427384e623b218acbc711062fba188c8f30aa22362120c24105d723cc16dc8d905af156c46842d593524bac4d5424184821dbc162c07100de01cc03a88f684e71bfc6e542418efa013c02a847d00a209044d389ad0ef626cc162850904e614544d442c5934e522c97589ab0a9e2612139c04f00aa11f40288509135215b47308ef284831dec372827304820b1497590671216244c2a78904858b013c02a805106ca01c403a85311b520b1416a848d1dd6137c833890e858b419c48a424184e601bc02a805100e608e41588241058a144c28482d7054227d216bc2a105ab276428a89c2858b01bc0398239056209cc1208055009e36a4a4582a125d627d44e1854913d509ce2b785770aea274c97589e28483015402782411d51098e99b89cc84c31a3c37e876f00f609743b3867d013a049c2328dc284bb1bf43b7908e84b712e43a0870118fd07ee0d3940b0355032e06586851f2208540fd941302ca) (ReplayFast.packedGroup 6 0x7443f0883307fa347c1dc8a0d01ea32ca0dec051063a341419583270602016461785d90ba606f42ef82c7117a3db46668c7505b207443f18809068106f61958327185e1af40de80731a3e10a44bb41bd865630bc0de8d2301c6220465941bd842a10cc5b38cb301aa09ec62f4073812a349c20d804d00a20c746828059185e17642e980731a3621bc63e8ccd1eda00e463a879505b2399a039c0951a4e106c026830100b2175c2e9803b243a01b4406883107ca13441a08c2d18e9014618e8d05041633340de8113185e0834677886f1a3606ec13e86bd00c60cac19380951a4e1cc41a78d1f03be0924152807300a213646538ceb04f6348c6a78c5e83bf06ec10a820f03be057c30a8210854b092412093408423175c2e9808b1b1a008c6918c5f01ea03c422e8cb3188616c422983e2812b059404a821105de337418e8d052126082c1068ccd19de10d466582a523310bbe1088207092d084610882ef012a100692181a484230bbc18085d90baa084466e81ef0fde20f404a85d709b213c427a8d2b1a3e4acc2008d2308b2118462f90ed126e0682177c3010bb217541088cdd03de1fbc41e85d705de136427884f51a56347c9598401086a348c22c84610b820ede96e8c5e85df0c042ec85d5042233740f787eb0f72025463a826f194e4d1c177802f09a64a6468d4211863a0ca46828d17080a32cc254826f194e05942eb85d5076e33bc69680f50422170c60082cf13fa347c6918cf718bd12b62698ca48953101465983291a2e0c74682809518ea175c2ea84d909ea347c2548d1b082e0ff441a88290163134c05844a9885a126424fc3b719dd12661088054880b0ca468b831d07723412190c0e301c2348c6778211059d06f66178207041633746668327065606f2177c0592211084e96680312215033e10282b119dd02c60b285d70ba60f946bf84151a46170407b82730bf902567b6809500be341418080590bb2175416980b119ba201c0f740b1985e0cac16384eb2499025602f8d0502ca30bc100820d040e082c6778cdd199a0b3c193832b1eda027c21a88fd1a46346c0118cd509d603c47958c5f0426310c2ce84051a3d01a61dc8d1680cf038c67a405f86320c748838f6c80b317642ea806700b232cc0a98159029a31d46828c8d00be0c0418e8f6d19ba43dc067405f80b232cc0a68c8d02a631d40ac8d0502b6349c0a48c2f012901660348059018e32340a5818d18e9016603480591a0a05540a78c7520ee323202ccca700b231d40ab872f1a4d0166034806100be016461785d90bae0664621809120ee32340a881051a4e1e143d0925d0162346c22a88ff0b82348a067c5d90ba6033a034c06100ce17642ea830100d2349c0ab815102ba31d46468d05031a041c18e8321194e33740f787eb17c61262067c2d305de033a24ccc2f0332310c04880b124ba115468d8d2310ba0bc2034c069191a053c24bc72f1a09125604884918332310a0f6c097021f063465340cf83a23332034c30100be016403385d90bae17540678c5f00d203f40878107194e31d404b81550f0e34143f5831d03de3372034c30100d2019c0a48c2f0bb2175c2ea918d228e3d7426c84eb1a3e0b1c1fe883b0fda07bc0f640cf80d2019c0a48c2f0bae175407480cf231a451c7ae84d909d6347c16383fd10761fb424881ed99ba0c746828f6d02aa31d2067c06900ce05242ec85d70baa009c08380cf18ea11640aa8d05063a33740f687ef107a0fec35d8d1e892317642ea81ec89070d14490447f8cd21a047d788bf0eea182c1d68ac515ea10cc80541278ede01ec4f38127137d11f629285c888f7024406f856488e304145964465898200ca228ca49039628ca225c39f06764e5221fc43f180d032e2c280cb230111269cd8a790892154c6034449a736178c299843f865a04cc4674079844a0adc1ef8b430fea01e443683b727850fde7ea81f71fa20a4a1faca9b07062a7203fc9fb00fd0cb654d8383134a2a7203fc07f236212a40b685d0810f0cb4043827287331a2c1cc916d02060fbe2aa8a6487db1b6c53243c1a2da040a1ccca690a9e29921cacfa116e50e3652a89d123bd0e0e2a58a7886ff0afc374924d11260c847a843718e1e0b1a1b6c16122b50da6a1385d086cb161c38387730eca18cca1e435f875a22fa18ac67306290d76338884523910d5e34583ad2639094620485850196094428440cb8b0a032a09ac14d182a04d2065c40901950d3e26284290e3a180427e9012869705941674347a68e490c260941a845b1dbc4ea82608007000c116401180060042196c00316f10c8e0018d0e8623000c9fd42eb80060d2a041c00301050ab600182ac859b000c16642e780063a1a171c0031b890b6e0018de8846b000c11a42d78006324a16ac00311f10b3e00189e8858b000c23842b1800625ea154c00311e10a660018916852b000c60242738006309a131c00317c10906001899483cb000c5d941b980060a520c5c003171105e60018b7e82ef000c167412d80062daa060c0031681026600189c68117000c2f4407580063e32039c00315fd01c60018ae680df000c56e405580062b62029c003114501460018a16808b000c44d4033800600ca011c003011500860108a5d05fa040c37e876f1e0629542a58a4c80430bf47508102803f19cc34a40138ca6)) (q (ReplayFast.packedGroup 6 0x1b403a805118be33bc0478c4301e2024c68280110182348c2138d1f012b11741fd4093805a3234103838919ba09e468b4063801a32cc41887c1105e1f9c0168c8d00c6038406d80e319de310c69180110012341416981d10762333203ac02d191a012402c806d00a233bc03a827f1a2d01d60168c8d23fe0c24034c27b19b9014610684968097036c0c98c42808f0034659882910a2016426685ad17e50036413803b0096003469384d1008e31d2006c82f0fda01a441587a51062209c01d802d191a012402c85d90bae0144691807501a203d407480ef00da33bc62f8c43019e083410480b3011e33746828ccd04721e1400680ff18e901d60288d2302de20bc3f68069104e20cc01d802d191a01cc68f92c717ba34aa039c831005a32340248059084e3004100806d01b2039462f8d8d19dd01460b7882f0fda209c419802d191a175407b84310b82338426c8ce71a3e0c8c665805080d300b464685d5083e107420b8d271a46347c0b780f701260c8c028d26719ba34145d28ccc809720c43e0802d191a012c88a8c748097209c01d8047805a323402485d90bae06640c68c43194e02440828784805b014404a8051008e031c6538101005a346c02c85d5216e1364025883519ce347c27a8d2709a244b4108404b808e00b468d8829042202c469340479966014483b80471a4e48ac0d24047808e014483b8c75005a346c02c841f09a201cc414883110a21f0428d925309b207c2023c05120ee31d40168d1b0baa011c693841f0b4e13440398d2b104e20c441987c124a64c0465380fd1f36051c26c85b51a3d011e0288c2f00ea308a016c05120ee011c6778069216e41bc088804b0fca009c016802f18ea30bc09b8d0505ce08340e892cd1999012e028806920de0444013802d005e42dc0258ca720ee31d461787bd026e341417392cd2476333209bc4bd0d4101a60238cef185e32cc1dd83c31a2e341469687152581012e028907718ea00dc0238cef00d2348c0728059018e40dc9158f9b1966341469384d90b620834210813d10ae21543f387a9046e074468f804b199a33740dd91a481034a2c68f40698856011c6778137196601a40e08163010102fe2eb85d5083602fa0e0c05120ee008c7d580f3034102161e7846b2276469430081c108c61782040c3c31a0901a6042808100a201a209bc42b00a205845b380f700d341dc03482d71a0901a663a85d50ba6086c0498ccd039e3372023c04700d232cc0b0808a812b41dc63a40758d3634b2034c04700ea341402880691cfe31d404a8d2706961db41008217194e04dc6664095808e01d402880691cfe31d40ef84cf01f234b43538c5708b207bc04a41f19f36329a0f7cc751a0a17642e9841b1a3e228487d8ccc812b01642eb85d50a42213c5ac88330fb60fec9e58d1f051a317a034c04700ea341404a8d2700d2077e2ce83371a5902560b2808a80eb08741074069808e01d426c8069012a04f602c851e812b31d40238059185e01ac20d8d1f079e44ec4508ccd03a21f8c3ec93cb0fe209dc62f40698a26011c03a8c7509b2215c42787e7106601a4035841b012901a663a81ad0bae175403483fd00c6025668f81d1079e442c666407582be022a023c13d00ea011c26c8cb31a46349c2d8842101c601a669380411965011e0348c5f008e014473f8c75006e04f46598d2300ea349c2d8842101c6025468280592282016461786cb0416081c666814390de3372034c13d19660254682827f00d101d66918051185e0594216821f1b1a01d462f80f11886077c31e814283bf175c26c84f109ea34ac68f8e350f6a4aca09bc13703a1073e16c9118827b03d40b0842f043e008a04ac051185e08743ff405180b20254693805119ba077c0b1813d1a36073c100820519de01d404580f501d603c46918cb318be310c2d88998839f07c463a8037027a346c0ef816300a2337402580951a4e0c0402c85d90bae17540f787ef0f3e1fb441e81cf0432080c677820f1a46108489e87971886034406c8db918be4a9c68f420f885603e4263420383be073c10c83010bb217540288cdd03de1e7c0f88c75006e04f468d83191a2e012c04a8d2700b24bfc691842b16ce0eec65941cf860217642ea805119ba07bc3f587e3027a346c0ef8163012a349c2e98ccd039e08e410184211a46022c1108cef1ae608f46214203860217642ea805119ba07bc0ef81f10fda31d401b813d1a36058c02580590f2e034416b41f183be014466e83010bb217542e981071eda448c1698ccd040643e209ec1df00a233740f88c75020e04f41019123199907c604a8d27083e014466e83010bb21754039882f0fda07c20efc05119ba025469383010bb21754682820703de1fac41481df18ea083c68d8211883e01ca107cd0500a2337410383010bb217540f787eb0fc6077c63a81d1199a424c10941d18bb2174c16c81d083bf34140288cdd040e30bc09e8d1b1eda06f663e8703013d04f618085d90baa014466e81ef0fd620a404a8d270bae174c09dc41f099a0f92039c5d70ba613441f240518652345c18e8d05093e06f409e813b0116348c02884fd0976347c03980d901be317c1c58c4280a3025469381bd0276022c691842109b2014410a83291a2e0c74682832b064e30bc2ec85d70baa174c1b885df1eda22f463a8ccd05b2) (q (ReplayFast.packedGroup 6 0x1cc71f80750e5e37640e48080810b072421680731c7e01d42d98c770b1e3764040cebb1ec20cd4619407581c6035476b82751b4101ce2db8ce080db06340bf8ea480d349cc6d0406388b211749648da080b3106c20f8ed3079e3b4202ac0fd117a0f7410b8d3101ea0ac476d841f00b237649db80551d7605b435d8ed300c619146fd84df03ea24ba031c31f0bfd01661588edb01ea059c083810924ce022c6fd8e151da63b5c13d84df1a9e368202ac2b11db6057419c841f01fa009c01781bb07ba085c6ec82e7276e46640f082570bc635e422b912d07cd014621082b11db5012e64d91088063085c02a402d8c86094c3fd401988621704670400d809600646938069005a32340188c7501fe003468d859d0eae1f3494580730836347a025c02d191a00c463a80ff0032349c03487570f8a003468d85d5009611640e680808097175c2ec802d191a00c463a80ff00c601243c3800d1a3601442158cf31886023c1db40318032349c02580311885012e034800d1a3600b4646928b0332064c68f8cb3194e106c1b5804a806301440068d1b015a01646668031043201b2018c0ad00b2333403a800d1a3600b46468c2f0bb217546828085221617c401883d3079e029ca0185ef1a3e177c0de841b009617fc41d8cdd0fda51ea042c00d1a3600bc885407580a2003468d8c2f040201b4682820d040e050c677406d82d2448c084928f034d01660068d1b00a210ac02c8209041633bc68280f90621016602c85ad196606340368ca680b3018c028800d1a3600b464680490bb2175c2ea80751a0a016465980f702ce063439c8ca719ba0414048878b17490166034806300a2003468d802d191a012402c8c2f01b602fc09a8d1f06020c1c0428cdc80eb01a4031800d1a360144215802d191a012402c829501a202fc040406d80d2018c0168c8d009217642eb810501224e9a034c4d900a2003468d802d191a137426f8d2b16d2347a031c00d1a3601442ea88eb0856181c7f84051801a346c61785d500c6349c0288037007223ac63a8ccd0dfe1c8c04f885280a3348c0368cb301c6003468d802d191a01642eb80511a5616a40d887d710660714040405180a2310c03a80931a4601b4659800d1a36018c693802d191a0164617887108aa28243ed81ab101604249a683eb05a6025468281c300d233ba04bc5af020502560318d27185e1f645f180b7199a1c5c47e40519a4601b46598093001a346c03a819318ea00b4646805914121f5c3e191ff00a2020203ac06d1966317c691800d1a36016450487d71066020420c80748127348c0168c8d194e04140498c5f012e02c2049c06d196600b46468ca71a46038c0068d1b00b2189c31680930122310c04a87d10b5e49ec504923509b21f5c3f480511a3e488431b8d2b08b214d42be917f02f90146691806d19660164071800d1a36018c693842d005a32340248255040201446f88cef02e209fc13d8264812b01b4659802d191a041469180e300c6349c0068d1b009201643ec87c523b20b9426c80671a5648846968d1f0e5a1064682833f0f29024e0168c8d020a01242ec85d70f0e1f640368cb31a460164504406d801a346c0318d27085a348c0168c8d009201642ec85d702de024c653810500da310c01a80df01221e1c04a8c5f01d2008c10087950832020204ac02d191a0414058406d80da066463a406d801a346c0318d27085a0b140498ca71ad64ea482a8f6b0a8a0a0c04a85b7001a346c691802d191a34ac444806d0f9a347c40e9049256211643048f66812b003468d842d005a323426c8ce10b6e34ac2708d1f0c2e4122049c00d1a36018c693842d005a323404984d919c216dc69584e10101024e0168c8d001a346c0c68c751a460204036c5d70baa316a031c0631966348c0498c75005a32340368105021d01b669180631966024c63a809518be01b4059818d092a329a036c02d191a13740368d2a816700b464680490bb2175c3ab87c501661e1a04acd2300c632cc0498c75012a02c4059c035092102c606c800d1a3600b4646804900b217642eb878701621f1422c845d0262347c26c8636812b024c0f68c748127003468d802d191a012401b80ff012634ac04a84d909be01b468f8c5f0c6e036422c80b1011e025c621818f194d02c62ec85d7204d02560168c8d084222243e688590b5604f2049c02d12d63232039c059169501b60068d1b005a323426c84df2442347a031cd230b62038c210800d1a3600b4646805903621f5c41980810097175c2ea84df07f9003600c8d270ba6175c006813a808f1c0429840198e5234b2006c82f104e20c43f68b470f82003420a806b083e10746938d23003231d402380ed01e6317c0618c4280331f0c00c4047805a32342ec85d502d60a546658d0528f6337200cc02d191a47fc004833b092d00360068cb3104e1f0c0168c8d008e349c0318c7502d6006407080e30642012c6778d2319ba329c00882ed1a09006601d8831008e349c0168c8d00920164036801900a233ba00cc02d191a012402c8831007601b410080471a4e018c63a816b059e348c00c8c5f086a335200cc0471a4e018c63a816b10561e944138833007601d468f807301e2006462140758bae175404a4063807620c40238d27104e1f0c419802d191a012402c85d90bae175407f878500c6) (ReplayFast.packedGroup 6 0x13d476940b1813600e400285cb00ba00e4200409f8072069204dc09b00ba116401c8e3f000a3b7408185a90b4e3b5c76d8431236e490c0d0409b807238fc0028edd01363b6c2d38102813711640028edd09ea3b4c22d84611dae17cc6d0408d81b603546bc80931b41017e07184210081017601c8e3f000a3b74698805d0b4e13e476d405d9a62493422c80051dba017476b805f1b42118476984fd014d017e01c90ed126e069a02ed24d0072001476e848708b63b4c27a85cf020500e60028edd00723b6c02f808d1dae169402e818d0136116422d845f1da6368427e80e91fea151c83b887b0b8e4ee204dc05d031a385401c8edb011a3b5c21080051dba16940cc8d7908aa037c607928080bb00e476d8dd902ae023476b8421000a3b742d2805f09b2147c4288be300ba38540c788011af24ae46d0405d82ea376470a8edb00ba3b72046c05f00723b6c0b08005011a38540c690431bb2063c2678d7914f2115c768842b22dd0236002805f02ea05fc76e853500723b6c02e8dd9153600e476d8d31099a3b442159055014d01960cc8d7880bb05d40bf805c80bf00e476d80051dba09bc70a918d249a044c6ec854100bb133c652405ba76e1fc42158d29094e4a2c1574057a5163b4a01cc0051dba00e41378e150a6a41cc8c6924d005e04440898dd90a8234c454d84d31da210e49aa40398a4a00e202aced1009b0f2c94c4039800a3b7408185a122ba3b5a013cd3109f10016002805b1d76017c70a80270b6e13c44b392371bb2055480a8ed3009a482476b805500720d846bc40559d76081c106820b01023a1474f8e7300aa3b4201cc23b1aca3b42013c005004e00e46bc80df00ad00e6013805d00723b4a02ec00502c24a7c9618da1005e036404d403980723b44002805b1d76017c0cc8e151bb23b6c0ae8d5f00af015c76b4039800a016c75d805f004e066470a8dd902023b6c26780391d3e058402b8ed701b236842178d8c80af16ec1b640399bb2015c032894b01ca368476b8c5908de4f42013cedb000a009c6bc81991bb2133c02f8e151bb2040402d8ebb02ba00e4769804d08361e6c106820b01023a7c7398ed10586178c046403980be3854080800501de016c75d815d02c24a7c04f805d0f360804506402780b63aec76d815d00be38540028161004e3b4c280809f2586493401780fd1bb2432c76b80630096114c768803901021e6a031d28b276d009e02f8e15006a016c75d8edb02ba00140b0922f1a62013420d8027046e1ef403180a71bb24edc91d90d71ce5029e92680b120ed018e02d8ebb1db6057420d8035009a009c11b87bd00be38548848dd9249a1364031402780be3854048805b1d7600140b0820d014e020474f802701163b5a031cedb0836013401a8ebb02ba428202fc05b1d760014137924f031a13642808edb0e863764769818f1af220046d0808f01a6133c02f836d1db63b5c5df845500c6323a02fcedb083601346ec80371d761d0c2ce85bb0c063b5c040802680b734c41ff40279da24edc6ae40059c7e001401385ad1db5009e927805b12ce48dc013805f1d7638fc69881a121da4bf423a83c311b63a7a02fcd310e4e1e8a02dc72f1c7e016c76980cf1bb2054c01b924f1c2a368402e8165016602dc75d89611d9a0504390802f06523a1494c82071da2482420b8ed711f61e2202dc165000a16740598d56800b02cc71f80c11da60014a3c8e1500b603ac6d0890702a6376402f8e7e80b738fc059800528f238540608ed31db6056c357847721da263a002c0c11da602cc71f80b71d7605640788edb013e03d423b9221005643b49268ed1276e3b5c6bc80bf00b6001207ac0c11da603c476d809f1c7e02cc05b805d249a02fa078ce3f1d7605640608ed30166493c70a86af01d7109c914802f246d039e1e180008183039c75d80c1249e38540678dd91c7e054c0b280b7233e06c47b087d7168e482476b84350436492401183c31b4203ac74f40e78e5e0302067c0b324990306059924d1db6106c71f815b009a02cc05b8dd9017e51e470a81b10fb21ee486340bf9bb23b6c05f93b70182020675d820b0101030676d8dd9006e38fc0ad929c817f38fc01b8ebb07863a7c0ad8fef1d76081c742827914ed02060408e72816702cc6ec84f11db61404769841b1c7e136491c80b781c6036c06a8ed71af247346d040b382be041c27d8d31027e02c61b88f6c814f057c0838d31040e082c7428e73117a204a04fc42100b2026e8658ed68127435404f86330cda43b42378b8b21da11bc76e8ed1012638fc0cc818f1bb238549ce84ac8127027c87680930002026c7a58e730412435433480e708de3b741988ed300020f0c75d80a7020635bc2d38eda814f0004070859d093606dc0a4814d02a6283c6fd8dd908da32e204fd0d5044e34c42334093a1aa34c404940959a62038c07080d51dae3a7c6d090d50127093412f8466810b37ec71f8ebb02b20cec09740819d7634c4103820d1d0a21bc74f4039809a01749108ed2802b053c024820b007207242db818d033238546bc810500ea00543ca8e8517c612644be407581be034c76b92df1b4101ce01c842d00e638fc03a8d310092053404280811dae31dc0b5859d0126385408483eb1d76082c94e4093829a012401c8b21253a35e41008209004603c474f4081885a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b5c266803b084a3b4c26f851c80771f143e880051bf6054401a8da100723b4420f84cd009a00ec3e4800b005e3b5c07b81670092008c0238201046d01360178ed7001600146fd859d0b7636cc76e40478fa2002c03280051bf60414048807502f614d476e4039800a37ec082802f1dae002c21581991af202440bd85351dba16ec96f4035801620640698064805f00bc0028dfb00be38540828487002a002c01a85b7033231dc6bc8ed11a66024494387a10f9e040c40d817a806b00146fd805f1c2a04140058edd0a6a066423d8d78805f015c76d84211af2037c22a8487177e017c70a92810f56211c2498459000a37ec3d287c7020a005491e8ed30c6e26047684015801606340178ed1002a3b6c20f80051bf6385401a8edd008e00e46d94047802a3b6c01a859f1db900d670a802f1da2005476d841f000a37ec0a884d9001600d42ce84cd0a36015c4288d7917c6016201ac0051bf638540828015005e3b4426c800b006a3b4c01c81991af2024476d841f000a37ec3ab91610f8a2efc5f1842500ea497201cc0151db600bc2668ed0806b38540178ed1002a3b6c2668005002a00bc76883cd1bf6041476d84d9001606646bc84570eae475c1f040158a52002c0c68e15005e3b4401d84d9000a37ec0248d31033235e422b80351dba16dc392803900ea3aec00a9281029e39cc3d286cb0062083400040358122041429a9240805f13640058035031a385401785c10b6e3b5c76e804709e63b4c22d92b110ce209402692b2808f002c01a842d005e16dc0028510805f34c40058035085a06340b38047259e01b40cc84e7253200bc1e8934d0a8a23f4158826900fa2bda01ac00b00ca001401a8edd1db613640058dfb031a140c70a4035800a37ec76d815109b2002c02b8d79006a01cc2ce85bb1dae108428d885117c6016402e407380ae35e476d84d90016040c5df805d085600146fd8151020a1d5c3e28be325be3684684942080bf0634005405d831a385201ac0571af200d40028dfb1db6054426c800b02ce01240c68e15020a01742ce8519177e03dc215802300ea08045d3878880bb00146fd800b031a385408280571af23b6c26c87570f8a2f8c0818059812216ec9428ed680af06640054039883e105c76d84ed1da5009e5b48ed08017002c0028dfb1c7e05340138edb0072385402b859d00ce49ec0d884d909be1f6c7698b590ba22da46258ed080af38fc01380391c2a00146fd8edb029a16b454e84cd1da2015c20589da80af3b6c0028dfb09b2137c77f8ed28073009c76d8e3f007216b408140399c7e1674013800b000a37ec2e892f91b42064c7008d78804f00e4768842d02d6009c0d3872f05c6370a013c0391da2002c23c85b31dae064c43881fb004e1c5c0028dfb1a6223f477f8e731da610640394027801616cc76b81931af2115471f80670b3a136401340399c7e11e4033859d000a37ec02b84d924f638540c9803880af002c23c85b31dae113c20e8e3f00ce16740b580051bf6053401c81931c2a48d43608e8104020154769845d00ba368201cc00b08f216cc76b8e3f00ce16746bc81a7089e10740028dfb029a06c43608e810fb21f7422c8be31072480c95c80bb1b420a7c8108e9e801738fc76e85a30016040a013c0051bf605340d8927b169238540c98d78801738fc03380051bf63b740a681b10fae1f643e18be3007213847698027246a04bc70a800b032617346bc925d25c23b42013c0270072136476e80051bf613847698055860200146fd80418e5e3d0c0274039800a37ec71f814d00ce06c43ec8be30fae1f0c0138d3124f604d48ec8e1501fa002c0c98d7924ba3b441f58ebb17ce0c1c76681391d09009e2e5800516023b6c71f8edd000a37ec0a6805f08163b5c3ab89db001638540c98d79081a036c3ec8b4900822f8c22b8059015e3b44885850700f9001602b8039000a172c02a8027153901a60338e3e80af015401380570a5a2a7202bc72f007238fc75d815907863a7c0b280391c7e001476e808b1b1a0b8c76b8da11af2023c1864055807238fc00285a31db9009e01c8e3f000a3b742d1802700aa3b6c0b28ebd00aa015c76d405d886a37c202bc0391c7e019c0b2852d0e5e3aec0ac83c303623a7c3eb8d8d05c62d1c0348d7880ab00e471f815b0a26009c02e80051dba01549db8eff1da6106c26d8597109e20cc1fc83cb2525015673f908d1ed9009e6988055011a3b4c28284fd00ae009c9db8f6d020e1ba41788730804f001476e80391c7e015476d85a7004e2a72034c05d00d1015e02b808d89b2017402a8edb083600e471f815b000a3b742d3851f109e20cc1fc83cb03ae4a4c768406781b602546bc40559a6213ac01c8e3f000a3b7402a85a91dae019c75d8165007238fc04580e680cf1c9c3af814480ab040c013c0391c7e009c6ec8153000a02342e784f51da63b5c26c805d007238fc0028edd00ce1f5c41992b500aa49fa013c08d000a00e401385ce811b00e400285cb09b234c427a85231da613e404f80391c7e34c427c8dd902a60594046859d00ba06c405181ab0fae1f646d080f310662d1c3dc80c50046075c0058ed1023a076414c8f6080bb017401c809b000a172a02ec05d016602c422c80051dba13d476984611b4243b449b81a8816702c404d8039000a3b7476b85cf08b6) (ReplayFast.packedGroup 6 0x1a741cd88230312068a028c781189a0d34139404f8c32186c16d80a90f021744251869d19d6013c624861b025a1a041f880551046014409481731f36068a02ac98903160eba028c0a90f021744251869d19d6013c624860b08861a04a2383f11046014411a818904620e744a281a30526046c0f38037005a015415a833b0ab60e1c510405595622a5420789ff159d01461d7839b0902407c0d3404f8c36182ca23859b0dfa3e3c0ff8dc3010e0e6a026c6190097186c16d4049894614bc13940478f020c0a020c39b06f6001201dd3130c0900e607b915d05a900de52380359472156c51e4031897e0f6a017cb4d0b0607aa016ca5d149a156c528402b872a159a013c3a5196d008e31d802c803319ec59840158e820b32008c7331979003e0998a1e801715a45c140098e0204643984005801e01a400780d100123b6c0028dfb00222c0426f8ed3002a3684912929f001500560048edb000a37ec00884df1da62c0400780d901ae3b5c74f85bb08d2428a005c00b0351003e004800f177e009c7698019002a3684007859d000a37ec0058dd901fe008c0158e3f26021edc5e780348057003c2ce8019004e3b4c2129258804f002476d80051bf6137c008c0110047002476d800b099e376200cc0151b42002476d80051bf6002c6ec84590032008c76984df17e9008e00a800f0b3a002476d80051bf6002c6ec84691dba2c042d38e3f01ee016c87f4019801e002476d800b1bb2001400c8dfa802b002476d800f002a3b742d28ed701da169c71f8005160237ec0058dd901fe052c01b80490eae1f143e487b9004e08dc01193b7023d008e2158022804f002476d80051bf6002c6ec80ff0296146408f40198a2e146487f4015801e002400a8ed300322efa011c201010205b4011401980123b6c0028dfb09be03b4237859d0012002c6ec80051bf643fc67693b6802b003c2ce800908ee006400a90108033003c2ce929f192e35e470a8019084a4b7a00cced7251600240028dfb001637640a58ed1276e114c025401581da1094253400f80123b6c00a8ed30836002c6ec800f000a108c6fd40158012002c0078063002300146fd800b21fe3762007c0091db600146fd800b1bb203fc0a5804909b22c0426f8ed3001e047c3de8011248a48740138ed6802300146fd800b1bb203fc0a5800f023e1f0442c80091db601ac290400f80123b6c0028dfb09be3b4c26c800b1dfe4eda004c0051bf6002c6ec814b002216740078e3f00ce00540d887d70fb21f0c3dc91ff00120cf43978eba802b00440078e3f00ce16740028dfb0016376407f814b006e01240d8929d0fae00643e18ed7111216cc76e84e125de005476940198022003c71f80670b3a00146fd800b1bb2052c20c8ed303621f5c3e1888923fe136402a400f802216dc76e85c11dae05bc0028dfb001637640a580370092003c3db87bd0f861f3c3f487a7111247fc2708ed3084e06d416d82010032063c6bc80df12a208dc028828680330c0476e859d001600146fd8e15035214d4644817d1b420d448768459073e15f47668753075d003e00885b71dba170476b816f000a37ec0058dd901fe052c56081b51da210b40118201003238549458ed30832284c22d84e1001e06bc79a4019802216dc76e85c11dae063c6bc94811b424b243468e12802300146fd800b1bb203fc0a58019023e004476b802f1dba00146fd81030b5238fc018800b1bb21edc3de87c3111213842b5856d1da6109c397802b14763cf45244031800a37ec0178edd0032002c6ec82d3137a28ac3db84d909c21f0c76991ff06020102017c02f006238fc00880971dad00d667d8d78806300c493b8da10032002c6ec80051bf62eb49d5800101de0a7469e8d788063004476b80e3162a38fa017c02f162a00640088ed7000a37ec0058dd901fe052c024879b08324054769402f80223b5c71f80e3003200146fd800b1bb203fc0249435083210747698ed109da3bfa00cc00b1bb2006421684d31da100660088ed7000a37ec0058dd901fe052c00c8ce109b204c43e4872f21e600ae16980051bf6002c6ec814b00923aec7b080310002039410692ad04263b4200cc0111dae00146fd800b1bb203fc0a58e3f14121f5c3ec87c30f72222400484d90b1e0212008c0051bf6002c6ec814b0862004470a8019035a06848db84590126368406a90c924260a5c3d884d90f7623d419d858f1d7500668ae8e3e80230064967801105a246ba00cc01109b200146fd800b1bb203fc0a581310f861f5c3e487b31c7e4b3c21880191af2030c6d092f9081a3b7200cc2d1236d0046008801901ee2f7200cc4310b1e141c6e14015a5163b42008cedd003238fc2d181028017002c02e80051bf6041401a801500223b4200ac02f1dae005400580051bf600ac76d8757247a2c045b48ed28057170463b4011801606646bc8091006a00146fd8105005e3b5c00a80110f421f3c0bd85351dba00e40178ed7001616ec0cc8d7908ae03dc00a8167000a37ec0248151247a107c2668ed3084a11a401180750111004622b802f1dae00540028dfb24ba4adc03080dd1b4204bc74f80111db648f40158ed2802300bc76b800b000a37ec21880110932013a01ac02f1dae005400580350073006476d40358f8a1f440028dfb02a200d46d080391da2107c3e68859005e)) (q (ReplayFast.packedGroup 6 0x1dc03982a10cb20c5446588850f1a01ec8148385164a198203dd029174101de18a8077275a29b203bc67314b24cd445988691ef201dc03d8015091e2e6c54e888f0a9e304203dc01516f62f2c53c93a30a922f0a03bd335116621a45d88015054219cc59f91df164d01ce039867323161b6c54f407593c22962039cacb0ea604cc1c88a2d00e629b2037d03d159201bc0288073950211345664071867608fa037d03d14d9018e3b7823905a60a84000868b10f63be4817826080a31dbca23903d1592511c3b78239002a049c1508fbd0001010e1d2930d1e2e21d201dc4e51701005600a8365007602743be81330dda0054a1686e50dfa511c4d28771073a01449678373008500ee3be943d0c66005437286fd0ee2511c1b282fd00f650b4376873d0ba20974219807f206a018c18b803b07ae1812028cb2916fa2f542f28af0802f01442958ee8802b212c00b944900de005403980710266511c4d28a2d17aa0c545bd40738266511c4d28adb16520c5458b4071934a01bc0998a21118e2982037c84b002e14cca24877d0e8a001c2a7943d065a10fc337806d954629942268a24808701f452240178266005ca24877d0dda010c4d28373153629045148a6914fa01e455b4017a88e01b400b80710afe16ec03740718efa40740c8889680df1df450084e528921df4037819d00e21d2431c8545172234ca038c6bd00ea151200bc06d0efa01cc00b81a300ee17443be806f06e640742b1917d09ca223ca24813300e2212403e86f30ce61d54296852f16e222c417186390002151415084b1145a230c50f407d954628bc564807914e101de9be8073034610cc631401780da5124099877d002e15fc272807700fa4ebc1608b1e80fb1df42e893a901f6065c9674077a89201b400b857f0efa139403b944900da04cc038888f00e6005c2c0857f00fa158c2438afd0efa00045fc83bb28be22cc43481e880fb13942b1817500fa0b040d5837314e20adca038ab480fb1df403bc5d127524b3c0cb8d32802f1df42e5852f0efa17342e5817902661bb4a248077126e005c1178f1d0da645ac0e340778efa05e44479449026601f41d7807680fb08bc3768fd503ee0fdc7e88de70c824fe203bc77d0b9a2dc40458120802f07cc00b40738efa01cc80e8195112d01ce3be86ed0e7a16040398dcf02561adc372810a80eb4d5c699407382d60da2038c88f0efa1bb451b877d0dda04cca238b710c723e542728a1d089a2912037c74d28021d3a036c77d259e0dcc0368a8902661df4376888f2892233c5198a7500f22922036d4491599018699b8777154d016e8be857f00c2016a035c44d09c901a61d08afa80cf0afc68c8efd03fa02d417b4065957a24cc56b40638e06066a02fc71300b9012e02f85830095018636982c9022a079202ed0d30152017202fd0d30d1e01762bf8f1f22fa031c9158c551f55016e38786f880b30ce41b983bf05e9015e17a8e2f076a0eec74740558142099a029c02b1571013e389837e809b111c019404b813a172a024c179005208bc9ed81f70c823e5417b853e808f108423840399f6e0eba01bc5731fe100c614792fd052100be2a8850a805b521456a402389de2b5a00ac44917ad001e3058007005a511c5524007805a29e42a98a9b006e00c402484a109461e041f880070072172c14a85390a7624640d280230345001e00a8031005a29e42a98a9b005e00dc25084a305d601243c083f119d6186c34e86990d42336c05283230b96001ca0a8544800f060c0c49441000d00c60168a790aa62a6c017803719d600b453c85531536312401780370f0212840258dc306e60054023839d0c2600c2023c4a30902216c2dd92c91ad100de00a802d14f2154c54d8c490f02186430d861305b601c42e8872f0556216c2a98a9b073a0ebc0bb837300632a9c5508879153d00560168a790aa62a6c01780a90c2600dc25093af08221284251806f0d021c0ca23878107e2186c675869d04e6014c16d8443211a172c018864d0a7a400400a829300aa049402b40318d3a1a0448c8031037208bc04c40378e061e043408613005a29e42a98a9b005e31241f880a90c32186c8b4912b05b61744038852f0e5e1c8c1558adf0b1a0c1401880590da61304199919303ee09c405c8032805f02a42c08077008e4c94a2a402d805e14b40259447169a0134054802f0f02013c024872f10b60e7439183f10e2e2b7c29782730c36182c2e683050b1a184c9d4852d288e3124a07912b0062016c2a284b10da6130402e83af274604340d1840f006e00b46f8873716be0cec18d81e71a22200a02ec33303ee00cc05c80c880b714ec04c90610592177a02cc5450bbe061c131836719b63ed2027c04d005e1e04377404d805e14b429782ac805f013401783490f023134139404d8f0201342e8849d19d6216c3c0804d0ba21274027802f0152016443d859a80b31e0430d804d0ba204b424e8ceb0d3a1a64251802f0e0618649698443211a511c1f8894500aa029c092833300af07dc1428919088e11140194055927a12244118b0d162501462678dde809f1e04027402f8f0200bc027c5c70946172c0d98272805f511c0178581169900be3099447009e00bc054859b00a2511c4fd8ff100aa0dcc0bb869e80ab27ec3c08c4d0d02511c1f8861b052a0b6c29b85d100aa) (ReplayFast.packedGroup 6 0x135a012c0cb1f2210242c281f8803f002c020401d80160a0a00acad70017005400581331449002e00a8133001600a45144015803a002c00a83f4803b00a400580150076007c333801d0ef64f8c1b98613004a2f045c98b3500f23042012c77b0016199c9f1861322d2182c5208025118e002c0288c1d00d23062012c13300162ddc5ca83df039645ac73b401f805200b4014803b001629a4014803b004a007c01b800b06ee015c3b78c9100c600141cb8b2e806f002c53d8b7719220c545e4401f805200ec01e80250016155453d898d13222ddc5d58377003e00dc3a34057889a015a01ec00b002a2f045c98c13089a277c60b403b850200a401e93ad0266002c02b803b178a2d4c36f865900ed00ee01493ad007a015c00580150cc600ec609807b16c100ee01493ad007a015c0058abb001619cc150838c806f1dbc09986df045a21ec0028001072e40c2014c0150a92040a012c071004a00a42a48071004a0e0c014c03700161dbc0148bc8806f016401d803709b204cc005806b153614540378a2d18362cdc036807480df002c01d8059006e01ac54d851522d21364037807d16462ce41ef809d1dd101f60168075a2d202747748f5f15c101be0058059153604cc2aa8b2315da01b61cb8377000901ae005946714810166a23800b026600ec51486fd001601440318f8f172e28642f2403b806e002c3768b3d001630745e481331612005416981cb0076308424782a100023ef47e88e788077002c0998b0907020b4c60e803d173201e446740378266002c2f1803b06a200dc02c806b1612184c037406b801600ec01b8a9b056e1cec2f1813300a2184c3038b03160a2bb40ee8ba280b31dbc15b873b0266002c5848bc90ef6308402c8607183e077454d403789b200ec1a880370266002c3bd876f18422c245e48b3d054208941bb839700d62d9484581c904861fe4446869680d70ddc11282a11f7e205c4348696806f19ac099800b0e7a4f8c59e86fd0c2a06fc43d82a3006d016615088870d2d015e0058abe8077002c01d83911e661dbc55f403b80162e641cc8b76805b002c55d40298aaa2a6a012c071004a00a4005854b153500a626c84e4804b13642aa84e4801f1b848c7400d85ea015c02c83b907863a62005c00d0ede1bb4006876f002a040c005800f288e12944478133024e40f45178a71148a1794564401f844a0ddc39d8675091a0a847bc8659110a223478a87f30d661e448318355048a10dc21d843d07920af415d939911ad00360068397111e04cc005800f288e007c0128a6315260c545114025802a040c007800b0266223c0068397003e0dcc2b78f9f115e3c54014848d004900a65178a71148a0adc8b140258016003c099888f001a0e5c00f8015020615bc7cf88b310d250247bc891a803f00540818a97146629d456a8a490cea12340128f78801b223c00a8103003a255c31c800d0a7e12e401680150266040c03584e4801b003c00a89570c723c240ba8651003a0d8c44781330016158c2cc801f05660034a04875b116622bc4348f150052288c5108af9145d00a67bc906314e1003654b8a3314ea279456a8a89044a00348f1401f8dca2552005c015020600a400780750b3201b4372895505661cf41ce920d0e1e00ac01d837302663c24a23817500160e8456a8a97146619d4246822516563de2005c0150206158c53a8a6314e2287c150848d0cb2007c3788a6f0c0e002a03ac39d0dca1dbc37e877080db0e4401dc03b111e279c036407387322982036c029001e00542cc8713241900ee01d800f002a279c4ab86391e1100ee099888f030e00ec4f38c72807700a47b5839d001e005437289e7003a255c2cc920d03c618cc31d84a512aa4ce47da83131b9a06346e0402980760e74007888f00da48340bc8957005207dc11786331f6901b61ce818080771cf4007839d0dca00540c08391241a1c0c015810300760e84531856f0a7e1b4c25c82f7133a299c0f385fb14dd00ee00a81030dca1cf41ce818107224834381800f00562a9c29f8a970da612e417b899d1566079c568856b0a2a1bdc33c402b8c9a1904223844527b6098c58e84c10bbd003e039800f1e3e0054081888f07de00ea007c88f005601cc007806d223901c600a810280db00540818667026628cc510806b8aaa01b2007c02b001e04cc50e402b80e6511c78f8015005601ac021c103005b2a9c2aa8a888057003c78f8377026600545228ad5005a24d41cb80430f26296a007c015001e04cc4478f1f288e01cc5388ad5005a2abc5178a8306a5003e03984411e3e003c346802b056e0dd439d813314662acc150822500e2297c553807526220d6c1ce81750a8a06e417b866b03fa2b349a48ad080eb28cc40b88150fee07747f58ad10c0e2b32015c13300d60e841ba8a2711c62892007c00f111e04cc0158ae900e71dbc354402b911e1a3c0318a74801f3c7c00a800f02061964150888f14ce15b4379801f091e1392007c88f001d002e1c8802b00e60dcc00a86730dca002c03a822522fe4c6c1cb8a3480eb292c5d88397146d002e1508659062a232c66b888711061bcc4328f0514ce425ca2f8fa10ade002a015c39100e60a8432c83a1072e28dc465886b212d002e3a9802b170a2c64389800a80571b3c015407380e601d203dc2a100ef1bd41d18cd680e7))) (q (q (ReplayFast.packedGroup 6 0x5416980110742003a008c00d06a21cac05d400f801e0b4c00683510116002c00a808f0046464c86e80791eda238c008808104b63d92011c00d06a20b4c047800500161afc16482cb004602dc006808b002a021402d8026801f0b4c00683510116002c05b8015001e0b241658325011e0014011808521a6009e040802592ea01e2011c00d01161d0400a80d300ea01a4057824101a9003e045807905a600341a88741002a023c4718005010212e4262400d80ee022c0c490a5001701f4006802500c6008c03c800f010201b4259800b004e01c2007c06d001a003c03c80278a9e4e8c03d400f80f2008c0128063001a01f4038800b096a009c03d400b802a1bd439b8891001e22bc05780cf0015009e9c181030aaa01b2012c0dd0047009c035801513c201f2005c015074645e443a867b00be035c2208087016e00541d188751f26008c005802500e9009e013800d02ee022a013c38f001b02dc03e801507461bd41d7806f1efa22cc7e3886917de02bc041829b044e022400680630cda009c30381db00ea09b444581e70061009e00a80770dea0e8c7be88b50f2222cc4348bef015e089c14d88b1100a1ff415c8071067642744dd81e722920a4401880750d1a030c136805f0dc6072462090ff05b900360068089016e005403e86f5074601bc7be8077116621a45f780af0106089c14d88b1100a1ff415c83af072601c419d89bb0dc20b7c0f381c9197200ba006c0b700de01f403b80150112009c041829b0dea0e8c7be88b310d22fbc05788b1100a0ae41d7800500761cac042830f001a16742e185c50b7a3b2476380471d95022604180b7002a01f437a83a300de3df403b88b310d22fbc05788b1100a0ae41d78373077a00ec185408380fa01bc03b808306e6023c00a86f507463df4459886917de02bc113808900c6194c66b4089802a19cc8af865700d9020e00a86f507460ae430f8cd680df034c03e80b7002a01dc0378987103e0e8c04183c5067601c41d780750cee4fdc05780c907263a62041c01500fa01dc15c80b700de0e8c1d7829b01a601d433b8f9327ee45fc0578223019e036405f8f37067609ac1c9807080df02240678373016e0ebc11380d9019209ac0698f368077079c14d8227197200c4844402f806209b2016c02d0eee01bc053898b0b0600bc54d803b0672027463286d7014e020c2ad8b5281070cec59793b1163500be01780b680df1bf406d8259012900ee037833b01050096012803a812b025401d40bf817e00ea020c0410075001e003803a81d30d7c01d40e788fe00ea072d3dd007502a6054803a81c73f5c01d40df915600ea06ec6130075036e3bc803a81b31e3c01d40d78da200ea06ac6c300750216347808481a7182c01d40d18d0200ea067c6690075032e3478ef881930a9c01d40c78312029c55f939b154d03160508cc480971ddc02540678dd2019a061c3750895003e2e9800e807700ec55140c1868a014201dc03b0ab62a1205fc3a3116222d4402879106160f140f3829b1f5902ee0478004802b02dc00a40af815e01aa05cc89900bd02de03c806d016e155408140b78d1645b4045409f845e08cc0014095989201ec03c854f00d901fe050946880bf01fc02f86230205017e03f805f149e0254531809f152e02e4264409f80be025403f89531e8e45b404f8a8e812b2a2c02f8a4f00fe02840038a930db651a444f8f05266a025454b405f80fe02840038a930caa017c05b8a9728120e9c8528a05151600a436d9191031215c205cc6db151502de1d4895280bf017c1ab8a9680bf298c1d080b5151e017c05b8a3a80bf001c549807f0142017c54686f3090a2a2a05bc07f12ba2a34014c057005201740454029805202d6299808a813f15445454029816a00a4257809f0ac6015c05b80b1156d02de05a8a9b0db600a42578057014202a43038abb15721bc49df40b18142249c43c88a7157221a4305860f0c222aec2ee82db016102d602b82e92516434c02f8f6d0a4a12e43a08029013e158c0bc82c9096e45f40ba80b5098a005a05aca650d622a7a059ca610d622a0204fc057016645f40ba82ff013d02ce02b80a1153612bc36d871b016d00a61808057016602d454d86db005202de0548aba8053028433986550052464205ad38300ad02ce02b938300ae2a6c36d85630602429481484d703220e3c33b80af01522aec96a80b1890e11f2057ca210ab62892053c3ab012d0296017822b12d1028604580a106e605da051c34311bd013e3a08343009d02861bc809f94c2156c5324025893a009204dc58b115e0df43158fc31e25025e4a98056812b1bf43bb8f8e80b7016c02e409380820212001c74108ca000a032d3a30111002e00580648047002c011409180161c42047c00b0d3d02360058db68117002c5a640898016258a043c00b1fcd021600587828107002c5b1408180162ac203fc00b152901f60058a5c80f7002c55e407980162a9203bc00b14e501d60058ace80e3002c523406f80162cea036c00b150d01ae0058a3080c7002c5654059859205e202bc00b03d5014615f9093249a4db2020c34500820e4c849404d87b21304026404180820bcc1a18ebd00820bcc4e587750cd2020c3518199211101061a2839318f900f616493848077002c56940378e0e1ddc2c38768805b1ddc7fe40298de2) (ReplayFast.packedGroup 6 0x1954113801319be0042009c00b06ae29d43398003001e28dc892889f1e0a229c4348655014229bc77e86111f8210a41ce8e310eb6121c2b182db0b91004611386730006449444f8f05114e21a47e387990dba19543788fb90026405c06285f70ac6179c00c848703ce0e741f981c900be00c4660400f8016003c008801d80e629d2008c7530022003c005800301420074525920d07da4c2a00ec00b001e008c53386f30022000c0508a650db61544a3493bf14d20e743a080670bb629ba008c00f0021005e0148a668023000c0038103001618c2007d3a301150036039800b816a003c00e80170016000c0508abf0742003454d8aa90db61bcc9df8006801f0074081800b0006008400b801d0016004400780af0006007c0148092803b005c00587770039005e008887b002d008e0148002802f008c00b800b001e02bc0038003014200141c980a500060e8405086550dba0adc04d895d018a411c2b18535155202c455c8607156d008e001800b272d005e00580110006040c00b801f0043153455f401f8206000c05083a10a9a290436e82b7013641343788052802f000c0508005001e0e4c057400b8042000c00b800b224a227c25588a710d2004400780af06a2007c081802303fa009c016937d1e3a05d401282f6805b1a1c0fe870d0e82000c02f83d508e621fc686817501662a22013c251004d008e00f81030042000c00b800b224a227c255801100463c7c0134023800644944528655056e1b74011802b80061cd45688ab303ba2a9a013c57f22fa01240ba8025873a429a011c3a112ba0314556401f8006028400580210b3a0214002800f015e089c00b874100220d4400f805f08821a34125824f1faa008c77e9345080e00e423b8099019a0112011c0030caa1b740118559219e2a22011c00315a2257478f8aac803f007c00140218006005c0059125114e21a4008870910f60eb43bb911f02062ebc02f400b8022003c05780210e120eb4064800a8043009c00b800f015e033c00182270d8a017c00fc1d3074215bc04d40178022003c0578003002e007c08180210ab228e2010c7130081007e0038017801e02bc00180a100ae00841c98017000a22cc45780611f8e1e3400f807e804300d400140178022003c057800301421c4c1c98017000a0e7403080c11efa3e4c20940178e821c4c1c980a2802300b4046802d06a200ac7a3802500060044010839f0046040c01b82fd000e005c5209429147d00b61a8802b1e8e009404883c08057000c01289530452040a012c00300220084050945b004a2acc31084b3154d0096010800300220284a2d802500ba010a012c02100060044050945b272d00860118003146a008452f895d0052294a010c3510042294c01b80568043008c51a800309b2009432a91250042229c02f8869012e1a2c1ce8017284a040a00bc0030caa028400882b7208e05d489288a90f2222943fe809d0e7e008c00780af0b3a00b43bb83c7078a0b8400281ad01c2046c080804b0346488c02a8016804b003c0578025004f001c08140258e7e0354001854d14aa111422380e68047008c52880030ab62932011c00300220284a2d800f015e0e4c002806100ad004600186db002202d454d401580061b6c4bc40118006003c057801500221ab435580a106a248348ba8877003f000c36d86d9153e00a433686071532089c36280b9154100563a080030db61b7436c800f015e2a7c51e868b26b1004600186db154d003e0088003001e040c00a802903a500560088003001e040c2ab8003154e2a641d0856d0fbd004600a8011001e040c00f802500462942012c003044a02849c68fbf0d9a1b6440b8a9f10d2181c2d78aa10ce23de2011c6fd0e7e0afc1a283ad1df6048c19784831542079c1ae8a98803f000c07480dd14a22bcc54f40158006003c2ab81028023003c0088a3d0206155c001401180063c6444f84ab26220e7404b400f800e003c4a9839d0eee08e41a8800301420a8443d801f0f5e00dc3748821013a0f1419c8c64801f089411c80030142004400382a110222b440078aa700c21b6c9ea8001271a229c52f87f71dfa09141548407080602b41f48d331511003e003805f0cea000c0038811001d00460038003076617d46b8800f80062a9c36d918a801b000c01480608017089c3a080d501a2038c06f80cf21da268401585ef01c9000e04580030102002c7ca80568017005400680030102022c0058441088a111c02f806d04c6122c32b807904b6018c7aa886b03d1003600180810152015a001c00300e20054012800c8007003c006808b00160054389839300d6000c88392691ea60c5406e4003802a00341d08003001a003c1c9806b044a002c381808b00f21d0416384bf06e605d404c83591faa075440b81c900c61e6432f88728007022c00587030e820b1c25f809f057e0d14389800f0022008c17d8fd5249a013400181850665008e3a082c7097e027c26082bf0e260bcc0d1918d066600f4144804d0156000a008c00d001e0e4c035822500160d141b98015015a067c17c8b8d01a6072403a806d0cee198c01f400f801a022c3a0800b0e06005400780710e260d1415f82c7009e422c19984bf1eb6072401e809900060e74026805100ea0a2c14482851f26178405588b30ca202b405e87f700ca091c035400f801a)) (q (ReplayFast.packedGroup 3 0x462c84c80ae801b294c9f68a548017000c32a800f0016028451b86dd0022040c0068a750ce6006c00b40118006003c0058a37224a227c782801114964cd400e40118006003c0058a37224a227c78286dd01421c0c008852d0cfa14945328a7514ce15443798f83288629a49df805f0ac64e7402c9325073a1a3478e8347022e22743ce81f7115a00ca008c00b06ae29d43398003001e28dc89288a710d23f1c36e8655002229b43038a6f0de203141ce8013015e089c46585f900320a6c0f3941700bd004e892836f114d0046001800f001628dc89288a7002224e4057401180160d5c53a8003001e28dc89288a710d2) (q (ReplayFast.packedGroup 2 0x1c02b40018016029c006800100c20212000c003001e002c053800d14921b740509125114a1ff40088a5f21be0ad4002838f015e11441508acd00021b9c30380cb005640bc00440118016003406390a4801b19cc0058003001e0284014801528d2462c008889f015e3c1499a818b00190046001800b0ce6) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31978 : (runProg 6 (evenMask 217) (s31978,get4 s31978 0) p31978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h87 h96 h102 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31978 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,Z4678,Z970,Z970⟩,⟨Z1791,(R Z5778 u106 106),Z1791,Z1791⟩,⟨(R u116 Z2649 116),Z7266,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u68 Z169 68),Z3823,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1164 87),(R (R (R Z4996 u15 15) u79 79) u102 102),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2027,(R Z6166 u64 64),Z2027,Z2027⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7587 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4136,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1341,Z5165,Z1341,Z1341⟩,⟨Z2233,(R Z6491 u64 64),Z2233,Z2233⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u78 Z631 78),Z4418,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1511 32),(R Z5531 u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2429,(R Z6900 u64 64),Z2429,Z2429⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R (R Z4909 u15 15) u79 79) u102 102),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u4 Z1836 4),Z5834,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2722 53),Z7423,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1197 32),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2073,Z6234,Z2073,Z2073⟩,⟨(R u116 Z2902 116),Z7654,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z464,Z4186,Z464,Z464⟩,⟨Z1377,(R (R Z5353 u102 102) u106 106),Z1377,Z1377⟩,⟨(R Z2268 u60 60),Z6542,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u78 Z699 78),(R Z4506 u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1557 32),Z5575,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2456 46),(R Z7000 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3690,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R Z4944 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u117 Z1911 117),Z5986,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z7455,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4052 u15 15) u79 79),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u121 Z1268 121),(R (R Z5036 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6338,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2935 121),Z7707,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4306,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1418 u60 60),Z5399,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2344 u110 110),Z6618,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z849 65),(R Z4572 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1620 32),(R Z5680 u102 102),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2498,Z7089,Z2498,Z2498⟩,Z3420⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3743,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1119,(R (R (R Z4967 u15 15) u79 79) u102 102),Z1119,Z1119⟩,⟨Z1995,Z6062,Z1995,Z1995⟩,⟨(R u53 Z2762 53),Z7504,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4092 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1311,Z5087,Z1311,Z1311⟩,⟨Z2207,Z6414,Z2207,Z2207⟩,⟨(R u57 Z2955 57),(R Z7781 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4354,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,Z5481,Z1476,Z1476⟩,⟨(R u46 (R Z2372 u14 14) 46),(R Z6708 u64 64),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,Z3247⟩,⟨⟨Z914,Z4622,Z914,Z914⟩,⟨Z1734,Z5723,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3582,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),Z4690,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,Z5794,Z1808,Z1808⟩,⟨(R u116 Z2696 116),Z7280,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u68 Z173 68),Z3829,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),(R (R (R Z5001 u15 15) u79 79) u102 102),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2032,Z6186,Z2032,Z2032⟩,⟨(R u117 Z2846 117),(R Z7604 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4148,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5171,Z1358,Z1358⟩,⟨Z2237,Z6498,Z2237,Z2237⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z635 78),(R (R Z4476 u102 102) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1531,Z5540,Z1531,Z1531⟩,⟨Z2435,(R Z6931 u64 64),Z2435,Z2435⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R (R Z4913 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5846,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2728 53),Z7429,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1215 87),(R (R Z5021 u15 15) u79 79),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2079 u102 102),Z6262,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2909,Z7670,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z478 78),(R Z4266 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1384,(R Z5359 u102 102),Z1384,Z1384⟩,⟨(R u124 Z2276 124),Z6550,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4520,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1592,Z5586,Z1592,Z1592⟩,⟨Z2463,Z7028,Z2463,Z2463⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3710,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1103,(R (R Z4951 u15 15) u79 79),Z1103,Z1103⟩,⟨(R Z1919 u102 102),Z6002,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2749 117),Z7461,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u87 Z310 87),(R (R Z4064 u15 15) u79 79),(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u121 Z1276 121),(R (R Z5043 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2143 46),Z6354,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2939 121),Z7736,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,Z4314,Z546,Z546⟩,⟨(R u124 Z1430 124),Z5411,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2349 46),Z6634,(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R Z3205 u110 110)⟩,⟨⟨Z864,(R Z4584 u106 106),Z864,Z864⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5686 u102 102),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2502 u110 110),Z7119,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3756,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,(R (R Z4971 u15 15) u79 79),Z1123,Z1123⟩,⟨Z2008,(R Z6098 u64 64),Z2008,Z2008⟩,⟨(R u117 Z2783 117),Z7516,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4100 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1322,Z5114,Z1322,Z1322⟩,⟨Z2217,(R Z6446 u64 64),Z2217,Z2217⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7811 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4368,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,Z5493,Z1495,Z1495⟩,⟨Z2404,Z6785,Z2404,Z2404⟩,Z3260⟩,⟨⟨Z932,Z4634,Z932,Z932⟩,⟨(R (R Z1760 u102 102) u106 106),Z5746,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2585,Z7196,Z2585,Z2585⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z4704,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,Z5817,Z1816,Z1816⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z7342 u64 64),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3835,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1177 87),(R (R Z5005 u15 15) u79 79),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2045,Z6198,Z2045,Z2045⟩,⟨(R (R Z2880 u52 52) u64 64),Z7634,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4158,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,Z5192,Z1368,Z1368⟩,⟨Z2241,(R Z6529 u64 64),Z2241,Z2241⟩,(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨(R u78 Z681 78),(R Z4483 u102 102),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1536 78),Z5557,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2444,(R Z6958 u64 64),Z2444,Z2444⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4919 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1862 68),Z5954,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z7438,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3883,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1234 u96 96),(R (R Z5027 u15 15) u79 79),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2083,Z6306,Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z7679,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4276 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1390,Z5383,Z1390,Z1390⟩,⟨(R Z2290 u106 106),(R Z6568 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u124 Z3101 124)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4538,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1607 32),(R (R Z5664 u102 102) u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2472,Z7042,Z2472,Z2472⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1108,Z1108⟩,⟨Z1936,(R Z6026 u64 64),Z1936,Z1936⟩,⟨Z2753,Z7468,Z2753,Z2753⟩⟩,⟨⟨Z334,(R (R (R Z4076 u15 15) u79 79) u102 102),Z334,Z334⟩,⟨Z1282,(R (R Z5050 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2151,Z6364,Z2151,Z2151⟩,⟨(R u121 Z2943 121),(R Z7747 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4336,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R (R Z5444 u102 102) u106 106),Z1447,Z1447⟩,⟨(R u46 Z2354 46),Z6654,(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R Z3209 u110 110)⟩,⟨⟨Z888,Z4594,Z888,Z888⟩,⟨(R u65 Z1692 65),(R Z5691 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u110 110),Z7128,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3778,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,(R (R Z4975 u15 15) u79 79),Z1127,Z1127⟩,⟨Z2013,Z6122,Z2013,Z2013⟩,⟨(R u53 Z2807 53),Z7528,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4114 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,(R Z5134 u102 102),Z1330,Z1330⟩,⟨Z2222,Z6454,Z2222,Z2222⟩,⟨(R u57 Z3010 57),(R Z7831 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4384 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z5508,Z1499,Z1499⟩,⟨Z2412,(R Z6805 u64 64),Z2412,Z2412⟩,Z3292⟩,⟨⟨(R Z943 u23 23),Z4650,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5760 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u116 Z2602 116),Z7232,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z4730,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z5823,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 (R u116 Z2709 116) 124),(R Z7387 u64 64),(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩⟩,⟨⟨(R u1 Z187 1),Z3861,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1181 87),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2056,Z6214,Z2056,Z2056⟩,⟨(R u116 Z2891 116),Z7643,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z436,Z4170,Z436,Z436⟩,⟨Z1373,Z5329,Z1373,Z1373⟩,⟨Z2253,Z6534,Z2253,Z2253⟩,(R u124 (R u116 Z3087 116) 124)⟩,⟨⟨(R u78 Z689 78),(R Z4494 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1546 78),Z5565,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2452 u79 79),Z6979,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R (R (R Z4940 u15 15) u79 79) u102 102),Z1076,Z1076⟩,⟨(R u53 Z1879 53),Z5970,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z7447,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3910,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u57 Z1248 57),(R (R Z5031 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z6318,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2931 121),Z7691,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z523,Z4290,Z523,Z523⟩,⟨Z1394,Z5393,Z1394,Z1394⟩,⟨Z2332,(R Z6600 u64 64),Z2332,Z2332⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z814 1),(R Z4556 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1612 32),(R (R Z5668 u102 102) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2488,Z7083,Z2488,Z2488⟩,Z3413⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1115,(R (R Z4960 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1977,Z6050,Z1977,Z1977⟩,⟨(R u53 Z2757 53),(R Z7478 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z5074,Z1302,Z1302⟩,⟨Z2189,(R Z6400 u64 64),Z2189,Z2189⟩,⟨(R u57 Z2951 57),Z7760,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4344,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1471,Z5462,Z1471,Z1471⟩,⟨(R u46 Z2362 46),Z6678,(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R Z3234 u64 64)⟩,⟨⟨Z903,Z4608,Z903,Z903⟩,⟨(R u65 Z1703 65),(R Z5703 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7136 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u87 Z1160 87),(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2023,Z6138,Z2023,Z2023⟩,⟨(R u53 Z2818 53),(R Z7556 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4126,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1337,(R Z5150 u106 106),Z1337,Z1337⟩,⟨Z2226,Z6474,Z2226,Z2226⟩,(R u57 Z3014 57)⟩,⟨⟨Z619,Z4402,Z619,Z619⟩,⟨(R u32 Z1504 32),(R Z5525 u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2423 u15 15),(R Z6847 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3298⟩,⟨⟨(R u87 Z956 87),Z4668,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1787,(R Z5767 u106 106),Z1787,Z1787⟩,⟨(R Z2635 u52 52),Z7248,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z4680,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1797,(R Z5782 u106 106),Z1797,Z1797⟩,⟨Z2659,Z7272,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z170 68),Z3826,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1165 87),(R (R (R Z4997 u15 15) u79 79) u102 102),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2028,(R Z6168 u64 64),Z2028,Z2028⟩,⟨(R u117 Z2843 117),Z7588,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4142 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1346,Z5167,Z1346,Z1346⟩,⟨Z2234,(R Z6492 u64 64),Z2234,Z2234⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u78 Z632 78),Z4420,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1513 32),Z5534,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2430,Z6911,Z2430,Z2430⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4910 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u68 Z1848 68),Z5837,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2723 53),Z7424,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1209 87),(R (R (R Z5017 u15 15) u79 79) u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2076,Z6246,Z2076,Z2076⟩,⟨(R u116 Z2903 116),(R Z7659 u64 64),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R Z466 u14 14),Z4188,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1378,(R Z5355 u102 102),Z1378,Z1378⟩,⟨Z2273,Z6545,Z2273,Z2273⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4508 u102 102),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1560 32),Z5576,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2458 46),(R Z7015 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3691,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R Z4945 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u117 Z1913 117),Z5989,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z7456,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4058 u15 15) u79 79),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u121 Z1270 121),(R (R Z5038 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2131 u106 106),(R Z6346 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2936 121),(R Z7722 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z543,Z4308,Z543,Z543⟩,⟨Z1423,Z5402,Z1423,Z1423⟩,⟨(R Z2345 u110 110),(R Z6626 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z851 65),(R Z4576 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1623 32),(R Z5681 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2499,(R Z7094 u64 64),Z2499,Z2499⟩,Z3422⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3749,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1120,(R (R Z4968 u15 15) u79 79),Z1120,Z1120⟩,⟨Z2004,Z6070,Z2004,Z2004⟩,⟨(R u53 Z2763 53),(R Z7511 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4094 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1315,(R Z5090 u102 102),Z1315,Z1315⟩,⟨Z2210,Z6418,Z2210,Z2210⟩,⟨(R u57 Z2956 57),(R Z7786 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4362,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,Z5486,Z1479,Z1479⟩,⟨Z2401,(R Z6730 u64 64),Z2401,Z2401⟩,Z3257⟩,⟨⟨Z915,Z4624,Z915,Z915⟩,⟨Z1735,Z5730,Z1735,Z1735⟩,⟨Z2560,(R Z7166 u64 64),Z2560,Z2560⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),Z4692,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1813,Z5796,Z1813,Z1813⟩,⟨(R u124 (R u116 Z2697 116) 124),(R Z7282 u64 64),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3830,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1173 87),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2033,Z6190,Z2033,Z2033⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7617 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4152 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,Z5176,Z1363,Z1363⟩,⟨Z2238,Z6502,Z2238,Z2238⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z651 u79 79),(R Z4480 u102 102),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u78 Z1532 78),(R Z5544 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2438,Z6934,Z2438,Z2438⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R (R Z4914 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),Z5849,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R Z7433 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3880,Z225,Z225⟩,⟨(R u87 Z1218 87),(R (R Z5022 u15 15) u79 79),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2080 u102 102),Z6294,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2914 57),(R Z7672 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4268 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1387,Z5366,Z1387,Z1387⟩,⟨(R u124 Z2278 124),Z6557,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4524,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u87 Z1594 87),(R Z5655 u102 102),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u46 Z2465 46),(R Z7030 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1104,(R (R Z4952 u15 15) u79 79),Z1104,Z1104⟩,⟨Z1925,Z6006,Z1925,Z1925⟩,⟨(R u117 Z2750 117),Z7462,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u87 Z317 87),(R (R Z4066 u15 15) u79 79),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u121 Z1277 121),(R (R Z5045 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z6358,Z2145,Z2145⟩,⟨(R u121 Z2940 121),Z7738,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4322 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1435 124),Z5414,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2350 46),Z6642,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3206⟩,⟨⟨Z882,(R Z4586 u106 106),Z882,Z882⟩,⟨Z1659,(R Z5687 u102 102),Z1659,Z1659⟩,⟨(R Z2503 u110 110),Z7120,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3757,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,(R (R Z4972 u15 15) u79 79),Z1124,Z1124⟩,⟨Z2009,(R Z6100 u64 64),Z2009,Z2009⟩,⟨(R u117 Z2784 117),(R Z7521 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4101 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,(R (R Z5128 u102 102) u106 106),Z1325,Z1325⟩,⟨Z2219,(R Z6448 u64 64),Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z7820,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4374 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,Z5498,Z1496,Z1496⟩,⟨Z2406,Z6787,Z2406,Z2406⟩,Z3261⟩,⟨⟨(R Z938 u23 23),Z4636,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1761 u102 102),Z5749,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2598 116),(R Z7214 u64 64),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),Z4706,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1817,Z5819,Z1817,Z1817⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z7352 u64 64),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u1 Z181 1),Z3837,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1178 87),(R (R Z5008 u15 15) u79 79),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2052,Z6202,Z2052,Z2052⟩,⟨(R (R Z2881 u52 52) u64 64),Z7637,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4160,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z5317 u106 106),Z1369,Z1369⟩,⟨Z2242,(R Z6530 u64 64),Z2242,Z2242⟩,(R u124 Z3084 124)⟩,⟨⟨(R u78 Z683 78),(R Z4488 u102 102),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1543 78),Z5559,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2448,Z6965,Z2448,Z2448⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4920 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5958,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2737 117),Z7439,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z251,Z3884,Z251,Z251⟩,⟨Z1235,(R (R Z5028 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z6309,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2927 57),(R Z7681 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,Z4280,Z517,Z517⟩,⟨Z1391,Z5388,Z1391,Z1391⟩,⟨Z2295,Z6570,Z2295,Z2295⟩,Z3105⟩,⟨⟨(R u78 Z797 78),Z4540,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u32 Z1608 32),(R (R Z5665 u102 102) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2485,Z7047,Z2485,Z2485⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,(R (R Z4957 u15 15) u79 79),Z1110,Z1110⟩,⟨Z1937,(R Z6028 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2754 53),(R Z7473 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4078 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R (R Z5052 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u46 Z2154 46),Z6370,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2944 121),(R Z7753 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4338,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,(R Z5446 u102 102),Z1450,Z1450⟩,⟨(R u46 Z2356 46),Z6662,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3211⟩,⟨⟨Z895,Z4596,Z895,Z895⟩,⟨(R u65 Z1694 65),(R Z5692 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7129,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3780,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,(R (R Z4977 u15 15) u79 79),Z1128,Z1128⟩,⟨Z2014,Z6126,Z2014,Z2014⟩,⟨(R u53 Z2808 53),(R Z7530 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4116 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1331,(R Z5137 u102 102),Z1331,Z1331⟩,⟨Z2223,Z6462,Z2223,Z2223⟩,⟨(R u57 Z3011 57),Z7834,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z595,Z4386,Z595,Z595⟩,⟨Z1500,(R Z5521 u102 102),Z1500,Z1500⟩,⟨Z2413,Z6821,Z2413,Z2413⟩,Z3293⟩,⟨⟨(R u87 Z944 87),Z4652,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1765,(R Z5761 u106 106),Z1765,Z1765⟩,⟨Z2611,(R Z7237 u64 64),Z2611,Z2611⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4732,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u4 Z1827 4),Z5824,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7401,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1182,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1182,Z1182⟩,⟨Z2061,Z6222,Z2061,Z2061⟩,⟨Z2895,Z7646,Z2895,Z2895⟩⟩,⟨⟨Z440,Z4174,Z440,Z440⟩,⟨Z1374,Z5332,Z1374,Z1374⟩,⟨Z2264,Z6537,Z2264,Z2264⟩,(R u124 Z3088 124)⟩,⟨⟨(R u78 Z690 78),(R Z4496 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1548 u96 96),Z5566,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2453 u79 79),(R Z6981 u64 64),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3355⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R Z4941 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u53 Z1883 53),Z5974,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2741 117),Z7448,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z257,Z3914,Z257,Z257⟩,⟨(R u57 Z1253 57),(R (R Z5032 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),Z6322,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R Z7696 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z529,Z4294,Z529,Z529⟩,⟨(R u32 Z1395 32),Z5395,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2334,Z6602,Z2334,Z2334⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z840 65),(R Z4558 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1614 32),(R (R Z5670 u102 102) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2489,Z7084,Z2489,Z2489⟩,Z3415⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3733,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1116,(R (R Z4962 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1982,Z6054,Z1982,Z1982⟩,⟨(R u53 Z2758 53),Z7480,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4086 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,(R Z5076 u102 102),Z1305,Z1305⟩,⟨Z2194,Z6406,Z2194,Z2194⟩,⟨(R u57 Z2952 57),(R Z7762 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4346,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,(R Z5472 u106 106),Z1472,Z1472⟩,⟨(R u46 Z2365 46),(R Z6686 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R Z3235 u64 64)⟩,⟨⟨Z908,Z4614,Z908,Z908⟩,⟨Z1706,(R Z5704 u102 102),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7144 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u87 Z1161 87),(R (R (R Z4993 u15 15) u79 79) u102 102),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2024,Z6142,Z2024,Z2024⟩,⟨(R u53 Z2820 53),(R Z7577 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z384,Z4128,Z384,Z384⟩,⟨Z1338,(R Z5155 u106 106),Z1338,Z1338⟩,⟨Z2228,Z6482,Z2228,Z2228⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4406,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1505,(R Z5526 u102 102),Z1505,Z1505⟩,⟨(R Z2424 u15 15),(R Z6855 u64 64),(R Z2424 u15 15),(R Z2424 u15 15)⟩,(R u124 Z3301 124)⟩,⟨⟨Z958,Z4670,Z958,Z958⟩,⟨Z1788,(R Z5770 u106 106),Z1788,Z1788⟩,⟨Z2639,(R Z7256 u64 64),Z2639,Z2639⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),Z4686,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1802,(R Z5785 u106 106),Z1802,Z1802⟩,⟨Z2665,Z7275,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z171 68),Z3827,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1166 87),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2029,Z6174,Z2029,Z2029⟩,⟨(R u117 Z2844 117),(R Z7596 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4144 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,Z5168,Z1347,Z1347⟩,⟨Z2235,Z6493,Z2235,Z2235⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z633 78),(R Z4472 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1515 32),Z5535,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2432,Z6914,Z2432,Z2432⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z5842,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z7425,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3876,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1211 87),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2077 u102 102),Z6250,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u116 Z2904 116),Z7661,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u78 Z467 78),Z4254,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1379,(R Z5356 u102 102),Z1379,Z1379⟩,⟨(R u124 Z2274 124),Z6546,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4510 u102 102),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1566,Z5579,Z1566,Z1566⟩,⟨Z2459,(R Z7021 u64 64),Z2459,Z2459⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨Z1100,(R (R Z4948 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u117 Z1914 117),Z5990,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z7458,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4060 u15 15) u79 79),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z5040 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,(R Z6348 u64 64),Z2138,Z2138⟩,⟨(R u121 Z2937 121),Z7724,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4310,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u124 Z1424 124),Z5407,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2346 u110 110),(R Z6628 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3158⟩,⟨⟨(R u65 Z854 65),(R Z4582 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5683 u102 102),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2500,Z7112,Z2500,Z2500⟩,Z3424⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3750,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1121,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1121,Z1121⟩,⟨Z2005,Z6078,Z2005,Z2005⟩,⟨(R u117 Z2780 117),Z7513,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4096 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1317,Z5101,Z1317,Z1317⟩,⟨Z2212,Z6422,Z2212,Z2212⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7788,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4364,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,Z5487,Z1481,Z1481⟩,⟨Z2402,(R Z6747 u64 64),Z2402,Z2402⟩,Z3258⟩,⟨⟨Z916,Z4626,Z916,Z916⟩,⟨Z1736,Z5736,Z1736,Z1736⟩,⟨(R Z2581 u52 52),Z7182,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z4694,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,Z5798,Z1814,Z1814⟩,⟨(R u116 Z2699 116),Z7301,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z175,Z3832,Z175,Z175⟩,⟨(R u87 Z1175 87),(R (R Z5003 u15 15) u79 79),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2038,Z6193,Z2038,Z2038⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7622 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4154,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,Z5177,Z1364,Z1364⟩,⟨Z2239,Z6510,Z2239,Z2239⟩,(R u121 Z3040 121)⟩,⟨⟨(R u78 Z679 78),(R Z4481 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1533,(R Z5545 u106 106),Z1533,Z1533⟩,⟨Z2439,Z6940,Z2439,Z2439⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R (R Z4915 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),Z5862,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),Z7434,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3881,Z228,Z228⟩,⟨Z1221,(R (R Z5024 u15 15) u79 79),Z1221,Z1221⟩,⟨Z2081,Z6298,Z2081,Z2081⟩,⟨(R u57 Z2918 57),Z7675,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z493,Z4272,Z493,Z493⟩,⟨Z1388,(R Z5381 u106 106),Z1388,Z1388⟩,⟨(R u124 Z2285 124),(R Z6565 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3097 124)⟩,⟨⟨Z758,Z4528,Z758,Z758⟩,⟨(R u87 Z1597 87),(R Z5662 u102 102),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u46 Z2467 46),(R Z7035 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3721,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1105,(R (R (R Z4954 u15 15) u79 79) u102 102),Z1105,Z1105⟩,⟨Z1928,Z6010,Z1928,Z1928⟩,⟨(R u117 Z2751 117),Z7465,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u87 Z323 87),(R (R Z4068 u15 15) u79 79),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u121 Z1279 121),(R (R Z5046 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2147 46),Z6361,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2941 121),(R Z7740 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4324 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1436 124),Z5417,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2351 46),(R Z6650 u64 64),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R Z3207 u110 110)⟩,⟨⟨Z885,(R Z4588 u106 106),Z885,Z885⟩,⟨(R u1 Z1663 1),(R Z5688 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u110 110),Z7122,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3775,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,(R (R Z4973 u15 15) u79 79),Z1125,Z1125⟩,⟨Z2010,Z6110,Z2010,Z2010⟩,⟨(R u117 Z2786 117),Z7522,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4104 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1326,(R Z5130 u102 102),Z1326,Z1326⟩,⟨Z2220,Z6450,Z2220,Z2220⟩,⟨(R u121 Z2979 121),(R Z7822 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4376 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1497,Z5502,Z1497,Z1497⟩,⟨Z2407,Z6790,Z2407,Z2407⟩,Z3263⟩,⟨⟨(R Z940 u23 23),Z4642,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1762 u106 106),(R Z5753 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2599 116),Z7217,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4708,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z7361 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩⟩,⟨⟨(R u1 Z182 1),Z3841,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1179 87),(R (R Z5010 u15 15) u79 79),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2053,Z6206,Z2053,Z2053⟩,⟨(R Z2883 u64 64),Z7638,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4164,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,Z5326,Z1370,Z1370⟩,⟨Z2243,(R Z6532 u64 64),Z2243,Z2243⟩,(R u124 Z3085 124)⟩,⟨⟨(R u78 Z684 78),(R Z4490 u102 102),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1544,Z5560,Z1544,Z1544⟩,⟨(R Z2449 u79 79),(R Z6970 u64 64),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4937 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5962,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2738 117),(R Z7443 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3886,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1239 57),(R (R Z5029 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6310,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2929 57),(R Z7686 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4286,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1392,Z5390,Z1392,Z1392⟩,⟨(R u46 Z2299 46),Z6578,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z799 78),Z4548,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u32 Z1609 32),(R (R Z5666 u102 102) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2486,Z7071,Z2486,Z2486⟩,Z3390⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,(R (R Z4958 u15 15) u79 79),Z1113,Z1113⟩,⟨(R u46 Z1939 46),Z6034,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2755 53),Z7474,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4080 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,(R (R Z5053 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u46 Z2155 46),Z6378,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u121 Z2945 121),Z7754,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4340,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,(R Z5450 u102 102),Z1469,Z1469⟩,⟨(R u46 Z2359 46),(R Z6670 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R Z3232 u64 64)⟩,⟨⟨Z899,Z4600,Z899,Z899⟩,⟨(R u65 Z1698 65),(R Z5694 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7131,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 Z1157 87),(R (R Z4978 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2018,Z6129,Z2018,Z2018⟩,⟨(R u53 Z2809 53),(R Z7538 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4118 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1335,Z5146,Z1335,Z1335⟩,⟨Z2224,Z6466,Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R Z7836 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z599,Z4390,Z599,Z599⟩,⟨(R u32 Z1501 32),(R (R Z5522 u102 102) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2415,(R Z6828 u64 64),Z2415,Z2415⟩,(R u124 Z3295 124)⟩,⟨⟨(R u87 Z948 87),Z4660,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1777,(R Z5762 u106 106),Z1777,Z1777⟩,⟨Z2613,Z7238,Z2613,Z2613⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z4905 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),Z5827,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2715 116),Z7405,(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1193 32),(R (R (R Z5014 u15 15) u79 79) u106 106),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2064,(R Z6230 u64 64),Z2064,Z2064⟩,⟨(R u116 Z2897 116),Z7649,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R Z461 u14 14),Z4182,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1375,Z5339,Z1375,Z1375⟩,⟨(R Z2266 u60 60),Z6538,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 (R u116 Z3089 116) 124)⟩,⟨⟨(R u78 Z692 78),(R Z4498 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,Z5568,Z1553,Z1553⟩,⟨Z2454,Z6986,Z2454,Z2454⟩,Z3357⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1088,Z1088⟩,⟨(R u53 Z1887 53),Z5978,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2742 117),Z7450,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z3935 u106 106),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1254 57),(R (R Z5034 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2125 121),Z6326,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z7699,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z535,Z4296,Z535,Z535⟩,⟨Z1396,Z5396,Z1396,Z1396⟩,⟨Z2336,Z6606,Z2336,Z2336⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z843 65),(R Z4560 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1617 32),(R (R Z5671 u102 102) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2490,Z7086,Z2490,Z2490⟩,Z3417⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3735,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1117,(R (R Z4964 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1984,Z6058,Z1984,Z1984⟩,⟨(R u53 Z2759 53),(R Z7482 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4088 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1309,(R Z5078 u106 106),Z1309,Z1309⟩,⟨Z2196,Z6409,Z2196,Z2196⟩,⟨(R u57 Z2953 57),(R Z7767 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4350,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,Z5474,Z1474,Z1474⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z6688 u64 64),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,Z3237⟩,⟨⟨Z911,Z4616,Z911,Z911⟩,⟨Z1712,(R Z5707 u102 102),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7146,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u87 Z1162 87),(R (R (R Z4994 u15 15) u79 79) u102 102),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2025,Z6146,Z2025,Z2025⟩,⟨(R u117 Z2834 117),Z7578,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z387,Z4130,Z387,Z387⟩,⟨Z1339,(R Z5156 u106 106),Z1339,Z1339⟩,⟨Z2230,(R Z6489 u64 64),Z2230,Z2230⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4414,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1507,(R Z5528 u102 102),Z1507,Z1507⟩,⟨(R Z2425 u15 15),(R Z6862 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u87 Z961 87),Z4672,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1789,(R Z5772 u106 106),Z1789,Z1789⟩,⟨(R u116 Z2645 116),Z7259,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),Z4688,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1803,(R Z5788 u106 106),Z1803,Z1803⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z7277 u64 64),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3828,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1169 87),(R (R (R Z5000 u15 15) u79 79) u102 102),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7599,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4146,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,Z5170,Z1349,Z1349⟩,⟨Z2236,Z6494,Z2236,Z2236⟩,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z634 78),(R (R Z4474 u102 102) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1518,Z5538,Z1518,Z1518⟩,⟨Z2433,(R Z6916 u64 64),Z2433,Z2433⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4912 u15 15) u79 79),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1853 68),Z5845,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z7428,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3877,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1212 87),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z2078 u102 102),Z6253,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z2905,(R Z7666 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u78 Z472 78),Z4258,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1381,(R Z5357 u102 102),Z1381,Z1381⟩,⟨Z2275,Z6549,Z2275,Z2275⟩,(R u124 Z3094 124)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4516 u106 106),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u87 Z1590 87),Z5583,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2461,(R Z7026 u64 64),Z2461,Z2461⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3696,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R Z4950 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u117 Z1917 117),Z5998,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),(R Z7460 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R (R Z4062 u15 15) u79 79),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u121 Z1274 121),(R (R Z5041 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2141 46),Z6350,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2938 121),Z7735,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4312,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u124 Z1429 124),Z5410,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2347,Z6630,Z2347,Z2347⟩,(R Z3180 u64 64)⟩,⟨⟨Z859,(R Z4583 u106 106),Z859,Z859⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5685 u102 102),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2501 u110 110),(R Z7117 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3753,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1122,(R (R Z4970 u15 15) u79 79),Z1122,Z1122⟩,⟨Z2007,Z6090,Z2007,Z2007⟩,⟨(R u117 Z2781 117),Z7514,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4098 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1320,(R Z5105 u106 106),Z1320,Z1320⟩,⟨Z2216,Z6426,Z2216,Z2216⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7807 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4366,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1485,Z5492,Z1485,Z1485⟩,⟨Z2403,(R Z6763 u64 64),Z2403,Z2403⟩,Z3259⟩,⟨⟨Z917,Z4630,Z917,Z917⟩,⟨Z1738,Z5737,Z1738,Z1738⟩,⟨(R Z2582 u52 52),Z7191,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4702,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z5800,Z1815,Z1815⟩,⟨(R u124 (R u116 Z2700 116) 124),Z7337,(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1176 87),(R (R Z5004 u15 15) u79 79),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2044,Z6194,Z2044,Z2044⟩,⟨Z2859,Z7633,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z4156,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,Z5185,Z1367,Z1367⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z680 78),(R Z4482 u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1534 78),(R Z5550 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2441,(R Z6945 u64 64),Z2441,Z2441⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4917 u15 15) u79 79),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5914,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2735 53),Z7435,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3882,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1224,(R (R Z5025 u15 15) u79 79),Z1224,Z1224⟩,⟨(R Z2082 u102 102),Z6302,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2920 57),(R Z7677 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4275 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1389,Z5382,Z1389,Z1389⟩,⟨(R u124 Z2287 124),(R Z6566 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R u32 Z778 32),Z4536,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5663 u102 102) u106 106),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u46 Z2469 46),Z7038,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1107,(R (R Z4955 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u46 Z1935 46),Z6018,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2752 117),(R Z7467 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4074 u15 15) u79 79) u102 102),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),(R (R Z5049 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2149 46),Z6362,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2942 121),Z7743,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4328,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1441 u96 96),Z5429,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2353 46),(R Z6652 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R Z3208 u110 110)⟩,⟨⟨Z887,Z4590,Z887,Z887⟩,⟨(R u65 Z1689 65),(R Z5689 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2505,Z7123,Z2505,Z2505⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3776,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,(R (R Z4974 u15 15) u79 79),Z1126,Z1126⟩,⟨Z2012,Z6114,Z2012,Z2012⟩,⟨(R u117 Z2788 117),Z7525,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4108 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R Z5131 u102 102),Z1328,Z1328⟩,⟨Z2221,Z6453,Z2221,Z2221⟩,⟨(R u121 Z2981 121),Z7824,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4380,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,Z5505,Z1498,Z1498⟩,⟨Z2409,(R Z6792 u64 64),Z2409,Z2409⟩,(R u124 Z3291 124)⟩,⟨⟨Z941,Z4644,Z941,Z941⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5759 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u116 Z2601 116),Z7221,(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z4714,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z5822,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u116 Z2707 116) 124),(R Z7369 u64 64),(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3854,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1180 87),(R (R Z5011 u15 15) u79 79),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2055,Z6210,Z2055,Z2055⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7642 u64 64),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4166,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5328 u102 102),Z1372,Z1372⟩,⟨Z2247,Z6533,Z2247,Z2247⟩,(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨(R u78 Z686 78),(R Z4492 u102 102),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),Z5562,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2450 u79 79),Z6976,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4938 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z5966,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z7444,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z3898 u15 15) u79 79),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z5030 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z6314,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z7688,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z522,Z4288,Z522,Z522⟩,⟨Z1393,Z5391,Z1393,Z1393⟩,⟨Z2321,(R Z6598 u64 64),Z2321,Z2321⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4552,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1611 32),(R (R Z5667 u102 102) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2487,Z7076,Z2487,Z2487⟩,Z3412⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3730,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1114,(R (R Z4959 u15 15) u79 79),Z1114,Z1114⟩,⟨(R u46 Z1942 46),Z6042,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2756 53),Z7476,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,(R (R Z5056 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2160,(R Z6398 u64 64),Z2160,Z2160⟩,⟨Z2946,(R Z7758 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),Z4342,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1470,(R Z5453 u102 102),Z1470,Z1470⟩,⟨(R u46 Z2360 46),(R Z6672 u64 64),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R Z3233 u64 64)⟩,⟨⟨Z901,Z4606,Z901,Z901⟩,⟨(R u65 Z1700 65),(R Z5697 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7132,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u87 Z1158 87),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2021,Z6130,Z2021,Z2021⟩,⟨(R u53 Z2817 53),(R Z7545 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4120 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1336,(R Z5149 u106 106),Z1336,Z1336⟩,⟨Z2225,Z6470,Z2225,Z2225⟩,⟨(R u57 Z3013 57),(R Z7841 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z618,Z4398,Z618,Z618⟩,⟨(R u32 Z1502 32),(R Z5524 u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2418,(R Z6838 u64 64),Z2418,Z2418⟩,(R u124 Z3296 124)⟩,⟨⟨(R u87 Z954 87),Z4666,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1782,(R Z5766 u106 106),Z1782,Z1782⟩,⟨(R Z2634 u52 52),Z7242,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R Z4907 u15 15) u79 79),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u4 Z1833 4),Z5831,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2721 53),(R Z7410 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3873,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1195,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1195,Z1195⟩,⟨Z2065,(R Z6232 u64 64),Z2065,Z2065⟩,⟨Z2901,(R Z7651 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R Z462 u14 14),Z4184,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1376,(R Z5352 u102 102),Z1376,Z1376⟩,⟨(R Z2267 u60 60),Z6541,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u78 Z695 78),(R Z4500 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1554 32),Z5570,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2455 46),(R Z6991 u64 64),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R (R Z4943 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u117 Z1909 117),Z5982,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),(R Z7452 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4050 u15 15) u79 79),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1265 121),(R (R Z5035 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z6330,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2934 121),(R Z7704 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4298,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1399 32),Z5397,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2342 u110 110),Z6610,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z845 65),(R Z4564 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1618 32),(R Z5673 u102 102),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2497,Z7087,Z2497,Z2497⟩,Z3418⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3739,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1118,(R (R Z4965 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1986,Z6061,Z1986,Z1986⟩,⟨(R u53 Z2760 53),(R Z7487 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4090 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,Z5080,Z1310,Z1310⟩,⟨Z2198,Z6410,Z2198,Z2198⟩,⟨(R u57 Z2954 57),(R Z7775 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4352,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,Z5476,Z1475,Z1475⟩,⟨(R u46 (R Z2371 u14 14) 46),(R Z6706 u64 64),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,Z3244⟩,⟨⟨Z913,Z4620,Z913,Z913⟩,⟨Z1729,(R Z5716 u106 106),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7151 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3806,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1163 87),(R (R (R Z4995 u15 15) u79 79) u102 102),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2026,Z6150,Z2026,Z2026⟩,⟨(R u117 Z2835 117),Z7582,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4134,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,Z5163,Z1340,Z1340⟩,⟨Z2232,(R Z6490 u64 64),Z2232,Z2232⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4416,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1509,(R Z5530 u102 102),Z1509,Z1509⟩,⟨Z2428,(R Z6873 u64 64),Z2428,Z2428⟩,Z3304⟩,⟨⟨Z967,Z4674,Z967,Z967⟩,⟨Z1790,(R Z5773 u106 106),Z1790,Z1790⟩,⟨(R u116 Z2648 116),(R Z7264 u64 64),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31978 ok31978)
