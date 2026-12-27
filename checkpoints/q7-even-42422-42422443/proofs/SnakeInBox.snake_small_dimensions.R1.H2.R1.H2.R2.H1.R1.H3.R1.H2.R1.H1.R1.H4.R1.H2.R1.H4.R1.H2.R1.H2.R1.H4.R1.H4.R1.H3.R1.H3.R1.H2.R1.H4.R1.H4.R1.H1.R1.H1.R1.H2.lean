import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s32568 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 122059079008326) (lf 90117)) (node (lf 1384489) (lf 1117024657909678192) (lf 1384489) (lf 1384489)) (node (lf 14027415751) (lf 8265123232001670463546) (lf 14027415751) (lf 14027415751)) (node (lf 8855486620552901755048) (lf 76969840640012) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1384581) (lf 810742499986800684) (lf 1384581) (lf 1384581)) (node (lf 3288719375) (lf 9371972904725949218860) (lf 3288719375) (lf 3288719375)) (node (lf 48934106488855) (lf 9150611998930776129622) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129454063665) (lf 9529950222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1812127763) (lf 102263507337270) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 9372026949020989390894) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956382669815962) (lf 1022413881831981068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986798679) (lf 8560081966206000955414) (lf 7986798679) (lf 7986798679))) (node (node (lf 270351) (lf 131950321729612) (lf 270351) (lf 270351)) (node (lf 14161600707) (lf 1035930175722176566) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 1022435873675477028) (lf 843875) (lf 843875)) (node (lf 3260681) (lf 96768029491236) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 8412499018511429255212) (lf 12416524453) (lf 12416524453)) (node (lf 999913480043151502) (lf 9298194943326812946490) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1941675) (lf 90169349013516) (lf 1941675) (lf 1941675))) (node (node (lf 13624254603) (lf 1116987274648551468) (lf 13624254603) (lf 13624254603)) (node (lf 26941189365801) (lf 95662612332590) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631447) (lf 9150612001129799385178) (lf 122609976631447) (lf 122609976631447)) (node (lf 974965) (lf 10334978068) (lf 974965) (lf 974965))) (node (node (lf 84023517546404981246148614) (lf 131948911968263) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279119913) (lf 8043618184630142189620) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 15234875406) (lf 1826911) (lf 1826911)) (node (lf 113643491687329514818043960) (lf 8191345243114743496726) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319065) (lf 1117010364392734806) (lf 1319065) (lf 1319065)) (node (lf 12027736542807803314182) (lf 1035945568885194806) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003056068993060733092) (lf 15235153968) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211553) (lf 7674674288259443916838) (lf 3211553) (lf 3211553)))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 1035922479140749356) (lf 11745452195) (lf 11745452195)) (node (lf 15101206673) (lf 1008926169741606988) (lf 15101206673) (lf 15101206673)) (node (lf 8389501029) (lf 936826793187508238) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 981880385338818606) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 8855274920576303972398) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526963769369) (lf 8855473106447699329120) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056419) (lf 491540) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 963872580610506759) (lf 10805780631) (lf 10805780631)) (node (lf 137451504287914) (lf 8855401024664405458996) (lf 137451504287914) (lf 137451504287914)) (node (lf 140202699612375) (lf 1022418280549646358) (lf 140202699612375) (lf 140202699612375)) (node (lf 1007707) (lf 10335256602) (lf 1007707) (lf 1007707))) (node (node (lf 29140078370853) (lf 1135026961925505114) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286981) (lf 1144037459110920246) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 1859644) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359031) (lf 107763951239216) (lf 3359031) (lf 3359031)))) (node (node (node (lf 335879) (lf 3473789) (lf 335879) (lf 335879)) (node (lf 95119232770189) (lf 8486466138791496826924) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832836819) (lf 1135039055815114828) (lf 14832836819) (lf 14832836819)) (node (lf 8523735143) (lf 7969714093854136991758) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 837768495663366196) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 8265123225404600696878) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 9150666050922397696102) (lf 16711885001) (lf 16711885001)) (node (lf 2040053) (lf 8117288050842128351254) (lf 2040053) (lf 2040053))) (node (node (lf 14832378011) (lf 1135009369605242938) (lf 14832378011) (lf 14832378011)) (node (lf 450607) (lf 8855464075059188760628) (lf 450607) (lf 450607)) (node (lf 12986944728738600517664) (lf 1044959918455324698) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1139548161054703836) (lf 10737909792) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8412526037914533249156) (lf 1144037459715145824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 963872580610654266) (lf 6107537483) (lf 6107537483)) (node (lf 136904835916005) (lf 16846028880) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375437) (lf 13153894460) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 155655) (lf 3342685) (lf 8560280156475442823248) (lf 155655)) (node (lf 7046766631) (lf 1144046255204073479) (lf 7046766631) (lf 7046766631)) (node (lf 16040730823) (lf 9298140900131284402234) (lf 16040730823) (lf 16040730823)) (node (lf 909421) (lf 6789077436038792790028) (lf 909421) (lf 909421))) (node (node (lf 1646737) (lf 94567060308012) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 9372026947921477763116) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038939215151126) (lf 9298194958719975735382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312604388730732592) (lf 114358739402766) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 117656670355510) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 837768490630168628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605901) (lf 1022431474018287628) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712130791) (lf 8191183113528157863958) (lf 16712130791) (lf 16712130791))) (node (node (lf 221207) (lf 138547525812300) (lf 221207) (lf 221207)) (node (lf 11953832472922519257092) (lf 1144016568389681206) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859747) (lf 1022413883576811558) (lf 1859747) (lf 1859747)) (node (lf 3244301) (lf 882795691481989156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3260777) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 7896017206044386557996) (lf 15637881001) (lf 15637881001)) (node (lf 1071978770662473870) (lf 9372026955618059157562) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958059) (lf 9395732492) (lf 1958059) (lf 1958059))) (node (node (lf 11476885643) (lf 1144008872412823596) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688721) (lf 1026916379263418414) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804116066455) (lf 9298194960918998990938) (lf 135804116066455) (lf 135804116066455)) (node (lf 811091) (lf 828752495148040212) (lf 811091) (lf 811091))) (node (node (lf 117657878806662) (lf 136347495350279) (lf 117657878806662) (lf 117657878806662)) (node (lf 11511308765289616048152) (lf 9150422829054728552500) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825498701911) (lf 124805710135316) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238713) (lf 127553416003606) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1843361) (lf 1144031962157006934) (lf 1843361) (lf 1843361)) (node (lf 15503794375) (lf 1144031961552699446) (lf 15503794375) (lf 15503794375)) (node (lf 108203214782563847118798918) (lf 1022431476971077688) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 107763280150566) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 1144008871808253996) (lf 1417261) (lf 1417261)) (node (lf 1080987069898621072) (lf 1135026961187029068) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389500973) (lf 6789077437138304417806) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745239183) (lf 1035923580733145134) (lf 11745239183) (lf 11745239183)) (node (lf 16174686377) (lf 963865983540887598) (lf 16174686377) (lf 16174686377)) (node (lf 12691900407449987383320) (lf 9372026976508780085344) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1859763) (lf 14898937876) (lf 1859763) (lf 1859763))) (node (node (lf 14563942553) (lf 1008908577555300357) (lf 14563942553) (lf 14563942553)) (node (lf 33539064504365) (lf 8412697181293080428596) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 1044959918186889238) (lf 1843297) (lf 1843297)) (node (lf 2056411) (lf 127553684439066) (lf 2056411) (lf 2056411))) (node (node (lf 88255274378863047984037892) (lf 1026943869269082208) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1135032458745249846) (lf 7047159881) (lf 7047159881)) (node (lf 62129454243881) (lf 15235317828) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359035) (lf 120958090969136) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598033) (lf 3383707) (lf 598033) (lf 598033)) (node (lf 130303739076749) (lf 9371909854331165917228) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482329) (lf 1144052852273938508) (lf 16443482329) (lf 16443482329)) (node (lf 17114734831) (lf 87970459942926) (lf 17114734831) (lf 17114734831))) (node (node (lf 14026940559) (lf 981883680853491717) (lf 14026940559) (lf 14026940559)) (node (lf 33538661834789) (lf 9371927869829187059758) (lf 33538661834789) (lf 33538661834789)) (node (lf 9150593986187843141784) (lf 9372063008604333998182) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980549813) (lf 6789140491931134230550) (lf 16980549813) (lf 16980549813))) (node (node (lf 120957017735308) (lf 1144016568389681159) (lf 120957017735308) (lf 120957017735308)) (node (lf 12416589985) (lf 8855473082258443518004) (lf 12416589985) (lf 12416589985)) (node (lf 123710025179297) (lf 124805307662368) (lf 123710025179297) (lf 123710025179297)) (node (lf 140204511772910) (lf 7674737335355692335136) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 56628003282983) (lf 1117018060839911524) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504387) (lf 1035930175722324026) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404841) (lf 16846094424) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342673) (lf 14764703804) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3473761) (lf 8560280160873489334360) (lf 286731)) (node (lf 3825606697) (lf 1144050653720461432) (lf 3825606697) (lf 3825606697)) (node (lf 16040730767) (lf 9150593969139103825978) (lf 16040730767) (lf 16040730767)) (node (lf 909387) (lf 7674539165976971395084) (lf 909387) (lf 909387))) (node (node (lf 7379454317793767374980) (lf 981879285827190828) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 810743594062610478) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 9372026971011221946454) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507057660081) (lf 8191345238716696985614) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182836929063844724740) (lf 123154228576310) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655831) (lf 1008905279020384308) (lf 3825655831) (lf 3825655831)) (node (lf 15101305051) (lf 15234859020) (lf 15101305051) (lf 15101305051)) (node (lf 16577781975) (lf 10066821142) (lf 16577781975) (lf 16577781975))) (node (node (lf 778267) (lf 981902375571374166) (lf 778267) (lf 778267)) (node (lf 13490495683) (lf 125351037075510) (lf 13490495683) (lf 13490495683)) (node (lf 107598678076773038304280612) (lf 1022431475763118118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178773) (lf 114360215797796) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 3154468899) (lf 9150395803058917769260) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192781) (lf 981902372551442508) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056363) (lf 8560262104693537964044) (lf 2056363) (lf 2056363))) (node (node (lf 42334217707533) (lf 95666571755566) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124826914795094032) (lf 1135002771930923054) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 9372026973210245202010) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 936845484885409812) (lf 2056437) (lf 2056437))) (node (node (lf 3825410071) (lf 138546787041287) (lf 3825410071) (lf 3825410071)) (node (lf 136901614280873) (lf 1008905279020564532) (lf 136901614280873) (lf 136901614280873)) (node (lf 6376087639) (lf 124808529051668) (lf 6376087639) (lf 6376087639)) (node (lf 1121531563521933496) (lf 8117288053041151606810) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11208532131) (lf 1026940570868416602) (lf 11208532131) (lf 11208532131)) (node (lf 15503909063) (lf 1080983764853276726) (lf 15503909063) (lf 15503909063)) (node (lf 128108608413863) (lf 15235219512) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 118758396592166) (lf 3457325) (lf 3457325)))) (node (node (node (lf 319495) (lf 3473785) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8264979109117012951084) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761491) (lf 1135030259721961548) (lf 1761491) (lf 1761491)) (node (lf 16175177901) (lf 82472901722126) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 1116988374025961518) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 1135002771931103278) (lf 3691421747) (lf 3691421747)) (node (lf 14564384921) (lf 9150621013826612281444) (lf 14564384921) (lf 14564384921)) (node (lf 8389599349) (lf 7231817313704694988822) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107389979) (lf 1026922978682372154) (lf 6107389979) (lf 6107389979)) (node (lf 1423171021246464044) (lf 9298140896832749518900) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 53332690018385) (lf 1022407285701640218) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020088513050675347516) (lf 7674638256163890004000) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565667) (lf 1035951068658057312) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 1135033558256894006) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 1044959921408114758) (lf 62129454227529) (lf 62129454227529)) (node (lf 3547567) (lf 1044936275599523896) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062946280693907596) (lf 9371927868729675431980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 134155184308434) (lf 8855419057754612645974) (lf 134155184308434) (lf 134155184308434)) (node (lf 1958119) (lf 8560081961807954444302) (lf 1958119) (lf 1958119))) (node (node (lf 11879587985) (lf 1026919677798285319) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286613) (lf 8855464071760653877294) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 9372081028500401651824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023543) (lf 6789149499130388987926) (lf 2023543) (lf 2023543))) (node (node (lf 14765260940) (lf 119855693643852) (lf 14765260940) (lf 14765260940)) (node (lf 1441952) (lf 9372026952319524274228) (lf 1441952) (lf 1441952)) (node (lf 123709622460577) (lf 15235022880) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162371) (lf 118757993938976) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1144039658604183652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1144016568389828666) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 15235530846) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473751) (lf 114362363281476) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 122060555403356) (lf 548899)) (node (lf 11879653543) (lf 1144052852877934716) (lf 11879653543) (lf 11879653543)) (node (lf 14966907023) (lf 9150611983537613340730) (lf 14966907023) (lf 14966907023)) (node (lf 1958125) (lf 8560009903114404757516) (lf 1958125) (lf 1958125))) (node (node (lf 5033271307) (lf 1035922481221517356) (lf 5033271307) (lf 5033271307)) (node (lf 1071953480082866318) (lf 8855247898978539700270) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 122610110881943) (lf 8855446081551400173658) (lf 122610110881943) (lf 122610110881943)) (node (lf 8892402629997261095088) (lf 127552879132686) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243022086067363844) (lf 126452763508790) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 3691307031) (lf 1135006070465806388) (lf 3691307031) (lf 3691307031)) (node (lf 16980386013) (lf 1022405085873045518) (lf 16980386013) (lf 16980386013)) (node (lf 66527500640313) (lf 114359276273686) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1318945) (lf 1026938371845161046) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 139646433067062) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 16845684774) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 8560081975002093977638) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745468587) (lf 963864884029079596) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078722576) (lf 1080981565829988428) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194661) (lf 127552744914956) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731940491) (lf 95666571935790) (lf 9731940491) (lf 9731940491)) (node (lf 11879702697) (lf 8043618181331607306286) (lf 11879702697) (lf 11879702697)) (node (lf 53332287348809) (lf 8486529217773582450784) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056439) (lf 936849882931986452) (lf 2056439) (lf 2056439))) (node (node (lf 5972893717) (lf 102263507484730) (lf 5972893717) (lf 5972893717)) (node (lf 1116994424494424216) (lf 1144013269854945332) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 15101321431) (lf 2056212) (lf 15101321431) (lf 15101321431)) (node (lf 1121530463204868280) (lf 8560081968405024210970) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013854883) (lf 1080983766396960858) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1026943867054456886) (lf 5436416071) (lf 5436416071)) (node (lf 8781695141208057757862) (lf 124808529051708) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309873) (lf 7674674293757002055728) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 1026915279751970860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698602707) (lf 1144039658134208588) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 84671925010446) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1144009971790233646) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 8486466139891008454702) (lf 12550840499) (lf 12550840499)) (node (lf 136903762043033) (lf 9372026978707803340900) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389566517) (lf 720658407778156566) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111115) (lf 1080966174210916410) (lf 14698111115) (lf 14698111115)) (node (lf 8523309111) (lf 9150593965840568942644) (lf 8523309111) (lf 8523309111)) (node (lf 53332555800609) (lf 1022425977399590938) (lf 53332555800609) (lf 53332555800609)) (node (lf 1139548161054703836) (lf 101165807632416) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 125906229469349) (lf 1135030259721961477) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564335817) (lf 1144046255204073526) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642313) (lf 1022439175163199568) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162439) (lf 118759604551736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384583) (lf 123154228576263) (lf 1384583) (lf 1384583)) (node (lf 3288719403) (lf 9371954890327439704108) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 1958063) (lf 8191183109130111352846) (lf 1958063) (lf 1958063))) (node (node (lf 1204243) (lf 1135006071070359604) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 9298194936729743179822) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675210) (lf 1022399588180606988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147447) (lf 7969741119849947774998) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612443) (lf 125353251864652) (lf 6375612443) (lf 6375612443)) (node (lf 4765294659) (lf 963872580610506806) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 1022418281489170468) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3383707) (lf 122056528871456) (lf 3383707) (lf 3383707))) (node (node (lf 8486285992611741450374) (lf 1135033558861054054) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 8855401027962940342330) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803273) (lf 5903597691702104670220) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227993) (lf 8117504250012521594950) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 127556637229126) (lf 155653)) (node (lf 2751782949) (lf 1117024658043895920) (lf 2751782949) (lf 2751782949)) (node (lf 14966989003) (lf 8486484160886587736122) (lf 14966989003) (lf 14966989003)) (node (lf 9150634525732254580904) (lf 5682272791614206427148) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1646725) (lf 94566925910060) (lf 1646725) (lf 1646725)) (node (lf 25841409253391) (lf 9298194935630231552044) (lf 25841409253391) (lf 25841409253391)) (node (lf 47834326425623) (lf 9298185951520720978006) (lf 47834326425623) (lf 47834326425623)) (node (lf 13577312605488510992464) (lf 107761669537806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3422740499) (lf 102263641554998) (lf 3422740499) (lf 3422740499)) (node (lf 101167217918116) (lf 9298276001523035996206) (lf 101167217918116) (lf 101167217918116)) (node (lf 1810525) (lf 1022418279878557708) (lf 1810525) (lf 1810525)) (node (lf 7986798647) (lf 96767089967126) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612431) (lf 136348368306252) (lf 6375612431) (lf 6375612431)) (node (lf 8338874188302428700867) (lf 1080966172666970166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 1044959919126413348) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 828752495416639524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 9150368781461153497132) (lf 15637749925) (lf 15637749925)) (node (lf 1071971074081079438) (lf 9371981919621785370682) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958115) (lf 96766418878476) (lf 1958115) (lf 1958115))) (node (node (lf 10403045515) (lf 1135001673023848492) (lf 10403045515) (lf 10403045515)) (node (lf 26941189365777) (lf 963865983540707374) (lf 26941189365777) (lf 26941189365777)) (node (lf 118211661586583) (lf 9298185953719744233562) (lf 118211661586583) (lf 118211661586583)) (node (lf 958547) (lf 999887084514967572) (lf 958547) (lf 958547))) (node (node (lf 83573018345606) (lf 131950455947318) (lf 83573018345606) (lf 83573018345606)) (node (lf 11511025036863824265240) (lf 8264979113515059462196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 16845488142) (lf 53332690034775) (lf 53332690034775)) (node (lf 136905775456473) (lf 120956346138646) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15100813465) (lf 1135024762768031830) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821732469624815622) (lf 1080981565829988406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 16845766704) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321)))) (node (node (node (lf 565253) (lf 3506547) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 1080958476085542956) (lf 12550791339) (lf 12550791339)) (node (lf 16174948497) (lf 1026940568519524428) (lf 16174948497) (lf 16174948497)) (node (lf 7315693645) (lf 999877188910219278) (lf 7315693645) (lf 7315693645))) (node (node (lf 3154255887) (lf 1008901982968873006) (lf 3154255887) (lf 3154255887)) (node (lf 11879686289) (lf 9150422825756193669166) (lf 11879686289) (lf 11879686289)) (node (lf 12691792317210438467608) (lf 9298194964217533874272) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056403) (lf 13959299092) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 963872583899070522) (lf 12416393367) (lf 12416393367)) (node (lf 137451504287898) (lf 9150548929844295155764) (lf 137451504287898) (lf 137451504287898)) (node (lf 17114587355) (lf 82470016352278) (lf 17114587355) (lf 17114587355)) (node (lf 1007675) (lf 114359544709146) (lf 1007675) (lf 1007675))) (node (node (lf 55528894308389) (lf 1144034161046044762) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 1035953265466703926) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 2056252) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211577) (lf 108863462883376) (lf 3211577) (lf 3211577)))) (node (node (node (lf 598023) (lf 3506557) (lf 598023) (lf 598023)) (node (lf 97318390243469) (lf 8855401020266358947884) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564352197) (lf 1144046255204073548) (lf 14564352197) (lf 14564352197)) (node (lf 7449927727) (lf 8117288046444081840142) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 98964972601396) (lf 9731956877) (lf 9731956877)) (node (lf 837768498751226002) (lf 8855419035764380090414) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16711884953) (lf 9298240003512342544486) (lf 16711884953) (lf 16711884953)) (node (lf 16712114357) (lf 8191075027137100775446) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832328845) (lf 1135009369739460666) (lf 14832328845) (lf 14832328845)) (node (lf 8523276335) (lf 9150611980239078457396) (lf 8523276335) (lf 8523276335)) (node (lf 12986944728738600452128) (lf 15234973722) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2089087) (lf 7305793446681575456800) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113556504708) (lf 1035953267547095140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 981886979388571706) (lf 1663171) (lf 1663171)) (node (lf 128108608659625) (lf 1022439175700070488) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457357) (lf 13288128572) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 120960238452816) (lf 286727)) (node (lf 3288670245) (lf 1144046255808168048) (lf 3288670245) (lf 3288670245)) (node (lf 14027382927) (lf 9371927876426256826426) (lf 14027382927) (lf 14027382927)) (node (lf 893003) (lf 7674521151578461880332) (lf 893003) (lf 893003))) (node (node (lf 1384601) (lf 963864887183458348) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 9298276000423524368428) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511405016791359471638) (lf 9371981935014948159574) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192074417) (lf 8117540248023215046670) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 117656804573238) (lf 12013756563) (lf 12013756563)) (node (lf 134152566751396) (lf 98961147215924) (lf 134152566751396) (lf 134152566751396)) (node (lf 68725987057741) (lf 1022435872064864268) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712130775) (lf 101165136543766) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375563287) (lf 139646903238732) (lf 6375563287) (lf 6375563287)) (node (lf 97926681079912863791333380) (lf 117653516156982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1022418281623388198) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 990882084149493796) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3359083) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8043591158634331406380) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 9298276008120105762874) (lf 1712209) (lf 1712209)) (node (lf 1859787) (lf 107761535320076) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 810743599364210734) (lf 13624369291) (lf 13624369291)) (node (lf 62125695672361) (lf 1035923578652377134) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571270) (lf 9371981937213971415130) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 999889283538255892) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 136348502523958) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 9371783757939645825076) (lf 12416622761) (lf 12416622761)) (node (lf 6510338135) (lf 124806918242324) (lf 6510338135) (lf 6510338135)) (node (lf 136905641107641) (lf 720660606801412122) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15100813465) (lf 1008926172224684122) (lf 15100813465) (lf 15100813465)) (node (lf 14430036163) (lf 1008926169741606966) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563847118798886) (lf 1022435875017654328) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 108862791794726) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 837764093791649836) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1144034160575987788) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 675618013457858574) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 1035923580867362862) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686353) (lf 1008901980485681198) (lf 16174686353) (lf 16174686353)) (node (lf 15101272279) (lf 9298276029010826690656) (lf 15101272279) (lf 15101272279)) (node (lf 1728691) (lf 15570108436) (lf 1728691) (lf 1728691))) (node (node (lf 14564139161) (lf 1008908580038639674) (lf 14564139161) (lf 14564139161)) (node (lf 68723570860085) (lf 8486484157588052852788) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051161) (lf 15234940950) (lf 53332690051161) (lf 53332690051161)) (node (lf 2056379) (lf 90170691190816) (lf 2056379) (lf 2056379))) (node (node (lf 88255274414891845003001860) (lf 1026943869403299936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 1144039658134208566) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 16845930564) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506491) (lf 122057602613296) (lf 3506491) (lf 3506491)))) (node (node (node (lf 335897) (lf 3408255) (lf 335897) (lf 335897)) (node (lf 792728653582860428) (lf 8412697176895033917484) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16443449541) (lf 8265123247394833252438) (lf 16443449541) (lf 16443449541)) (node (lf 1974511) (lf 90169483231246) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 981883683739484212) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834773) (lf 9150593962542034059310) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 9372081023002843512934) (lf 1794139) (lf 1794139)) (node (lf 2007269) (lf 738672806287671318) (lf 2007269) (lf 2007269))) (node (node (lf 14765260954) (lf 1144016568994218042) (lf 14765260954) (lf 14765260954)) (node (lf 12349472928) (lf 9150620987438333214772) (lf 12349472928) (lf 12349472928)) (node (lf 123710025113761) (lf 1022425977802244128) (lf 123710025113761) (lf 123710025113761)) (node (lf 140204511772894) (lf 8560181050895361425440) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 56628540153895) (lf 1117018060974129252) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698504331) (lf 1080966172667117626) (lf 14698504331) (lf 14698504331)) (node (lf 136904835915977) (lf 14764761180) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359063) (lf 14898937916) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 120960775323736) (lf 548875)) (node (lf 7046832169) (lf 1144050653250650119) (lf 7046832169) (lf 7046832169)) (node (lf 14966939847) (lf 9298167921729048674362) (lf 14966939847) (lf 14966939847)) (node (lf 811083) (lf 84671790792716) (lf 811083) (lf 811083))) (node (node (lf 1138699) (lf 1008900883457245228) (lf 1138699) (lf 1138699)) (node (lf 792729753094504590) (lf 6862999539014284247086) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311441748119) (lf 9298276023513268551766) (lf 119311441748119) (lf 119311441748119)) (node (lf 132506789224625) (lf 120955809267726) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1243006692703223812) (lf 123154362794038) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 31339772698647) (lf 1026919677798301748) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 16845471756) (lf 16980353243) (lf 16980353243)) (node (lf 1144050661371723990) (lf 107762206408726) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 188431) (lf 1008923973201428566) (lf 188431) (lf 188431)) (node (lf 15369543875) (lf 131948912148534) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076771388835266596) (lf 1022435873809694758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195157) (lf 120957285662756) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 9371756731943835041836) (lf 3959808043) (lf 3959808043)) (node (lf 53331750395921) (lf 1008923970718318668) (lf 53331750395921) (lf 53331750395921)) (node (lf 1663147) (lf 118756651761676) (lf 1663147) (lf 1663147))) (node (node (lf 9887652990688889487364) (lf 837765197128482862) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 1144009971319881774) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061472918) (lf 9298276025712291807322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 972874282441244692) (lf 2007267) (lf 2007267))) (node (node (lf 5972893719) (lf 138547525812278) (lf 5972893719) (lf 5972893719)) (node (lf 136901614280857) (lf 1035926877187440692) (lf 136901614280857) (lf 136901614280857)) (node (lf 8523604059) (lf 124809065988116) (lf 8523604059) (lf 8523604059)) (node (lf 1121531563521802424) (lf 8191075029336124031002) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11476967587) (lf 1035947769988956250) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1117012562409111606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805189808295) (lf 16845832248) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522861) (lf 120957419880486) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3506553) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 8412553061706957799468) (lf 33538393350157) (lf 33538393350157)) (node (lf 1794259) (lf 1144037459110920268) (lf 1794259) (lf 1794259)) (node (lf 16980484325) (lf 5903651735997144842254) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 1116988374160179246) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 1144009971320061998) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930391) (lf 9298194966416557129828) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131109) (lf 8117261029244364079126) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627475) (lf 1035930177802911802) (lf 12550627475) (lf 12550627475)) (node (lf 1423205656064114732) (lf 9371927873127721943092) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332690018337) (lf 1022408385213284378) (lf 53332690018337) (lf 53332690018337)) (node (lf 14020088513050675216444) (lf 8560081971703559094304) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229436579) (lf 1080987064797626464) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1144040757645852726) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 15235334214) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195205) (lf 12348522552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1106053) (lf 95666437472263) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 8412724198492798189612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134154915823812) (lf 9150566962934502342742) (lf 134154915823812) (lf 134154915823812)) (node (lf 16040911023) (lf 96766553096206) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027071633) (lf 1026919680147488820) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 9371972905825460846638) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357895706) (lf 9372081032898448162936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523817079) (lf 747680005542428694) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214813719) (lf 119855827861580) (lf 2214813719) (lf 2214813719)) (node (lf 12349472928) (lf 9372062981116543303732) (lf 12349472928) (lf 12349472928)) (node (lf 1013431976714764496) (lf 16845635616) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227907) (lf 8191345248612301635616) (lf 3227907) (lf 3227907))) (node (node (lf 127004935774371) (lf 1144039658738401380) (lf 127004935774371) (lf 127004935774371)) (node (lf 51132727140421) (lf 8043744288718243676218) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388457) (lf 15570108515) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490135) (lf 120959433146436) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 127558113624156) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 783720896786710572) (lf 12416524455) (lf 12416524455)) (node (lf 16040648847) (lf 9371972912422530613306) (lf 16040648847) (lf 16040648847)) (node (lf 1941731) (lf 87970325725196) (lf 1941731) (lf 1941731))) (node (node (lf 9597722763) (lf 1035922481355735084) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082833550) (lf 9150395804158429397038) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 135804250415303) (lf 9150593986731289870426) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919390896) (lf 720658405899026452) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5838675991) (lf 126452897726518) (lf 5838675991) (lf 5838675991)) (node (lf 93696104703966975552176150) (lf 1144013269854765108) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843421) (lf 1022413881966198798) (lf 1843421) (lf 1843421)) (node (lf 13872496543863466164312) (lf 8117540252421261557782) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6509830169) (lf 1035945571099918422) (lf 6509830169) (lf 6509830169)) (node (lf 56630687899719) (lf 981902372551442486) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229124) (lf 1022431476434206768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326229) (lf 96768163708966) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 11611234467) (lf 981879282806997036) (lf 11611234467) (lf 11611234467)) (node (lf 15101206729) (lf 1117010363385823308) (lf 15101206729) (lf 15101206729)) (node (lf 8389533805) (lf 675618010907705358) (lf 8389533805) (lf 8389533805))) (node (node (lf 11610988683) (lf 963865986695086126) (lf 11610988683) (lf 11610988683)) (node (lf 11879702673) (lf 8264979110216524578862) (lf 11879702673) (lf 11879702673)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 1044936275599491092) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 102263641702458) (lf 3825475609) (lf 3825475609)) (node (lf 1531963) (lf 8043744285419708792884) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 1022401787874983958) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056315) (lf 96767358402586) (lf 2056315) (lf 2056315))) (node (node (lf 12013887651) (lf 1117012563281772634) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 1080987063388209206) (lf 5973286983) (lf 5973286983)) (node (lf 9076843046387410583718) (lf 124809065988156) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424565) (lf 8560118009296671146032) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 1116987273641558060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 1135033558256894028) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 6493974567954688507918) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 1144009971924451374) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 8855401021365870575662) (lf 12148170915) (lf 12148170915)) (node (lf 15101272265) (lf 9298276031209849946212) (lf 15101272265) (lf 15101272265)) (node (lf 7852564533) (lf 7231844335302459260950) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698373275) (lf 1116994971095728186) (lf 14698373275) (lf 14698373275)) (node (lf 483375) (lf 9298167918430513791028) (lf 483375) (lf 483375)) (node (lf 53332555735073) (lf 1022431474957811738) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105000128748) (lf 972865486348320800) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 125906229502117) (lf 1135030260326170720) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077641) (lf 1135043453861691446) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642281) (lf 1044959922079203408) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260743) (lf 120958627840056) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646727) (lf 139647037456389) (lf 1646727) (lf 1646727)) (node (lf 26941189349391) (lf 8486529189186280128556) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106587207) (lf 9150593984532266614870) (lf 48934106587207) (lf 48934106587207)) (node (lf 1974385) (lf 101164599672846) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 1135006071204577332) (lf 1543675923) (lf 1543675923)) (node (lf 93091568007182266614972436) (lf 9371981913024715604014) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956933029675162) (lf 1022401787203895308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800679) (lf 8191102048734865047574) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214780943) (lf 125353386082380) (lf 2214780943) (lf 2214780943)) (node (lf 13356277955) (lf 981886979388424246) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 124805576097828) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178761) (lf 127554087092256) (lf 3178761) (lf 3178761))) (node (node (lf 1035920284480454790) (lf 1135033558995271782) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947140) (lf 9150548933142830039098) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803241) (lf 7674485122781442850828) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277145) (lf 114362497499206) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 8560262142076933308496) (lf 548869)) (node (lf 3288670247) (lf 1135039056419192944) (lf 3288670247) (lf 3288670247)) (node (lf 14027415695) (lf 8855419042361449857082) (lf 14027415695) (lf 14027415695)) (node (lf 9150666052579047833768) (lf 5903633720499123699724) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1253521) (lf 837764097616855084) (lf 1253521) (lf 1253521)) (node (lf 3154436111) (lf 9371981911925203976236) (lf 3154436111) (lf 3154436111)) (node (lf 52232641372183) (lf 9371972927815693402198) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488510992432) (lf 108861181181966) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 8926101558) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 9372062977818008420398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555817037) (lf 124803965485068) (lf 53332555817037) (lf 53332555817037)) (node (lf 7986667575) (lf 7674674279463350894614) (lf 7986667575) (lf 7986667575))) (node (node (lf 778273) (lf 136348502523980) (lf 778273) (lf 778273)) (node (lf 1613893) (lf 1116994970222805046) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 15235055652) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 8560118002699601379364) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1138823) (lf 3457383) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 9371729710346070769708) (lf 12416589993) (lf 12416589993)) (node (lf 1071978771065159822) (lf 9150666026733141884986) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2056431) (lf 7674674273965792755724) (lf 2056431) (lf 2056431))) (node (node (lf 11476787339) (lf 1144008872278605868) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 981880382318624814) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 9371972930014716657754) (lf 122609976533143) (lf 122609976533143)) (node (lf 958515) (lf 1044923081459761172) (lf 958515) (lf 958515))) (node (node (lf 963853893275631750) (lf 136347495350277) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94300641405253634983526424) (lf 8412553066105004310580) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825498701915) (lf 124805307432980) (lf 69825498701915) (lf 69825498701915)) (node (lf 136905775456441) (lf 8560289131788860375062) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319057) (lf 1135024762902249558) (lf 1319057) (lf 1319057)) (node (lf 12027736550504451858438) (lf 1117010363385823286) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1892455) (lf 124806918275128) (lf 1892455) (lf 1892455)) (node (lf 3227941) (lf 101166210285606) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155205) (lf 3539315) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 1116987273641377836) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353737) (lf 1080983764853276748) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315693613) (lf 9529622542) (lf 7315693613) (lf 7315693613))) (node (node (lf 3154239499) (lf 1008901983103090734) (lf 3154239499) (lf 3154239499)) (node (lf 16174686381) (lf 9297996778346138517550) (lf 16174686381) (lf 16174686381)) (node (lf 12691900403601495359512) (lf 9371981940512506298464) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056371) (lf 14496235540) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 981886982274367546) (lf 14563877015) (lf 14563877015)) (node (lf 137451504222362) (lf 9371909858729212428340) (lf 137451504222362) (lf 137451504222362)) (node (lf 17114587351) (lf 1022431474689376278) (lf 17114587351) (lf 17114587351)) (node (lf 2072827) (lf 120956614574106) (lf 2072827) (lf 2072827))) (node (node (lf 55528894341157) (lf 1144034161180262490) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 1080989262411497526) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 1022431477776384068) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277113) (lf 114361021104176) (lf 3277113) (lf 3277113)))) (node (node (node (lf 204817) (lf 3539325) (lf 204817) (lf 204817)) (node (lf 130304007577765) (lf 9150548925446248644652) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832787653) (lf 1135043453861691468) (lf 14832787653) (lf 14832787653)) (node (lf 8523735087) (lf 8191075022739054264334) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 98965106819124) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 9150566940944269787182) (lf 1482805) (lf 1482805)) (node (lf 136904298930377) (lf 9372026979807314968678) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980549861) (lf 8560009908611962896406) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832377997) (lf 1144016568389681157) (lf 14832377997) (lf 14832377997)) (node (lf 1040439) (lf 9298185932829023305780) (lf 1040439) (lf 1040439)) (node (lf 123710025212121) (lf 16845586458) (lf 123710025212121) (lf 123710025212121)) (node (lf 14093884496544902529118) (lf 8560172043696106668064) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113757855876) (lf 1035953267681312868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794251) (lf 1008908577555447866) (lf 1794251) (lf 1794251)) (node (lf 136905372803303) (lf 1044959922616074328) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244369) (lf 13959299132) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548871) (lf 3375457) (lf 122059750096976) (lf 548871)) (node (lf 3825541157) (lf 1135043454465704056) (lf 3825541157) (lf 3825541157)) (node (lf 16040845521) (lf 8486511182484352008250) (lf 16040845521) (lf 16040845521)) (node (lf 892971) (lf 82472767504396) (lf 892971) (lf 892971))) (node (node (lf 1646745) (lf 963864887317676076) (lf 1646745) (lf 1646745)) (node (lf 131403519221927) (lf 9372062976718496792620) (lf 131403519221927) (lf 131403519221927)) (node (lf 103367511432038389123694614) (lf 9150666042126304673878) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507191877809) (lf 8560262105793049591822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161240211) (lf 119855693643830) (lf 14161240211) (lf 14161240211)) (node (lf 134152768102564) (lf 963869282075590708) (lf 134152768102564) (lf 134152768102564)) (node (lf 1567305453124927564) (lf 1022439170599796748) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 17114783975) (lf 936831191234347030) (lf 17114783975) (lf 17114783975))) (node (node (lf 221199) (lf 139647037456460) (lf 221199) (lf 221199)) (node (lf 11953940559313576148996) (lf 119852807847990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139018789) (lf 124805710315558) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 999889283538452516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 8264952087519248678956) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395977) (lf 9372062984415078187066) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859755) (lf 8560226075896518934540) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 810743599498428462) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 1080959575597170734) (lf 62125695672337) (lf 62125695672337)) (node (lf 8191327264458147414166) (lf 9150666044325327929434) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 111830139851395718072385586) (lf 11006148628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1677910037) (lf 138546787041285) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 963869282075770932) (lf 12416622745) (lf 12416622745)) (node (lf 8523620447) (lf 15234203668) (lf 8523620447) (lf 8523620447)) (node (lf 136904835801273) (lf 7231844337501482516506) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15100813457) (lf 1008926172358901850) (lf 15100813457) (lf 15100813457)) (node (lf 15503777987) (lf 1026940568519524406) (lf 15503777987) (lf 15503777987)) (node (lf 108203214782563297027211302) (lf 1044959920468590648) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 8117504232420335550502) (lf 3309863) (lf 3309863)))) (node (node (node (lf 122887) (lf 3424633) (lf 122887) (lf 122887)) (node (lf 24741897609229) (lf 7896044227642150830124) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1080987063388209228) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 8117243010447808053262) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 1080959577006932014) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 1080959575597350958) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384969) (lf 9372063005305799114848) (lf 14564384969) (lf 14564384969)) (node (lf 9224480056518695862450) (lf 5903651740395191353366) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972878685320454294) (lf 1008908580172857402) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 68723570860077) (lf 8855419039062914973748) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051153) (lf 16845553686) (lf 53332690051153) (lf 53332690051153)) (node (lf 2072701) (lf 8560036935707285307424) (lf 2072701) (lf 2072701))) (node (node (lf 95119098552483) (lf 1035951066443415557) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027399367) (lf 1080990361923141686) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 1022431477910601798) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309885) (lf 127555160834096) (lf 3309885) (lf 3309885)))) (node (node (node (lf 598041) (lf 3441023) (lf 598041) (lf 598041)) (node (lf 1062946280693907620) (lf 9150566939844758159404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098999269854691524) (lf 8412697199984778100822) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16175194287) (lf 91268994875406) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456909) (lf 1008905281503756340) (lf 11879456909) (lf 11879456909)) (node (lf 29140480991253) (lf 9298167915131978907694) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278171) (lf 9298276037806919712880) (lf 51133398278171) (lf 51133398278171)) (node (lf 16443547829) (lf 90170020102166) (lf 16443547829) (lf 16443547829))) (node (node (lf 120957017735308) (lf 117656670355532) (lf 120957017735308) (lf 120957017735308)) (node (lf 1507504) (lf 9371981916323250487348) (lf 1507504) (lf 1507504)) (node (lf 123709890961617) (lf 1022435873407041568) (lf 123709890961617) (lf 123709890961617)) (node (lf 140204511707358) (lf 108862389141536) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 56628003266595) (lf 1135032459349426276) (lf 56628003266595) (lf 56628003266595)) (node (lf 44535388921925) (lf 1116994970222952506) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915945) (lf 15235514460) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408215) (lf 15570108476) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 122060286967896) (lf 286739)) (node (lf 7046897705) (lf 1144050653854679160) (lf 7046897705) (lf 7046897705)) (node (lf 13624729743) (lf 9371954898024021098554) (lf 13624729743) (lf 13624729743)) (node (lf 614443) (lf 6789122472035066576908) (lf 614443) (lf 614443))) (node (node (lf 1006739467) (lf 1008900883591462956) (lf 1006739467) (lf 1006739467)) (node (lf 1071953480082866342) (lf 810743595539005486) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610110881991) (lf 9372062999808240975958) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085498367919587536) (lf 8560289127390813863950) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10182836929063844724740) (lf 125353251864630) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691405351) (lf 1080962874132054068) (lf 3691405351) (lf 3691405351)) (node (lf 1810651) (lf 1022399588314824718) (lf 1810651) (lf 1810651)) (node (lf 2039929) (lf 108861718052886) (lf 2039929) (lf 2039929))) (node (node (lf 6375530511) (lf 1008923973335646294) (lf 6375530511) (lf 6375530511)) (node (lf 15369576645) (lf 136347495530550) (lf 15369576645) (lf 15369576645)) (node (lf 130307766132933) (lf 1044959919260631078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227925) (lf 127554355527716) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3408241) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 837764092583657516) (lf 3154468875) (lf 3154468875)) (node (lf 62127843418129) (lf 1026938369496236108) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224444023323630321834) (lf 120955675049996) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9887797105876965343236) (lf 837765197262700590) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702701) (lf 837765193303277614) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 9372063002007264231514) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 990888681219162132) (lf 2007251) (lf 2007251))) (node (node (lf 2214797333) (lf 139646903238710) (lf 2214797333) (lf 2214797333)) (node (lf 16711622825) (lf 1116991671688069172) (lf 16711622825) (lf 16711622825)) (node (lf 8523604055) (lf 127558583386132) (lf 8523604055) (lf 8523604055)) (node (lf 9187586568371679461560) (lf 87971265249306) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013838499) (lf 1035947770123173978) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1135026961187029046) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 124807723647036) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211569) (lf 122056931524646) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 9150422824656682041388) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728707) (lf 1117018059967332428) (lf 1728707) (lf 1728707)) (node (lf 15906676909) (lf 6493947546356924235790) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 1135002772535476270) (lf 5435957263) (lf 5435957263)) (node (lf 3557187603) (lf 8043744282121173909550) (lf 3557187603) (lf 3557187603)) (node (lf 123709622509721) (lf 9371981942711529554020) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131061) (lf 84672461881366) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111123) (lf 1035930177937129530) (lf 14698111123) (lf 14698111123)) (node (lf 3959873583) (lf 8412724202890844700724) (lf 3959873583) (lf 3959873583)) (node (lf 53332689952801) (lf 1022413882771505178) (lf 53332689952801) (lf 53332689952801)) (node (lf 14020088513050138345532) (lf 96767761055776) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99517413531813) (lf 1117015861816655968) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 1117024657037197366) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 16845946950) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260741) (lf 108863999754296) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187975) (lf 9060139013) (lf 1187975) (lf 1187975)) (node (lf 1062946280693858444) (lf 9150593961442522431532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184259268) (lf 9298140915524447191126) (lf 134155184259268) (lf 134155184259268)) (node (lf 2089199) (lf 7674674275065304383502) (lf 2089199) (lf 2089199))) (node (node (lf 14027202705) (lf 1116991672560844852) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 8855473078959908634670) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584816600607743361050) (lf 1022395190134030348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147495) (lf 7231871356900223533078) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813711) (lf 123154228576332) (lf 2214813711) (lf 2214813711)) (node (lf 12349472928) (lf 9372080995515052818484) (lf 12349472928) (lf 12349472928)) (node (lf 8302034753247350751392) (lf 1022408385884373028) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3416479) (lf 120957017227296) (lf 3416479) (lf 3416479))) (node (node (lf 127005338443943) (lf 1080990363332509798) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 8265105217603160948794) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899593) (lf 15571116136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178841) (lf 122058944790596) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 127558247841886) (lf 1138821)) (node (lf 15637749927) (lf 6862972516317008347180) (lf 15637749927) (lf 15637749927)) (node (lf 16040845455) (lf 8855473085556978401338) (lf 16040845455) (lf 16040845455)) (node (lf 2056429) (lf 6789140486433576091660) (lf 2056429) (lf 2056429))) (node (node (lf 10403029131) (lf 1080958477495304236) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 9371756733043346669614) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441649815) (lf 9298167939321234718810) (lf 119311441649815) (lf 119311441649815)) (node (lf 1085498367650955440) (lf 999881586956746772) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5838659603) (lf 131948911968261) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 837768491838160948) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 1022425976594284558) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164280) (lf 8560262110191096102934) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6509830161) (lf 1080981567239487574) (lf 6509830161) (lf 6509830161)) (node (lf 56630687883331) (lf 1008923970718318646) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074085041039229092) (lf 1022439173015715888) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162391) (lf 828753594928267302) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106501) (lf 3359091) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 1008900880973873196) (lf 12550774955) (lf 12550774955)) (node (lf 16174948553) (lf 1135024762163740748) (lf 16174948553) (lf 16174948553)) (node (lf 7584194637) (lf 720654007852498958) (lf 7584194637) (lf 7584194637))) (node (node (lf 11611021453) (lf 963865986829303854) (lf 11611021453) (lf 11611021453)) (node (lf 16174686383) (lf 8412553062806469427246) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348761) (lf 9150612004428334268512) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023635) (lf 12348489748) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 963872580610506757) (lf 5972959257) (lf 5972959257)) (node (lf 4094124059) (lf 8265105214304626065460) (lf 4094124059) (lf 4094124059)) (node (lf 17114603743) (lf 1022405086409916438) (lf 17114603743) (lf 17114603743)) (node (lf 1024123) (lf 7674674281662374150170) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 1117012563415990362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1117015860944044086) (lf 7047028807) (lf 7047028807)) (node (lf 9076870067985174806694) (lf 127558583386172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473717) (lf 101166881374256) (lf 3473717) (lf 3473717)))) (node (node (node (lf 139271) (lf 3416479) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 1144008871808434220) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1144040757645852748) (lf 14698569923) (lf 14698569923)) (node (lf 8523751535) (lf 6789122473134578204686) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 98964972421172) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 9150548926545760272430) (lf 12148170899) (lf 12148170899)) (node (lf 16711950553) (lf 9372063007504822370404) (lf 16711950553) (lf 16711950553)) (node (lf 16980582645) (lf 7674566193072293806102) (lf 16980582645) (lf 16980582645))) (node (node (lf 981886983751221386) (lf 1116994970222804999) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8523309103) (lf 9371954894725486215220) (lf 8523309103) (lf 8523309103)) (node (lf 53332287299617) (lf 1022435873004388378) (lf 53332287299617) (lf 53332287299617)) (node (lf 139105000128732) (lf 999887084515196960) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6641602578041397330052) (lf 1135030260460388448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 1144050653250650166) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 13959454800) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293511) (lf 122058139484216) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1187973) (lf 783720902088310828) (lf 1187973) (lf 1187973)) (node (lf 3288719399) (lf 8855464070661142249516) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 9298167937122211463254) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856913457) (lf 936826793187835918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 1144013270325116980) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 9150666020136072118318) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9224371956933029609626) (lf 1022407284762116108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800663) (lf 91269531746326) (lf 8523800663) (lf 8523800663))) (node (node (lf 270359) (lf 126452763508812) (lf 270359) (lf 270359)) (node (lf 13624713411) (lf 1008908577555300406) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 1022424878559035428) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211529) (lf 747687702123823140) (lf 3211529) (lf 3211529))) (node (node (lf 1035923583082487942) (lf 1144040758115811430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100344827939109294114947084) (lf 9298122885732774887482) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150666052579048063176) (lf 78074720927756) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3342681) (lf 118760544075846) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 118761215164496) (lf 90119)) (node (lf 3825541159) (lf 1144046255673950320) (lf 3825541159) (lf 3825541159)) (node (lf 14966988999) (lf 9150566947541339553850) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052578913616040) (lf 6124994649384040972300) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1384593) (lf 94566926090284) (lf 1384593) (lf 1384593)) (node (lf 97318524510375) (lf 9150666019036560490540) (lf 97318524510375) (lf 97318524510375)) (node (lf 103367511432038939215151174) (lf 8855473100950141190230) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510795824) (lf 8117504219226196017166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 9060319286) (lf 12013723795) (lf 12013723795)) (node (lf 134152768102578) (lf 9372080992216517935150) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725987057755) (lf 1022425976460066828) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114800375) (lf 8117396137233185439766) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812127759) (lf 138547391594572) (lf 1812127759) (lf 1812127759)) (node (lf 55530505183301) (lf 1135009369000722486) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 16845668388) (lf 1859779) (lf 1859779)) (node (lf 3195149) (lf 101166076067876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 810742494550982700) (lf 15637815465) (lf 15637815465)) (node (lf 1071978771065127054) (lf 9298239979323086733370) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958091) (lf 101164465455116) (lf 1958091) (lf 1958091))) (node (node (lf 13624270987) (lf 1144008871808172039) (lf 13624270987) (lf 13624270987)) (node (lf 62125695688745) (lf 1008901980485500974) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653068439) (lf 8855473103149164445786) (lf 135804653068439) (lf 135804653068439)) (node (lf 974931) (lf 10737680404) (lf 974931) (lf 974931))) (node (node (lf 117657945956486) (lf 136348368306230) (lf 117657945956486) (lf 117657945956486)) (node (lf 11511308765289750265880) (lf 8855274923874838855732) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510338139) (lf 124805575901204) (lf 6510338139) (lf 6510338139)) (node (lf 136905775325369) (lf 122055857782806) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15100813457) (lf 1144031962022789206) (lf 15100813457) (lf 15100813457)) (node (lf 14430052551) (lf 1135024762163740726) (lf 14430052551) (lf 14430052551)) (node (lf 57731273252903) (lf 1022425979412856888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260709) (lf 11140562982) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 1135001672419295276) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353681) (lf 1117012562409111628) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389501005) (lf 5903633721598635327502) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448974183116652550) (lf 1026916381478387758) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030833297) (lf 9371783754641110941742) (lf 132503030833297) (lf 132503030833297)) (node (lf 103972048137830297584074776) (lf 9298240000213807661152) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 14764703764) (lf 1859795) (lf 1859795))) (node (node (lf 12416458905) (lf 981886982408585274) (lf 12416458905) (lf 12416458905)) (node (lf 1126002723126591642) (lf 8265123228703135580212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1144037465621479638) (lf 1022435872735952918) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089211) (lf 122056126218266) (lf 2089211) (lf 2089211))) (node (node (lf 88253503491431971867082756) (lf 1026943867054456837) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 1117018059967332406) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 1044959921273897028) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309881) (lf 118759067680816) (lf 3309881) (lf 3309881)))) (node (node (node (lf 335889) (lf 3359103) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 9298122878036193493036) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832836805) (lf 1144050653250650188) (lf 14832836805) (lf 14832836805)) (node (lf 16175194343) (lf 8560009904213916385294) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879456911) (lf 963869285229969460) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286643) (lf 9298140893534214635566) (lf 33538930286643) (lf 33538930286643)) (node (lf 136904298930329) (lf 9298276032309361573990) (lf 136904298930329) (lf 136904298930329)) (node (lf 2072821) (lf 87970996813846) (lf 2072821) (lf 2072821))) (node (node (lf 10738679948) (lf 1144016568860000314) (lf 10738679948) (lf 10738679948)) (node (lf 1040431) (lf 9371972909123995729972) (lf 1040431) (lf 1040431)) (node (lf 123710025179345) (lf 1022408385615937568) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443678942) (lf 107762877497376) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 1080989263820882020) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 1026922976333365306) (lf 1663115) (lf 1663115)) (node (lf 132506789404873) (lf 15235481688) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260753) (lf 14496235580) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 127557308317776) (lf 155659)) (node (lf 7046766629) (lf 1135043454599921784) (lf 7046766629) (lf 7046766629)) (node (lf 14966988943) (lf 8855446063959214129210) (lf 14966988943) (lf 14966988943)) (node (lf 909411) (lf 5903651734897633214476) (lf 909411) (lf 909411))) (node (node (lf 1646761) (lf 981879285692973100) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 9372080991117006307372) (lf 131403519221903) (lf 131403519221903)) (node (lf 122610110882003) (lf 9298239994716249522262) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507057856689) (lf 118756785979406) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 945853788618670227) (lf 119855827861558) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825655847) (lf 981883680853508148) (lf 3825655847) (lf 3825655847)) (node (lf 15101305051) (lf 1044959917515800588) (lf 15101305051) (lf 15101305051)) (node (lf 17114783959) (lf 999881586957058070) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375563279) (lf 981902375437156438) (lf 6375563279) (lf 6375563279)) (node (lf 11953940561512800755716) (lf 123151745384502) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 107598678076773038304280644) (lf 1022425978204897318) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162383) (lf 11006345252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3506539) (lf 1335435) (lf 1335435)) (node (lf 3959791659) (lf 8412526040109193527340) (lf 3959791659) (lf 3959791659)) (node (lf 62127843418185) (lf 9372080998813587701818) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056395) (lf 114358605185036) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 95666437537838) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1116988373153005614) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 9298239996915272777818) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 11140382740) (lf 2023669) (lf 2023669))) (node (node (lf 2214797335) (lf 138547391594550) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 981883680853688372) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451415) (lf 124807857881108) (lf 69825364451415) (lf 69825364451415)) (node (lf 1121531563521933528) (lf 7674566195271317061658) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2617548835) (lf 1026940570734198874) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1035947767908483126) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 12348842040) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375405) (lf 114360350015526) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 8043618180232095678508) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107586579) (lf 1117015860944044108) (lf 6107586579) (lf 6107586579)) (node (lf 16980517101) (lf 8191029986742780477454) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 1080959577141149742) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 1116988373153185838) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 9372081019704308629600) (lf 16711885015) (lf 16711885015)) (node (lf 2007157) (lf 693636810013884438) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 1026922978548154426) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 9150566944242804670516) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051105) (lf 1022405086678351898) (lf 53332690051105) (lf 53332690051105)) (node (lf 14020088513050675347548) (lf 91270202834976) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 99517413499043) (lf 1035951068523839584) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 1117019159478976566) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 1022435875957178438) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 936849882932019256) (lf 3350935) (lf 3350935)))) (node (node (node (lf 598057) (lf 3473791) (lf 598057) (lf 598057)) (node (lf 8707655931444491223180) (lf 9298140892434703007788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120960776290500) (lf 8486484176279750525014) (lf 120960776290500) (lf 120960776290500)) (node (lf 17114718439) (lf 7674638246268285353998) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940557) (lf 1026919680013271092) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 9371954891426951331886) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961290) (lf 9372063014101892137072) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007221) (lf 6494001593950499291158) (lf 2007221) (lf 2007221))) (node (node (lf 14765211788) (lf 117656804573260) (lf 14765211788) (lf 14765211788)) (node (lf 1507488) (lf 9150666023434607001652) (lf 1507488) (lf 1507488)) (node (lf 123709890961569) (lf 1044959918857977888) (lf 123709890961569) (lf 123709890961569)) (node (lf 1148555360443678942) (lf 114359947362336) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 56628540203047) (lf 1135032459483644004) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 1135009369000869946) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 16846127196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424599) (lf 108864805060676) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 127557845188696) (lf 548883)) (node (lf 11342766245) (lf 1144052852743716988) (lf 11342766245) (lf 11342766245)) (node (lf 14966939791) (lf 8486529196882861523002) (lf 14966939791) (lf 14966939791)) (node (lf 109412288176133264657432618) (lf 7969714092754625363980) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812045835) (lf 1026915281966759980) (lf 1812045835) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 7896017207143898185774) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804653084887) (lf 9372081014206750490710) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919587504) (lf 122055320911886) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1243022085866012676) (lf 126450682740741) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3691405335) (lf 1116991671687888948) (lf 3691405335) (lf 3691405335)) (node (lf 16980353243) (lf 1022401787338113038) (lf 16980353243) (lf 16980353243)) (node (lf 66528305946681) (lf 8117504223624242528278) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 778263) (lf 1026938371710943318) (lf 778263) (lf 778263)) (node (lf 1026930679425286276) (lf 138546787221558) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132901) (lf 15235072038) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 6789194543922755797030) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (node (lf 3959775243) (lf 94563100704812) (lf 3959775243) (lf 3959775243)) (node (lf 12396644407632368042000) (lf 1035945568885194828) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941613) (lf 122055186694156) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270329483268) (lf 95666437718062) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 132503030849709) (lf 7896044228741662457902) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 9372081016405773746266) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 11811553300) (lf 2007219) (lf 2007219))) (node (node (lf 3825410069) (lf 139647037456438) (lf 3825410069) (lf 3825410069)) (node (lf 16711622809) (lf 1135006070465986612) (lf 16711622809) (lf 16711622809)) (node (lf 15101321435) (lf 1859604) (lf 15101321435) (lf 15101321435)) (node (lf 1121531562716496056) (lf 91269800181786) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11476983971) (lf 1080983766262743130) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 1144034160575987766) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 124807857881148) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 127554489745446) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 9371783753541599313964) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728659) (lf 1135032458745249868) (lf 1728659) (lf 1728659)) (node (lf 16980484269) (lf 7674539167076483022862) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731789) (lf 1135002772669693998) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 8265105211006091182126) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043081) (lf 9150666049822886068324) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389566565) (lf 6789122477532624715798) (lf 8389566565) (lf 8389566565))) (node (node (lf 12550627467) (lf 1080966174076698682) (lf 12550627467) (lf 12550627467)) (node (lf 483383) (lf 8855446060660679245876) (lf 483383) (lf 483383)) (node (lf 53332555800657) (lf 1022418280818081818) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852565098911132447113276) (lf 8191183119025716002848) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692598437) (lf 1117015861950873696) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 1135039055815114806) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738601) (lf 1022435876628267088) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342661) (lf 114361557975096) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253511) (lf 119855693643783) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 9298167914032467279916) (lf 1433647) (lf 1433647)) (node (lf 134155184308420) (lf 9371927891819419615318) (lf 134155184308420) (lf 134155184308420)) (node (lf 17114718383) (lf 8117396132835138928654) (lf 17114718383) (lf 17114718383))) (node (node (lf 7674638256168252850316) (lf 1116991671687872519) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 9150620984139798331438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584825607806998102042) (lf 124803965157388) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 7674593214670058078230) (lf 8121147479) (lf 8121147479))) (node (node (lf 270363) (lf 123154362794060) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 102259682132022) (lf 1597507) (lf 1597507)) (node (lf 1013431976714764448) (lf 747687706351681572) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3514795) (lf 8560289137286418513952) (lf 3514795) (lf 3514795))) (node (node (lf 783718705347707014) (lf 1117019160485757030) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 51132727140365) (lf 8486466146488078221370) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835899561) (lf 16846225512) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211609) (lf 127556503011396) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 7895990184446622285868) (lf 11879653541) (lf 11879653541)) (node (lf 1071978771065159878) (lf 9150620990736868098106) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1941707) (lf 738667308729532428) (lf 1941707) (lf 1941707))) (node (node (lf 11476770955) (lf 1116987274514333740) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 837765192095285294) (lf 1450033) (lf 1450033)) (node (lf 135804250415255) (lf 9371954915616207143002) (lf 135804250415255) (lf 135804250415255)) (node (lf 1085497268139327664) (lf 10066509844) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5838921751) (lf 131950321729590) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 7896044232040197341236) (lf 66524279136309) (lf 66524279136309)) (node (lf 2072797) (lf 1022431474152505358) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466033208) (lf 118757322850326) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1297089471455625232) (lf 1117010364258517078) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027664485213765386246) (lf 1026938369496236086) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8707908163813707907236) (lf 1044959919931719728) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211543) (lf 7305739406784581795878) (lf 3211543) (lf 3211543)))) (node (node (node (lf 172037) (lf 3391859) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 1026915279751790636) (lf 11611234443) (lf 11611234443)) (node (lf 16175079633) (lf 1144031961552699468) (lf 16175079633) (lf 16175079633)) (node (lf 7584194605) (lf 792711602964168718) (lf 7584194605) (lf 7584194605))) (node (node (lf 774698310208405636) (lf 981880385204600878) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686313) (lf 8486340039101441851438) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769417) (lf 9371972933313251541088) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 122052099407892) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 963872583764852794) (lf 5973155865) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 8412679166894570913844) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070935) (lf 1022413882503069718) (lf 14967070935) (lf 14967070935)) (node (lf 1040507) (lf 101165404979226) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 1135026961791287386) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1135030259721961526) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 811068) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 11811651632) (lf 3522869) (lf 3522869)))) (node (node (node (lf 204807) (lf 3441021) (lf 204807) (lf 204807)) (node (lf 97318390292621) (lf 8412679162496524402732) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 1117024657037197388) (lf 14698569875) (lf 14698569875)) (node (lf 7584210991) (lf 720654009731645454) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436088337) (lf 98965106638900) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 9298122879135705120814) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 9372081021903331885156) (lf 15101272217) (lf 15101272217)) (node (lf 16712114405) (lf 7969714098252183502870) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805797005) (lf 1116994971229945914) (lf 10805797005) (lf 10805797005)) (node (lf 1040443) (lf 8486529193584326639668) (lf 1040443) (lf 1040443)) (node (lf 12986944728738600517712) (lf 1022439171539320858) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105000063196) (lf 1044923081459990560) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 8412490009117514285188) (lf 1144037459580928096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1144052852273938486) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 15235416144) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 127555697705016) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253509) (lf 810742499852582956) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 9150611975841031946284) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232775720983) (lf 9371954913417183887446) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129856716849) (lf 999877188910546958) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5570207763) (lf 1144013270459334708) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740197) (lf 9298239972726016966702) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224362949183415074970) (lf 1022408384273760268) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800631) (lf 6789194535126662774806) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375612439) (lf 126452897726540) (lf 6375612439) (lf 6375612439)) (node (lf 13624729795) (lf 1026922976333217846) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 1022431475628900388) (lf 827491) (lf 827491)) (node (lf 3227913) (lf 91270471270436) (lf 3227913) (lf 3227913))) (node (node (lf 1035923583015338118) (lf 1144040758250029158) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 9371909862027747311674) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063144) (lf 720652908340871180) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359067) (lf 120959567364166) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p32568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c945ef51278db6210642788410d591e3e42a878ea24b0d545ef47f18e02121c3f885a8a24718bc3128a528f0f215c3c3512181aa0c9a88fc149222f03c40484b6586b22c961ae8ab094a7015402d842292ab23cc4f786250d2e1a544aa8047009237dc6c3858d1b9521fe1a6834b10fd255607a86b10d721cc4112911f0e8e1b04312874b012241dc02d85b714a625544ff83591235294e6fb8d990b4e3752479c9ef0d821ae431286b1224223cc2f786970d2a166c398859d044a03d402480910052089419782c503b923ce4f78625222e23cc11285fb0d2d27be35c86250d6217e434a83d90e5d23ce88b912113de448c3a58dc3059623ca4f7d117224218c4312874b0d3627bc6e188f301de09c41978b6514a62c925b2c34b16c923ce19788f320c6253c1a588ee91e725441a588f293df27b44f784430121445e89086b90d621cc42fd85f9222d448e4f689ef2215445e6d98dc3222e44941788d38a22f18943a58951129e445c8918090a24b1b1431886b1060e2d92891c69b01e60dd25b2c8f316ca23bc1a68091221628bc05e8270a2431b1435c874b0d62447c2f78dc3066e1ccc6d98149060e34e41788b65164a0dd41a682c5145d447e35c86b10e5e052c3984a53869e294a88ec4e30e65446e221869a936326c44d78090a23327244e58090a22f25444a7910a8f031e0408988310f2d16be03885af0ff5444e889877ea22b1fe4889c8470fc91e9642387a4a22327c44f98090a21f03a4048510d82960242885c2cb05920242846c66d053111de1f2908c88df11bc35a8476a2131d2433a83e50ede1af427c51078e8e1c343378768a04b1d242899024a1171d1484547618e8a1b9c3b051058c42187430c90e1a1c21da23f7c84f0fdd17fe22985fea207052c11280f50121440615a8294a1ff20ec41250fd8dfa14d43b250fb889a148c27750f98e86054429384f2a1ef20342b150f590ba203a879c15b219d43c60ad9034a1df0d9458b50ed8df619843b250a39002428a854c6790c691d6e327875aa0470f5c04850218e9640841a3902305be0b8485450eb8b5e01c2810c74b0c66091412390208f8f202c3e350e9889a1222873c1a921cb132c2bb50e38cba1de2870c6bf0681437e32e8764a1bb051c19c50db8cda1a6a86cc82d0c2d435e3348766a1ab0f9485e50d3823e3c9a868c70f0ecd429e3a586cb05be0b8485385008eeb1dd442d50958e820f843239094a19f1d2c1218344a19b090c31a47798e8220043bc90a2a1971adc3658470a1931d2c121867706821afc3b747798ffe1d943bc86a110b21d3a863c8690ffd428e3a084f309e2184485150c5901e158a861c74b20a71b9c82948138cd21db2400c73d10ce21ac3bc877510b2200486147778eee204a861c4f309e2182c351874ea183041409450bf8dce11c285cc64921721d92259c45508ae00e2256c4b30d7a12b285ec66b0c690f9e1f383e3007116b62c085aca177161433883b10e2216f22bac4cb0ae942e68498754a16f087410b859ca16b16142c481f8a15f42bc30b482b8ffe20ac27786a90c2d42ce3bc882b0c2d42c62c186b7205641b410e859ca15f20bc27788078eee201a856c4df012142ae42e8800a1530fac853c3e90071416e82d8800a14b208c43650a38d4e1d92850c5870b1200e284fc8610fc720ec3f1509d8d0a426e42d885d106942668148832a12f0f8439f909590d61dd440088670ef22164284874f0d4613ba83cc5830caa41e2849d08710cd208e4278822a12318a431283408fe3209441d87f0a11f185c402883b1059423622c84f88ecb1cfc3b2508b8a3240923f0c4ef07fa1ffc43487e0a1131ffc843c86910b142160fb867303f51f1602c81f70ce641b2193c32700e21f142d7c8310f010a3602c85af051a07e2186c047042e06c40f0430386061adc18650838f26215c3d0508185b20d0283fc6bf0d9612aa247c48f092e1b3283ec5b107a241d283dc1b103bd3dae37783069ecb086410b826c9ec73d8c7b583b71ec93d8e1de83c31ec541e63a5823d0c69004e0a583dd20ed0006009800107113d3610282131e9941d602c9074a0ef016410d8090a0eb07ec01b83b2a0e7016c1e88090a0e33dec3408f6ea0df16143a3870d0d9941ae02c906aa0db085c02c81b103f541ae0fd8021012141a602c821903f91f6642a87d8a0cf1d1c38390648f971cf43e487cb0ef21ddc42c880709e213cc351860b0ead419633b87688ebb1d1432986e50eb514763a2851d0dba1d72831c335066e0242830c3db01214116229850f0e9214dc822505f90d21f2282ed04f0abd416e3ba886aa03f407c28050358e9640d22c9c57f0db619142c9505985b20c2a82bc5830b3541560a7816aa0631d2481850538a3e1d72828c3d50e5d412e28f904aa09f40a4406504d85b20c1a825c6dd20931d143ae50478e92116429f904587ca13e2821c74908b214fc1f28500a0831b64324834f0ea11d8628f8760a07f1d143ad4593838a164a81ecce506ca2f3281dc74b068140e61eb8604a06f1cfc3ff88010ef21dd442c886b0e9e18243b25035847a0d12819c31f0e3d40c61f284590a0140be36886470ea140b616b833ea0570b7c0fd502990d2219a813c32f060d40963738760a04713fc3658346a04313fc80fc45d08be00e22ffc51309f117f62fe808f0bfd) (ReplayFast.packedGroup 6 0x211447985e5068213b48a8887e89db011c8a886b9010201cc42288f30bca0d04833882100921cec8b184ed129e24541ac89f089db01f4040807f11e61794041906b00e60af4336869b068216fc8338295045618cc40b895309da0d6446e44ed8dae15fc324873d038a0b4c2c887af06b2206c4348919109e1f2441e86fb10be0cfc3568757029e13b4225850309fe24324a9c6d70afe192439e893511fa27f41688703038a16443d7881b10d2213c3e4883d10be40b43568757029e13b4225850309fe270a40bc43f0dae15fc32488e112a6259c4a581c50a5a16448769029102d458e35c808100e6211447985e50682455c83388a506be22121a0c2bd0cda090c14a902b068143d6441887d06aa22127bfc5810cc61c0c7bf48458d7220844228dd521ea22cc1af88d8a1eb1ae46ea835b06ce259a843d0f510b53dfe0f785aa90ff0114023915d10fe23841a788849efb01248b14845a10e01cc040802103ee44bc023804522ce012439d8dd522de21148b8834f11560d8c47e484580e6020401081f722e23df44228363115521164228363118d211632481c505a21b6437f8073010200840fb8047108a0bdc1878f7e908b15fc39e80490f7e1f4443288450eae1ab4281844b0dc211d27bec04711b223f44f88f7d13f945c643e8363114945be023804522ce245446e88af110619040e2822d069e45bc12b88af00e6020401081f7008e09f47bf516f8e7a1ecc3e88865208145b636b864122d71cf43a85169869e3df60e281ef1ef944be2c2912ea2cf0b1411e826e8f5f15fc40b87af0b22095c2df829f0d2d3bae7c18eeb06263df23dec7bd0f6320ec3d851659f1e3b041798fd2a2c713742375161863a0c0a843c0470dc64162415d08710554556335843f084d1d4e39e8752a25f1794384912ea2a707147c7514f8cd610fc34d49558cce1a5a41fc44d0a5e13c2416c52f0ec9124624886cc9043012439d89ed0afe25542df85e513f2208435986c90c5a188c41688f90db645548ab82bd20ce228c50b8645038a1bec3308591102e21a440f85ab03ce0a52416c047105920864aa85e513f216fc024873b13da011c410866d22ae228c15e9067142e20fc8a986610df619142bf86db0b22205c434881f0b56079c14a82431aef0d7c4b0483f808e07148a9482192aa17944fc85bf00921cec4f6857f00e6008402380810d7223540fc8663229e24bc38181ef1aee16ac40f882110d2217440b883f22a217944fc892f0e0616fc024873b13da15fc022801f0042011c47c86db05a2164435686450896228c162826f0dc211cc11e872322bf0b8c366515d858a09d28adc04722a145660239058903b0bdc40e883b0f79455e0228047056e08e41375155808e23548a7915312aa17944fc86630b7e012439d89ed0afe1b6c497870303de16ac40f8869102e16443218986a29f011c8a7915391f245461978302a29f012439d89ed038a228c1628047008a09d28a6c6290d35452e1018d94a26f44dc03849558dc225528a3c66b0d2d44be33385b692ab1ae44aa8a171bab1c1c6b9c6690ed125563358695085610fc4ed89550d7a1bc4384870b13f2268c33085290eca219c434880d009211cc23a84b70a06157a4aac0490cd61a54215843f0e5e133c4d18955096e261c4ed8d73137e361e229851508e935ce39f83e1089a141427787ff8ffe21a4406855e92ab14b44ed48f38cda0af434b473b8b061b7c2f7859a8d731ae4022804712aa23cc3188d730d2609bc39d482d865e0c2239dc6930bca15fc3a487470e761d2c6ea86431b0e26fc50b896113f2228c1f0822f0cc2185c416883b100a10fc1f089db2247141487c5117899e12aa6c3c0490e921d1c39d86c30d621b5c23a84731bd2140c2678d87114a223c449889911160f8429286fb206e43ea6c3c045008e361a889c83b1039361e6d18d8704a2344a6eac98b12fa24e44c3888712e21bec330834d1baa10fc4ba4dd58a0e444a6b9c6b9008e01244aa85e50e921d1c39d86c50d8618943a586b10d3635cc162847508e637a4281872d061237544c5897d1272221c4b889750df6198443f91138a4a42e26eac045009237526f4c4dd08e537566f08dcb07ea344a6b9ca1712c20af41ae88d49a9b19842d44d39908e1dfc03849ef8872444c03846b98d621ae44f789550bf61894897869b11e6448c88b85e50b161b1436086310cf61c546f08d7301be37a439682cb012213640a28d39007e451c6ea83b9060e0b1415e81e51a9a41a40de51499036213c42f51479a7200fc06f83b3006e0dec6e583bf057a35366a6804f1b6604ec0fc8d990626081c1934de99bc21ac435c91171ae6037c38a8de9078a04f42ae84390fca1fe642387f9099145160a18090a22f447c88b87328f3b21543ce514389ce024288bc147222d450642e883f0d5944be4aa89ef08861ae4358912f0e661a4c8a090628f031e0403851419bd2368c36186b90c62189402b805500b2016c6a68d231b320a5c6ea84b104fe120445e513f8fee44f642b8792a27714246294a518696294289cca330696295a89bc7870ef944d63fc884722671e8c0cf512f88861cb434985fb09c644bc04851318a12141c4bb512f8c4a01543188059052e015c6d98da31a9a348c6cc831304fe22c2896c145024544ae2238090a2530d8c5624b25970e)) (q (ReplayFast.packedGroup 6 0x187430c87928b8f14f41bf85c7083d19fe043867e991f1dfc5564af784a6093c71041ab83562ab433a877e83572ab40d5877f10cf1d1c3c9c7070ed1166e3238b928357166c5e68ba3155a2f5c48f812717aa06ac36880870f2617f410e858315ee219c6cc8efd014e2f460c98e6c95ef049c6d18f03014e064c7394af197aa2e8c2748bbb09763f1a4f7cbd517461d1c3b380a709d22eec25d8e8e8f271c0433185811bee37d47e68f29014e3a6413f8fb70b5607fc40f803710d20ecc424900309021c6a3b3c7470a7a1d9c1bf86bb014d166e2cd85bf0f2524965d88917a12a2e4a3c9caad104a1dfe1b38bd88ee31dc400d459b8f2616fc5d18bcd123e248448e812717aa06ac2e185cd178a160c48b859b0dd61dfa48bcbcd0b862f142c189250e32245c7d849258b063e9448bc6eb216d166e2c184e90dd615242cd90b7122e0e4c7d78efd02620ecc07087511f551dfe85b877e922f160c375859b216e0e4c7d08ef10766038408d87511f3d1e4e2df8ba3179a248448e81270412169c3c9871510ce20945ec85351f963ef47e28f031f8604c41e38419224239ca433c27d1559209638386e10e611e4e55681e70b7e2f5413e877e8b8f032c01883b2835718145e881ab03fa049c04885c7104a1e4c7e6482599c22f5457e8eef19191e4e09381fd0c0a3ce43bfcbcd0b862f142c18f9b0b4e1e4c7e145c7824e07f42e38ce117aa2bf48c38c8c8b8f19fc10980cd024e07f42e3891d12422f345d18aad0b9609f477e8faf1f4a046c38c80711f621dfc27488470a921f9421c45c78cfe049c0fe8605104a219c57a85c70b86169c7858d4b15e23c5418f83b315320dec376859a90cf07bc13f8c87023e45dc72848259f4a1c648c18fb08f271bac1d9837b0b3519fe0fe86050cfe2ab48bc8fb68ea30ee44f7467f83fa181467145c7823e2b6a0d5c1fd03561d44042812b0cfe2abc5e78925125220947e685c70b9207f47cd8fc50b4e3f0c1d98031006a032c0948e7301aa1e4a412ce7105520a9c13f88250d02171c1938fd6904b403c7ef8e99064e032c1dc80310766400a33fc0850cfe43040a08129006a00b41d980cb104a3d5479d885b82ea39ca412ce7120e245fc3408ffb1d12169c13f8af68ea306ac0fe81270122033433f8aaf179e249449487511f9a171c2e487939f7a1e4c7814751824e19fc4948925179e033415387510d02171c7eb8f190f2704c41934751824e24a449280cd201e3f7c7948131064e10bc5ca467f8cfe3cdc8c4467f9ce23cdc7ef83131e5106ae0fe8793010a06ac8ba8149028a3d54781817b02e639cc8be8f3a835702147a98e710cfe06ac8608141191e04a233fc5c50d022aac6f08ddf04fe3a24053c0cb014a029c31a41ab840a014409580850c7637cc8078fdf1e5219fc07081ab096e05247bd8ecb01f61d44555827f02e63a648be8f488ea300fc368873d0dea1c6c428884b10762174412885b0b521d441dc82f1022301c4088913d0ef906ae04281ab054a09fc74c9181019628e4052809b04e106ae80b8f291546460425d817b154e06ac838479383fa3d4c0938091019a219c7cd8fcd1f7a3c0c02885db0bb217140988917174201c408e877d10ae1e4c0898eb690cf3d4c73888670b8a1a04555827f22ee3a22433c12710ce2aac8c28ba090cf219c8bcc27f1d3245de072837490cf1bd4807867f024e3ca46f986d1154645dc25b84e90e362144424883b10d2209443385a9090a407486f853d156545de5518f292302405c0bd84bb20e206b45534f5399c63cdc093814522ea1a047eb8719200d3cde79b8f399f363ef41898f029e6f39c43408fd706263c62671cfb71fbe0c4c79490c1024e05040948085191f46347bd4bd183fa18148bb808517a2338c57f8bd7191e07bc8608141025200b40658f019e6e3d3c0ba8e6c97a32f445818bdb19ce07bc7cd8e719f6e1a047d74bd1810a45e48ba8149028a462c5e885c51e023d4c0b9817b1e7239c48bec0a3019545e68bc8ab117a217147db827f231e2f442e28ba7230205241ba5179a2f2322408f917d231f05041ba517d86ea06ac0a4917ca2f302142e29179218205040949071231b00b4065917f9d3205d47a4517783fa18140938091191e45fc8bb918b17a217147e6518ba3121714644811f1e0546267cc8fbb06263c02647cce315fe2f5c8c38c8ea2ff049c8bf8b0319262f6c673918783de047c77e517f824e45fc5588bd1174e17147db918584fe46048c1c4e9035a0dd28c0cf29202e3a6423f8481203a1064801517fa2f2322408f8375035a13a48beccc322f712ec78f51798b8a3edc0f78adf023e3ca28bbcb0319262f6c6738eef823e07bc77751759f9a3f1c38c8fbc86ff109c212837f076545ce366810f015945c67b08fe50aba3f9a056c62d0c5602b4850516f82e205ac04e80bea2c719842d551518d661aec397514380aa016414b511d8dbe17bc397511b8c8a071412b506b8a5a14cc64e50518e821cfc65b502d80b612b2798c5890c5a078413744ed8dc24472163c2c709d937a636f90510b352be638586e1099e1cca4a9c6650cc22be239cc6e11bd11cde39b86af0e7121fe410857c908b0f3c1ea8382904313948a1481780f200a40f047c99e623b840c38e628f5f1b84270872e89db19ac88d43418d72020402380731042) (ReplayFast.packedGroup 6 0x1daa3f8c2270c010afe16182bf01211d4622c85010d9a12d408590508e2f041409146b18ec22f5a2e3c3e109e5116e3be87b905650dfe25684ab08b6048a118c6df0c0106ae5e68aad0cc6049c0d5837f04622f5c6478d4d17aa20942e38653178a1b4c2e1901e8b8f06ac1bf823117ae323c6a6882517aa41a45d18127179a2ab433186b11f6e3f7c80f81e90d461c5c3a887f086ff2e8c49185210a6a14ac2988bd917762ec433a837f07ca039c2e34231835608c44128bd50da22e8c0938bcd155a198c2c08c8f203e170c5e286b10c3218dc32a8a43172608b4434876ca0a70d345c146b1979a2f542e18bc5104a41a48299065104a2f545d186750a7a2eec27484bb1ffa0ecc2098af1006e1ac2832cbd50732169c7d287190a7a13a47d85053a0d22f343b58fb50d5e169c82b8af12001407e5ea8ba3203a3ca480f8481202e14f4274501f979a2e8c38085a921fe14f44288bbb0ecf12ec38d47519746049c794811b201e1d44240854909d2405a3a8cbbb124624743a88675019a1d9a358c58320ae167c35886ed043e18d412e81dc924b05ec7b648578e0216a438d84811e512096113860484632e8c11885210c2f14d45ec82358e0e1daa118c73d03562f345d18701155a198c2c08923123a248448f8c8f0e0e1dac33a88250a8614f42df82270c022ec45dd80910dbe113428380cd01ce1ccc25b87f107320e6c1ce842307be20a45c988051006201c32390ff0fde185c2d590e9046a08c40f488568ee314dc49240c381861dc2210c627084106ae5d181ab0a5614c45dd89efa08a2ec20d5c9230356323c6a68bd517462f3455686630b0227bc31b86530cae17f45e28b931486170c1168869203927be49181ab191e35345ea8ba3179a27bc2df85c3178a1b9482b87590b3a41b42338af11e623ec429e84bb17753ec67d885a71ff93cc67ee871920292bc61bd83b293df248c0d58c8f0cea35345ea874517462ab4798853d15e22eec27484bb1bce405c3028087043a27bc13f8fb09e6340741bf8df10c0a021c0534d4d8e0e35346f4c5210ed535365d18bcd155a198c2c087610c3218dc32b876f1726290c11688698a8614f45d88bbb0e8211341f08505215d217628b904890af046c08e87718ee21dca3a8c0530ea11f863a087e090ab1cf485c40a780aa029a427c5831e611fc62c087f0909b1d2480f48478b0637a2421c74721c120fe31d9096907b16048b1483b8b02353241cc65122b920c63289166905f1cfc41f48298e8243ea413c0592161163e2bf858e8b5316042d441c9808207220e5c0410395071e02081c68717010c1c5438980860e221c6c043071902ce01e80b2816b00f405a40b7807a02da090c04f0241045601f8114818f013406341f180a207c208cc03f02310e3e021838e822f00fc08b4113807e044a1d0c05307410e8e02983a2873f014c1cf43a580a60e922d5c5810b55206642e88188f0721a43c1481f90d2207a3f5c8690fd51f0643487c08fab20c43ea47a790621e9a3c5c8310f15205641888288f6f20c43db47e790621f9a3edc8310fb5006e423801a8fa3211c4134795908e1e523dfc7d10f7d1ece3e887b28fe720543f9481b90764362405c83b10712026427884c8f77213c3dd47fd909e206a3e7c7cf10111f5e3e787d68fd31f3c3fe47df8f9e1fa23e9c7cf0fbd1f3640587cc8f73202c3dc47ad90161eb23d4c80b0f511eae42b87d28ee321543b8478590aa1eaa356c8430d591e0e41e86ac8c2f20bc30b40718f0a01c23bec78300e11dee3be80708ee71dec038401b8ee6006a19fc743067d1d3e39e874e8eaf1cf43ab47558e7a1d52817c73d205d13ce3a084f289ef1d0427b44ef8e8213ba278c74109e113d63a084f48b2315fc2c842c78ca20b1a422c5871089414602b912c9bab1d1c6ea4d738e8e35ca35cc7450d7111de3a4847690271d1c409475b8e8a1d6a820c74721ad40ae2a191089f571d1c868428d84320a323e2c2170f893e8602c90849f3f1d148294f538b0642da79cc05721813cde3a590809de3085c83d4eef843a41f2710c74720c907de02c81f683f301640fc41fb80b207ea0ffc05903fd0ece02d83b28ed71d1c3b547698e8e1da23b6c7470ed91dbe3a3876e83fb01640fe41df808e077a6f9c059205513f63a484fc89f71d2427d45018e92140227cc74909f113fe3a484fe8bff1d242ff41bd8b1206f21c1c587070516f62c285bc824b015c092412980ae04a2093c057024d032e02a80ca817f011405f412380ae048a2cec5830b3916862c185a08b7716142dd45b98b0a16e22dbc5850b6d16d62c285b483bb011c0ee41e5808e07920f0c04703c1078e02381e2872f01241cb43438e960d0a1a2c74b06890d1e3a583469b331cf4820459f8b06167a2d1c5830b451d7e3a2875e8eb31d143ac4ce38e7a414240bc047102d1cee326873a905719448ab467f80b242d20d5cbd7179a2ab40d586190c3e18dc647867f0b7e20945ea85c3178a19545c98a43045a2f543688aad179a198c39e8ce30a4214f42a18bbb1762142c1f0882b0e9d338e556812706fe107c1d98031006e032c0ff80e519c609f47818fcb02fe3d52671cfb51e9e05fc77e467f991e1e4c33f891f01222f5430f8619155a2e8c2e384e917762bc425d9017043a09f47d8467f810e19fc3028fcc8f27))) (q (q (ReplayFast.packedGroup 6 0x4ac0d5903109cd425e3ba884aa0631b74857412b979a04ac0d586dd2172435c8578bd9095f43b486084af17ad04ae0d5812b212e2f6428e8bcd095e43b230bd1090e5d12be48b89ee82571b740958617174504ae0d586dd02561c2c26990af17b214cc5d88459206212bc8bcc10521b3050c09150978dba08d22ffd063035a15ee220857a83571b740958bbb210a06ac5ea90d917b242bc5d190970976052c80a41ab9776421436e812b179a06ac5d1823517b243b443587750ee22ec48ce83e50bfe2f5a3b8c86b2156460c5c941ab9776421436e812b179a08d45ec90ed035621ac5d88775233a2f5c28b84768dbb04ac18e8bcd0a421b748bc8bd50dea14f45ec90ed10da20248d18bc521821dc45eb51798dba14845e6853d17b243b48c78537176106b60d69062a21308a430046dd8a4204ac5e68bbb23362f64876886b0eea43648d08547233a2f5c36e885ca1b32f34876886b0eea21b440486fb063a2f548d18bc521b22ec48bc9108a1b3245c86c51a38da6170c38e51a18a4206ac29f8bb0a33f08f41a3519d865e2c5436c917683571c2c5e690ed066a245c5eb86dd0eba06aa8cdc5432332151480f51998e0e465e33a8768a32b2024401518b85320a6c12081fa9e631fbc40148578f721df2118c91d09e506ae26786010e5d04ae0958857035608c4273cba30a6227ba118d0af17b214cc4f741ab90ae06ac045823117aa181480e8f310292051426acf7902fa3c9a158c77d0f720ac2118cbcd035604ac42b823117461c0404584e7046a1cdc80a8bd90b7e180433090ed218221bc5eb90ff0b52120479381410aee2e4c84a8511176108c6045823109aa2f543028f312039215e09581ab01162f34290853d0a722f645d1866121da21bc43690ff1012462c5ea86050e2646545eb874521822f1442b85c3025237d408381090dce1b328cac521232314f45ec877121d9462e0958537176214845e6853d17b243b40d5808b09ce1cdc8c58600923b42243ab45cb848640ea095c1ab177604ac2e5891d203e461e1f2918188a6457628a84f8923b42140458bcd046a2f64876886b0eea138c39b86010eba24745eb45cb979a04ac5d18bbb210a172c5ea901f07ca150c5ec866121da21bc436886b21fe20243ba845322ba2f5c289875d09fe3ce442b515da2f22eea80fcba317762f545d8915d12433e7c5eb45cb82562eec0d5808b0b962f642a3892117ae1b7428b87590ca618042718736924342145e690ed10d61dd448ec6e109da1afc5c990fb0db20c1c58a45cb83561c1c276412b977642140d5812b01162f3448e892108f208c45ea8605203e3f7480e8f31042a172c0a481451ef23b24793819d01f6414e090879d0ee5407e5dd9085179a06ac045823117aa18144348bd921da14fc5d8891717ae1d745c98bc50a0a170c28f901a8b371bac82b42318e16022c26c873704621cca0d5cbcd0356414c8c0901f17b2166c0938ba30a6a435c79389ef21da11348c3848109ba40522cdc1ab20a6460480f8bd915f2166c299918d9762144423b459b97aa407c5ec8bcd21da21ac3ba90b921822f5c368918b176211dc281859b0e9d462e860891717ad407e33b916323161dbc5d186bd203e435e85c90d71725460682985370a42414c5e68bb1231a2f6433090ed10de21b487f88092302049c5d1919123262f5c860885797aa2f345e285fd0da6170c42b5193a2ae2f528c8c52121da463e28e8521122d463629e9052a31719dc383876ea30f1c04437918710d9462615d82b90121461e87f87ef1076121c2df84b70e6d460629c905383562f345dd908520a646045ea90972172458c5ec90ed10d61dd43ae917917ad46068298bbb210a2f3411a8bd921da21ac8558af9174646045eb8b9323062ec48c2c3e50bfd460e28283e1105146065dd908522fa2ec45c9850b0a2a40628bed085122d458e33b8faaa25b141483e51218cee1db2829cbbb22422e8c8298bd509d212ec89691630a862f648be910997ae1b943299108a2fb2eec8428bcd21da21ac3ba91798da245de87d8b92a2c7049c2748ba317762f5425d8f1f210a2ec4226916317ae1b9432987590a062e4c1f084ef218e20348b3c17d0ac1458e5d8915da10a455e85b8b92a25b2f545e68bc50bfa170c80b5053a24206ac8298bd70dba21748338546a0a719e45dd9085179a419c5ec854721da1d241f2886b0eea2e4c285864721f61d5436c86d7162a2f142c190530c6a1954521834d1e6e2e0a829c2390486414c5215121977642145e685450a7e2f645d890ed10d642ac48b8bd7172614141f090f921862e0a884c5170eb143ee28590e18c8e1d3a3bfc70f1c4106ae55681ab0efe42145dd85210ed642bc35e8ba3203f14c45d883e5203d4216290852d0a5610365ec90af174506ae556840d03562e4c84290b921ae42bc3bf50d98eba2f5a86bcbd5174641145d890b721a32f5c860c653211542e65ea8bcd178a17f42e1901ca16f1b4485ac6470a124204858d0890e9d421629e877e835742140d550af8cea3eaa84bcbbb17aa2e8c27484bb2029147628e8bd6991f1464824440d881a323a842c44901e603d41ba4c8f846a323a206caad0efe06ac2068866a1031134284907d87c213ba83dc70720cb19d429e876ea03f144427c4d4d9cd205f472841ab8356323c434c70f0a8a) (ReplayFast.packedGroup 6 0x4ac8f283650a0633bc3688c6307c243ec42c90c709e643e40a78c2923cf433c1b08b00a3cb2bfc2a3812b06ca0b0e57c832f099e281c5058b710f5e418c0d28371058603d4544834f22e1478e1a78756a3c316043818840a3bf1b8c197904ca3bb0b641a151db86ae30a28ecc6ef08e53cc637c811f089a12ec7989182a3af091c1a24f319e6212228eac2431e6d474e11c82b504e147460948f39020e0d0a653c78310b11aa6354881a95ff140c095910715fe32646578ca70e0646646228cad0c8e1b443a7885f10c620243bb836115c638843878c710976473e38f8561063a06641b74affa3322bfc8e1c35702552bfe8e191cf184e46ec57f51cfa39e2fac6128ac11c4242dc3878bf8a39f46ec8e751c384ee470c8e78c26a38747445f591c31849474613b91cfa37a151433a876910861afc35e8633047a0914123834302c2054c1b8836f044a0b34044807d00ea021407a80e709d200e4211837b08e5473636890faa38742dc8e151cb85a22c9a8e4c11f21d1409e3719026a38f18cc13851c5823e1c1487451c38a8a2fe28e0c145024d46fe1b08357158107f610d81fca37b1abc35b90910ed146ee33b8243108546e60448396a36f1bbc23851b587960e5a8d9c47108de46c63758396a35f114423851a5a11213ca8c9c245207545de0a781a902d542162299084a2bb0214224508587ca13e2647c14102452e4e89e877a9707076c32a85a293df11d40a483d509d1217611e903a8ee30b643664751829e433a3a2c6f30da24602272c6410dae1d3a23bc23d1e6d10361228291848e12ca095c12b052212bc5ec840d09ca1abc35a87450a6614d45d88ba30ce20f9423b83b1095615b420f4745881a27bc272874502560a4427286b50d5e103442e8ba307621dc2272c12b052212bc5ec875109ca2ec4822840c89cb1034647812b05221394206919317462ab638883b108a21dc626584aa8ea314cc29a8bb117461d243a845ff8e1245da272c12b0e12103427282911246247c26e85ff0e651036148812b095e2f645dd840d0ee22ec435a83e522b9245e1d8841e8ee31b845ea8745210a245a3a8c7110ea110361489187177642140958291095e2f645d8840d17aa245c5eb8b930a0a147c80c440d82560a445dd9085095e2f642068ba30dfa11343b887650cca0d7c5568b8304863cdc58a91a521862f5a8d2c5070db246023a8c3e50b0a11641d88751095512be386866f0edd0a462908291095e14dc29c8bb117461d1442ec6cf216a2e4a257c291095e1d163738bd6895f2eec09582910a421b845ea84af17b2245c3a28bb0895f1b3c35786710a4215142a18ba31762113437b84bb0a0e12bc3f6884b23490a4629082910a6e14e45d88ba310ba464c647cc8f17ad460681b84ef0c1618443a790930ec92176148853d17b204ac3388923123e1c2427284dd0e660d7c1b38b83155a090c19b90632312032414c429197760a448c08bd510ba1d1629f8ba309761b448d78744a3030a448c0885d90ba2f5a8c0cbbb230246be2858b92a3030a440958709235e114c5dd8745096e1cbc39985bf0bc246045e251af82561c2436c86d7162a2f142f0832f0e611d162a18bd90a7e2e8c37e8521235a15840bb85151e8a14fc79c817d1e450a465dd812b0ce214842c28923123e2ec48838bd90a8e0ec438884510b6a16f410e840d17aa245c5eb87450d9a0a4425884cd0eba181a148c21d037207dc3a2810707ce048c04680850c0e11243298423052218d26b2c1770ac1245e37985070da2245c81b8765214619941af814f155a433c5c1440d88a204ac38883b1081a133c57c874b09622e0c0a18151024604146b251ad901e20343ba90290e9e18243b251aba05213bc8d4c6110ec9469e889858ea34b469438d440d8e1216141d8845115f2133c20651a5890e16fc1cc85b4a2ef17847a94fd59faa12047854f538b6a16ec30c86731ea645dc0fb51a188a611b28ced09322d5460636b8641233a2184889858f070a1454236502182b640828bec7090bc21cbc39884b7066a121c1cc85b50b7618647d09177836216728abc17309114346337870d079e0f742da50b9843a181a5e6c1a70af9139627285eb0e5d1ac610582b08a3b048c25844af8eea1d3c32086eb1789103636684b1020e4362095c6b1208a45dc5d8840d0d622ec48bb8bcd02562e8c2578bd52172455c86844af846a2f6487689170a3904ae358917702562f3485791a117b212bc85c501fa15613ba206c5310a661032358c6b107ca45dc8c046b1977642148bb8bcd1762469435890ed17b242bc80f46b1a10a42e48be86b10ca62f5a8d2cbb1177642148bb812b179a08d48d08bd917461dc487651a1811a1c2c26b83a706fd1ac68be86b0a323194c3728758a2ef45dc490518f879e0f44397518d8da6163a8bbd1770a4246445e651778a422f345dd918d17aa1b448c78bd921da21ac3ba9176a31f463c8c68543203d466e40f8848a31f14845e685450a7e2f645d8891721d946365dd852102562f34270919917b243b44358775172643ec36c86d7162a2f142fa832f0e6d435e7b88f6d09023b9a860c7750fd9211e2fa88468f5f1c2c26b86e108a21ebc818c3d708e51b7617485908d5b201c35644e78146032a0d5c6e109c21cca095c6dd035604ac2738bd90a6a14cc8c68ba289cf)) (q (ReplayFast.packedGroup 6 0xd40924a1380a239b410d8e7b043a3a644ae84b70e321cdc47bc8f705e639124aec0511cda014c7428d231a421bbc77792ed094a12742518e8f03720b6497781fb03fe087410d91631d3239ec38c892912ba0d6450952ef80a63a141d892ed80a239b40298e8525da4bbc0a1814520ea39ec74785b10e323a62976c2e50012017c97792e91c8a4bb43fb52efa5ea1bbc0288e6d00a63a146918d2125dd4ba602f8063028205147348e8f25d21322777d2f50dde0b940288e6d00a63a14004805f1a46348438a8e45022a1e6c3f492f71dde4bbc0a181450e6d4bde0298e8500be018c23c849d098a3a3a97ac0531d0a0f3c1e5808d0dde11cc979c45125e3115c09248f185e6163447852ef824a00d494885b30765128e25184a90d994bb689e8114a0eb02340459074a5d7086c0fd52e980a63a142ae85531d12101c74b52e783620772919c44d2465464e16f91928b1f1b4c2c752e581e603d41b850a781ca139a426c6cb214d09163198245048e2132971d063012217ec39b52e1858a1a5a94dd29b1091485e2c2871108a2485a96fc6fd089a1a7a48ed0810a1224728ced19d0ec91a7e28391808d3b1a7c30c869ca5bb050409252dba11213d296cc6f70a0e12ec96bc74f212e1c6a96ac2d10e0a1e0a969c5a90e360e6425b84aaa5a30ec490992c7096a16f4828821d006607da967c143024d4b3640f8858a59721844058682a593021409150a78a020fac85352c787621c44255482d8dfa20b2899cd3922654b1632a8270a58716fc34152c18b9e1c6a95fc2ef0b2148fe81490ec847f08ec11f923e8f6b036415780b30f0e1ed295ed29f0e354aee16e830aa5731c7495bc809106d4ad638885b4a5670b443c152b187ae0e5a957c38507f54ab640388630ea94aae32e863d08621a0a954c1b103ed0a46365928b05220d1a953c3e9072d206640c8834a46f48dc43652a58b9e1644951d29f0e394a8622884e88b1f173c2c7529f9032212a8d3d1a710a120fe32e8525107e1d9294ec4530a2a46da94dd0290ec94a6636c834b22d54a5e2d3901aa52b10c4285855ea3d319548f45099a1321a0a949c5fb068202420e3c2f3038d1cae0a1872b0e4e0494948c109020e1b32947c0fb02294a3630091fd0c0d4a2e16f8245068d4a263e38798a50f0edc1bc811324ca0e220f8c5a703e14a160e8859d8caa1672941c14304360ce2940c0d7007a013c07d8780a4ff051c0729022a4fb01bc0358067226b44d4261527b87ae496293cc72d24c249de3268602a4eb1bb42d1442786f20e22210c421084d49ce2ae9014a4e30e243ebc7d70f1949be302926d811613a2935c0f5089149a604284e89f633ec480b52678d5e1af423852658fae1e6a931c14909d149863968604a13b18ec84e525f877a34e292ec61f0c6609b292dc22907ba1cb4303446b88c611ac36652598b2a0e5a91cc0e32471495e2cc83968217042c366525581f6044a929c7230c0e180c38884e9088e0e5c0159022a49716643034015822a003c059401180da01a400880152495494624e8124a49f1cb419c524d8f1202ca925c0b32493487c089524781fa044a922c109025149069208448a48744f408947a98f521e62920c5df072d48fe16e8038818f0254063523d843e078284ed09d0e9d488e1f39222a4771bbc183830b0442077a811c049204548e604d80bea46f202438e52358a5e1d12919c6f70976148c24352318dde12cc2394f5181a603447a84e5b81be035472d522f878a376a916cdcf1b26169c6f246098c121d3a578c3cb15e148ae404886ca45306bc0e3522784c6077a912d04f0ac50b0e28a82c2a3e70504093479f822a44f43cf42c38586147c8f98caea44719c431a42f98f760be28f0c2d123c148861a183450d7e18a43b4521f8f161e5a90ed0eb0ff6131290dc105024948661c284b723b1485e37786cc8587147c161521586ca04aa909c6710e220ec42da521187ba181a8dec1c50db61642161c4eb058544168de9105207d483e37a8840a41b1ba481f520b81ae02da904c151067d47be383909189ba1cba57fc1db06150b0e09582c315fe0d5c6134aff82560b0c57f909123dd481e82d84f2a40b19d43b642c3858647cc0958357180947e61f38634a3e704ac1618aff23da04ac864836115c50b0e0958365058542be08f81271e4d0b0e09590af23b6146c16151e78e221b3248bc671122d45f63769056858742bc1618cef0da2140c0958cc918c60f8487d8859218e13cc0a791e68587146c37090af23be2dc436c812b05a21cf46648c6305863244382844d2102200c3f791f9108245f42bf8cd88bff1b7c2ff51e38c2613ba8e4c6d90c92478a857caff0256481411a84af224247cc857851b2391481657f90918ed61db435f9090a407026c01c52018cee1dba8ffc6490e9d47ce38186f919c147268e491f306ae303c25d8c24a39347248ff844d23e547fe28184ef09e20f840a88beaa393200c3f791c923e547f638485bc95ff146c57f51fb856a0dc28fccb7119ca0b4436c91e0a3ef076c18151f58e0e1b8a8e5c2d7239547ce5fc835515b52476323891c8dc71b8c1978732a3e31b6481bd0372145479616c834695ff2bfc09591e523df0d9467851e595fe04ac8f291ed86ca32c28f5c6d121f631128f4c1db0b39479657f812b23ca0d9466451e595fe) (q (ReplayFast.packedGroup 6 0x186c6b653bb820e4142063c0cf018d489e10f92269ea303547a84e5b81c2396a41ec6fb107920ee37d883aa603038c98052a9842e4aa2030c04d00c12e0e3768b828d73187435c47c583621f12778c0471de102ae08580ab02b939e60bd817f1cf14e3616e938ca7731c1c820510d844a44329dbc6730b714ed61cb8031017d4ece10f81dca7630f6c34982270c0d4ebe24f81248927124c09253ad8dd616829abc3d726ad1f5e06d83f5071e1f5c05b53ab811e02241319227005e02fa2ddc7110b7545f60ee917d03bd0e2e0378067016e1f5c1c553a98cf2108a9d3c0fd0272044a9d2c13f1a714e8e09f871909914e8607384e6a73f18a43198428a73b1a4c935539b85e60462036c6190c5209b2008c06d00d200429ccc04901de02449cbc02b072d4e560a480f320454e4e3ca9246a72303bc05f5061844e4182054c0ab015218d29c7c45302b93c3e0798448904b1a4c4124e4b9e1e060c725538d85b600e29c5c03703bd4e2632383e10a120fea9c3c70f1ae51dc63a58770a70b0b6c16e83e6a707055c0a990a085130a249c0c0e7014d426e84d8686a6ff1ad435e8732a6fb088413552698c9e422a14dc08924d10a4e14d862905254dee2c0865b21654de60a09379024a117c27c537982824dde978921b09fd4dd622c854109f1423615e908ca6e718ec94c53718da246729b7c6bd0d6a1cba92ac12d24a94db62528124898f43ac3fd84c6a6d7037c89953698492078a086d3310765042e086810aa6cf0fdc04a80cf01694d961308634a6c70f3c04847df80a644ca3c6c78d0fbe10da938c3f524e24d3213ac7c7065109ae135862104e94d860298780a6bf05942375231805a009c00f80332461495e1eb9256a6bb1f641cf535b829210429acc2dd1ed5490e26292430fed4d5e2cc8602a49f052c927535583f63e842da53538b6207ea9a8c379073d4d3e0ee8a1303c14d3606d83f501694d2e04b80b4a6930ee41cf5347845202429a2c5152687114c27f53418c3e10a299fc04907aa024299ec5ef0c9a1a5a3d0c7a1033d0e261f98388a677114c27d525f80a6497a99cc01f004e0242944c01d004a0242180c30105fe1b3200ac78700291e96944811886fb0df41cb41c98e161c241d9401180de094400881c90f4a1e9c3c487970166003c089533785fe078299ac2290c054cce57893318ce216da997c135248d4cb604f80a10c694cae24c9320a65300fc0cf87a10f4644f469c800902254b9e10b92e6a64f022c0934781807e1e02992c03f02720f143c043a186f2169c1d053238a321b9c8245321828a486a98fc4510969104602280eb0121101620284110c694c0633c930088371b448b54415882a106c31a428985120a3c31a531d81fa4a1a98dc0fd05e6045298cc08b011a16c4302524b87ae492a98bc1450932049298ac77d0f8e0c8a989c0fd227f04e4089913f09854bc625092f0a6230414828530f840606bc0e547db88a2133c081c6e108e500163ed90eb000a0e7a080c10102061ab427a506181ea4182697cd290b4e34ba6a4c4811a91369605190a09ab735742ae8d5a9adb18b46b642ef85de35e46d282f51a55347e0688d1e9adb09cc69382709a4b349409c8d6ca61b0fd406d80b6a6170bc409b8114a6130f6493552fd8b0616146e3cb5f16c617145b04dc59b8a371c1df8ddaa2974bf48a58d82a60f0bd49145305827a04d46994f659eca07ea981c0e32603026c06552ff808e0114139523d812e02ca693c5830b1248f2660ccc116d50bbe97f8d2d05de349a97fc2f105e635ea97ec20f041235d26bec043008235f26e2c3c70786371295bd2b70ef54bee06b80df1a114be669c877b0f12005689e8014a56f44f408c4de39bb615746f24d9fa56e1a126c4cd891b3e08146ca4d89842608246c44495879e12526eccde31bae154c6ec4de38aba15546f152f79a66157469852f58d264422660c5c116dd32ee2c185890e5532e665d8cb90b9e330265dc5c30b8a32ea977c3dd0c054bb62c1858904460782974c52325071134278484f80fa021c07780f5109d12562c28587092a0eca8f4cde71bbe15746b8518f87a60e5a160c2c104521a5a83ac3d312b93bbe2c1858500f601e4300495d81de112247bc857055d23c61868294902b1aec359918e8e5708840f045b38b061614046808b0c0105660ac8155007116be37691e880c3013c0308e50894716bc26140638c32188414c40619a46348402980511d0a39b425185b10b6623c4030872f0e62127439540619a42348c0288e6d00a63a1425185b311e24a440308eef1d1d018647b858b12ba014473692831cf6348469180531d0a128c2d988f1252216c474c85a500c6018438c85dd102a1fec97b92e9024923de4ae80511cda4a0c73d80531d0a128c2d88e99061a39ac83a88f71d1d49460dc82e2a0eb01447368d211a46014c74284a30b6623c49488eee91e3014c74280511cda128c2d88e990b6625746918d210d6e1b843759283061a39ec73592511d1e11ac74188f11c89284e32a90568947014473680531d0a348c6908a1303f600cc0dc92ed094641d409252ed80a63a140288e6d142607ec0198eef1d1e41b4735895d0dc21bac9418e7b24a23a641e88602a4a31b8447bc71911ed3bbe0a2925094270144736906d1cd6014c742808f0116284c747849d0766) (ReplayFast.packedGroup 6 0x442356c74123061134356430b8dde0c2aa12d1c9069e0714a12885ea7e314c485a504d8dde4132854c2432151452640393f087d70fac8a484e48f731ee4157423f970651fc3768393047d520e07d8780a8230f8440d53ff8c8a4ffa99bc58328214b7e29292de955b14e455651e78e92479a2d6c6fb0b5946f632291bc89270424249527f80aa49fa930c3dd24c147be37091ee836b06d499b546f865651baa40c2b506e951fe32a8b8303b609cc376839301764e32a1fc2b5287d51f61f0850507f951762e1945d2345207632291bd038a2072a3dc51f28e151e609a8780a8ef170c66c547586ea0b148b7544386ea1a6c1959442a8e71864310829ca8e3195c3af53e58e1a4f92a37c22306050b0616282c0a8db0d24547544b8eee512aa35d0ab1051122e029804f0915194e32993e0a8d331842e78c56a8cf177c2cf525d83a24972a32c80f0abd518e32d8682a8c30d5454e545f89ca4b349e154338e2250caa2ed29f2889516e1bd839694271bac50954598cd6108aa2bc4310c7a1a1aa2ac65d0d05514e12987b4a8a3191c3208a589cf300c473c544fa08e13a28fcc66b23f1513628a933aa15b1bac23a8471072a42b2891c51b02d541261f091228dd31ba482452af8c7a0f8421892af0d054ca636a93288e871d0c117863f103540ce25d9032a5831b4c960544b8862157aa24c3d508e9503ea07906ca88f047c63a5279845249e2872c51b21c9511636986430b21510e1968444a41b195c90654418dce1d6aa1fc23904d950f625d855ea8770f2469c54398a6a31d2a1bc51b08a2132c8db54358a4a44b2a19c3b10969193e32788f2a863021c0428338a85f06a41b7542d83520dc2132c25d04ca18d2318c1a906e916e633385b8853318c414c52c5847a4b12a15c15b09f914462889046a3cf16148f352b58ce64ad2a14c1070251509e3288696a81f199ca0748198b9e2062a12c7bb05ed508e1d785bca84318ec3a7508f8b02198c847541f810a0b32653c57f194e139217cc2f910bd479e22c91e68a2f145c9ba42c1844201b4160541d8b8a1be441188090b560c3c38e51e390be216442090c723c5462e33688f3052608748c5540f8c9a503aa0dc54322414af622c853f2836410a2c7c5cf257a163aa0dc71107624b1c98884b4a83307bc2d55417863e3f6aa0ac6f321bd416e417905b1059504e32e882ca82316142fe8df4a1b70af486d51578a6a455a9bac64f0ebd3eae7d5862726e9503e2ef8696a81b0b141b8540b857a0a4aa04d04702c2410aa03c62904e150163269056907b170c41e54038ca209c2a00c503208d4ffe2e191bc8b5b19842d653fd8c72206a9fdc16b02e202740ae42b784720ada9fccfe71fda1c647e953f78e1e1b329fac63309fd4fce023830aa7e3218c87053ef8bbe484a9f6c53518d54fae74081831ec143363a386772199150638785410ed54fa62a1876a9f5715047d553e79fd63a040ca8f10a5671be495953e58cde16d29f1c42b08414f8602480470b454abe2df92aea7bf48e40b3520f8b02483a432c29f04e11efe3df88648fcb1e543f253db8c561b3227ec51109f94dee38485b4a2bf016402d85bc9eef196c9ed4f7387c20ff22d5c65b0b8a1bd42d54f5d81fa04527abc5c50dea1c72784cab724262afa76bc5811dad13f61f2853709f93b8601a803722bd20ce9bd88329033163c40c86829daf1c044204d9f8c72173c6cf93c0837b0b6c0de4ea38cde1c342db416d817605b211dcf771cce065477241bd847606f274dc047008a09aa73fc3ef0d0d39e601a815c95ff042c0ae46ed8dda2bfa731c0ed017d397e72f8ed9032a3d7272ece631dc206547b94e4b9c9605fc0bd8e7e9c9339247ab8ed7032a3972724ce791e12060c7244e3d9d363a8c0ca8e3ca7bb07bc42653db8b8a1a12673c5cf19cd4a9631c92a4a7b3197c34253d78e1216da9eac17101da45ba957d2af20ad0ebe02d83af00714f4e2e08cea903f207c41953d18cf20a529e7c14502494f362e28cd4a33741fc82884b4909b1bd432d85c50b56466c38e4245848a21341a3501f905a1134297901f10d542ce8598832a2c70b14328869a89f316fc342445fa59e0c1a22ec53b22c50ade33682b70ca21a5c13685bf037e0fae32086d70b210fa61f4815909f613f422f83eb00710fa622e83e909f146961f08509234a13920dec1cf03794f2e16c919ea79318e42e791131016163c1f98682a78f194411e826ca78b08a430353c38b863dfa9e0c6db0b9e4ca2118c3e10a1208c295cd2b90d0944ae1a7822d054a366488d87b38f662192222c44522554ca618f86f90e39113e09a93288203113c08052938bf24a4a911c585244502ae31780aaa48704e4921400580a60012920c3d32481494e1ea92528fc30f843f047d7877e1f5a9b8c6f326e14a060979280a4df0f749374f318a4e3cc2249c14509254e8e1e493a2a73704dc9cd539987a64e629bec22526f94c6e09b931a87430f0c1d0530784064c1a160c65105814efe09a8112a4ff08a493f44278776109a9dec133251d07c610481f0838f08340e3527987ba49e2930c22924c10b0e29082c2a3471bd48d153af828a4eba9abc22326ad49661ed9258904b0f6c412533784424cda925c2232495493e114924ea6a708749a95229840648a2427c61b109d163e31c858e9adb))))) (q (q (q (ReplayFast.packedGroup 6 0x142c857836312b2502c45a4b6f8f92251c4a8896b0a9201dc03d84b7128613a437e852907ca305a4a8c07300b601543ffc3e522011f263e4893a8ec301dc03d93b90ec213a23e4c07300b601542108073096e10ac24b85230a4a250c4b587618e1e11445b744978a0e33b4a324073896e14843e4894d0ec2258c67089470a0e24ec55f80730cea1ffc4b54073896e1f244a6876112c633844a3893b0a0e148402d8059004e0094039802900aa4254676880f0abe10ac218842312b2254442c90c72102250c2a28497284625ac677d0ed0f25254628391cd09ca257c4a885ef191933b68558775225a1a8c9ed4ce18ec2258c3e4852100ee01ec25b853f07ca150c4a184e912d61bf460bc94d00ea016c02c805500f624ec28587ff084610ac224855f225e203491f87928fff19643358765182e25623b0c7c900ea016c02a807b28821ffc4a383e50892108c30c87608fff51044ac87c9129a148425b8ce1128624ec21885050ffe460a670d44112b21d744a88521096e15144b5922b099e257a66bc5c10f2532b6337870d22bd1f263e485690ace009c0128537128e057426e8cd70f26015403c807b12be32b433589590c0a17148bf8f7a995b016c02a8cac99af016c02a8671195b108c30f893b211614244b147c98ad21594013802500aa015c29b815d0f9205f40bb8ed2991b19ac30f84030d29317e29e9120984b17949bd4bd5a3063014a4b8c0a96df015c02d84b495fb1afc8cd447d88fa12047934a0380b64d8a500c36506ce2aba306c5270a5a32d2122d4b1184a18346568a03140209141619020848b52c4612860d195a280c500815b04892a1e28a90468c1b3e7ca57852719da335c5b78afd150e1b64a5785070c1a0d2c612823d068a053ca5984f3100e218ca5a460da95e141c3068c25047a0d140a794b321ba13ca306c6d9295e141c16981510f964824306823118bd2bf666b8b6f19da33bc5ea86d9295e141c8e48afd10bd2f561b08bd495fb1d0457e870f0e1a2f546468ce105a2113476b4cd7a95e15245018a0119ae52c46128cef05b20d0c0a98157232600e479b862d0c421bbc826923b081a416419583930ee241bc8be91d90e1e49ba677d0c919dd335e66b814f279605446124cd799da317c5018a01047e469466b54af97aa0d94a5754b5a7b6317aa59c3e118bd52c61ab8bd4a95f33bc41394ab8a7a481286ed08921b94ff611282cca7b7142487050dda1ba1d528ebc0cb09ce475a1b9d1f306e5440633a8428a1bb191c62f50c986ca2f527b9c657204937a61e683b29a87145481545018e924f6c2804ccd8afe4ff2665c5850b06180a608c6470a123dca413c8272956304264dc63b22d531ee352833e977b086c86e4b5984520ce2575c22303bd29d6788817b1d01209e4138b5923aa2bac1b08bbc904f37a45de886918f6430c66586d9104e29d41a7873d05a20d84382811f15d643248e88d430a86366464d885f089a210265ec44d189f14bc37e918093af19a44214827977a33345de8c4f197a195411e89d713aa217417094af104e44041b08aeaa20319dc88054afa326195411e874b244533361b28ccc989f313c6f4cccd06ca2ef2627cc4f047a430c42e834519961afc0a7815b193637a48d254ad813a00e2a55c357177952a637780470611017e51d834d16f5006e3ca801b00be0452355c15124121aac27844f7889a054427b54a782b648823b3c6f70ecd4b4e37a92d2a5c31944970509783ee0cac1b7441ba12e106a41dc3990b8620ea41ec86110be43fc404883d061e468aa52cc0906b22ed2a51c25b01b2095aa50d00d0ae23de28d5d0c723554fd60ad93f523c943f615e90fca88714e4255522b8de6505491592c0a67b2abc1ac8ac2a5a319441629442a59b1944036869a8f3f03ec096879ea4f30aa421a868695fb388457e52378a624202881c67125a11a3e3478634a1fb10fc34e50b18ac2157c09d80df262942be37a863b0b8a4b5a2d5c63b0b564b343a74f3181ca032a66dc3651709308e3799237282930862e285c119b5211e36f8846983f17bc34e48478cd21c1c4234c1da82a305e218905c981b1c1c9f44c038cba43f25fbc3cf07652fa616294028f271e4c601851524f240ac61147938f2649e46114b8185620844109871c957f191c28286a70d4242c489647938f26307c5f490af10d230345fb8f3117011e4e8578c0d17d2141429386e11baa30743c99067157e197c3b08c2110d22fdc8c190b5100a1b5c3f1880b182d211e32685ef267a4474423869522061cc2a4fd0870ac52bfe0548afea937487c92a527986ca2e02873c0a302b942bea4f90e71846146c85785210352528455f94a317ee1bf4a4d90df183a10fc15e857d21b61a7493c8372a94714e485754a1a1ce0d9c611549ba15e14847cf8c21212a2fa2873c53d215f146c873949b184652845c08bf7215e047c26f8f2723e615da857cbf7215e2e029a3c3db268d5286434904517ee14c4601549b8a36526ca4fd0451805527674b817b1e4d526e7cf8c210a6640642848be8a933157c1cc93e2a92f14a4a4ac6fd21bd524e26e857ca92314bc85b548f8a5e42d2957c50709c9305e9578c16a91b0f6c884548b8a8e107aa44c219036e0a1c0fb5487a45620b2a42c12702461c2c94851a7a346170c8d3547f85c20d1a088c13901fa) (ReplayFast.packedGroup 6 0x89465f814b06721b24316903b053e1acc30d903f03860c7431185830d2a0b14165834107b2442c8888a1911524f8ca584a79844a32fc0a581c30c461b242c1861b0b0a1acc19793f316ba1a5416583d922164e0c88847bd902a32fc0a581c30c461b2430d86b319aa08943de832f27e62d7434a88f305960f6446d80908f7b1b24316903b044a0a7c359861b207e32fc0a5831d0b06349c53c833919ae33645808c2916e20ad41a587bd1511335e359861b207e32fc0e186230d2a23cc165834107b2236c8314cd5902a1acc30d903f0386188c31685830b121a5c5ae8cd516020cd41978d2f03c22dc4614826d069620746bd481599d20cbc6dd85830d66186c81f88150c5a1b242c2903b1b820d2c66b8c1a9acf52f46cb4cd5902a33c265fc1c30d761acc3978cd5197d34be36485ca99ab1acc36384730386186c3118a8f0d2932fe5ae8df496db48b426487f7227a04546978d3496bb33a42c18585048a51dc6724af395e60f241e38dd695e748bc6f24a8f8b06161c8c74a09941237d2542c5850b124baa504cd970b4e374a427c93713fe07bc46d48158b06161493745b39bea37242c68d848387070c6da832f25da160c2c2884f22123bbc316861b0d6640fc13685b3102a370240eccd922022dc240ac583296916ce04181eb8c5a1b249b141c3909e3bbc8aa82290b66408c6da832f25da35f42c18585221220541ed83b5103a152439687150b1207ec18e862d0d92186c3598369207640fc50481eb1b2636446c78d751ace3634029813d01be48fc15a8315098e070c5838355185d131ea308b2a83870d2c60d81c322650c565ef8b1b06962e220f5c6b30c3640fc364862d2076160c2c2805103d62f2c5e98bdf16362e2431c86d705a60d2c6bd8db70406131a0f5c6b30c3640fc2c18585150a335466f8b6703d618ec36c8314950b1acc30d903f150a1b6c36b8b74950b18e42be85030d66186c81f8a8503d60c52542c6c90c5a40ec2c28ceb16da1e4c1689425150a0ad41aa8afa862b0144359861b207e1b24316903b0a9207bc53c83151b9a373c6b5813d26d529e62c18b0716ea30bc15a8a8e862b07bc364862d20760c5489c82b5158e0d2c54e431580a20c542634a098d66186c81f85830b0a33945048cd917b22dc48e58cf118521b6c1a586411b1a36dc0f584c6909f36d430d86b3109e4bd4529833705964a4a529c6230c56294a427c81d0c36453a40ec623109e18b42c28589045207ec14a8af31782160c65f8db50b7e0c74364861b0d660cbc15a8b5d207e40ec53c82d10db6333c89c881ca5eb160c2c292f495e72bcc42752f587b64bd2579c5850b1208a40fd86230c5a160c14a94b7057a5232427cdb50e5a16142c4822903f6160c197833725da52e4a5b83db221252eca5f858315e623644278d84a97f160c2c283db22121a4ca5ec27d1b414a4e81f9292a97716142c4822903f6365aa5cc6c90b0616146628cbf15de2f045ae81ef1aea0d540e28c1510ba29e2a5bcdb5065e4bb4396862d0d92160c30d86b323d20da481f903b04da3704a5ad23f1b09213e54e88db038a4b8c4278a249b6b161411485830c0636d404683dd06721b1c8ec54b38a3615f2a58c8ff0f7a25aaa57c3dd28c95286114908aa8cb089c66554238b061624887523fa27248fc5ba5139a2724f8e1a7834d165536d62c1858504524f8a682cd051b6a0fd46dc53e387ae180a6a7d13b199d34ee41588a48837106c38e4d179a76345c0bd8d4e83f308740fc53d38b0a162416482bd03f14f363498374a77312dc239538393fe170c50a5363a7060d1a9a0c505196d49be9e98cde951f48fc54783491af548fe66f81c5151d0c8e3d283229b77160c2c28dbaa46b1b243598306a413148c85a513ba412141c89d5209993e142c6254dbb96ce17045b64d69827a44ca263cdb91b761cf42a4857d1ad2140c06f813d0eae131c42f847b1dad4726169834b05ed466e6c28da104a234428c2c21d0cfd45562c185850112021c3004ce98b0a45542e785c119d145562c18585279a3372887c21f03bd44060e28a888f7b0b4c36d822f038a446c3de82f6a1bb0f5423850c98b864cda857c73307ba1fc26d2c1051b49429639983dd0c01422e1ed8ccaa0df188431486969da70f6488745ada1da42942d64ce19eea402c2aa9018982f3dd4809855d20152dbe7e28f9104a238ba400c80121d925462ad8559200d251e267872e8f93149c27945fb889a48d2241c6470da2171496590e088b317e42fd809080e7120c22c894d00e6016c02a85190dce1d6430c9340890711644a6807300b6015402b848312d6108421587c9293a52823e4c459129a41144a3852f0996250a241c963195a1e4c2418959127601cc02d8055096e1ffc4a382350a12257c3b0c6d1215d12d62df94048907015402d807308b245544a644598a9201cc22c896b0ec2152403a805b00aa01ec4a8445988b2258c03984b7096a250c49d852900b6015c7939001230a120c4a3912d0a0a431c40687c892a3112421044b588b2258c039893b096a14148c28946896b24ec22c896300e6015c25b84b5128e14943e4880f101a42ac814912d21da112ca1987928f93016c02a93e30abd12d6039918488b301cc02d805900aa015c25b87c9128e25444b58b6f08b212d4388870b0f26257c48186d11276)) (q (ReplayFast.packedGroup 6 0xb9412487d280e3000c0358067040202b46e48a8f0182160c2c48de31a6a01c465d81df05ca09242278d0f0fa700543d0444f815a000c183c0710b0616249138a851b1101c6542914a8007000c3ef8dcf00e203046e48a8f1bae037c6f293051a6600fc92f8d0280e3000c6e48a8f15e603042c28dd9060e342c0388af1094a351c94092f680e302b41838cf70006342c6e48a8f15e633046e780c11b922a3c6eb80df0b06161c1cb808d260a4bdc03892811a8a1f4c3c08d471ab6005c90d847926910c1e0608dc910322a3c0018dd701be02b457985830b0e4c1497b8397079633046a281631ab5000e6e48a8f018206648f488191b922a3c57987df1a12160c2c3839700f602b418380c1027a01242c2851b0a3e07ac2278d2d1a82000c4ec8949138e27341a585c3150a2db26a0ccc11ad134266e48a8f0182037c06e8d1f25f6366c98182b52471340e3d1819f018133de01f803d19ed33065428d8e8fbf422c6e443079b92160c2c391b5018204f46e48a8f1bc60c1c6878ddb01be2bcc6e88053007a1dec89e80ad094634d423c8cc1277e050c07c8124860f374402980c11b922a3c6ed80df1bc604f45798d35007e340a056cdc9151e2bcc06085830b0e35243ef80ad060e37946ed8d0f1bc6037c69a8397007e0f2c6e880531a07128c3bd8cc1227a34f49978d60860f37243ef80ad018235245478af30b06161c1838dab1b52340c695855d01be00fc1cb83cb1b4e014c251877b090244f46a0932f1a7a355a183c8191b921f7c05686bb0d661cd40608d49151e2bcc2c185870a2a146c1cb83cb1af20c1c6eb8d331a16037c0b1878101fa3572183c5030d92160c3598719104e154c2ae92f71a1237340b18d5b1b720c1c07e82f1166a2d8c5a792430c8611ec3f04d799b92160c2c386b310320e5c1e58a8f0d761cd406080531b9e37342ae8d809a8b03f43c047df8c5a160c30d85850b1208043ef8215041e08246bc8d8b1eca077a3efc2010b0a16246d6820703f63652056c0ad0182035c6e48a8f15e61f7c2278d348fbf37245478d45015a030406b803d1a922bcc84587df1b4d351605686bb0d661cd440c8d451b0234ca6a2c0ad01821aec35987351a92372440c8a8f15e6422c6a28d818e32146c4134d459a8a373a056c0c11a9237245478af30b0a37646f192f7015a36ac10a8d451b9e2bc425292811a8d351610a80c101ae00f42c1858900a6497c3bd8789227a4efc08c939b001e0b946c09369016502b60608dc9151e378c97b8dd901ae00f46a48af3009215746d48215015a37b46e680530ef644f4311862b24aa351402b8da5084537b60608dc90b0a2bc425292811a8902b60608dc9151e376406b80af1ab637b46e68419015937b607e93609bcf08a48114dd38902130a6dac3c5086e44542614d0181ba035c6804d8f80a601446c74d638da6469a6a4c13d027636aa68fc0df1a3d33066f28d491ba12da604d80a302dd17062c292fd198217042e78b6890331b1c3598470818303046b88dc9103210962338424903337246dd88191a4236d40d48d629983161466092fc9ac710646f6816102ca374c6ef8de71bea34446b18d3700a6036c07e9325042a084c6d883691b4137b630d86230d2a45446f38ddf1bea37b42ab8cb89b6b06a430d86230d2a45446fa8db5197120665478dc88c7318e440c50c98d7642be3118768818337242c18587231e372406086230c56108c845c5830b0e46d2777c1410e2d37a609694829b8b188c31584228d27160c2c286928fe30eec9d246938d261fc26ddc5830b0e4ac26dbc34d0ead109636385830b0e1acc86e8396815b2a3c02486230c561b1c364858500b62bc40568425094a043a6dacddf1be215446f34d8d8282486a69ec057020a34f26bec62b0c4610926bdcc4902a22fba65cccb9104d35d602a92029ad70f642744cb98b06161465c4d678b0a161c6f44d3d8b12161c02294ac8cff0864145867e9a37025c06c80b29a330254059411585ea045200cc1f10b4e00641d14d1584521cb4845441f87a2107a674c05104121dea65fc6c90d660c1c6934b75876a51946e24b5d84aa48a2479c0d101ba346a3dec6230c364f4c3de91850d2d1ef63de861b11e6436c10e908a8f7b1aec3598a8516ea1cc22e0c5c30b820912182ccbf02e605d468a41c3860a34f43de862d0c360d5c1b08ac71a32070c15a826c83871ef469e830506c20d5c5638d191656160c6b381c314ae07145ae8ce89acf0d5c60d4d3d8c5a1b2481d4d2f80aa016414e4d198c4618b42c2906d1a4e0a52674cd791b060c3c5ba8d74860b0c142c2858919d207fc6b38ab299d3070c35d86230c5a186c359829516ea1cc434b8ce8860b070c35d86c90b0616243598d190e62339411382c503be0c141778b1a9a331acc30d903f17be160c0e186c90b12370467482c5059229240ef834f060a2c6a674c58517a6160c5e590c917b9339635d85830b0a1acc857873099b352a447e4cd78232335602983bd172532fe69e81871a312d760e186bb0c361acc2df88f30e622d725bac5850b1229e610e81fa903b03e40914815a27230bca368b748f7b48d40e1c1c31bea2a140e186230c5a160c30d8585102a1ef453c869716ba33945ec832f03de32ec6ba826d103929e63de88150c5a1b2481d8a79197e2f641aa8c28997f) (ReplayFast.packedGroup 6 0x20c301864f13f1195e118824d10f214944e989c90cae20ac67e88a28caf195c44e49d38c8619742e784312132505232bc6571409272612682310a4a46940a790cf06be08c41b2890090f308c41b2892685571a9c86f424d9a0608c439f807d008a011c02480830556209c4f489830dd6168c69486370caa0914224824d113d0aae681823100fa011401d80470092020c37989e310f227244ba86530dd6168c69489db19b219544e984490da2140c449865d213a47fc14f82ab055a217c42c8b6f101240a4217871b0e3a505409f85350945278e11886f31a0601f402280470092020c4f186530dd6168c6948cd90c6e195422485031a66261c44389810da247fc32e909d10be216414f880920522dbc38d8551282934ce39f8045008e01246998d3b140a093632e84311c5e3e447f88ddd0d060fc412690b29a771bcc02486d1239a217c42c8809218e1c6c3b384b708e6112c2298451286a263a699c8a3113a473432e8d3188624b2a28ec3b10a39347e29294149a0716fc0248047275a278a67ec6e719f9278e1188365122926de2e289e2935f16fc2e785c3133a484c81e49a7936e173c4d7441b8da20bd4179841a846308c44d3898a99b301fc02480831a61269e11889a71422347c32980810106340c3038a071a7633641728a1100fe011c040893506720c7c7c28ebb05ea3f4266cc081134e020c6818d1f0ca6181c6998231142227c43698a070c7a34ec03e804519b22144889880b288a4c8c4ef84490cae10c471688a504a21a22699c231134e34cc5084d1f8462012468f88fd0dde34f46c389c29a7b347c1188d03140e269c5088a170da234ec9ed885f10123364699c6f91269336647e86ef00921c6c38e84b7063a11cc3658cd89a3f08c46818a07134e284450b86d11a76347c4e193db10be20246994d3b80fe01f402380490102020c2df85cf275a4442699c231134e34ec5084d1f8462340c50389a71422285c36880470092347ca10885f101234cc9d685bf1a774ca449a4d339422281c03e8081010627c430385cf208a277c2248d2d8862403a68fc50b208a277a681c2311a061bbc37388fd142e34b44c58d1f0a12270a681c2311a06262a698c46f254211d2681c2311a62285c93489a719fb01fc02480831a06114467e4d038092340a698c2311a3e270c2848d2d11fa24d48ea835712cd34b611889a7142234a44f886d31a7624d4168831f284934a602380490dd619342d14d1fa08a347a289c45300921b9c2894d1f934e343e28a8d0d80fe0124041944f08dd33fe2bf9126934f2bcc67f823100921f6c4d389df0a56007c03f81250a8e434c49a46ab80fe012404186af0d55144e28984749a07147c23a4cfd89d2147c2374c7b8b7e4eb24f3c6370c8218ec9f089e693ab18ec3aa46ab8d7a1c3c2748472846308c46818e208463011400f801d0092145428d823102ce05742e586b70d9611cc03f808320ce1aaa4b0c431092d1aae3bf84e88463147c0b090cf046225841ab892e8463146c0b090cf0462252c1ab89108463145411885210a56149c900870f131d08c628185150a36147c83389cd02c2433c1188cfd10c61ddc42c905f218e06642b084bb0d56275430a8357069a220a4eac77f127d1aae3bf898e8c2b43e430a86aa8463256c4ea8a0d113e26ec4c18151045e19241a685270f9631ec1184cfd8da233f20c7c18f030e3b8a685ce650316391a684c0490dde52a4683c6cb08e9340e0248d018d5e1af423a4cff80921b846c34cfda39a47fc4434cfb922a194c4974cf98c82192444b4cf78da24b6267ac90d11d60c7c4dd4cc1925e23e418f8a0c984706a40b84b6d8a06284437c8047142e1b443a7885f1012458438f4af38a363df2547c96d0a5e25c24ecc9750a4a25c24e6c2b51d35271e02484cb08dd1b962998531134d194e3728652929340bc4b846578472195c97f462780b20154319862705391ea61e5945a838f071c3d4931a855f09fc15742b18d020f1c15848f38a36499a40cc5cf0cba190437990df10de4dc46119113257d1f7e00183850d8e1acc23a47a1808a16242c38d7483e3139c0b3411581ae034408a92fb19ea07c467c840f02fe34320f8c0d7022a1e8497d86931a1e034467a867f19fe102c68385a703e201546d287de83e3000c2c18585008e07c44f147df822a035c0688cf525f633ec20781791a1907c62c68cfc822b1e8406f80cd03e2347c04d867f1b72364408a85890b06489c6bf8d31260e092405f411581be07c42c487a10b06489c6bf8d1f00aa011404d90a101f201943d387971b72045469847d380060e1436386b308e507c60688d2103e21acc0b187ad80060e14363847483e31e84349840f0fa607c40bc8d6083e316243d08583244e103c20587d302f219fc00186bb0c4618b436485851aa635446ac83a1035e169c3ee876f068e1e4c3d681c306ba07c23e9c1771abd1a4e1ed86928f43037468088f301be366c3d0817f081e36723d0cd3f1a7a103c6aa81791b39109606e819e800737242128002889f487c9a5430780ce4952060c3b921d502b61de90ea80e30464033d13d0f41000e6e48dbb015a000c0338de504122a146c94067800602b4183800300e208240568dc9151e03042278d910aba019a227ca850159019e03580670402160c2c48a851a5233fc8a58cbb03be))) (q (q (ReplayFast.packedGroup 6 0x13944df89a3130e0f8480f865d0cc228144fc85e50c8919b632780b1046201243ed86e1107a24244888529111e11bc23a84b70896114c486866d123e224c18b466d8462242429486fd016219b444c8c25123243b4449c89310d522664848399090e1fb4449c905215644b2447c83d0a06139428f892e90f31b5c87d46e58ec61b9429a898e8c9f20f4327482b9056264c292898e907b0d94118482b8a5214bc4d5464f81621b8402487db10b240a4863823112120c5c48f89050c86198448c87090bca191448891831b0e2432322c6e12121190e37e8765105a14a4486904512210c5e32e9497105a2444287890c816308c432280b1107a35da058c0b10a36193c18b864b0c861b3c377823110f220f4445885f10121bcc058804908de271c25b882b0e3e411467a488b9b3245ac1a688e0907b190c35b85ca9057190c367823110f20c5c9ed8861222614242fd86eb0dde193c05888e7132e20f48de46438c8a21e4321888b11f21b54322864310f2222c47c80b10a1e26fc41d89a3089a08c441586f30e7e01fc040892f19820ce499482d1109636bc8a0488b846247546bb4643905602c4287864f10f20c5c3688643111636644a488eb069a47544a2488b905602c4287823110f21bcc024885f10121c6c38e84b7063a11cc36594a919e9190e11886d10de601249ed885f1012190c38d482b816220ec287831710f2011c02485bf275a20ac41e90fd134d20f62df82310a1217ec4cb85cf21fa2672415c049008e16fc9d680b10c8a21e487e882a9077012422884cb08e520ae4f685cf1409193e058864f105620ec11888790c8a193c41588a3057a02c469483170102020c28485fb087e222c34e8aad0c05193e3228317016208c402380490102020c32793ad0dd6168c3028655113a228c32e850f111e1754556888a8a1f0124229850f08e9193e058864f139a20ee822888e8c9f020404186071076193c4e688969077273444e464f81620124118831710f219142c78643896e146c237458f8b9e197432186d30de6011491592c10b1e14bc428884b10161dd434193db07ea268c2658e308c8b4c8c05845d78a5e24722eac3e10a12407a18bc983016208c402380490102020c18b89790ca64eb43758d29130e16fc30289810da2197424585030a1e25c42fd8aad12d9122e379804908de271c23a84b712da114c38d948712e10c5e05886d30afe08c4379824d096e132c18b884910b24b0438f8981063a20ac9348887130e19143a78d990a063424471431792da08c439f87eb208a25c4547844d21d21e0c18b8904849b1b4c024846f0a06143c28c8971130e17ec320874f12da218422890ff08e62ab429c86af12fa20ec25540b1816225d443c824d046224141ac893923aa238c67e89870916141c879897089171904168831f0da650943a7888710be20ac40493c1130102c667e824d10f220f42e185bf0162122c11891d512320d643c9448b8dde01fc0248083242613a423986cb27e502c6245883d0b7e093443c85c30baa224c2eb882b0162145447545d78b9e485411845d580fe0124041846f1a1a13a490989b2816321e4327824d107a122c11886f3239a217c3dd85c30b7e1b4c0589213113224640e2834f05ab0c7c16882f68163020403f8339239a217c40485d70baa1b4c00f812505aa02c428a8cf485ab220c819888a816307148e6885f1012142c36980450076011ca128e1d1d521c7c77482d105aa02c409684bb11db013c82948938916343c4df483d849a162c41e807d0102020c41586070892214e02280491c723fdc1fa900e907b122c43c824d0462343c447890d06b225148ea88eb237a4a7c9944657838a0faa327c48b1a1e26aa28ec50308dd122e03f8083049a21e4245851d09d2114425b86430da608c4379858b0102193c38d8851109621248898775205216449ed89db0dce195c4e7858524261c44303891110560d64449894b038a1dc44764657846214cc876464f8b7e170c90989ce8a3b1b4c118804908de140c32790e10bf6264c22884730d5e14744e7883d1221147603f801f0a39193e118804913b61b9c23986cb12220d642e5894a8917195c4e4850507c2093443c86d304621bcc02489e3091616fc32788530e361c7425b89af08e61bbc3738cc0935f08c42288b6e90a708c429288790de609340248851109621244299113215646ac3bb91bd09e6112c6998473096e3592327d183232a1d9a245c6570462093443c852513a6272428286d30de615fc39f803b135e50d48d58803100e203442487ef108221c4876864f1a0612ec87492330ece1c7c2af848b062e0ee42eb890105a642c2327c24d0b1608c43b1864e935f08c443c86f3049a162c3b1844b089a340c4d78d3b21da193e327903c9a7721bc4369113101234ea4d7c879049a162c11887630b86193c4d74d3b8da601248de871b096e11cc699c6ef0dce23e2681c23124262dbe49f83591211278e118824d10f214944e989c913c633f450249e393c6090c4e48505046214941f0824d10f21b4c379858b00fe0124041886d10d62024855943509e6112c0a783470d6e11cc25b84e90e3616fc2e192130c9d278e32b89c90462149412688790da61bcc2c5807f0092020c876864f0b961adc36582d908e612dc27492130b7e1c6c4289113237a1d6c47c464f8102) (ReplayFast.packedGroup 6 0x19546cf9110803b02c400e825b2332234200ec10d003a007c14f8f9f0162008a00fc42f003a0a7c058807f003e096c74d886910fa049445d834f1b32217c3dd842f0daa1c54058807f008a020419c88af05a20c7c08f82f704a2382212dc10d003a0a7c1528e9b06c2220a011c25b11a9007633a801d0a7a1db200ec01d0e0e1aaa00ec675003a02c403e80cb0ed614849f4906510d210bc23486d9064e01fc02380490106219c2748023133a267c45d89090cbe367c27c909d18f6265a011c07f010613a404080b1004207dc21786d90a1e1134011810d864e02c44668361123d008e27c8023010618ec245886110b2202c86384ef07be184484e86870b7e10ac08684228a1f02c445f8361121913e6024851c8917012428e942088d33e7c05888d506c224ba1a0c03b016223642df85c31d462322193cf9f00760c9c1a0861908d2219c47e44699f3e0d0430c8045008e20e401d84690916219c50b448b80760d3c24544699f3e0d0430c8045008e20e401d84690917219c452446981023e7c1a0861900921cec01d807f00fa020c2348867222111a60239152864f011402388391f3e02c403f801f0042020419388f5113e28341a781f70672249c69489e9038a048c7754327864e10be46e80b106c222aa193c327085e1aac6b9442f810201fc19c942e864f01140238839007622947cf803b142e0d3c05888d900fe01f401080470102020c0fb893506720c7c7c18f9d038a07bc888889913f90aa64db85cf0b8627d213ccf8104f2388a153c0471f023adc17a8fbe84f309547df425b854a3a6c451424d8dd608c6023804927c2168431b84f880770d9c01d86ef0162011c82c8904807702c411888cd0076510446a4231816222ac01d88d50ca6231c11881c504b508c647c803b01622354023824d1d5a02c445b8513117e194c46386db0afe012417882eb254a23443ed823111761ab4461424d816200ec12688d484b751ec43e424d8162011402380491c3e3e2445b83f90a3e3e2a01dc0b100760d9c45b403b849a140c01d825b0c7619ec03e8045008e01240418449054e10c41548f911c5e09e443091cd21f621e43aa88eb13d209545c1889e84f301f4041803b04b619ec2248045054e10c471780491fe20fc40238f911bba197431d873f0162202c40d86830d0e16fc2c693ad04f2231a154c2a704b619741549497016201243ed88bb06c62422154c4310c7602c4023804910de21ac40587750d061a1c43c85bf053e4eb474d88c7054a225a153c03b01620d9c461424d8076096c33d807f00fa020404182a708920aa466c86eb0c0e214c193824d104d0c9e285843120150aa6153804908de12dc01d825b0dc21f6c23a845310560aa4a4a899312c2263a154c871212a1ddc94a89aa854f00ec0248975054e1b843ed847512da1b2c229897125be1b649f988e2854f00ec12d8cd913061b3c37786eb11c625e440c8d0d13b109362e791188077012428d846f096e00ec126850f10762a3c7be825b0cba011c4c186d1091648ac2df93ad12f1093601d86e10dd60a9c2348983049a25e2153d0450dc200ec12d804908de271c25b8a8f13061bac91589788077096c01d82a70d9e50842818892854f00ec12d865d008a143c15385d50552508417ec50318450aa63688af313750a9e287883b0092263c9ed86d10db2267c47382fd27e500ee42c902900761b3c36c883b0a1e0a9c1ae82a9127e20f447342a984b60d8c32e8642854f096c32e80b11176175445f403b8a922bcc19386eb0b1e411442f880910c2202c12d863b0cba19ec058803b117e26ec43b8593134e1bcc23c86850d061c6c38e82a7055210bc09f84a28b1f2bcc19386eb0a36096c32e85d5010219ec04186070e9a012423789c7096e267c2c78996864f2bcc42c902904b6197441d850f0b261754193899e8b272164814825b13760c9e372941484b7096c058836711990bf6365873884b734a4488889d11de20c4058804904b60d9c455887d118e0d3c6cc8861222646f42df82fd117e175c45d87db242623449ff88c885fb011428a815b02dd096e41882fd06ba22144a7857f0cca191c39f822d11160d7443088e122261ec440d834f038a164c1f8825a85fb20c432380b1007621cc455887d118e22cc47c834f1b320714117835905a6218442f91130f621eec4048593237a095ca5191c905fa0e1c10a813717020c9a488c0b1107a241441e835d06c6240244ec6d70db2227247cc0b100921bcc37e88d10fb622ea477c045008e20e2443c6fd0a524672418c0b1008a011c4778981116e221c1ae88311271199e3338c2491df23bc058883d11f224164598359115d23e61ae893891df02c448288ef06c62332477c081016200840fb8047009223bc897873b116e238c4bc916912f923be0588047009223ac4c188e31b320b4418f834f10be1eec40482f726520d8c0e285bf275a231a475c6d10db223d244ecd2911dd226632680470092519a41ec6ef22b119161688cfe8a33437c18bd093284102c6322883d016108c628c8f7c816302c437080490fb608c4023891519f624249d6873b0b7e241448f89e70cba0c5c2ea886f121a202c287868308622442336c3b70c9f013c6f446458c9e19143364893808a308a447c5e50e5d1916058823100921f6c3708f7d0e72143c28185190d7a)) (q (ReplayFast.packedGroup 6 0x4e00e80128eb300748394039803a00e2048c01d0121094671482511f1d1cfe99e836306ba2e12245d32909162122390c74727ed1b9600e840d0d9640ea36dc57f0db60b448a046cf9a9a064c0c08ee6803700fc00d40c180a60302355c0530fe11a7e3658afc8a271b5c289407d8a0a01f2342c74b2151194e3248db68c8714c48e245ab8da216aa2ebc12d251d168607e930a8b3f0edc9a845938a861ffa2c7c6ef0ee1147616293c68a271cf4653450f8e82478a27ec6fd22ad117e377845e82031d0408044f98e22440a245c6d5256510be36992a4815718ac055439b87b64e7208dc5250d3d031600e83dd044e447a060c0df0181030e02a805b0842030c08d854707ca108c9d4866b018a0d9c46740c58186046c02d80550842151c1f293a9018a015402d848b0186108408d854707ca10bc27c852121da21ac3ba84fd2686056c1cd875f06b224ca27ed0fb2686056c27e44f9818610bc08d805b00aa10842a383e5084619c44cd949710d61dd427c89fb21f625fa27cc0c300b60154210811b0a8e0f9421186711336525c437880b2752232c32c897f086218f434382a51ee6226a217c0c30236016c02a84210a8e0f949d480c500b6015421085210186046c2a383e509161a8486f88710eee13e436c842f11ca114c9fa84fd86be24ea217c4310a1610ba27cc6cf0eb24d0c0ad828386be258a08dd0470186046c1b2890e83db19c48af41e9a1da0d9448d411b83d2030c02a805b09161084290828303da201c43890ed06ca0d9c08d86790ce2232a08dc11b12350f7e7918e9302f63dd20f6c0c300aa016c24584210a420f7c85184f307c207b21efc05500ae0e7679181871d250e6e3af89628507141428381ed8ebe26220f4c0c300aa016c062811d8c4e4ea208dc71122bd03161b388c4818726341ef867113fe19ac505867911b621ec4f0805500b6122c2188283208e26a4061850b204a2862061c05b00b2012c02a80571e2e3eb47fc8e87023604740f681e907360e7406280c285070f7c3358a0b0c7a2784218867113fe19e446d865900aa016c02c89c50e8214141f08fad1ff23a1c2d3828310661a0a1efc9e100aa016c24584210a4201dc02b807908460f7c31983e5131a151c4e285050ebe28642538a15239a216486390f909e625ac0a791e5126e0ce447f831f1cee061c78344a780b6015c38584cf08a212c2245c6190c3e108a157c20510ae0aba234c6af0d6a12c2217c05500ae3c5c743817b0ac5107638584b087df424ca4b43ed820a4b2427341c7835e071a184c6ef06110e2624c91c08683050c0918127094e4a42193c41d27010bf61298d1a85ef007483142cf803a4d1a154c379076e0e32153c3790711096e01e80cf0ee5093606b80df1c5d08c6228870b222d04363a582d9242d02c604480870c09020e3708470810300fc01e8dfe80ff1c2c370894680fb10c48c18523218e2034a1e40498dde4aea023c2430529011600e8091221a089c398403b803a015c8a24021803a4f541b8401d803a1bbc01082cf27e50086058808300420d6c4574021803a0434234807d0c821bbc7cf803b009200849f982310d96476425b8b6c8043020c2348045069a0082022c24d016243d400e86ef27e61afc02280470ed2186431482728043020c03e846922da096c42f880900fe0c7404080b1004207dc36b83550df20d0438e425b821a02c44688355124d020e04185030463007437780491a0e4fca041c08308d2139403e4083803a0934480810d12b61be405888b30076259c03f831d010200840fb846900fa1b5c2bf873d0dde0124430885f21fe202442093c308961e4c75185bf27721c8203fc01d008e0c0a03ec24d003a01f403f915b12b501fe12680b100fa22cc024801d129e2e0c442804724ea19344ab82a50cbe1bbc2d085bf0c6e240423486d10df2427495c8503063a342203ec01d00920a9c03e8b8300fd01f6153801d008e012403e927500ff0d5448a407d80fa093405890f480fb096c00e915b08d20d3415380b1004202040fb82f7106a01f41aa89150c9a247a03ec01d0dde00ec03f807d0102020c33d865f054a1a1411885bf222227a475182a885ef11a43ba835522d61b4449342a781620d5c457425b88d2007402380490c6e49d467c424d907a0072086d15b0039008e74c82851f6d007e36c9420803b10bc1938f9f0076007450b8a07003e259c9b9803b003a10bc1938a070162236401188a5054a007c4b382331f3e285c1a5865f10c21ec4405911b049a27c2011c023053e3a6a011c03b0162007446c801f12ce08cc7cf8a17085e0d2c1698327140e18ec39e865f00fe01f404080830046277c4c5825b10c2216482f833f029e043432a9111199a0f8427e89c2821b00ec7cf8a170c760d2c01189df021a096e7cf803b142e1b6402282fd0ead043601d898b01622364119886110163e7c01d8a170c761cf405888d90cbe01fc03e8045008e012404080830d0e1a142df859f222233341f783ed1c55008e7cf803b142e18ec05888d90cbe043494c401f80760c9c00e8a071f3e285c31d842f0db202c446c865f0046007c4ef898b21f610c484d410d90c2202c34384311315008e01d80b111b20a7c1528e9b1149007e01d8327003a281c05888d90cbe10bc03f807d0102020c5798a11054e0b3411e92ff126a) (q (ReplayFast.packedGroup 6 0x43ec42f885920521d94307884105a22ec439d8bac862f310c39d8c4485db0c5ca4b42eb8db2046c6188c6d21f61cec42c8c71205214b486f42e989121b6430484510896145428184e510b240a4174949705d6046c46a42eb8c12122428184e510b240a41749497218e114422585150dfe2e6ca1a8b8a85d31224281860909ca216486382910a2a147c671846108a21af422586b50a360ba437f86fb0dfa0bac39785e517410bae638943518710ba628184e510b240a42c586d90236144c168864111aa14a487687650cb22ebc2db830d0a8e0bac17482ed1d7d0bae75582eb1f191906281851309ca2184889885f0c821b642df83eb0dba0bb4760460985221224052851508ca1144365844b0a36182441346dd8dba33fa304c5030c121fac5a38b31189e175436b865d16aa1cec5ab47eb8db2313c1b38ae106be172c6004609986631ac59e864707c21b643a78859218e14cc2774291814a1b2c28d8291204e209a25ac6610ba90a4624480a50d96409c14843ef8a4a2afa148c46508a21b2c22585150a0612d4122865d0e8a0c2c1f786d70c122e0c0e987eb18e626f45368529096621541a68c0702ae0a423f5c4650a2a12d41228503089611443a283ef0dae18245c1865d0c7614943bc91ab107e053c42c898514b60a443aa834d17d918263048ca087df046ca1083ef18e51d1635086fd09fa31ca304c83f18a913f6292918125be2afc61d44b5896a2614372835f17d912d623284510d96112c28a8503096a31cc5d986fd09fa3284289836305ae2b94297c5cb180d13f64de86cb1ed60cb418582210d8e1b0c35a864d280a074c2f884b30122069405c81670cd602a225ac6bd08961ad42928abf2302425436b90ed0eca196425a86e509fa0d643c98487183113f65e38487179d12d68af89f68913145428f84510a361ad422586bd08c2338c05284890a5e119427e8c65187a1bf4304873b096a315c43586e3166e1b6c5cb46098896145428f84510a361ad436586bd08c20294244852f09fa31242818c3d0dfa3194630865d21be416c437886b21fe1cbc5cb814f187a1bf4671860915a2433c6bd46098b7e3dfc62d85e118ae409c36d8b368a5f14a42928c7489fb145428f851b0d6a112c22880a5091213f4297912d100e21c43048365292e2e9a304c36517ad14be1b28bb489fb145428f851b0d6a112c2288ce3014a122427e8807286a31d465984b510d6147c28a84650e76328c2288c750dfa112c5da86db16a2118435e86e289fb118422886bd0d6a147c43884fd096b1bf48d484b489fb21c48768c93111e322225ad0ed08c21af435a851f0a2a12d4659888f195112d637e876521da1b2c22586b50a3e140c41488030fde12d433389530b960d7c3c944b58dfa1d9433286cb1606172c1af8c2a8913140c4138c7d193a314437e852f07c21fac40188070fde21c480f90ed0cba330c3338cc6890f177ca0240a58a2a147c28d84b508961b2c22886090a5e1bcc23286bd0a061d14436886b10e21fbc40490ab0eee1fac25d85610abe121c244842b073213f40528173105d029625d86b51892307465780a50ece16fc2e194051945029633589c108ae1b1c36186b50da61b546518b510c9a168c0e983e710fa12cc05284228a5f14a42978c9c89fb1bcc3f584bb0ac2121c1cc84fd189232a460e86710b6a32bc2df85df0e361b4c65144fd89fa20ba3f5cc9d20fa31423a2c745193a20b43328aed0b960d7c60947458de6140c29487650cca1d1457385cb29491d1637985290eca184425d91ab09de203440185610fde05f4244460998ea30f463e9435100e21c4461866515be172c1af8bfc896b1454228874511aa1194365844b0d6a146c28a8503096a18241b38ae10b961faa304c6d10de6182225ac6d110da21ac404877509ca4384a108c411886311425a87668fd71b44379844b0a062364304c5290fd61d9442c860891b3146c28a8c010a3614541ac8baa8fd71fac36886f3097614a424491ad22cd23561b28b9a8e8b140c22585330e892346a248470898f133c26588268037131c1ac83631525002e006800b0012001c00d924c919b0c2416d81f6919300f406c90ea918f18f44058e7f1035230e37985250ec922fe1a3928b0d920b8443e42b184260ac245dc36d043e0c22333c7090cce17941cc872f096e121a45bc3e127b6142496d48b3a65a02fa457c3db089122ae16c86ec914b0a949ec48a38e82504244fc1a50342116244ec5ef0d290ffe32383fe8bef1b8426e85f58e0e1cca223c447179915ee17083e6835b1b7c269870b0e5e1ccc2fa85f7066e15ec02d81ad0eb115ee38584d306fd06b60d6857a91370bdc57c43ff807a010c1f0850907fd22663968374912f14544294893a60e0bd43d387970bad007600e8ed283d700740f54459803a1162445c01d1405211e00e8846910b00749684883803a51d211fc01d047d21fe00e90ac90fb00748fc43af803a0eba43bc01d27a90fa600e83e8888b00742224873803a4e12433c01d2719215e00e910c90a700748104159803a056241ec01d20c120ee00e92e2881b00742064291803a0a42419c01d244520c600e9188835b00740d6482b803a45ba410c01d22e50afe00e82be8fff007443f47f1803a20823b8c01d223d1db600e910a87cf00741f344b3803a12ca3afc01d20ed) (ReplayFast.packedGroup 6 0xc4c7db498b82824d6409149878f121e5408b4323826e0c8a4c1c1a126b2048c79449819d4a193c77243cf879e12744bec14509d125e60d2809091770cac45d497587e64c724b8c7470e92151a4b6c3bf06f249c24b3c2631cc525864b08967042608147d1496792c23e5c1048fba92c3081c10a82111f31256e1df809524e1255e93282a889431284922494f828a222a4a5c6af0d7a11ca4a4c129024614e418b4219843207da1a8cf5d067a1e643e68350928f12ec321469f85c21a7a4a2c36706ca2a8249fc71109611a162929207118515ee2e58685232615ea0c7c939031e05cc0bc8e4e927324e40c78d0a9273394c76681951e6524d6a4d80b2925f04dc3c0427984f2094657b8250924f391475081871d3d247e1e98448923b03b49fe49198b8a4b4a2b9c5770ae624560a380f3059d13c6226853109e1244611c85830caa18d2486c451099a11ca00ec055003924261e9926a8f0b1adc365846c83f7051410d888b03f63e849d785b486fb00fc97c428d8b324e2c92b40198f0a1f6400c426583620a341eb85991de20df41324905a5224b72466c48101f6490a3abd2a9043a23320c7c175031d022e045941e8ea71d4c3ab41b9837207ea480d37f08e50d761aa835d17311d5e3ab8a5691fb157476148f981ce024247aceed1cd605ec7a548e3a332151a447c88f11c631fc2988c9e91df18642de48eb870a4ac40018ee0835b14e40d6461780b2087404843a78e160ec41d3861691cf110421d809091c714cc9f648e1a4e64032175c35f05d523761b28a328b1b09542c686b491b73cec7a186811e9123661ab8b98911f14b4295852718ed21562aa8553200d21062188c28907f188430c8d2e8eab0d941b38a908ea71d4c3aa482f905e30545e0835515dd20be4178abb06c62df2417c35d06b22a9a416c36106b60d9c5c44823958e1ff61b28a9e8fdb4af43c947eb96ee0b4458e475786ce28723aaca4906aa28923a9c35d06b2286a3a2c43124491c7e1f293428dcb0b6c0ef46b5947e1ad41b28a808dbb0bdc9e687368da70cbca1746b58d6a1c3c3698e2114411ad635a8a5f0dba150c53546dd8d6a1b7429e8a728dbb28fc3698a2120ce29fc25d86430fda42ac8c18a588da70d8451f46b5947e1ad411a8a7e8d6b204c38a9121144212bc53d81ef14fa17f42e294191f6e43fc0fe81ff1de221440dc9329061228ba356c21122651a260b08f548ccf0e14001447b8dee208c404920f0b5211ec38d46598a5650f22c8c6d30ffa20242c8871d037e0c74184464197b22e642188bc08c130c7c37c871e8bcb18f421886888b6f16dc0fb45d58722138423945b784360874398452f87c214143e4451389ba146c0d4843f0af912263838d73220e42943984317811a4572174c6d72169029618b80a50a360ba4175cc1506ae2f02174c489062e0bac17480a50d96112c28a85030a5e312c5cc8bf10a460b5c2db8b39204e319c36885130a1e316432986ed14b916de16b86d90696143c3a9452f89120c5c17580a50a2a14bc36c85b72412302a2dbc515014a0bac244852f0db2191c281834b0eae2164863918306ae2eda297c4890c8e0c5c17582e9014a145423286cb0a0614bc2ea85e5204e16dc65a45e58c8e0c5c17582e9014a119436386bd0d86112c35a85150a062d4c58d8b2b16e2148c8c182d70862201486383ef0a261f84405880d22722d9c05785630caa066482b81670b7e2bfc32c86828bab1794813873b16a62c6c5958b6705ae17522f2c647196a2dcc2dbcc2d2306201c43185b68bab15fc36b86ac8b6f13943aa8cdd069a1bb4546452fa39a1b4425d885f10b22024863871f23060c747b58b528913029428f8317091230ba27ec63d0862518a244c35717bd0fbe32392ad23050c5e18b82eb014a114435e86cb0a361454372805700b2271449b85230a8e172c08f8efb03da213a18bc0a50d96146c4f0840d20750bae05285150a3e1144225851b187e31dc63f8c9705d62d1436c8317100e218c9ed42eb88a2029428a8c77187e147c64b851b18fe112c1758859218e0c5e293912c85d7114436591cd204e3252174c0a508a2146c28f851505d230fc63b8c7f192e2afc1748451014a146c28a8c770a4e31fa174c705014a147c5ef86a1014a146c28a82e918a64fc464f42e9814a14543828bb70e0a148c55f8b9885231b2c81340a588a2145424482910c120ba405286fd165a0fbc59d40a585d212243048291014a118423284510d7a112c35a85150a060bac18b8b3b165e14a427e8b490dae1394176885f10b22d343f7902921da199c5a544fd8c8e1cec5a69497086221bc40594550b7e1cba243ca2b069a2c8218bc5030a2a1ad4225845108ca029424482910c120ba4175811b0dae121c41f831716821cec59f448791ca1b941af8b1c862f112c28184890c12149408d86d70a2a1ad42288465014a0a4417482eb0d96175441f8ced0cc219943f6831716c2199c5af43178e762a642e58b2706b22c52175cb43169e2cd427e85d5107e1b5c330824516c6121c5b542e98912182405285150a3e338c22886cb0896140c36c82e90e8a13f46398c470a5243ec42f885920521d94307866510822b94169852e85d3122430485150a3e338c232845108960ba417586ff0dfa2e6c2928abf17150bae36c850302360bac29482ed062e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9471c8ecb01b2403c80d8fed07ee094c05b87890f2a175c08b881d1e51002e005837d02cd10960b98f1886fb0034838829f0016236c003837d0d023b0c6f08ddf042603743779123132e05e478c834120190df6838829f11b637d4377817302f237dc79483412039002e00690710f8e261c21286811d8604d4717821301ba0b940b88fe508ce094c7f8800b07860df2212c2e51c723b2c838813502321e5c3c580dd084a403c21889b31fd9261e00690710f8e0b940b18425136e1a04761900b130e153c7fd900d26563c640bd84191d1126de807855b2035109683889b70d02109476149b7a0e2109476541b98372264e836830a9303093c1f547c7801a0b944c0899320e21f1c34082131d86401c1e489b68f8f41c471c8ecb0f8e10943cb91710f16094c696920a936f04d408c8797007e037432790eb1e1a382c129800a9367094c05b49939302264a4d3d17902cd199e37792310cce4a424c0c00d053e2604838817711b5260600682e502c602748db926708de115422b845103624ccc4c0868120e23b0c7fd8987807e084c06e813519ad260600682e51d9641c421289810ab615748084981a012156480241b180b206c24a4c1190bae04e478f47c78232175c09c8f1c824303ec09045d9877a193a1c0c38108e902067b18948801b1bbc33d800d0a3602044d5823b8d7a024e8cb80a48103003428d867b000e0b943e3816701020f642338449019a03a411d9179012626044df82131dce17647b34981807e04d44dd811904261e5c03090eb07863f847158f1313663a0a11dc42b05ca1484203932b04763a9c7b189bf042625263278ee6847708ec01f813502321e5c4dd821300c243ac05683c31fdd08ee4d3817b1d3d02063e3800d0a3619ec1728949136e270c8ec891f019a03a44c380811d4e260411d49c38d7a1dac052498781ba270c01f813502321e5c4c3821300c243ac1e48e331fce3c7c4d98e8e930f261c21249c3933a39124dbc7c71327059c8bc800692931f1c33d82e5081e101c4a489b701023a9c4df8993130126fe7728f5f1cce386406989b293773ca40bd8e98936f03744c1803f026a04643cb878b136e38e47f68e9904a634624dbc21300c202b487583c91ff925264a481669303084c4c08e611c8e0f243274981842601344c083c91c2e3d6c76f89b384a626be04a8934930f26bc4c38e8c935f060c0bd8f248363219c01c81b1061526760c1817b1d39261e2a98e949303260408c879721d623240698df8930304e40968ede929304144a447c7801a146c33d83170dde0b940b1895d133e0ed41e683d90d7a115c05293e50ed6048c20789810d960c2c83687c69303084c03089871d4e26044c9c0d31cd1261e03080dd130604d43278d451da9260e74f817b1c891f1e8bf87c6930300fc3278ecd02223b7a4b0c1bd017612ca3e3cf4d1cce034c4c0400d8cf6003407987c711e624161ec844891e703cc48f846e8f8f06a4006432381e6051c191871987b215c42244323a36e11bc365845507a60c2c1cb82210b5e4a249c8400d8cf605c4077800d07b21124003800d029605c4077816b0a9250dc90d832302960f643af82e50656109400e888b1e9a3dec7b68ee71cd20ef4069864e8647001c0b5800d029650dc90d856701273a9c764817f1d3d00360b8816b013a46dc23786cb08aa0f4c9c886ed072d001e37782e50cf625843408007001a146c049816102ca3dac36589ab1d723cf47128fcf01fa261c17e4093800e25843408fd7000e19ec00687190f8e145482682e526b2059c7ac8ebd1c4e3f4c09a825302321e5c3c58092801b25843408007001a3f5a056c05301590036191867b001a1bbc7b586cb1355003633d83230019109609a811921061092191c00712c21a047eb94370a921bbc3d6800712c20c8c2b8856b1b663af44798fd91fba24141e48f0b01f611fc89f4071826a01c23e3c0dd01b23852191c32302e11e66340829f1c5e3f9417e88da8e33146c377899f0d963daa2ecc3c30c9d0e36074891e86471bbc7b5830302d61b2c04e91b708ea4e4426f81d50b5e4e62006cf6b0d96268a003c96104261a0414f86ef05ca19ec7b586cb135e0c8c003851b001a03341ba898b0b6a26744c1400d85ca04dc08c87990f8e0ca42ec87190b9e1e5c3ea913d007e09d48758ce9001a0e341ba898b0b6a3be42338ef4800f25841728213135e0c8c7b586cb0d020a7c377867b08ea26cc00380cd123e0dd44c585b513073c641898fae800f25844c989af1ed61b2c4d986ef08ea0b94109813702321e643e383290bb21e5c3c5913d007e1a0433d827521d633a402980071306268c83a898b0b6a381c77982530165260e7b58983131616d477b498393063da24d9c29f0c6126be4b08681053e19ec3188f6b0d961bbc1ba8ec3135706944cec449123e26724d3cec31d92103c72242758232193c3cc85d904e9264e0cc899293471bbc0b8907508e9024e059809302b9267e4ae9075133b0f64239498380b6260a4cbc29f0cf6193c1da895d11b605cc838496192c2264a4c1c171130605aa4c9c29f06e9263e252812893071b2c3778163013a11d41bd886692c316d44b047c58dde0594468935b236d16d602c81a503423dac181906d0d7e1b2c3e282170b6a024444583cb23b125867ef8983053e25841728ecb0646) (ReplayFast.packedGroup 6 0x388c148809111a2115c9c7429183520b94047820106560a449ac871502ba411c9314291855a3eec7dc82911dfd0c9618983248523036c14846ed8dda403c1de8ffa8ddb0f1c1dc90028b7b38340c48e1283b3003433d81a903b2118e47981a50e31076600681d9000e19ec361878d236e114492286ed08c616f23c6c16f000e4c4437684631d6d1bb60038e228d8706940d486ef06d2124c7b582cd0d7e1b2c71091b711a2030c3b845bd8b2a3acc7588eb51c7e0f142ab83f70f1a4d9a2cbceb708c6388a2cac0cf01b639ba231c4630f121e5492a8f028927087c112830288c739cc7e293671f910c8e06780db1cad0766006800b0cf6057c07581a103b2118c04983230925024e1b481a9000e4a748db926708a2024a249c00d01d606840ec846306d206a40af80070dde124c46884cd0d7a114c049d245232e151c0494493801a068407581d902be002c231836911b64774003809100e60da419e8fbe88c71bbc7b586cb11a20ca694480be83b31bbc04788bb06561b2c181847503b24ed2006c329001900661de801886fb3cd473481871dcd0ca6043882a801b00340b84291878e193a0e9ce8902f63c620d3d1790151044602a80e30121003691c816b013a044400681a703a61b3a0f6cf511cb639ba0e9c32d065e05ac33d83cf24364cac22889a3084104460b5800d000e50dc26d84df2436044404880ed01c602a20d3c6ef06063dac36582db08ea077c1c9881d1055022684f9388801b46dc365846f02e205ac185809d02220034044882a801b115425981d3072d002e33d800b001a069c0b881ed0e5a0f7427191f70606088c30081a50c2e1d640fdc671251907b614891b6834f1bbc05e81a70e5a0f7427191f706063dac11186cb012211d401592b0834f46dc23786cb08aa495c185400d801a002a008c1a3034e0242006c6ef065e409c18186cb05b611d42cc8aea801719ec0058011001a496c93086ed047e1afc0f640b987ba13a2009cf551d6e3e0409a81190f2e1e9c3ea8fc1261e0aa47cd85b11f85002e1948013000e19ec196801107ba002c365845708a20c2c09284e90352448c0b8891d0172139c054400b8022498492d832d04521bbc23a924b03f606a40d2800a83f70c2c43b81fa865319ec00640a99ce63d540bd8f02802719ec00940939e763c0c0c58fca802700441ee86ef28de181c302800d0296004c23a86cb08a20c2c274859703a606a42de401380220f74a3786050ce6181c37787ad2496165418587c70d8a0ca4054816e801b1bbc7b583030d960df2003c493065e001c249800d08a2004c1ee814b09d206a4006801308c619ec003849324b62e0c23086cb061605c405c882a8027003435e8093000e19ec008400d800e124c11486ef0cf61b0c0a3800d0d7e0bfc0d481a50eb2002c3eb925b24c2119c00988ef0b451f5e249800d0d8619ec00381470452069435f91d9207207b4811400b84521bbc8db847511a2496c93083932482408c00580c2801b1b0c24980070dde19ec006851b02ca26ac185924b08e60f7492d926124c6162c90b8dcb1a26370c6f082530fad07ee377847502e20e4c0fd400d8cf6001c377800d08e907ee35f893500ea07ea49ac3d720464a248af806d017d1b0e14f83708b7b1b1c35e86c30ce616f4259932d015205a240ec07510cd1f1e35f86c50c0e18141c986730b7a4cb443347c59d72389473a89af1e091e9675e8f0b1c4e26bc73d479984220ab22e8cff520023a5c8068e3706f2256a2dec67322bd124e14f836c884b3d0c2128f6e877f0dd40a4897886fb492c23a43298d7e0f5c8af886706f60e4c85c85bc855b04dc3d283288173022403a80b9278a074c25941fb8172219a088c075105500468db846f0d960036925830a801718146568090800f0a7c172800d0022236c003800b0d023b0c07e81170f2e1e2c3cc400b85ca38e476580fd022e1e5c3c582fd1fd9001e0068011053e236c003800b028e0b940b280eb077e1a041098ec31fca00fc07e81170f2e1e9c0fd8f19025a04441be822111163fec15680ac86fb3f9476186ef061620747c84111877e1a040068ec303f63c64096804f007e3f941098011053e236c172900707920444156c2ad06a107ee17283bf0d0200347618011053e236c07e81170f2e1e9c005816501d6001c02b837d03f6088424987c483f73f94761830b009207ec7c843bf801603ac0b2800d00220a7c46d8007028e0b9476580fd022e1e5c3d387d50ba20efc80780e120363ca449a82211116400c1dc82a70c9e3fdc10283d50f8d24d67f68ecb0dde0c2c7ca881d8d96093c98388d10f8f1d7c73843bf8ba20b940068ecb00220a7c46d80fd022e1e5c3ea87a7001603ac0b28007028e015c3e3901b077e2074110935b129e0f5480182a71fed20767f68ecb061601247ca81fb85b6093c98381fb1ce10efe1da83b9077e00ec3af90031fee088424e933300924eba3e3c00d201d1746172800d1d96004414f88db01fa045c3cd87e9001603ac0b28007028e46dc23786cb0616088405b85d1201e406c80b90031e52155c09c83c51ba51746005816506fb46dc228845725b902de02d83cb01210046003800b028e00340b0815f016e1a041098ec31c5e3f9406c82530e2e3c643278935076a0ef42e880951ff60044744805b1f2203941108090816f)) (q (ReplayFast.packedGroup 6 0x465c05140c78722219a051c1230962151c44780c71ef102860408369065a0894000800b0a2a146c33d82b523aa038c8ec89090142015491c816f02ce0e441ca80a310ce0c9c91d40e38d7a388405240a185760204196832f044a000400585150a3619ec05086bf0d7a0c2c8ec924b016e042c21086790846151c319921301c5042e040832d044a0aec00080a10d7a476405b84150cee0a7431993a8814302041b480a102ce0aec8ea832d044a000400585150dde388405291d9016e07ea050c2bb056a0204196822500020ca4731802f01421afc35e923b072a4762050c2b50016398c0508081044a0cb415d80011c4202948ec80b72751038e0dc829c818f23d44c189490f2e1e9c9148f00813f1884120823922f90206000800b0a2a146c37782e50cf60dbc0b2816101e2124c7b583030d7e1b2c8ec89ab0342262c05b87330962492c8cb811880cb036c0678e88802700fc95b40018016146c00386ef0cf611840328001133e0f644d5844902ce03a40d3867b0016146c00083d9089201d40438065077d000603280071f8a000402a80650016119c00382e500260204195832d013e06940b0809107ba1b0a04fc081065a0cbc19580130002019400585150a36001c377867b02ce028c04f83dd24c2332c05c810d0e2205746d1810a813f004c032800b08ce001c17281108103002c28a80650002004c82693590102058423380070ba50206873816680270004032800b08ce118400382e50cf605940b1923901c62e0c0ea8013065a496c4458eb711b63d547e08fc301fa037c09a807108624a1a009c09b00aa48d47b5830310ce09a413086c500aa0e0a000c065000e3f14032800b08ce118428d800705ca19ec040832b065e0cb400083dd24b6498466580b90b161c44244915f012206946d1830100250006032800b08ce001c172809f1c46044475b81610001027e032800b000e05940b180c68103027c0058161000e019404084670ba5027e0328374810305941ba40658016146c33d93090926002c2308065065a0da404f80e702de09340b3878d010202ae7b7817d1e310206249809f01ce01941b4800b08c20cb40b7824d02ce13341ee888b065e145428d808109ce1bbc8ea828f05164edc38980ab2915093602a92390136098c191830a8103019404f80e706d2020498181f08103124c032910703720cb404f816f07ba0ed4073888b06d2002c233851505ca0ad48ea8e2124721afc0b390e70f1a00cc07c923b0b160934040838f02fa3a7a1c7c03f00e204d408b84310f2e44f43ea838f1fee33a47d440819d4e3dec7a782090101093612680db1c35122637786190c4a0c042d144159c42441c35f8992813f01941b4809f02ce0cbc005851b0d9e0f3c995842086a300bc193c03302b90c8e43383e3108907ee05593a8813f0194196849301da222c04f81fb03ee4aa413ac2db061507ee15a8e6301424ea204fc065065a124c076800b02c60da428a851b0cf6027c166826300921b3c01d84cd0249027e07682b51cc60ca404f84cd053a19dc44785471e8e063474b40658926002c28a851b05ca48d47b586c50d7e019402a836f02ca05844c580c50ee213340ec8119911e151c08c900c83b338843b587690c320c9a08cc88f0a8e16f47ee901d1e4e3b2406d8137042a09d2032c4930016119c33d836f03420694445806507ba031430b811d059a2e0c0fd860080cb07641b7898b001605840b281a51ed60b6c181849308ce0b9433d85b5082a0b34124848900ca3a840c68e4080cb01943e2813702321e5c3c5923d0166025472b406580ca0c8c06783511cf91226708818d1bf507661b781a109260694445800b02ca119c28a851b0dde19ec0ec83dd018a04741668b830c0e122426788e3111e17420ecc36f0342124c0d2888b1316002c0b081651ed60b6c18184670cf616d420a82cd0492249c172878f007e1bb40ec478f81b616f220ac2b528e645f21c1c873082a0e0a3c6c057028a486c26680908e33368c6d086cc8d873adc711800191b603f408b87970f161f540008fc48ba73efc7e28fbd1f823adc7118f3b0b42036c1fa844e83b301843d2813702321e5c3c590eb042a07622cbc5db0ba6172466842919c5e346474441d99c724c347fb41cfa61a02cc04a8e8282df015447c41119d6e3d5409a81190f2e1f543c58e2300033f347e083c707ea00049a640c791b6216c7aa400d8f1e031a005c0070cf6002c00685af022246dc14886cb08a205c40b7830b1ed636340d481cf06d21b0c4798596822319ec0ec83d9022206a4787446386ae2aca0ecc00d03aa002c2d780070dde04440d081a9034a076404986bd08a2114c8cb8547111e3f2a0ecc1a5035206840ea85af0dde0da4231904d1ed64d640b786bf0d961cc446884e925121dc40ae8fab01850446006800b0b5e05c405e81d503b2073c23186ef0e321b0c468811102960dd238cc00d001616bc0b880bd03aa118c0b58007034e0dd20eac1d506560c0a361c05516d212ca231c26303b10a4605d91b708de115422b81b1072e01ec4b041d98dde0c2c18186cb0296024e23a88d1272e0242006c67b001a024c0d48462812700340ec80e516d2032c8ea8291253a46dc36584571ed605740494291801a07640728b690196475433d86c30342015400580070dde48e40b78eef1d6e) (ReplayFast.packedGroup 6 0x353c1af859c930742144bcc54711de214c175496187b62572175c2eb182a0d945be495b8cd6458a4a8c95b12a20d3c528495b96b62c8c1a68a2c92a329dc1a48c12843f098c10f494fa0263c8c2408ffe8d231a44162886688db1af42364949858a0dd249cd2151271020e22980829273476c095491d8862251239fc76b0e7d23be42d817111de2472231c4631045006e3aa801b163524d607780be924f25740b8491da0ea11ba47cc24321191b76221843d0db923d6324945091e70d7c1b28b8691df503442d844310552386379929b0e391a66958918f0d3122ce229847090e7115423791b91055216e42d8c1690ab2154439433186660cc2452c4590e5d21ce7ba90130aa6406227dc4530ba213ea42dc9511ee2155c7b7485590aa216a433c0ef1165216e7bc8559202921562a5854f1ee1207632890bc903332e499b47d7960e449461747c79992303c1ac8bba8ed70d7c3b5435d95a60d745f8459d8b3a2f923e2cf151e52169c77e47ad87ba0f6434c47a587ba0f6434e479580060f0c1db8dd08f1f015402d84208f1b3ffc94b8fb28ee342548764331866202423b5c36715811cfe614835b16011cce50489e4808b0154022471f875600e2389c3111d791bb626684d12511156e670855b1ede153c806455b8a9a156c7bc46e58c76438a2eece5d0bba3c840bd8e9085030d5c1b1882284fb09f41408e6c892b12540c4818d1ca1125672c81931da90ebe1d7931e88cb119424a949c8d8b3c8c0c98e928d87392c72f45d588aa175233bc63f11490bce1798d7c824304b4090428d84460a32157c051055d185629386148563038415846678daa2062241c65b090518be79d81911f9518667498f7502ea3d12303cf4f1dfa05ec736460186ce0d7c41145dd82fe060c72645d38c4a18bc214444f81b6113a2e8c71f0a8d07260e4837b1a0116f61e385dc8b6b1cfc2da8c2d06aa2f722dac73f1609168e30c86210529165e0eb829c843f087c2cb459d980214246094597860607922cac59507df0fbc0b981791e4d165679a8ee703163de224ac18302fe3942000c0012409122628d857888cb3b9c7bc81951cd1118606c80db1f89063e49c818f07df3b540bf8f4683e329d47b040b993763dea000c53d2332000411381f1233202e41f7816108c10f9e0be8f02860b034406b8dfc83a7074c7b7428f860a345a12dcf291e061a0478c42419dfa0c3c78540b9800211942b28489044e02e40f8c30106dd02e600084650912159411385152382488433d83e708ce3e7c25b814907de02e419c90d10a4212542ca81f11e3206247a141f1851e096c2e281f10f26284c12045959e2215760c48f40892b403c7f68ecb1fbe0bc4147448988ca14542b288e288cb05ac8cc83ef08c30f54680919685c70a5c4c4850513810a5e4bb89dd0a1226b20ddd25105c606ec14b439d873a3d1220ac4151e6a0624773441582ee05f476a439187223ada1f7c56924c50f9e1ec8567062e13a21c8cecb0d023b0a1bec1751d11039e1be80e71cb205ec76a40e782ea05cc728404581ce01121c7c5ed01210e0e8388f54864f196c3c943238a0e0fba05fc09d017d0c0e7b586e5060509867b583030d920982180c14b0671089e047926c82df089c0b742f3892a3712139c61b0c5a09ca16ec61b0c5a09c216dc61f238d0ab630c9406853b1bac2ce428f851e209c2188b34851f0a3c59b843116b50a3e1478b3304d21d82147c431104e09d65a390b7167909a659b8b2f0a0e2cc2130c26926c907c60f885c506961e4a12dc827086231941a58bec849b2a2c1a58a5484830d241a58a8283f7141c2858c4680cf019c99741f19842339c66941ed826a35120d3c14b000e069a0e6c14b034f13a408cc08f0671045e98186ce818f115c22993fa8153062479540a184d209840e683e70c6902060268095007a34e40058789054a02ca024c20d05e60ab2006c2f10559002e006825a800f19ec17286ef000e002c0008049014202a40638119014a4764040816501ca05044c5810b23e6048c195927f01f20b7499c80b71d6e3f347118fc71b463f1408b9217072a3f0c01f859701b604e466a4119815200043a381190282049c091870f0ccd046600080a10cf61bbc00580c70092001c040c2e51f8e3adc7e28f5501be0202054c00700920004005867b0dde028406380a902c2044678181891e75031e28d80e9123e103c4e18472815302840248001000e3f1c7aa8eb71e063f141e2855d01f644fc23f84811f9610647e140a18016146c377867b0142031c0a080a925e626aa054c0a1018e0504005816102ca0124000800705ca06944c58123065600cc07c82dd24624ce41ca8eb71c4648ec08b859504921e5c3c580a88217409c35f86e2818f002c05081610092001c7398f3b030e3c0a054d23d0166025472a40a18092002c28d86ef0cf60284054837522f2059c4cf8451248902a60248007015102860248001000e0b940f68fc71eaa3f1475b80818aba01c2024c0010cf60204112832d06d20284071804901ce05bc16681f100aa026c4b0826323b2031c18540498002002c3778049047611ca024c08106d20cb402481670e2e1b3a071d2a904ea425a051c85511c101260058465014202041b4832d044a000428a851b05ca19ec0b180ed123a02dc12482630616012435f82db03ee))) (q (q (ReplayFast.packedGroup 6 0x1a5c2d981e3133e0b720f5c0450b06161417985fc838718b430d826f0c461aec3b78df105de466c2f5410f8c46186c34d804d808a20646f88ddf0aaa35c200dc2e3003601340b28369197e09cc349858c809b070c1718cbf246a006c349867f0d2632fc1779235080e1e5402680450c46058c08782970b824b84731802d262e1f4a0e1c2e300360d543e9401b85c6011431186c90c36070c0f58369197e3dac17790c900361a542e08df4803732fc17786c91ed601142c185850bfa0af400d410f8d8e1b2408787a1051d0a5e6de8d6f1b5a360c69a8d61022a1e6410685a083870b8c28d82971bbe1aec31187690386186c34a81eb0b66508c8fd835d0ed516ce6fa804500060e1436485830b0a16cc18588991b8d0a5e0228003070a2dd431185830b0a52bc2fe946523d20f4402691630f7a508c14b46c1808a52bc3e9467f9ada16321aac0f507b2215a179d4a127990b8e3e9851b008a1aec31186c70d921b0430d86b306e205840b282e312fa2084207869a85c718b430d816504e201142c185850bfa19fc0f1c6c90b06162417181e2852f281414b42e394123daa14bc003008635c45038115226501ce14b82e32262142c4b940458fbe01143e987330d76188c31686c90b061acc1798161068e01cc38c8f6b0e62205c34982ef2286237c1aa88ac8e3301140b282f30fa634541b4861b0e6601e431685830b1209c40ef858c85e7186c359903f0fa618b4364804502c20d1c179873300e6059400183850e323dac65f8d6d05de239447d8881069a3412399c7df008a1f4c35d86b305e60314398871986d20112179c04502ca0bcc2c4862d0c3609c42c186c91ed6078c38c42f38c5a186c138872d14121632022c2f30d761acc02287310d26294c3e984e305e61aec35980450e621f4c1ee876d19c9161e00183850b0616142d98732885309cc2c640458fbe0bcc3e9814b00060e1435d86230c561b1c2c285870d661ce43ed84e117ee0114214851511c5163600185831b8237d4688858d1b0922666e08d3705ea3612179c61b0fa6188c17983d911321a5c4ae892712ba1f4c35d86b311321cc40a5861b05e618ac31684d30ace05ac0b8893504da26bc110801c92bb22643e986bb0d661cc417983d90c36188c34b862d0ada25744f742f391321aec35987310c3618b417989ef84e2282433f42f38fa6226435d86b30e620bcc1978cba85e7186c316826d24720bca44cc8990fa51e6609a813b1a551c6638a86bb0d8e1b2435987191a6e36c417787988cff18b430d826f00060e142c189ee809b013433f8d8e941b12940934a0980060e1430d8589044245f2503cd850406365a026c053009a3472502d3051a4917b659285ed2251280e03d8075089127f641389cb0b8627424f7c5b323361ad24bec6230c3625f2347c6230c361a3c34b49ed80f601e4665468fa9421a6a031c0632315109e22989ef1165105e9de9265084d0a2620b866b081e0a2434d468b8d161a3a120c2410622278a4e1c669138525c64b889ec93f346fc09549f58c9a49ec8c7869c8c530b2c31486210eda17c434a83d3280925f624c897c8d2312cc23841818d2206040bb8e58859b03c416641e1855a09ac16d907903c127c65578aa309762a9a4f6d0d50a8d25f63d6897c93cf19ac31a84030d35126e24d89e311d902a64f380a91db127a67f48fe70aae3f9208cc08d0231279e0be81771d9d247634e92770d351346268814c8e431c3c857872086bb0bac48e835c93cb082405646418df219024f1c3191f49243622883cd07a612ac357890c93bf1bac239449b8262126a4edca6d054a2b9213ec27d1f360a1473949d98c424532488c5511f8d07e62d881f88dff0fd46da44d98de61bfc26c46fb8d9612c2320c6f517a5136637d8bce89370c44476449189361242058c9110b6202c21d7c711075d0d761ae882f0c8210c4614835516010e3e1c793d689af136426b80908bd728cc516852514550e3e2f5838e93a70f1425142af81a60aba3b3c3cd1e1d1d162948745292d182625d86088c171d9c67b884b0c1651aa287c44d0a46143a4e7c5c509f9273636a8608913b193444e458f8b8a163a4e4c5810cc6228a1d9c0370765271e36886d91685270e326869a8e131b445b986d919e5096631f82a5045a09622f6cb650fad0ea633883a90bd64dea0f9c7090bda07cc99841f583ea17b49eb49bf8da21c6a4ddc6df0e5d207e37594048b1f506440f8676881b3cdc206858e936f207c341447f9fce3c4423f8fea9367138c27088308017013400549af8c46359c21449ab8d7e1cc24d1cc8d28b10e065fb8af10701168601f8b930b41260e18280cf1cd124be10880d3125d24461e893190c2d17ce01f803d1c01028e05185f291e3244411c88f08147028c4c145f381463dc22f8c5f30be202420d9c1b3221d265e7a38feb1c6e3f2c7649001203a0bf401e80d90272014c1dd8213226d264e23783d32365261e1eb86168e530af49d047258e521c9436649839ef215447b7497992ce098c01793b28d233cd40c68e688d1b1a343484873933a390a05fc0bf28e2464443990be817f02fc0b5459d847a2fa2092c2bd06e102fe2ce898302e225e486585cb2606054c05f8085024a11924c1c1710b3a02f486585cb09ce3ce44bc846491df4cec447459d930625e4477888f2032) (ReplayFast.packedGroup 6 0x3a5c2408e8f1cda081c0988061018243ac7348569122610cc483404380b2015c728805b1d0a121474b84811d1e11e473680770ace35ac38a80430f8644f40f2c5d71c89070e3cf8120802711e42408e8f0e5a35aa007c201001e081473d800d07b603d401d86ce801f0eec1038061038639a409a803d0ef61eac3c390eb0f2e4e6c3c080131cd6003c17282230166092414681e51d06073e2c582a8826f081c18988ec82230f1409f877c801b073c7aa800d0222073c7aa800d1e0604dc0cb8fca826f073c7aa800d1e060b6c7e1813707663f241f38e7300aa03940af840f1c463f1423083b907ee3adc0968437250e193c2ab8fc104023f1c0a4933e87cf073c7aa800d03263c0a09bc1cf026e3d5216dc1cf1eaa0ecc09b82da8767073c34442db839e3d5439a8fc9083239cc75b81cf1eaa0034781812d0e72101c7e241f987a207e42d883b2838f04f4a1d4137801a3c0c07d8eb6801b050438b8eb7001a04dc0e3400d801a071e7de8f3b1f7e05046d18123020e0d0c16d83410c5d042692185c30745003675b8f3b01fa04247e2831d001a0ed41ec83db1f8e45d4921847923e5003679d86df0f221f640848fc501e6050402b8091001a3f040e3932708f212742cf8fc2838f00347e0814100ae04247e280f301223cec18e8eb701fa3f1c1e091f308f2490c8ba82230c2e3e047cd81c726be09e2006c7210282015c0848fc501e60244100831d1d6e0f9c7df8f0f001a048c8ba80350be20e5a255c4ab0dd61ea2390c14100ae04247e280f301224c9c24f8da3277611aa36fd2471d6d04261b68fbf1dde3cec0a083e71b46048c8f9810702120d0c16d856f0e420d0424f82eb12223f2a16dc141024600cc8f9833d1d6e1bbc16d8f8105ea2c241b2886916550b6e37782210e561b7c19c42ad84d60ab416d88f08f332cec29a8b528f2b11444c9476f8f460c843fc476b842a02b21f3c1a907cd10de1fb84370fca044a39cd24926cd1cd60af8e2287cf3d540e7c3e7039e0664148d0d906e9073e08281771e750196032829100ca073a399c8fd1d891c961708153233d1c7e32f85c5136e506238cca7925d61cd2376c3dd28de0242366ce6d06263942364c68f23e91b1e26f84db0ed91b060038a308d77161482846a990d214f435446b39f3e2efa354c00109d91a8628d8649887e14f42bc464189a60002276c51b0aed06ae27681ab0ed9121e3208487069e0d2c5274641981229bc1a48b5084af192432087b304ad1a7e02b902c8d2b06a441346938b0a04a2347c86900011a363498c3f29560eb67cf83ac8c2b141c30a43ad987a1a3c59686d9186625bc5c5868d0d2630fc8338c3b06ae2f848798243219e172c8c98c3113ae054c0ab86b70d7e141c61c8039003e217c404941d26524f0461b85bf186a0eb47a9469386ca2e2a347cb8b0d1a47541ab8be08d1b2e2c1b08ac88d171c2c37084510add05ce40387770fe64ba42b0817321d119fe19789488ce70da436742f98db236641a782f88c8319248b546358da24b5a144c2890b29117e22f85330a6a31c2231c82d08c518b632685f10d29107e1b3841e8c570d7c66d461f8762245c1bf84210c3e02140534623a19e172c8c9815302ae1c7c34f46218b7e484c62e44e7823e1f121a3d06f068d0a262738464808f19e4023400380060a2230dc0030d15180600189708bd7000c4f3449180061242206c0030819175600187248b83000c34645b38006219a2d0c0031039076600181d88143000c050457b800615ea132c00304c90d0600183408b1b000ca424589800621f22c3c0032199101600184048b0b000c948446b800611aa053c003014d123e001848e8b07000c31a456f80061b322aad41506ca2f6a222c32b065a1112280c32b065a239a1d1c379074510a635094208847000c33586210c660a24211427384e610a222fccb10a623242022c651047a0112214cc970a6232da20fc36515490f0e1ac8bea85c71b44a10885f10122184405863b0ec216ac2418f771eae0144102843505c50d761f0863b0e7a508445b86a910c10c96299804c85e724643c942ef9e5a3cbc1fa8e0e85c704fc4e942dd9c0a3b741fa8eda852f3b441fa8e02837b04f40998ee6836306c40de428f90e638f2139c533287109be3b1860084bb084c47b41f5934610820f5d42908bd078e1ec890c838702bc4c140438262010a0d9c6f30c81045637085d4821f19cc0fa40ed84ba06ca026c509212a437c35083e10d4e452427740458e9622fa021c2070649006e3708900802b0eec46640038fbe000c00a87d30ade011403d89ed00b60164311861b00363c3c34b8369197e161a00ac0150005006e5298002802b015c02a8d711a9605ec69040038036000c00a804306d207aa021c6c1003718b430d801504e2006c0f186230c361a5c2d9401b8d9218b430d801504e216242c18aeb061601142c285fd0006006c28d86bb0d8e1acc34781610a02070a00ac1650007013400d810f01da07ac0768003008635c469b8df51a22045409a83c30852349ca1182e5049200546748a851b2d07ae65f842881db0114311862b0d26107ca32404d821e058c02681eb01da1f4c91c8e63005a0b2437693cf051d07ae36085830b12489c2d9404d821e0b1428d86b30d8e006c4cf804c821f006c28d86230d8e186c359810f03d6)) (q (ReplayFast.packedGroup 6 0x12ec080410b8a0e1d34085848509024054098c54300e5042e02d8ffd0a9612ec80081018a8646644de408980b6015c4a7402993c210dc4e281c51432141c02c80891f6637bc011842b00ee04c44d484a708a2040450a8029021612dc1de91b7126e23fc18294168053129c02d8027004a00a402a805700f201ec29083af0c0a2094335939f2286213a098c023086e27140e28a1901122784283805b1ffe015c791842b0a461204085c4971319040602d80590b761e344ff4089838a286421b8023131a02244f986d70201022609888ff0186071450c8437138a02243688a150e76119c0854089931a191c05289e10a0e008c21590fb03ba022443089ff0b7e17bc3f18a1527121bd490c86348263008c03a807b0892071450c86d9026210dc4e289e1070e0226011842b103e26341c2808921f50e1e0e28a190db204c44f085bf0bde28544c690fb10be2024994893683bb016c02c80c3026f177c2dc4131886e0714011898d020328644f089c50a0e27cc2728859218e217c40488610fc615fc43d8055001e10ac02d805900ae01e403d83e1271230448c18387019e26a425390bb142a27fc30186f50b861c743e281011f6e04c409b41c5886e27144f084610a3e00a403c94710dd2464445481dd11fe27cc0e28f9288c314144c64437818610dca208a18886f26344f0850b0a2a108e02a80570d89030e501802380aa015c36780230056030c02a805702c21252015c05500ae06a436740238056008a08ec05b00b2015c8018fb109021f12011c11d00460d844914023823a32b403c807b233218141b08cad00b2015449580231235047608e8423119e1e3c33a85430a8a14f43b488c1117a231438388b900fa234a211c627107e161a08eccad00b6016402a805700f201ec08e84370e2a181421188cb001e064c3e2442380f232b403d84370e2a181408e8422886f047421b919911a510de1ad919912bd108e211835b12b1108e1ad8cad00b2015445a879300471714011411d80b6015408e402b886e118423588130846150c013802502ba015401544238cd2204c3a3805b0846210a235c05b00aa015ca2c83e50c4e11ac4e285090d9e12540b086c488d70d9c1b288b088c3016c02a9459120e189c1b088b8886f510402a800f00b6016402b94590c4e235c14281931df9108628d9492882f13944d843e7904e25dc85b89ac8787016402a940a877b016c02b86bf0df50ece1f08684874714e44d443a180b601644ff867123f90e2e02d805713fe26a4228893e86f342ec2a3432989961a7a182c5d516b10b6e0ad944c828b499c8d784ab08dd01969f58fea803b484c1ee90bb043a1c44338915f08a250cc0a28091003a108406484f8803b1144a1981452426133c388867122be0f7485d821d0122110c00e92110ba61bac032420595762adc55c820515690aae8c1874107c208b484742a98976148c8c185051006431c3f7880d293248ca146c17310c5098e38282098a0e143a102c523216d080e513834d1631079658b81e506ae2ca20f2c1e5153643bc8dd8b7283cb0d8458b41df8a4a201443782ab09dd073e09d80dd0d59072e28a846e838709bc23141af8786318a032c6bb093e4702021c4cf0001004e357846c801f3a040078e690026057c015c0570929004e6fe800f1cd2010c73d80591cda015c7288e45039639ac009802b102e070c0d7402b805601ec0328396838703640e140659c8a015c72882e50bae1e5c02c8e6d039639ac0218e7b025a003c734805b1d0a01842cc8e9904120ef446481c28027015c72880591cda37f40e5800f1cd2010c73d806505ca004c12981c386d20032032c0571ca2016473681cb1cd6070c40b401380b63a1474183b700ae39440968dfd0086175c3c887970f361f643c587d50fd201940098e8f0902105c26283a328ba0aa2009c05b1d0a0de41db80571ca2010c73d80591cda01dc2b8839f0742004c74c41cb84aa224a0e1ce8300ae394409680fb00b63a14097c58b0183255c089400f80b63a1402c8e6d005201e40cc80c1025e39ac0ee88170492162c0e18dfd060a39140b881af1d060de40e58209040a0e2c74c800d07ea3a24007839b0ada3a3a0e5c05b1d0a3a0c1db8057250239420d7c0591cda166474c8209035d070e060812f1cd6205c03c802903ba01647368263001a081406e8e4500ae394402d8e85035e19b474141af80b63a1402b8e510b32176474c412f80b239b402b8e51025e37f412a88931c8904be72280591cda015c728807700ea01e403d81ae8183016473680571ca201dc03a807900f63914060830501ba00340978e6b035f224c1248328825f00944b340c185ca015c7288e450bae1e5c3ea878b227a00fc0978199008639ec02d8e8500b239b4015806113ca3a640608e6b05fe06bc3bd92571d06073c02c8e6d040a00340218e7b00b63a14014807903be489c1248dfd00ca003c9d8872d1d1d06be02d8e8500ee01e469183b707720eec7418e891d1e1664929846a81830b9402b8e511c8a175c3cb87a7007e04bc02d8e8500b239b403b807900c2080c0d78b5d039603048758dfd0b163a241db93991d05010e02c80571ca21b3402181e5038639120f2c1e51c89010e722804303cb0bc4740404380ae3944021828d0f2e0792146c05b1d0a3a241dc805900ae1b3443a8e51090a) (q (ReplayFast.packedGroup 6 0x3c1df41bd801e15ca0cac00f113d063e0078de6818b003c062417b801e0b3a0aec00f08b105660078846826f003c4424131801e08fa08ec00f10fd046e00785888217003c1f44101801e4e52048c00f082101ee007885280f3003c0ac4077801e20f203ac00f107501ce007902280b7003c4194059801e20c202bc00f057d015600787fe8097003c3f84039801e1db2015c00f096500a60078038804f003c0484025801e0bda011c54925d213cc1f083ac801f00ac007835f00520094481800f00b2009c011904b121e24cc96f86d923be237a012c025121500a61b2800e804f0f9428a93450046003c825842306be00a2011c025001e008c013804b230e1454229840309fe056c1af89428097003c012802713421bcc08e89a50da226543b18023085626442928507235a40dc2b1814f0332151c0854027823a003c01389dd104e012c4d680730bf5012e0078763004a461c28a85d102b60d7c4a64027804e012c28a80548097009c08e8a0f001e14a437e802500f226f408d86d70db227ac0f28007048a012c4c284b502010156012800f0ec6461c2e8815b06be257a013c02500ee008c6b5807500f612ec013851500aa11240078763004a461c28a85d10a2e00a41af800e80ab015402b8e8b03263c6a013c4bb001e14a437e80230856009c2af80c3101e1844332865d215620a446083c31371009e011850300e64dd450140258262009c08e805b00ae0094007931f0d7e0a0c2e5836711ad04c602b802500aa06a42324027804a0ca40129187004e016600783651225009e007852d0e9a016c02b8025095a12dc011842b00b242ec039855f209e003c011842b02b900960078763004610ac02c8521004a06640d4811d004e04c425b853f06f201cc09b8563101a40a40aed0ed136a125c4bf41318a7e01640078763004a06a402d805708d20ef40988027023a06642908023085601cc09b8563101a40a40f44137935a25dc3b889d0804f00940d4811d004d04c68f38378804f003c1b28932804b14e4098814f0a42003c0118059004e009402a8a030a7e42ec08e815d00e623e4253813713ba2704507898912a60eca09bc137137a20044fb41378de61b4481b8367118104c602a805701cd047601186e70eb6280a085c05500ae063a061d05d0ec900a6039815b12c624ec285894c801f00a4a55800e81133e9c1898fd280f326f422689a08097016c02c8136801f012c014802300aa015c00780790112159c78f817b1ee10226025807900aa015c232407980aa003c014802300ae15ac2b88f1f032a4052025c029004610fc014851b096e015c0d48079037a012a03cc57700aa003c02d805701a2435c1d1404b941600a400388ff0a9206a40448a15018612dc43d807700b6012c02b80790216435c899832106723f52085ca0b005215240d48089142a030c25b887b009601e403d838b094616942e2927d0c0a3dea061c055001e016c02b83bb124a3c52044c0290a3612dc08e8a0b000e06a42bb852111fe1b6425380c3135224dc4e28089021504767cf8a18821711343a0898d2102200c76b83a081874114014408985ae0b444b591df11fd00a6014810b195a030c011805b00aa164c43480890a0610ac03b807900f651046ea84e90c0609b409889d113fa0472098c07b195a01e4301826d00ee13a402d8059026226d44de84bb1f6104c603d8cad00f2180c1368055001e016c02c80570a46040409887c503ba12ec4c281c513d509b66568055001e016c02c8057134a26544cd899913221a343e28527038b061c8d2413180ee01d403c807b026207142af880f21561dd41369183082e2702136c98909ca25ea0e2c9dd135a25dc17489ca826326944ca8991092e1a32085c023018621a40448077021635ac233873a8217030c044805b00aa164c011864d288232b443485030e8e003c21581c5026220942df800d04da14842f581010456042c4d2899513221a344d084970c8e33b455f86d1097e4734260884b10c21c743f189c90422002c608410b8e02042c1f389dc8217042c4e089bd12e6191c25d86348217015400780570552261425d810b1e3d0aa602a800f00b2015c8c18805218e1f8c40685630abe066409e81dd09720c8c60883ff0c0e094c157426d80460224061805b00aa164c3269441026232b40e28825001a1bac43486750e8e41049cf86bd070e09b42d9825111122254448888d055222821c3d35708e504c60e2805b00aa164c43481310a42204a0e2c707223904c62818cad00aa003c215805b00b2015c08087c51f62077409881c483bb27744d284bb141d0716346811f120d04c60988995132205ec67690c48263047c48790b7125504064da897f13f6266c85b89f68113008c03a807b0892016c02a859310d20224011842b26ea01540078057131227744d289c100e6460c2918f23218e05ec87b408990d20404011805b00aa164c4d6913100b619d44ca8cad13a201dc02c80890f1a35ac3918768820321a4080868d0a16108a080c02300b60154080859300ae3c8c02d8fff090a10ac240855f101e1dd427290ab08f201dc0448d6b008632b402a800f00ea016403c807b0262042c4da89b10bde1e32085c55f101e42ac08541319372042e0c392e882031d3423c802300ee04046b5813104690406283805b00ae042c78a8f1f08fa) (ReplayFast.packedGroup 6 0x8540388fbf1fda05ec03b8fe484470d0437786b70d5e4bc410d90d9141a0c140199354827704ec74081cf031a3d020f6c3691f7d073e777800a8277002c8f9800b1dde3d040728dc306821adc0a08499094a3f9c7f1836900a600341a1813b02ca3b042f98e290272025c20788691fca05ec0c78fed0d3a0ac434082770e7d04ee00584991fce12947f183bb08f23bbc7a0813b26263b020bdc96d1fc104ee20789e88017002c79c8f6102760e248b88f4102ea113a09dc00b259e05ec7f1841902f63f8c0e78fe7012a3d8422e80610275073e0bd8fe326563d047b08175033f1064740417b87123f9c1dd8f6100a6002c22e92cf02773b0400b8fe680e33f4c106817a802f3d8401f813d22663f4c7b0813d033e1dbc038400b9ec2117423c8499094a3f9c7f1813d00a60eec760803f002e04ec714800b24fa128a0bdc2651f1d002e7f383bb00a63d8409e854922e205ec8b8840f001505ee7e98ec1007e3f9c1cd8fed27f2085490e413b89323f9c2528fe31ec2117409d91710ab2103c7f48e8102c605d47a0413b9fce0eec7b0813d08f244d200bcec109323f9c2528fe307763d8409e84790276130c89f87f5002e4d7209dcdc306821bbc4d381431d8212647f384a51fc60eec0298f6108ba45c42ac80ef1fd205ec0b18fed1e8203f409d800d042651e209dc14301de05ec7f68ec112f207b47c7410580ee3fb204ac3c500cb101c7f2400b9d023d847e9800d02ea07c40328f41012a3e9c13f8105262e3f9c74082111ec204ec4c78fe30776002a04ac105262e3f9c7b0800d012a02bc01e821101ba1c5c4c78fe30d56073c3c4854922e202cc1248279062e503c77841019fa61e9c714803d01e6003406c82110ed643ac7f683b707763f847f381490202261c1118fa71f1e09e48b2922884cf48e46e1825f84be099c2024469881e3faa132cfd31b86081c10882151f4e3efc1328fec88cf014c03084191fc5118606d80cf08b1117606f80d108b33f94227c40f1d0111167f4843782c23d02219c44f248d08fe0a5823f09d110a633d8316839f014c1dd81ce828b11440a244238a3605c2200c0ef004d06de1bd840924b24d4c0db84010b0503d61e980f50075105e430886f0852437a208c65b2571103606f800481ff03fc07e84f4880714c427b43e98a661e621f3c5330a5a32621dec24702ae0d12102c505004504de25d91cd0a1604da0f5d0671f3e506c1de84790e8e08145c28c2b180e047c2848531246e201c4318c5f03d63ce49ed84e51e4e3c8c1d88c1902c2193400186ce83d7301c1de8479170a48dc41390c7101a201c43185310a12047c0f593db09ca05dc1d88c190ac60af421589c283d74f6c76a86d903d60792102c20507ce0ef436893f087cf0ef437b8c090da2317c60084bb0a164734295885f10c620243bb91ce877b1dfc1de83bf9f3e2ff21dec3bd077e1dfc5fd43bf8da21dfc710912117ea1bc4290850b239a217c42c88631012431c3bb83bf0a1614840bb80230a862fca1dfc941127a09dc2b08563098212fc218843317022fe415e800c877b11746a18bf30a12146c1748f23035205f47ba43b18db21b440f2837f800e0912174d1c10252049c922847108de00d404691b0840b317c6a18c091856304c3bf8bfd0976460c40187ef0c862e1a09bd44b10c5027604e8ab90ffa350c563409d85e60ba404e84eb1f3e0814562409d86fe001c56081a90a3605c4891809d076219ac0d48171026e21dc9c8869a87630dfc0038ac10352146c328802086ff0dfc29b8ab90a7a2b1c1798ab705d22ad47cf949115890dfe1798ab706fe41142988ab886ff2a4c7cf8ac506fe411455c437f8e7a0ba436a82f3156e113455a850920fa17ec4018ac7095e2a7c8f0879285e70bcc7cf8ac4864f19bc3a387110a8a0ec400e837f062e187a179c3bf15760ef4560863b05d21b4422883e71572141c3a7886110be216487f88092052347c563854505e613e419342f38e1e151427c82f287cf2ad41df8abb05d20ef4560850b0862120c3f643bf877e0ef45609045157214cc0268ab48787146c2ba43bd877a2aec29c83bd157606a487243bd877a0efe4348ac6877b0ef455c8525077e2af41e1909515690efe1df8a9305d20ef455c852508f24abc42f8859101240a48768f090b7e4ca454f43bf85d20ef455c85070a4a1b441df8abd026228748ff885920520f0e9f78cee877f149417486f30da211e4957885f10b2202481490ed0f263c2485d85bf0e3a0c743ab43bd85d20ef44358775239a2ad21ded2bd0f2614b487641ab865e0dd481386bf03550ba6561882310d22ad438382e9158200046068ab920f62aec55b863d0a0a460c403886320961b8c5628a930db21d3a174cab7156a41ec55d8c0d1572056455e852320960ba456241ed841e07b21d9d2e107b6458a1d7c6d9110d0eb62df8954803b0ec400e43a3859605721d0c5070da2182a007c00f0dd906ae00781aa871f003c363438b801e225a1c3c00f0c590de6007844486ab003c2804331801e188a194c00f1135011600780448647003c1aa4313801e18a217bc00f12290b5e0078690859f003c1c742bf801e135a157c00f13650aa6007840c8507003c2f8426d801e229211fc00f066107a600786dc817f003c05f40a1801e02820eec00f0af500460078010838b))))) (q (q (q (ReplayFast.packedGroup 6 0xaf418881a900d21dfc8338e210d7e3dac0f2835716462c9c58f800122f501a60328049000a0bc415e8939000e01a2037ceef23e6262c867877f00d30d941ab8b2a80cb012403282f100090196187831106d2018482691930eaa08641b08a9d24423bbc77e406186ae0d8404e404980920da41878ebc80933abc00b80491dde3a8419e9489068a47cc1b0818d05e60a2c722405da5520ad497340499d3e0da4389403d86ce0d845ee40398dd60e549a793ac80130d0c1708c8e800b00147888039002e3d8422e8008802f005c7f380051e2200f423f84811fc6067c00b8fe7000a3c4401e84811fc611fc0248038807b00e40028f11007a3a04067818700ee38a201ec03900d2005c7f380051e223b0407d803d02be05847148fe901b63f9489f840f0a963faa01ec03900d2005c7f38ec1000a3c447a0818b1fd600f40b2840f13d24c4a01ec0391c52036c0304039802e00e402e89e922e200f474080051e22061c21b405d807a001400b8fe71e2201bc7f184811d8201c40f880f301f604b4027878100ca01747f0406f807a00140374071807a005c7f3800507763f8c037c40727cd00f600b8fe7007200f47f5855101123f92032c3d300dd00f600b8fe7012a00e400b84191fc6103c7f2917113d2058407280171fce001478884811d8204b401f804f1e820594714803d015a023c1eb80651fda032c01780710ee61f640fb80cd074901c60488070815b00f476080051e22193c037c20100e2051c013406584ee00147888ec101f604b401f804f07ae3fb41588fbf06d20a2c038849a807b00147888ec1025a3f841fa8432807300e400b8fe7000a3c4476080fb025a370c89f8113078a0f041e483bb0f223f947f08fed1fc61e7409081b706323e9a01cc0171fce00147888ec101f6013c23f84811fc600e49928064807300147888ec101f604b4089879b0fd2005c7f384811fc611fc23c8dc300de132438a80391ec200f47e993f90422081c7df8fa7082607e405882870c3500f6100803d1fda024610981ec807b051c0028f111d8203ec09682f707a23f9420c80911d0238a40c38739088900e60cc80171fce001478884811fc600f423f4017807206a4005c0ad1fd6001478880d1015a3fac0028f110016035c0568feb002e3f940028f111d8203ec09690a702be4484714816102263fa43cd83f70a9a1f3c7cf850d230e14cc6a740d7815a00149f340d5a606059a056c0051e22157401c815f1c5205847f480051e223b0407d812d02261e5c3ea80171fca036c0a4804f0e723a0407284191fc60ee415387811fc208041ea802680730014788817d1ec1005e00b80d51e81005e056815f0072005a044c0051e22103c0cb8fea807338a41ec80f30292009c1008479000a3c4476080fb025a3c3c33d81130f221e5c3ce87b7024200e400680d9056609441108217011102b67b080051e2207c40bf8468802f0f640028f111d8203ec096803f009e035c00b814924c603cc0af8161004e38a406f80250402044c2308fe30f2e02b4082810081bf0f640a4926301e6009c37081c9070210240f982cf021e16da06bcfeb000a3c440058feb07b2498c8c38235111d03560028f110316061c2278fea81a3062c7a04095878a018203bc15f1e8100f620c81f0802f103c00281f0801705fc7b0400982fe3faa002c00b1fd600f47b081791e823ce40048fe1012a3f940058feb007a3d840688fe70aa604f406f84791b6a0fcc7f4800502c605e47a0400580163fac01e8f6101a23f9c2a9813d08f200247f080051fc638a406b86ff00ee3f92004c0051fc612a401e8f6101a23f9c09e800b1fd6154c23c8dc30f521bac2c280951fca0f1426187f7227a0f1401e8f6101be002c7f585531d824efc00490d9002d02560028fe300ef00f47b0800b1fd6102c0c18e80800b00f47b080d11fce002c7f58553012a0e640028231104d001606a8fe508f203447f383bb007a3d8409e800b1fd6154c26187f50fb20e7c1bb859f1fc20e943fd80eb00ee0012075c2010b9a01c407a8fed001a495c1058f8e81ab11e40688fe7077600f47b0813d00163fac2a984c30fea1f641d285a50b3e3f843fd87e7073241fc6e180df081a10e410085c90cf63fb4345903881a300f47b0800b1fd605e49888f40819b169c7d34095807a002c872407781ba035c0688fbf1c52099c740405d82261e443ec859e807b3bbc7a0800b03223faa005c389007a002c2308e28801700f402e800b1fc5017620c8e8100930354032400b812a3f84005813b1fa6073c01e81651e823b0407e8fe71fd201747df813f028203044ba858b1fca087c03b8f8f27f2012204ac00b02763f4c0e7803d02ca3d0476080fd1fce01747df93a70f361fa406681411b8602547f289e901aa4e8c7408fed07ae05ba04ac56b0b82247a02ecec100ba01a449780e108b101862078fe4807b3f9c01e8e29039e3d0476080fd02763f4c09f80611fc6014c1dd8781042208340388fbf1f1e3f84097821e80c3073c7a080fd001603ac09d8fd3027e050420c809500c21e0410082150eb23fb201ec13b1fa63f9c09f81cf1e82002c0a0803d1fc602549b680f91d82101c7f2843307ea3f8423380710f0100f609d8fd31fce04fc1dd803d00a605ec8758797039e3d049238ec082f7073c7a0809702763f4c00581410422) (ReplayFast.packedGroup 6 0x6dc51d850706be17ec65e8a35148a1b5c36c866b0d6a289c082889c836f292428a83e52686056c1af8a34836b3e7c5248a47292e21ac3ba81b50a1628da0accf9f148e28e40ac8a431a8628ec0d59199148906d67cf8a4702df007c0b741ab8a0e14ac36886f709760a34a10415982b2350c51d41599472148c51b8f9f148e42dc85a8a450dae056435a419f90822fc2027c053009e12320cbc52b0a4e31ca0c8c66922c602241d9817912920b1c0904179834251bc0bc418d845a1ec4463825883171bd42e28410830f14d4299808e830b0d3c00240df89da005c06f411d805604720c1c4d5032e0614773417f80b24e820bdd1d9014a11ba0bcc3db01e6009a0b7c007144d05360f5809c828f431c22684030c261e0a0a2c65f24f105060a282e88137026c12f8e62803300643b9413f86ca0d7c5bb413b991e0a42097c625053104b60968141179104b609d8bc5027e2f2c097812c827f04fc0a3412d825a2ee209fc141179204fc0a6812d1795053609d8bc51baa2f1c0a6814117922e4440990b70a862eb20aec34d00090536295813e828304eca208bc4827f2ee409d8bc5027e49a45e4413f82762f140978bcb027e37545e3413f8da22e449f89045175904ee09d8bcb0d1e04fc5dc813b179619ec8838bc302822f1c2fe85c5202e12ec0a3c869173d050609d9199179504fe09d8bcb027b06a4354413b82760d7c5bf413ba18604ec5e4412f825e144c5e3412f825e2eb4299926917921b445c8948f212a2e7c8768aad178504be0978517179104ee0978bad0a6601345c8412f825a41145dc412d86be2dfc096838b175904b61af8b7f0a4a141c5c88abf212a1d943328aa923aa2c4c3a891f0825304a407689d91e6d03b616c86ef1ed60c2c81d832d062603b2094c443087a4134090c32d0656009a083c43f0a8d04160828333209904161978107020a057439b410781e606aa082c3d905b23dac0a5830b0442110c013410182ba1a7207dc143044503e6951918c81eb47bc2fb853b037903c61499301052903ae11c82710c3a0ab206fc0d1047a057c1a240d381a62d4a06bcb51176a0c7c65940d3976e0c7c65a40d180de033e11e92c504d606d481d40cd9c7a267471d817f051d032e6a7913b268231a2047cc77111e148400280cb035209cc28d84890aee110406680d117e60d2c047835526b2520406740d1a3f61c94067d3cf05110336447852103521224220851b1055032e991888e818b1bdc25d8172816f08bc1a6852702a21f2c30a833f100e1a94431865281631f2c42c90c70c2902b638389ba80270f4c00940a78696001204ac66b014d015e1ab8b8e80370b2c164805700360e8c032873680931adc4d540358bda1f5a00dc08d0092005c16582c900ae019400d8737029a17bc1cb80350251023e3b183e880e31bac0384039811e00e2048c6d505a9022633492e081030074963406f86da005c1b7406981a60202032c4e109c6009a02bc2cb004a17e4270936f0dc2015c19b82c908e602dc02fc2c5002e07d439493de80af0b2c21e802480930b2c57c80250bf201fa016c09500dd005e1b480650092015c00b802d03522efc5da80b10121015e03480c52055005e03480650342022402b8017005a06a405680c50122141c815805e812303141b4806513164d640d0808900d240ac04840c586d201944c580690e8e05847b584950d7e0762056cb7d069a28f2048c6c51e46439c056406580ae01a400b802d03520da404880cb012a464c91094a72766057c0b080c50a0e019204ac74d012a0d3c1a58a34819728f41a78b10818b2c3c1a78a3a8123015c0348017005a06a41b480912326488488294a72766057c0b08bbf176a0194058c505172d024602b8017005a3e7c037ca47170e0d2458c405780d2005c01681a906d20ad4162947b0256024402b80b100de0d2c1ad8a9080df0a7c5be8b09013a197c0628b850dc201ba062c6d9220e1e4c31d873d0dea17147bb909d257220dc28382e708f62dec2a08b78812300b4162809081632e1c1ad8ab080d33e7c03440ad83123d12032c0651c6a3e4c12a8a2680d301a4056805790ba40d435b86cb034205844688056815b01a405680cb002e00b40d4836901620312065c3692099031601681a916222c6c2968755057a433c879812b029e2c3c28386e481630d3c51e8a4906ce286c86790f302c228ec2838064815b01a40168bdf03420d9c55885cb219e016435b86cb02c22342034c02d00d2070c15e8091800e04aa034c02d002e0c5404882b500d102561018b08812309bc18a40898dde0da48c991d508ee3cdc16c88bb06120b34189910e80e30e54141940480d30d7c4798a35069e2c22032cec705e23f6a024c4930eba483418140099dde0022016c0f106d201940248069000a01c47778c8f005a041c06583431f4a3cfc73d833d050a0272038c36900ca0124034807080ef2a74583834f144901be383806f0be901c64f18f0a80d308648349193220e0a042314049800a0af41b480491ed6413435f8e2100bb001c49c4049856a0194024836900d20bd47c3805d27663e940198319191e3c2a037c0c50e6101a61b4806f1e160c647d2828b032639ea032c04906d20c4403282b5000a0bc40378069209a464c86791bb2766057c46e8eed04aa3832034c36900ca012400282f100de)) (q (ReplayFast.packedGroup 6 0x1c3c35f818503562a8c5d1865f054a17141a1909d02b6141c5cd41ab8206041c0c2870f0d7e40ec1a1822b029e056c0d5836115b506ae368870f0cb6163c56a81958a0e0d7434641858d7e172a083c6bf0b961afc42e870f020e05641b08a1e820f04a4081870f020d04ee1b08adc820f041c1b081851619041e0c28a9682071c3c35f82990b960d8414a40f5817a2fa2056c5250a0e1462021c043027e2fc2021c04329562f92021c1ed00862fb4434868d1a862f8c05681ab17d502b60218bed10d21a340f68d4317c60e842df85070da202245bb8a4b128e43048ff4043808637545f5404380862f946068be30d9207b42838b1d0db2007c434868d16ee1fac131404383da30345f18641020647d4226868d020e010c056804302762f9428d80f48277041c2f087930b7e2c74353813b10c2007c283940117c504ee32d90ff0b520e642a28230820f010c37087070e8e112c083807f11d611ca083c0430dc21c1c225868d089a2f8c39787070e8e1b8447585152341040e5bb810317e2419c030410389ba1b8433d81030d1a114457c870b035a0e9ca2141038dfa41145f1941310da2ddc26e873d000e146c0d48b1d0afa13b436c864523c2101c5f385ff0f25034631e85cf258218d49e48850812330b46148091171101ce0d4851b0afa15dc22381070622220a007c0d103420694007807281a3080c0d480d101a6012489d8fda81a306845ac4073834205ec0d2946f00e50126101800501a20124538834d069e302c8ee8b528093034402482030a06040c9e590cf25161c945a98c4b0db206541ba813b01ce4c0c9be81e0832b080c32385030e9e21844058ae9053e0b14658865f28ae146c64f4103800a080c605834b16a6040c0038cb0820700141018c0b06962d4c32882c50cfe25246258cb5063a0cb432386d1176e01b43a786f9026206fc17f885f194a51742c883ad1955034600282030a06058c28d80d11962040c538859d17d220e41628c0b20de06fc1a585bf16a60fac0ed8ca48207080c1a6834f181604a45a940d182c6080c00280490a06327c08188611016001c5a98c4b06960d3c6058a7123f62ba432f9457053e0342024c017000a012465881650406001c5a9834b069e302c0688a708207080c00f800716a5012600b8203001a00140d081a5035205940cc8503009232d4081842b032a07dc652864d0506451a0fbcc9f040613941f588630b7e170c3bb8cab0ac6484c4474195837e093c41c8a7082070034002820313b21a74a0185bf050629c44c08ca48093001400b81a1034a05940b08195020241bc08194030f4a29c4012834d0092302a081c1950342069403a936f07a6040a0dac5271991067e6268c450a0e07da07fc1cd00dd012600b819500920d1a05bc507016d01b6036826b259a0b04a1383db080102960d494b28123001c59582170c7619ec36c80910a06029428d851528422fc460a8c0b10c2217c0cf83e10fc620241fd89cd27820e1425b89df1835024610b86d901222fc40da885f01fd06d618f82e505a206d410b86d90f76202417d9329278206fc2df829d183503fe07f82168123085c36c8091096e2734425877517e203fe87d93db182a4114605409197e2085c36c80ff19361efc04840ff8df20c7c10b86d905ea10bc60d86eb116611c48d78c0b08962ffc03e88b722ee3052048c46f070a085c31d86f90db225a464d809110c2217c42c841b041e1f8c40490c70b9e273460d86eb1166302c1f08509271203fc21a9324862311440b5926708de1e541bd91790961052e1ee814b004d00ce0f58bea805f00bc01981b081af3e7c06b40779f3e01da016cf9f00590c3e7cf848686133e7c38443039f3e155217ccf9f11e500d67cf803485e73e7c4a840cb9f3e032a126cf9f049909a67cf826885cf3e7c40a42d59f3e51a2167cf9f288d0b367cf906a858f3e7c67142b39f3e337a158cf9f12610ab67cf892c854f3e7c5da42999f3e2e9a14acf9f15bd0a467cf8a8a851f3e7c632428d9f3e324a145cf9f18550a267cf8c9c850f3e7c65942859f3e3022140cf9f18e909fe7cf8ca884f33e7c5ad42739f3e333a137cf9f1561099e7cf8bde84cb3e7c63e425f9f3e2f6a12acf9f160509467cf8cf2846b3e7c628422f9f3e2bb2111cf9f160d087e7cf8c8884333e7c64b42179f3e30ba10acf9f19d508467cf8c68841b3e7c67842079f3e309a101cf9f196d07e67cf8b5083ef3e7c63041f59f3e31220f9cf9f172d07c67cf8b3683db3e7c5f741d99f3e316a0e7cf9f14cd07267cf8ca2837b3e7c64141b785c200a20dacf9f185e295c17c8b2a82df1ebc1944159820a28f40ac9045147505667cf8159148e142451b4159836a05bc0ac81b7149106d67cf8105147a28dc0da8a4302b229245238511064a28ea0dbc1b7147105be43587751f3e291c0da816f148506de0da8c03148506d60da8a3b036e04140d48a3c836f3e7c0828a3d087e05645248a470a3615e429c8a390bf6108452241b5820a411451e4159820a28f40d481590d42290a0acc105027a28f2082c10510d20562082c1b5147614540da8a3b020a411c51c41b59f3e291c2838a49036a216427286b50a4a041451c8a37009a425452190ed27de29020dacf9f148e0d7c51a85250a0e431c8518367029e433c50d41059f3e292452381b51486) (q (ReplayFast.packedGroup 6 0xd616482cb006a00ec0374035806a0af400b811702cd00d600b82cb05921ca401a867306dd00d601a808d0e2d00d601d836e80430b2c037812100420c8c1e98138804301bc19682cb00420b24445814b00bd008600b82bd01c60b14165806f02420084281832d00e20c74076801b253a04e41c2818f079604242dc91710146148409285b5006a1d4c0d988f50da20d343a788230f2621643318d6320521d9460d4125802e0b14165806f02424a74196807101da35cc35f81248273252c6b9817a821301bc08482bd01da04e435f8d73105d04e6037801701da0cb4165812100e20b14092c30b24764eac1a88166823b171c941868c8213005c1c78379296501b60368108819b1b0c72482f10199044e269853909d901b603681e4821309340f240c18272044c3c887d901820f0408440f3a59e0dca072c36506c2289206ad3a106e1030e1f680d480a3014402987930b5a25a205dc1f103f2141413c40ad89961e1204fc1fb050e1414147407787ce06d465840658a5a0bca005c00b00dd01760e78a4d069628a2016c52105b6223a005c1a900ba03cc1ec802524c621a40a4805d064603cc1ec875f05ee009c01684b7004a498c056840b04fa10ac909940900ca027c0a4805d064603cc1ec875f004e00b425b80250242498c00580ad081609f41e7813b26fa0d9403b402d80160f6409082210646168c023802c815b0bdc2dd80f30856070c004838b23ae09f403287c5013e0c645e8409f95662a9c1378aa50a5a1364330850701850196555836515f50176056806524c60f5404f805d0176005c34e81cd000e1cfc8ee82a902c23402032c33500c9027e8cc80ad0002441c02e80bb0292005c34e829b044e222c04f91f303fa04ac13e8af509ce2b6a04fc29b0002005c34e91d713f101760568017017601748838e210d7e1c1c9318227039a0f540dc811c80bb005c05680bb0d3a027c0e691d500b9027e197800b0292005c05d81250526168c0728335004e011c1ea809f0059049610d8065834a019208ec09f061502b6056811d024904ee0af93030929049643486ef03861d2c8ee8f3705b2123c24890a7273d02b608e80bb002e0694092821b066a04ec434800d0d3a054c73881c30716002401e825b06322acc5488aa5154e09bc37986d50159054e0958365160104ee10d827d23ae21a40e1411d834a04743bf8017024a088410d85a3008e0014016d43f005a0d941734125857e0c0208ec1490656047407284cd004d027e04f93d0823b0cac0a4801701760a4c0d2888b256a06e205dc229034a052a05ac2b504721954a1f827103a2075c041c51b017a02ec08e40398a2a020a014c51509f5004632a88ab0e4a146c2cd859700720e4c008802902ae05b203dc2690a12142c5a3402b8a36068c26f8423236e02ec22a8457036200aa030cd3121f500f605a80610a0601ec01e81fb0a0a0a1a01ec827295600f2030c06102760952030c061016b2b3c1b08b9480c3018400381e5003e21641c590c7007a52ac4139035029e02d406d83611765036e1f087c8816b04945574099a58a0c32030c061052202644ed80b5151a14cc0268a5a816b0a4433d94ab02b2209c28386c107620b4400f886904c6008a04cc06114460e2c1ad8a5480c3018401eca01007a2c12036c34f06920a2a030c06106b601b2030c06110d20262030c0611709026607f80990552079204cc0ff00da08b432f82a52956209c31f813b0e7a366436c834f2256218443182571b7e1ec440580410382063440d82590cee1a1c04c80db016a0f1c3c487d10b7a008c38093e9032e0d844948bb31a72141c25e817282770d8412f406d955e01b404e812581fe0954a5588270cf64fa44348ae50046141c38283b1000e508410482d103c901b61ab8aae8047008c5fd828d02ba008c5fd828d00da029c0f2402380462e948ea813a8047049414689c70046299481a90f10d1a053c639819721f642241024023824a0a340f28d9910b2431c5d2836115ba433c879814f18e6065c1468507004504960c38827295632540a9869521e631cc0c8812504890646146804d1875061e56e882729560d9c64a4153a856061a036c37f14ca0b140a9806d104e0de4318406d82a629945d2868d051a01b464086d721f6218488982b715ba0d8c0c88c9482a7256c532406d858a16bc0ed8179279a0cb40364107802e0032082d17928fe436207fd4ab01fd040e0c091f3092903fe38380ff104e041c36881030d7e0e2c2e5810502a64fc41b08ae082a70d84565410781fe1afc35985cb06c208ba082cbab0a6242d45c740ff82a6065408280ff02061c34383870f0d7e06ac25d8bcf0716172c5d989f1020e2e520d5c6bf0b961c3c8e886bf06863c7c0be81931ee2429c74741958d7e217207fc1530e1e00040958707025203fa0a9c70d0e0e1c3c35e86bf0b9640ec8c9834323a207fc319824702a600a4120818524ce05841b893a10ce5061614d81cd108a08fa083c64b0555040e35f85cb02061c3ca558b9d06c22b5a081c1030e1a1c1c38786f10d7e2174083818502b229945308a63032a172c50f41958b8a18eca0c871f03de43fc2d588510aae26fa0c2c7070e1e1afc0c28ba50b9604ea0c2c103020e1c3438786bf0da2061464385cb20760d0c56c822b029e056c32f819518dd061608186d1020e) (ReplayFast.packedGroup 6 0x217c42c87e31012431c278805b116e0ffc2e3852f0896148401682e30102331202dcb990d1a0c7c9948f570c4101560258c67071632d49ed885927e2431c01180ff18ce14242e3852f098e148406f8826809b00f431d865d009a43c481a814f06ca2e545d985330a121de2026c0550de6197401e836510ba43c481a9193077a1adc0268b8d00e60ad409680eb01a2058c25b82d6809b40d40a790f10cba00f431d85330ef201340414055807a25148788325083d00f601e825f06ca015201ec055007a50ac0ff86d50132016c02a803d0b9e16fc1b280ac813301540ff86d5007a50ac19d824901ae0c8418f81f3013216fc2e780ad802204b204cc533282a21b4404886f10161bcc31e82b1055a515438d843502221f341a9800480b702b41b282a680ab012c0ff825104221b5431e805b042a099c18f93dd03162134111829f03ce015202dc04b03fe094401e804b042218f436a942b04060b1c392823d0e96099c37c831f01324ca442588490ce22ab410c844d25aa1b6c30782b32572195483c829f24ba016a04cc04b0b7e173c00882b2807b07fc025838b007a05cc0658203042209cc1f0807d0c7a10c410c81c903b20854133932910a21f8c40583fd0bca02bc14f826b013242ea0ecc04b09fa20dc404932904cd0726025821104e6080c03e82190b7e1714909821482e707fc1c5803d0e4a08f43a5865d039208d40fa88c310da20240ef85bf0b8a05cc0fd81d883bf4ca40f941c98392077a0fdc6550dd607ea0efc3650d6507261c5803d10ba40d41de82cd029e01dc181886f10d6202c85592ab0a5e16fc2e781c90726284a01ec04b04a20a1c14788270cba0f84282863d0862077c3f1880b28fa515c057829f01d600f20ffc04b03e201bc15a91fb177a01520f8c75516360d8454e40f9820a19ca008c6eb250a0042041c0830da21b540f84083810603e41b28b0a81f303e4041831f03e62e34299866703fe04b207cc08301f2020c05685cf03fe08161b2812c83ff020c039894481f30d945c640ad8cba14cc4704083809608f40658b3904220c2431d8b990df20c7c0568c59016a195442e8ad305be197c9ee801118ba16fc2f192b901062192056c04b167208445cc831f0df218ec62583090196140c163857f0b9e122c07c844d070a2174056868c83fb09cc29382028163149c05889d483f74a1402d40738caa077202ac23900a900ce039803283f34e1c019401b803600ca048c67b012103d607a803283ef451c0194129825200ca080c1010065025604a803283df37540194089811200ca0f6c67b076107a633d832683cb192401941e1870e00ca022c0450065076e4fa80328007000c019403b807600ca0ebc91d00650756300803283a319ec4b041cf8cf61d9a0e6c813006507061418032837f19ec1c641b9a5c200ca0dbcbe9006506d62d0803283671a6401941b184da00ca0d7c1e9006506b63d6803280c7018c01941ab8f4a00ca0d1c67b1e1d067e33d8904832b19ec48f41918cf62422045c67b0115063e60f8032831b19ec45741878a3a00ca0bdc67b17a905ce33d82d48237046c019416d858200ca0a9d1630065052e6b98032829319ec83a407580ea00ca0a2c67b24c1050635c8032827317a401941358bce00ca095c66b006504963348032821b194401941098c9a00ca078c67b089103b6221803281cb10f401940e38d3600ca063c697006502f634e803281771b4436c81e480cf146c2a4857d0706137c265800d01ba0e4409a8067026a02ea033c25b2436019c46d40bb81ba0c1a049c0e502b101ee1d584b080ef0b7c0db407180f602ea02fc63d028900ee00d89c2806700148e180328057075409886ef0a3606a40158171018e02f404940338076485407180330a12318c019803b01c6142427594ab033d00ce03b807100be00cc03b807113f2017e01d9199048a1b44071886900be433c0a781dd0c6e1d3c06dc859218e047202fc8692332091401d86d101c6017c85a80da80bf017c56d40db80be2b32038c077242a30a40388cc901e2036c8ea904d021a04ac58081fd207a07bc7d982c31f69036e01d921501da038c5b8834f1512318c9ed8859218e036c07fc14f206903c601d921501da038c0788c9081db485401d86d90762477c5b84071a42a30a401d807701c603b4648807116e21b64078d0b518c501c690a807081db00ec90a81a90a3601dc071943716e21b6463183e127b62164863905509e501de07184eb0a4203b403b845f0996146c0d480598786050402c40ed81c614c429394ab10d231e2052c0a5088210ec012806e81c7038c6a180ec81c703fc07680f101c604ac01d87c70212049408f850b0a2a0ba47914125835e04aa07fc38b01db04ac8f680ed007603c464c80e318e20914368812b2386301407f82a9169a1824425877523d503c682294ab01e10426071812b17f20d6464840ed82120e2c076411782b600a2084c939181a03b2078d215196103b60958365233232c2071ca87025647b454380e30efe2b8a071ca8701c621a465840e386c604aa046c32f00dd01c68ea8b0100bf0d840954059895a102c2ee403b8076248202ac0f101d500ee1b2820d0076012e07f91968077470c103403582c611ba010c337044a005c15d85cb00b2015402586b70d7e0f6c397401b80de00d4010801b0231)))) (q (q (ReplayFast.packedGroup 6 0x142007c003001d023e001808e8193000c0e140bf800602fa063c00305cd0316001860c8177000c16340b980062c6a05bc00317fd02ce0018b448163000c61640ad8006151a054c003153902860018ba88137000c6054099800625a204ac00312c9024e0018b528117000c655408980062eda040c00304cd01f6001821680f7000c595407780062a32038c00314e1019e0018a6880c7000c453405b8006306a025c00316cd010e0018001017d00f6192802e8077000c0654037800600241754029805200e2018c50b0a0a0a12011c50b293e4732001c023003607e40e680f3000600ec08480ed081e07dc01e86ce8007008c00d8d4303f203cc0a586bd0d5e000c0258043006239e40ed803700c61b3a01bd0a706e100c601181f9003607340a58043005e03cc35e86af0006019c981840f006e02f4018927b00c6016a033c02303f2040a031c00b08e500de01181f9003603cc0018f310829000e011801b03de1d1c0a591210d5e1af43868063081e000c01d80bd0b46087401b92ef2061017e07280ed0241010e011801b024a031c07183db03de1c3499a806e804700140038d430ec6012c02280432332008a02ec50b005d010e09e88690086012c02e805f0696019c29585271675019e38a863b00ce01c459d40678a0e054406d803280bf1c5431d804b00ce01dc283803310c2216443187e31016431c3bb80c50a0e012c03386d10c7609244a0893d005e0474218814d092e51f404b85630cbe017c05980610f12176c0e340778096019c5f98071826e00ba033c52b0a4e2fca02ec02f00ba019c1a58bf50a623002033cb3d0a622d1a02ec05d069609d202ecbf5216e3002021c04b233201b4025804300e20174033813d05e501c60258d43061e1c3c038906505e501c6017804b00861b449ed8859218e21844058549139e41240f581e90f25019e03388630eee00bc02580430a1610c432c405d80ba0d3c1a68b1e80cf012c01791cd0085015e218802e80034704000800b03050006014800b0002151c2b28057264205aa02bc0290002151c2b3800b00de105426d805709be001c0bf924f00cd015e003924f00ad00a60009045005205543a480710dc2114c2708117000e01dc157806f0e4e00942b780c90cf206ea03bc001208a045c0e14071a08a069c037405b80b60bbc0c482dc80b710940be8177052d01668228c0680af02e40e98673010101561af8cee809309840b840458086085c1ab82668087350c09e886900860a241538281059e01142148127009212ec8cc80548093000478f4045851200bc2188001200e0a9c16782810e8e12ec02a87070dc21a4c78c404390d2010c1df813d04ca00bc8838059043d010e09e802f00861acc03e919904bd010e017835706c20532017c02f00e207ca017c009008606a401786a90089010e004802f0012010c6a1805b10d21a3402481ef00ae02dc0388b9502b20e842df808880e300241ab804280931a34038804920ce0d6c56540498e7a008c02481ed0dee0b4c9b9814710b101c631d853102a2141c1ad80b125060d2c403800710c62a54833803280b7350c0218357171901260038b30806f04ac0eb402f808604fc46c402d806e00ba010c52d0a4e0122004c0090042009e00d837080430024016903523ba0d0c17080210096016c04981f1069e02a409190d9004d00b6004802101aa00b4023d17900dd00b6367800980de005c010804b001204ec0838005077a033c798809304a601c2013c08b06d500861218021020a01ba010c027008e01bc016851b004100b600b806f05724754121874b0602146c2be802d013605c2023c0270572005c8ea804b00de172c86786bf0d96056c0ab8077008e0c0403d8094808f172c867815700ee01bc15d81150049009e04c83710b9606940d080470142009c1d48df28143011c8c985cb0d7e1adc087800b0e3102661b880470132086c03740998342475419c806e812b151c0c14083859a07f202dc05b04ce0d8411140818d020032039c3df24361862038cdfd0326383202dc36706ca09ba011c86900aa04f4413819700b6141c011863b0096001c05d8033216a216486384f102a2010a02dc04b180e0d5c5d9405580aa097a02cc65b0b02054431e83e1086214bc40287e31016228c3a1947d28ae1a0c11982370b921ed202ac04b06ae0a2a022c1a90089013609c8135004d011628d81e4807b06840e0403381761d3a016d42d01f201ba008c011000e04a2008c04b047a00440db801b021a1c943a5802d025606d4022811b07c600d492e81b2805b00441c5802d00de00cc0b68300805b1c94828838b0e9608f400880f5021a00b404a81b7030e006c0958045014206b40af81630602009c26881d50bba0334038402d821a0772008c38b007a02ec0ff804b009a01540168bb701a61be416880592842032c00888490f82016c63b811f06c20c6c57481e7056a011a02dc04b176e2ab429c8cab06624f74574401180962edc99493c10b7e0044652405980962edc42f880927823294039836115d100b681a814f007a02ec0ff804b009a015401680590106007c42f88591012431c278805a80b3152402593db0a124fc445b886110be216422587e31012431c1ff85c705c6148402c808117524ca49e085bf0022321202cc1a91916132c28d8058805b012c065801f10c2) (ReplayFast.packedGroup 6 0x142c003824902560044002842b000e00240cc802f0016000c01b801300da031c03280228027000402f806e8023000400d800d034a068405e81e10b7e001412783eb0259002e000801b002602f400581ab002201ba009c00b0e5a01ba008c0ed0049002e01c80010dc2006c005823b002206840d2847302020f4c03a40118002002c11d86e10282006c01b8011010a1634972818f014602b420e84190f5203dc01a80e6802300dc0b780ad014600040d7400b800200dc005885510b602b4076816e80170004370801b0342069408081b1002601d2001c00905f2000a003c001004d000e040800906ae01f2000c011001200040058007018e0012000c00700022a1c00a8037005e10c40018017003e218c3bb8859218e21843f180090c760064293947d0a5e158c057814f0332059a00cc00b0042026a00bc00b0012005a000c0010016006400480b680330004005835701410006000800380ba0062000c00108f218ec0058003002a00dc014874f10b2431c8148009005e460c065802186ae0222000c00300161b640038479000200a4049400188f20084000803680431b5c00386d9001600bc02586550d4618ec2918ced0862460c41a87e1100a02bc3f191d3271202a41c2865f2586284a005c65d00420064005802b0062092402e803b005a1bf4a4b852905da21bc43688710d46001c40587ef0eee013c474802f08621d1495594570abe037458784bd09720d8c12e402d807600ac0168021000e2cea01dc01900160174015802d00421b6417688d4806300ac016800b0c760064010865d00120d7c5f98007061e0ebc590402b805600b600580190a5a00bc285841710164aac2df807f000500761b3801c805700a40014015802a000a010c009007a0be200cc003006e00560d481130003000c00080a48007000c0088015001200bc192801900b20d7c00a4019802a004401080190056000c1af802f001200c4a1080b50cba00b443793c9040900c60048859205200b200cc007003100b61b2803128290066015801100060054016803b10d61dd464d8009003100ee0048365282a0d7c018c533208a2dea016c0090c560052015c1ed0021008600a83670041006600c802e8043005400ec00906be027200cc325208a0c3a00ac0070012005400bc07b06ae02e200ac0090022029c048401180160024022400b80120be2001c00b000600dc00a8017081e006413b80570021006600480c8802f0024064800b002a058424a8015002e000c0378293025e03ea00ac01d0302000c01b806f003a103c20c8057002a37847b78ffb084a09dc0cd819d00a612841c492cf0682050c07d90070e6611e435b86ef060a0ce47d783bb007e403c1008018803b01bc001803722f20074207802f086202aa00ec06f22f200dc0178431000e074c08c943101e100567b784251e86030c1be400b8006007400580010042005405f4021815a0f9401b802f0862402c214840f26ee01cc0af839c8017007401b802f0862000c23c800b201603bc0a481d10852101c207819f1fe6406c7ff901300420f7c38b86188043057c7a28ec701fa030200ec037005e10c431e80030a4200740cc81a5002e003401084792812002c05d900b1bd638d42b18407081e06340ca80d910223ffc749901b1fe6084c33e83f10b3e206c3ee827b04961ee2010c01d002e00340d28037005e10c40018001015a0f949bc8015201638d48098f23081e068c0c681331d260ed480d821300d1005600180ad07ca4de40008009034a00dc01784310a16011432e81cb032a401c78c81a5032a0e1401b802f0862109c37587a91d863fec24080150c7206f200ec003003a010c005c5210a7e002a00ec037005e10c4001900b003a103c30c401d8006103c02383de801700bc01b850b0a0a00ec04f941510de202c95589cf0b7e484c13f4003806e000c0058e37003a4064010802f08620fe48068ff5032206541e981bf010e0694232885522f20712010c01d0016000c80c8e37006e00bc21883f9201a3fd40b481a50329007600e800b000600dc0178431201a10a401081612436060a010c037005e10c480684290002405401081a5002e073c0c689968043049c2ca401d801600dc0178431201a008400e802100de078c07880e922f21192010c1e3034500767a38037005e10c48068f7902ea3a5c07481e301e1002e0059187006e14ac2968527011e0314041800f0da218ec909808b0cb61714030802e801700dc29685270016215425b8001003a411c045806f018a020c2e28761028a153c7bd400b806e14540104003806e00ac001806f0016058c010859520864b3a005c03710aa156c077819e800700dc015852d0a4e00240b2815f000a4cec00180c50106026c0079213069a0d2c045807101261714005901a805700dc0178431201a03bc0a4819f26be00dc0178431201a03bc07883cd2002067c80a81d1203a05247fa8f7910aa01bc0b183ef1e8e3b2496780fd08f20302008c01702ca05840068e2f1e863b0c002809705fa514c3c4806b2725002e00586d3002200aa005c00b006e0234008802f00761414285803106b20a9a005c503011a00b4377845311a204c423a92a7268a01e494e90450216001c3a4812b0a7e061400580488007000c47740838006020a010c0030041032e001817a8123000c04840518006)) (q (ReplayFast.packedGroup 3 0x2409585270a5614b40098005069600540dc8153001e05e4a0480b2802b01c4a0480668023001c0048003006e00440ae80128023000c0ae80010022001c00481a503420664001801b005e00dc095800b013a0074000800d05420a8c28580b1013202548e6802310be218c215842d10121ddc05e81e10ac216fc026805b09821e4c32b91a328be4c52008c001003600340038009034a06840cc8003005e191c01b850b0256002c13b815d0022004c00a842b01c210b405e81e10b7e01343c980510e060d94058809500b618d41f584c10d610056011862b0161004e293852b0a5a026ca0480b6802300040018037005e) (q (ReplayFast.packedGroup 2 0x6a400140018002006a001c0010016006c0018037025600bc2858647000e06640d081a5001200340088005001e004c21580e1085a02f40f085bf009a1ad41f588790082082c42c886320521ddc2b0805500ee018c260845a8027008c52a835f00ed003e00081990372054c21581790ac6421c01940058002) (ReplayFast.packedGroup 0 0x106e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32568 : (runProg 6 (evenMask 217) (s32568,get4 s32568 0) p32568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h64 h74 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32568 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R Z7831 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z970,Z4710,Z970,Z970⟩,⟨(R u103 Z2004 103),Z5559,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2715,(R (R Z6738 u74 74) u94 94),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z166 68),Z4128,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u31 Z1137 31),Z5182,(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2198,Z5804,Z2198,Z2198⟩,⟨Z2878,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R Z4314 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,Z5309,Z1329,Z1329⟩,⟨Z2347,Z5982,Z2347,Z2347⟩,⟨(R u57 Z3013 57),Z7236,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R Z4498 u102 102),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u65 Z1700 65),(R Z5426 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6382,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3355,(R (R Z7511 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),Z5067,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2025 103),Z5579,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2741 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4180,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1183,(R (R Z5210 u91 91) u102 102),Z1183,Z1183⟩,⟨Z2228,Z5825,Z2228,Z2228⟩,⟨(R u57 Z2914 57),(R (R (R Z7067 u64 64) u74 74) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z517,(R Z4355 u91 91),Z517,Z517⟩,⟨Z1409,Z5332,Z1409,Z1409⟩,⟨Z2401,(R (R Z6098 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3076,Z7287,Z3076,Z3076⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4612,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1788 u39 39),(R Z5476 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2610,(R (R Z6490 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3470,Z7582,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5097 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2065 103),(R Z5680 u102 102),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2758 53),(R Z6895 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z4224,Z281,Z281⟩,⟨Z1221,Z5231,Z1221,Z1221⟩,⟨Z2261,Z5843,Z2261,Z2261⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4387,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5386,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2439,Z6190,Z2439,Z2439⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z875,Z4644,Z875,Z875⟩,⟨(R u4 Z1833 4),(R Z5493 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2667,Z2667⟩,⟨Z3572,(R (R Z7666 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3877,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1108,Z5160,Z1108,Z1108⟩,⟨(R u106 Z2163 106),(R Z5703 u102 102),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2817 53),Z6941,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4258,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z5285,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2282 106),Z5863,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7198,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4414,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u31 (R u15 Z1570 15) 31),Z5404,(R u31 (R u15 Z1570 15) 31),(R u31 (R u15 Z1570 15) 31)⟩,⟨(R Z2477 u64 64),Z6286,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3209 u94 94),(R (R (R Z7452 u64 64) u94 94) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z914,Z4672,Z914,Z914⟩,⟨(R u53 Z1879 53),(R Z5523 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2694,(R (R Z6672 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3671,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3749,Z7838,(R u1 Z9 1)⟩,⟨(R u4 Z980 4),Z4719,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2009 103),Z5564,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2721 53),Z6753,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4144 u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,Z5189,Z1158,Z1158⟩,⟨Z2212,Z5809,Z2212,Z2212⟩,⟨(R Z2885 u64 64),(R (R Z7026 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4334 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1338 u74 74),(R Z5313 u91 91),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2356,Z6006,Z2356,Z2356⟩,⟨(R u121 Z3027 121),Z7245,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z4508 u102 102),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨(R Z1734 u42 42),(R Z5430 u91 91),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6402,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3375,(R Z7523 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z5079,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2029 103),Z5583,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2745 117),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4188,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1192,(R Z5216 u91 91),Z1192,Z1192⟩,⟨Z2235,Z5830,Z2235,Z2235⟩,⟨(R u57 Z2926 57),(R Z7084 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4359 u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1420 u32 32),Z5337,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2407,(R Z6118 u74 74),Z2407,Z2407⟩,⟨Z3093,(R (R Z7292 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4620,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u103 Z1797 103),(R Z5480 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2634,Z6510,Z2634,Z2634⟩,⟨Z3495,(R (R Z7611 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3858,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z5101 u91 91),Z1076,Z1076⟩,⟨(R Z2082 u102 102),(R Z5685 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2762 53),Z6906,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u103 Z317 103),Z4234,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u96 Z1226 96),(R Z5249 u102 102),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2268 u42 42),Z5849,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2943 121),(R (R (R Z7171 u64 64) u74 74) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4393,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1505,Z5391,Z1505,Z1505⟩,⟨Z2454,Z6226,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z887,Z4650,Z887,Z887⟩,⟨(R u4 Z1838 4),(R Z5497 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2673,(R (R Z6626 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3589,(R (R Z7684 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1121,Z5164,Z1121,Z1121⟩,⟨(R u106 Z2174 106),(R Z5707 u102 102),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2834 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4281,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1293,Z5291,Z1293,Z1293⟩,⟨Z2293,Z5867,Z2293,Z2293⟩,⟨(R u121 Z2979 121),Z7204,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4419,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u96 Z1649 96),Z5408,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2487,(R Z6310 u94 94),Z2487,Z2487⟩,⟨(R (R Z3259 u95 95) u128 128),Z7468,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z924,Z4682,Z924,Z924⟩,⟨(R u117 Z1914 117),(R Z5527 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2699,(R (R Z6688 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3696,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3761,Z7844,(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z4726,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2013 103),Z5569,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2728 53),Z6773,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4160,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R Z5193 u91 91),Z1167,Z1167⟩,⟨Z2217,Z5813,Z2217,Z2217⟩,⟨Z2901,Z7031,Z2901,Z2901⟩⟩,⟨⟨(R Z461 u14 14),(R Z4342 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u31 Z1347 31),(R Z5320 u91 91),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨(R u78 Z2378 78),(R (R Z6026 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 Z3039 121),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u31 (R u15 Z721 15) 31),Z4592,(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨(R u106 Z1740 106),(R (R Z5448 u91 91) u102 102),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2582,Z6426,Z2582,Z2582⟩,⟨Z3412,(R (R Z7556 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1036 53),Z5085,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2044,(R Z5672 u102 102),Z2044,Z2044⟩,⟨(R u117 Z2750 117),Z6876,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z244,(R Z4196 u91 91),Z244,Z244⟩,⟨(R Z1207 u32 32),(R Z5220 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2239,Z5834,Z2239,Z2239⟩,⟨(R u121 Z2931 121),(R Z7112 u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4363 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1435,(R Z5356 u102 102),Z1435,Z1435⟩,⟨(R u15 Z2414 15),(R Z6146 u74 74),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R Z3100 u128 128),Z7303,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4628,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1808 103),(R Z5484 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2649,(R (R Z6530 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3531,(R (R Z7626 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3862,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z5108,Z1088,Z1088⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5691 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2783 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4242,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R Z5256 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2272 106),Z5854,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2947 57),Z7180,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4400,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5395,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2459,Z6238,Z2459,Z2459⟩,⟨(R Z3180 u64 64),Z7428,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z897,Z4656,Z897,Z897⟩,⟨(R u68 Z1854 68),(R Z5501 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,Z6646,Z2678,Z2678⟩,⟨Z3620,(R Z7695 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1126 u94 94),Z5171,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z5792,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6980,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4291,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1300,Z5299,Z1300,Z1300⟩,⟨Z2318,Z5871,Z2318,Z2318⟩,⟨Z2999,Z7216,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R Z4482 u102 102),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),Z5414,(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,⟨Z2498,(R (R Z6346 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3317,(R (R Z7482 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z940,Z4690,Z940,Z940⟩,⟨Z1931,(R Z5531 u102 102),Z1931,Z1931⟩,⟨Z2704,(R (R Z6706 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3721,(R (R Z7807 u64 64) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R (R Z7850 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R u68 Z1002 68),Z4732,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2021 103),Z5574,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2737 117),Z6791,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4170,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1179 u95 95),Z5204,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2222,Z5819,Z2222,Z2222⟩,⟨Z2908,(R (R Z7036 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4350 u91 91),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u31 Z1358 31),(R Z5325 u91 91),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u106 Z2386 106),Z6042,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3072,(R (R Z7282 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z758,Z4600,Z758,Z758⟩,⟨Z1765,(R (R Z5453 u91 91) u102 102),Z1765,Z1765⟩,⟨Z2602,(R (R Z6448 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3418,Z7576,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1053 117),(R Z5093 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2055 u39 39),(R Z5676 u102 102),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u53 Z2754 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4208 u102 102),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u96 Z1213 96),Z5227,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2247,Z5838,Z2247,Z2247⟩,⟨(R u121 Z2935 121),(R Z7122 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4374 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1444 u91 91),(R Z5362 u102 102),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u103 Z2432 103),(R (R (R Z6168 u64 64) u74 74) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3104 u128 128),Z7341,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4636,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),(R Z5488 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2662,(R Z6546 u94 94),Z2662,Z2662⟩,⟨Z3550,Z7637,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R Z5132 u102 102),Z1100,Z1100⟩,⟨(R u121 Z2121 121),(R Z5697 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2806,(R (R Z6931 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z4250,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5280,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2278,Z5859,Z2278,Z2278⟩,⟨(R u57 Z2953 57),(R Z7192 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4408,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u31 Z1566 31),Z5400,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2467,Z6266,Z2467,Z2467⟩,⟨(R Z3205 u128 128),(R (R Z7443 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z905,Z4665,Z905,Z905⟩,⟨(R u68 Z1862 68),(R Z5505 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2683,Z6662,Z2683,Z2683⟩,⟨Z3642,(R (R Z7726 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3947,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u31 Z1131 31),Z5177,(R u31 Z1131 31),(R u31 Z1131 31)⟩,⟨Z2189,Z5798,Z2189,Z2189⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6989,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z387,Z4306,Z387,Z387⟩,⟨Z1311,Z5305,Z1311,Z1311⟩,⟨Z2342,Z5962,Z2342,Z2342⟩,⟨(R u57 Z3003 57),Z7222,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4490 u102 102),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u1 Z1663 1),(R Z5422 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),Z6358,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3341,(R (R Z7487 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z966,Z4702,Z966,Z966⟩,⟨Z1942,Z5555,Z1942,Z1942⟩,⟨Z2709,Z6716,Z2709,Z2709⟩,⟨Z3727,Z7819,Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R (R Z7832 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z4712,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2005 103),Z5561,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2716,Z6748,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z167 68),(R Z4130 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1141,Z5185,Z1141,Z1141⟩,⟨Z2204,Z5805,Z2204,Z2204⟩,⟨(R Z2880 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4316 u91 91),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5310,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2348,Z5986,Z2348,Z2348⟩,⟨(R u57 Z3014 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4502 u102 102),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1706,(R Z5427 u91 91),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6394,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R Z7512 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z5070,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2026 103),Z5580,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2742 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4182,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1185,(R Z5213 u91 91),Z1185,Z1185⟩,⟨Z2230,Z5826,Z2230,Z2230⟩,⟨(R u57 Z2917 57),(R Z7079 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4356 u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1415 u32 32),Z5333,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2402,(R (R Z6100 u64 64) u128 128),Z2402,Z2402⟩,⟨Z3086,(R (R Z7289 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z797 78),Z4614,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1789,(R Z5477 u91 91),Z1789,Z1789⟩,⟨Z2611,(R (R Z6492 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3471,Z7586,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3840,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5098 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2066 103),(R Z5681 u102 102),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2759 53),(R Z6898 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z289 15),Z4226,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1222 96),Z5232,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2264 u42 42),Z5845,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2940 121),(R (R (R Z7162 u64 64) u74 74) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4388,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5387,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u103 Z2441 103),(R Z6193 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7387 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z879,Z4646,Z879,Z879⟩,⟨(R u4 Z1834 4),(R Z5494 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2668,Z2668⟩,⟨Z3582,(R (R Z7672 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3878,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1114,Z5161,Z1114,Z1114⟩,⟨(R u106 Z2164 106),(R Z5704 u102 102),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2819 53),Z6942,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4266 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1282 u91 91),Z5288,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2284 106),Z5864,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2976 121),Z7199,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4416,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u31 Z1571 31),Z5405,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨(R Z2478 u64 64),(R (R Z6290 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3211,Z7461,Z3211,Z3211⟩⟩,⟨⟨Z915,Z4674,Z915,Z915⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5524 u102 102),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2696,Z6678,Z2696,Z2696⟩,⟨Z3675,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R (R Z7839 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R u4 Z982 4),Z4720,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2010 103),Z5565,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2724 53),Z6758,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4154,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,Z5190,Z1161,Z1161⟩,⟨Z2213,Z5810,Z2213,Z2213⟩,⟨Z2892,Z7027,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z430 65),(R Z4336 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5315 u91 91) u102 102),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2362,Z6010,Z2362,Z2362⟩,⟨(R u121 Z3028 121),(R (R Z7247 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4510 u102 102),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1735,(R (R Z5445 u91 91) u102 102),Z1735,Z1735⟩,⟨Z2560,Z6406,Z2560,Z2560⟩,⟨Z3376,(R Z7527 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5080,Z1023,Z1023⟩,⟨Z2030,Z5584,Z2030,Z2030⟩,⟨(R u117 Z2747 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4190,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1195,(R Z5217 u91 91),Z1195,Z1195⟩,⟨Z2236,Z5831,Z2236,Z2236⟩,⟨(R u57 Z2928 57),(R Z7092 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z546,(R Z4360 u91 91),Z546,Z546⟩,⟨(R u96 Z1431 96),Z5339,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u15 Z2408 15),(R Z6126 u74 74),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3094,(R Z7297 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u96 Z803 96),Z4622,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z1802 103),(R Z5481 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2635,Z6514,Z2635,Z2635⟩,⟨Z3498,(R (R Z7617 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z1079,(R Z5103 u102 102),Z1079,Z1079⟩,⟨Z2083,(R Z5686 u102 102),Z2083,Z2083⟩,⟨(R u53 Z2763 53),(R Z6907 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4236,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u96 Z1228 96),(R Z5251 u102 102),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2269 106),Z5850,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2944 121),(R (R (R Z7172 u64 64) u74 74) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4394,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1507,Z5392,Z1507,Z1507⟩,⟨Z2455,(R (R Z6230 u64 64) u128 128),Z2455,Z2455⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7410 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z888,Z4652,Z888,Z888⟩,⟨(R u68 Z1848 68),(R Z5498 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2674,(R (R Z6628 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3595,(R (R Z7686 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3882,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1123 u94 94),Z5166,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2176 106),Z5789,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R (R Z6958 u64 64) u128 128),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4282,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1294,Z5295,Z1294,Z1294⟩,⟨Z2295,Z5868,Z2295,Z2295⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7205 u94 94),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z4420,(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z5409,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨Z2489,Z6322,Z2489,Z2489⟩,⟨(R (R Z3260 u95 95) u128 128),Z7472,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z926,Z4684,Z926,Z926⟩,⟨(R u117 Z1917 117),(R Z5528 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2700,(R (R Z6697 u64 64) u128 128),Z2700,Z2700⟩,⟨Z3716,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R (R Z7845 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z4727,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2014 103),Z5570,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2731 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z175,Z4162,Z175,Z175⟩,⟨(R Z1176 u95 95),Z5194,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2219,Z5814,Z2219,Z2219⟩,⟨Z2904,(R (R Z7033 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4344 u91 91),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1349,(R Z5321 u91 91),Z1349,Z1349⟩,⟨(R u106 Z2380 106),(R (R Z6028 u64 64) u128 128),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3050 u91 91),(R (R Z7271 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u31 (R u15 Z722 15) 31),Z4594,(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨(R u106 Z1746 106),(R (R Z5450 u91 91) u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2585,Z6430,Z2585,Z2585⟩,⟨Z3413,(R (R Z7563 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1038 53),Z5087,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2045,(R Z5673 u102 102),Z2045,Z2045⟩,⟨(R u117 Z2751 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4198,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1208 u32 32),(R Z5221 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2240,Z5835,Z2240,Z2240⟩,⟨(R u121 Z2932 121),(R Z7113 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4364 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1436,(R Z5358 u102 102),Z1436,Z1436⟩,⟨(R u15 Z2417 15),(R Z6150 u74 74),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3101 u128 128),Z7304,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4630,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z5485 u91 91),Z1815,Z1815⟩,⟨Z2659,(R (R Z6532 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3534,(R (R Z7629 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3863,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z5109,Z1090,Z1090⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5692 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2784 117),Z6917,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4244,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z5257 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2274,Z5855,Z2274,Z2274⟩,⟨(R u57 Z2948 57),Z7184,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4402,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1524 u14 14) u32 32),Z5396,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2461,Z6242,Z2461,Z2461⟩,⟨(R Z3181 u64 64),Z7432,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z899,Z4658,Z899,Z899⟩,⟨(R u68 Z1857 68),(R Z5502 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2679,(R (R Z6650 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3633,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3907,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1127 u94 94),Z5172,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5793,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u117 Z2845 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4292,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,Z5302,Z1302,Z1302⟩,⟨Z2319,Z5872,Z2319,Z2319⟩,⟨(R u57 Z3000 57),(R Z7217 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4484 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5416,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R Z2501 u128 128),(R (R Z6348 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3321,Z7483,Z3321,Z3321⟩⟩,⟨⟨Z947,Z4692,Z947,Z947⟩,⟨Z1935,Z5551,Z1935,Z1935⟩,⟨Z2705,(R (R Z6709 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3722,(R (R Z7814 u64 64) u128 128),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R (R Z7851 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z5058 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2022 103),Z5576,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2738 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4172,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1180 u95 95),Z5205,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2223,Z5820,Z2223,Z2223⟩,⟨(R Z2909 u128 128),(R Z7038 u74 74),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4352 u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1365,(R Z5326 u91 91),Z1365,Z1365⟩,⟨(R u106 (R u78 Z2387 78) 106),Z6054,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R Z3073 u64 64),Z7283,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z4604,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1773,(R Z5473 u91 91),Z1773,Z1773⟩,⟨Z2607,Z6470,Z2607,Z2607⟩,⟨Z3420,(R (R Z7577 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u117 Z1056 117),(R Z5094 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2061 103),(R Z5677 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2755 53),(R Z6884 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4218,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1216 96),Z5228,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2248,Z5839,Z2248,Z2248⟩,⟨(R u121 Z2936 121),(R Z7126 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4376 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1447,Z5382,Z1447,Z1447⟩,⟨Z2433,Z6170,Z2433,Z2433⟩,⟨Z3105,(R (R Z7342 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z854 65),Z4638,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),(R Z5490 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2663,(R Z6550 u94 94),Z2663,Z2663⟩,⟨Z3566,Z7641,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,(R Z5135 u102 102),Z1101,Z1101⟩,⟨(R u121 Z2125 121),(R Z5700 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),Z6934,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4252,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5281,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2279 106),Z5860,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2955 57),Z7194,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4410,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u31 (R u15 Z1567 15) 31),Z5401,(R u31 (R u15 Z1567 15) 31),(R u31 (R u15 Z1567 15) 31)⟩,⟨Z2469,Z6270,Z2469,Z2469⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7448 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z908,Z4666,Z908,Z908⟩,⟨(R u68 Z1863 68),(R Z5506 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2684,Z6666,Z2684,Z2684⟩,⟨Z3647,(R (R Z7729 u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3970,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1132,Z5178,Z1132,Z1132⟩,⟨Z2191,Z5799,Z2191,Z2191⟩,⟨Z2859,(R (R Z6991 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),Z4308,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1312,Z5306,Z1312,Z1312⟩,⟨Z2344,Z5966,Z2344,Z2344⟩,⟨(R u57 Z3010 57),Z7224,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4492 u102 102),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u65 Z1689 65),(R Z5423 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u128 128),(R Z6362 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3351,(R (R Z7488 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z967 u91 91),Z4704,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1945,Z5556,Z1945,Z1945⟩,⟨Z2710,Z6725,Z2710,Z2710⟩,⟨Z3729,(R (R Z7822 u64 64) u128 128),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7835,(R u1 Z7 1)⟩,⟨(R u4 Z976 4),Z4714,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2007 103),Z5562,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2717,Z6749,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z168 68),Z4134,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u31 Z1146 31),Z5186,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2207,Z5806,Z2207,Z2207⟩,⟨(R Z2881 u64 64),(R (R Z7021 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4322 u91 91) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u94 94),Z5311,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2350,(R Z5990 u94 94),Z2350,Z2350⟩,⟨(R u57 Z3015 57),Z7242,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u31 (R u15 Z715 15) 31),(R Z4504 u102 102),(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨Z1712,(R Z5428 u91 91),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,Z7520,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3789,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z5072,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2027 103),Z5581,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2743 117),Z6833,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4186,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1186,(R Z5214 u91 91),Z1186,Z1186⟩,⟨Z2233,Z5827,Z2233,Z2233⟩,⟨(R u57 Z2918 57),(R Z7080 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4357 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1418,Z5334,Z1418,Z1418⟩,⟨Z2404,(R Z6110 u74 74),Z2404,Z2404⟩,⟨Z3087,Z7290,Z3087,Z3087⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4616,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1790 u39 39),(R Z5478 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2613,(R Z6494 u94 94),Z2613,Z2613⟩,⟨Z3491,(R (R Z7587 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3841,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5099 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2073,(R Z5683 u102 102),Z2073,Z2073⟩,⟨(R u53 Z2760 53),(R (R (R Z6900 u64 64) u74 74) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u15 Z295 15),Z4228,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u96 Z1223 96),Z5233,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2266 u42 42),Z5846,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2941 121),(R (R (R Z7166 u64 64) u74 74) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4390,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5389,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u103 Z2444 103),Z6210,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7394 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z882,Z4648,Z882,Z882⟩,⟨(R u4 Z1836 4),(R Z5495 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,Z6606,Z2671,Z2671⟩,⟨Z3585,(R (R Z7677 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3879,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1115,Z5162,Z1115,Z1115⟩,⟨(R u106 Z2167 106),(R Z5705 u102 102),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u53 Z2821 53),Z6943,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4268 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,Z5289,Z1288,Z1288⟩,⟨Z2285,Z5865,Z2285,Z2285⟩,⟨(R u121 Z2977 121),Z7200,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4417,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u31 (R u15 Z1572 15) 31),Z5406,(R u31 (R u15 Z1572 15) 31),(R u31 (R u15 Z1572 15) 31)⟩,⟨Z2481,(R (R Z6292 u64 64) u128 128),Z2481,Z2481⟩,⟨(R Z3232 u64 64),Z7466,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z916,Z4676,Z916,Z916⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5525 u102 102),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2697,Z6682,Z2697,Z2697⟩,⟨Z3691,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R (R Z7841 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u4 Z984 4),Z4722,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2011 103),Z5567,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2725 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z172 68),Z4156,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1162,Z5191,Z1162,Z1162⟩,⟨Z2215,Z5811,Z2215,Z2215⟩,⟨Z2895,Z7029,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z431 65),(R Z4338 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5318 u91 91),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6018,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 Z3036 121),(R Z7251 u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R Z4512 u102 102),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R Z1736 u42 42),(R (R Z5446 u91 91) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2576,(R Z6410 u94 94),Z2576,Z2576⟩,⟨Z3380,(R Z7528 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),Z5081,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2041,Z5585,Z2041,Z2041⟩,⟨(R u117 Z2748 117),Z6872,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,Z4192,Z225,Z225⟩,⟨Z1198,(R Z5218 u91 91),Z1198,Z1198⟩,⟨Z2237,Z5832,Z2237,Z2237⟩,⟨(R u57 Z2929 57),(R (R (R Z7094 u64 64) u74 74) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4361 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1432 96),(R Z5354 u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u15 Z2411 15),(R (R Z6130 u74 74) u94 94),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3098,Z7299,Z3098,Z3098⟩⟩,⟨⟨(R u96 Z804 96),Z4624,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z1803 103),(R Z5482 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2639,Z6526,Z2639,Z2639⟩,⟨Z3505,Z7619,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3860,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1082,Z5106,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5689 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2780 117),Z6913,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,Z4238,Z334,Z334⟩,⟨Z1231,(R Z5254 u102 102),Z1231,Z1231⟩,⟨(R u106 Z2270 106),Z5851,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2945 121),Z7173,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z595 u74 74),Z4396,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1509,Z5393,Z1509,Z1509⟩,⟨Z2456,(R (R Z6232 u64 64) u128 128),Z2456,Z2456⟩,⟨Z3158,Z7421,Z3158,Z3158⟩⟩,⟨⟨Z891,Z4653,Z891,Z891⟩,⟨(R u68 Z1851 68),(R Z5499 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,Z6630,Z2675,Z2675⟩,⟨Z3603,(R (R Z7687 u64 64) u128 128),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3883,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1124 u94 94),Z5169,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2183 106),Z5790,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u117 Z2836 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4286,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1296,Z5296,Z1296,Z1296⟩,⟨Z2302,Z5869,Z2302,Z2302⟩,⟨(R u121 Z2981 121),(R (R Z7214 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4478 u102 102),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),Z5411,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,⟨Z2491,Z6330,Z2491,Z2491⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7473 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z930,Z4686,Z930,Z930⟩,⟨Z1925,(R Z5529 u102 102),Z1925,Z1925⟩,⟨Z2701,(R (R Z6698 u64 64) u128 128),Z2701,Z2701⟩,⟨Z3718,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R (R Z7847 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z4728,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2016 103),Z5571,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2735 53),Z6782,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4164,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1177 u95 95),(R Z5196 u102 102),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2220,Z5815,Z2220,Z2220⟩,⟨(R Z2906 u128 128),Z7034,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4346 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u31 Z1352 31),(R Z5323 u91 91),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6034,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3052,(R (R Z7277 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u15 Z723 15),Z4596,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u106 Z1752 106),(R (R Z5451 u91 91) u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2598,Z6442,Z2598,Z2598⟩,⟨Z3415,(R (R Z7566 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1039 53),(R Z5088 u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2046,(R Z5674 u102 102),Z2046,Z2046⟩,⟨(R u117 Z2752 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4200,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1210 96),(R Z5223 u102 102),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2241,Z5836,Z2241,Z2241⟩,⟨(R u121 Z2933 121),(R Z7114 u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4366 u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1438 96),(R Z5360 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u15 Z2420 15),(R Z6162 u74 74),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3102,(R (R Z7306 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z845 65),Z4632,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5486 u91 91),Z1818,Z1818⟩,⟨Z2660,(R Z6538 u94 94),Z2660,Z2660⟩,⟨Z3546,(R (R Z7631 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z5112,Z1093,Z1093⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5695 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2786 117),Z6920,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4246,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1245 57),Z5277,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2275,Z5856,Z2275,Z2275⟩,⟨(R u57 Z2950 57),(R (R Z7187 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4404,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u31 Z1564 31),Z5397,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2463,Z6246,Z2463,Z2463⟩,⟨(R Z3182 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z901,Z4662,Z901,Z901⟩,⟨(R u68 Z1859 68),(R Z5503 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,(R (R Z6652 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3637,(R (R Z7717 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3914 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1128 u94 94),Z5175,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5794,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6986,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4302,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,Z5303,Z1305,Z1305⟩,⟨Z2320,Z5954,Z2320,Z2320⟩,⟨(R u57 Z3001 57),Z7219,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4486 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5417,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2502,Z6350,Z2502,Z2502⟩,⟨Z3331,(R (R Z7485 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z950,Z4694,Z950,Z950⟩,⟨Z1937,Z5552,Z1937,Z1937⟩,⟨Z2706,(R (R Z6710 u64 64) u128 128),Z2706,Z2706⟩,⟨Z3725,(R (R Z7816 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R (R Z7852 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),Z5059,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2023 103),Z5577,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2739 117),Z6795,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4174,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1181 u95 95),Z5207,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2224,Z5821,Z2224,Z2224⟩,⟨(R Z2910 u128 128),(R Z7050 u74 74),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4353 u91 91),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1394,(R Z5328 u102 102),Z1394,Z1394⟩,⟨(R u78 Z2390 78),Z6074,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R Z3074 u64 64),Z7285,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4606,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1779,(R Z5474 u91 91),Z1779,Z1779⟩,⟨Z2608,Z6482,Z2608,Z2608⟩,⟨Z3422,(R Z7578 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5095 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2062 103),(R Z5678 u102 102),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2756 53),(R Z6886 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4220,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1217 96),Z5229,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2249,Z5840,Z2249,Z2249⟩,⟨(R u121 Z2937 121),(R (R (R Z7127 u64 64) u74 74) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4385,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u31 Z1450 31),Z5383,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨(R u103 Z2435 103),Z6174,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7347,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,Z4640,Z859,Z859⟩,⟨(R u4 Z1828 4),(R Z5491 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2665,(R Z6562 u94 94),Z2665,Z2665⟩,⟨Z3568,(R (R Z7642 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1103,(R Z5137 u102 102),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z5701 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2808 53),Z6935,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4254 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5282,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2280 106),Z5861,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z2973 121),Z7196,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4411,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u31 Z1568 31),Z5402,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2472,Z6274,Z2472,Z2472⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7450 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z911,Z4668,Z911,Z911⟩,⟨(R u68 Z1864 68),(R Z5507 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,(R (R Z6669 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3649,(R (R Z7731 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4122,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u31 Z1134 31),Z5179,(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨Z2866,(R Z6995 u94 94),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z392 1),Z4310,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,Z5307,Z1313,Z1313⟩,⟨Z2345,Z5974,Z2345,Z2345⟩,⟨(R u57 Z3011 57),(R (R Z7226 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R Z4494 u102 102),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u65 Z1692 65),(R Z5424 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),Z6370,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3352,(R Z7491 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R Z968 u91 91),Z4706,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1948,Z5557,Z1948,Z1948⟩,⟨Z2713,(R (R Z6730 u64 64) u128 128),Z2713,Z2713⟩,⟨Z3732,(R (R Z7826 u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R (R Z7836 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),Z4718,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2008 103),Z5563,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2718,Z6751,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z169 68),(R Z4142 u102 102),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1156,Z5187,Z1156,Z1156⟩,⟨Z2210,Z5807,Z2210,Z2210⟩,⟨(R Z2883 u64 64),Z7023,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4324 u91 91) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5312,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2351,Z6002,Z2351,Z2351⟩,⟨(R u121 Z3026 121),Z7244,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4506 u102 102),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1724,(R Z5429 u91 91),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6400 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3373,(R (R Z7521 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z5073 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2028 103),Z5582,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2744 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4187,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1189,(R Z5215 u91 91),Z1189,Z1189⟩,⟨Z2234,Z5828,Z2234,Z2234⟩,⟨(R u57 Z2921 57),(R (R (R Z7081 u64 64) u74 74) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4358 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1419 u32 32),Z5336,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2405 15),(R Z6114 u74 74),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3088,(R (R Z7291 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z799 78),Z4618,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u103 Z1796 103),(R Z5479 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2623,Z6506,Z2623,Z2623⟩,⟨Z3493,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3854,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5100 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2076,(R Z5684 u102 102),Z2076,Z2076⟩,⟨(R u53 Z2761 53),Z6902,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4230,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1224,Z5234,Z1224,Z1224⟩,⟨Z2267,Z5848,Z2267,Z2267⟩,⟨(R u121 Z2942 121),(R (R (R Z7169 u64 64) u74 74) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4392,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1498 u94 94),Z5390,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2450 u79 79),Z6214,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7396 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z885,Z4649,Z885,Z885⟩,⟨(R u4 Z1837 4),(R Z5496 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,Z6622,Z2672,Z2672⟩,⟨Z3586,(R (R Z7681 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,Z5163,Z1118,Z1118⟩,⟨(R u106 Z2173 106),(R Z5706 u102 102),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2833 117),Z6944,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4278,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1289,Z5290,Z1289,Z1289⟩,⟨Z2287,Z5866,Z2287,Z2287⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7201 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4418,(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u31 (R u15 Z1573 15) 31),Z5407,(R u31 (R u15 Z1573 15) 31),(R u31 (R u15 Z1573 15) 31)⟩,⟨Z2485,Z6298,Z2485,Z2485⟩,⟨(R Z3258 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z917,Z4678,Z917,Z917⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5526 u102 102),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2698,(R (R Z6686 u64 64) u128 128),Z2698,Z2698⟩,⟨Z3692,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R (R Z7842 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),Z4724,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2012 103),Z5568,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2726 53),Z6764,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4158,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,Z5192,Z1165,Z1165⟩,⟨Z2216,Z5812,Z2216,Z2216⟩,⟨Z2898,(R (R Z7030 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R Z436 u74 74),(R Z4340 u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u31 Z1346 31),(R Z5319 u91 91),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨(R u106 Z2375 106),Z6022,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u121 Z3037 121),(R Z7254 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4590,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1738 u42 42),(R (R Z5447 u91 91) u102 102),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2581,Z6422,Z2581,Z2581⟩,⟨Z3382,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z5082,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2042,Z5586,Z2042,Z2042⟩,⟨(R u117 Z2749 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,(R Z4194 u91 91),Z228,Z228⟩,⟨(R Z1203 u32 32),(R Z5219 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2238,Z5833,Z2238,Z2238⟩,⟨(R u121 Z2930 121),(R (R (R Z7106 u64 64) u74 74) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4362 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1433 96),(R Z5355 u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2413,(R Z6142 u74 74),Z2413,Z2413⟩,⟨(R Z3099 u128 128),Z7301,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4626,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z5483 u91 91),Z1805,Z1805⟩,⟨Z2646,(R (R Z6529 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3527,(R (R Z7622 u64 64) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3861,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,Z5107,Z1087,Z1087⟩,⟨(R u57 Z2102 57),(R Z5690 u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2781 117),Z6914,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4240,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R Z5255 u102 102),Z1235,Z1235⟩,⟨(R u106 Z2271 106),Z5852,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2946,(R Z7178 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z599,Z4398,Z599,Z599⟩,⟨Z1518,Z5394,Z1518,Z1518⟩,⟨Z2458,Z6234,Z2458,Z2458⟩,⟨(R Z3179 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z895,Z4654,Z895,Z895⟩,⟨(R u68 Z1853 68),(R Z5500 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z6634,Z2677,Z2677⟩,⟨Z3613,(R Z7691 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1125,Z5170,Z1125,Z1125⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5791,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u117 Z2843 117),Z6976,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4290,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,Z5297,Z1299,Z1299⟩,⟨Z2316,Z5870,Z2316,Z2316⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7215,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R Z4480 u102 102),(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),Z5412,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨Z2493,Z6342,Z2493,Z2493⟩,⟨(R Z3263 u95 95),(R (R Z7478 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z935,Z4688,Z935,Z935⟩,⟨Z1928,(R Z5530 u102 102),Z1928,Z1928⟩,⟨Z2703,(R (R Z6700 u64 64) u128 128),Z2703,Z2703⟩,⟨Z3719,(R (R Z7802 u64 64) u128 128),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R (R Z7848 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),Z4730,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2018 103),Z5572,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2736 53),Z6788,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4166,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1178,Z5199,Z1178,Z1178⟩,⟨Z2221,Z5816,Z2221,Z2221⟩,⟨(R Z2907 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4349 u91 91),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u31 Z1353 31),(R Z5324 u91 91),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u78 Z2384 78),Z6038,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3068,Z7279,Z3068,Z3068⟩⟩,⟨⟨(R u31 (R u15 Z724 15) 31),Z4598,(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨(R Z1761 u102 102),(R (R Z5452 u91 91) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2599,(R (R Z6446 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3417,Z7567,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R (R Z5090 u91 91) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2052 u39 39),(R Z5675 u102 102),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2753,(R (R Z6882 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R Z254 u14 14),(R Z4206 u102 102),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1212,Z5226,Z1212,Z1212⟩,⟨Z2242,Z5837,Z2242,Z2242⟩,⟨(R u121 Z2934 121),(R (R (R Z7117 u64 64) u74 74) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4368 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1439 96),(R Z5361 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u103 Z2429 103),(R (R (R Z6166 u64 64) u74 74) u128 128),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R Z3103 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4634,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),(R Z5487 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R Z6542 u94 94),Z2661,Z2661⟩,⟨Z3548,(R (R Z7632 u64 64) u128 128),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,Z5114,Z1098,Z1098⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5696 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2788 117),Z6926,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4248,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1248 57),Z5278,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2276,Z5857,Z2276,Z2276⟩,⟨(R u57 Z2951 57),Z7191,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4406,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u31 (R u15 Z1565 15) 31),Z5399,(R u31 (R u15 Z1565 15) 31),(R u31 (R u15 Z1565 15) 31)⟩,⟨Z2465,Z6250,Z2465,Z2465⟩,⟨Z3183,Z7441,Z3183,Z3183⟩⟩,⟨⟨Z903,Z4664,Z903,Z903⟩,⟨(R u68 Z1860 68),(R Z5504 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2681,Z6654,Z2681,Z2681⟩,⟨Z3641,(R (R Z7722 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3943,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,Z5176,Z1129,Z1129⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5795,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u117 Z2847 117),Z6988,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z384,Z4303,Z384,Z384⟩,⟨Z1310,Z5304,Z1310,Z1310⟩,⟨Z2321,(R Z5958 u74 74),Z2321,Z2321⟩,⟨(R u57 Z3002 57),Z7221,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R Z4488 u102 102),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨Z1659,(R (R Z5419 u91 91) u102 102),Z1659,Z1659⟩,⟨(R Z2503 u128 128),Z6351,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3337,Z7486,Z3337,Z3337⟩⟩,⟨⟨(R Z964 u91 91),Z4700,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1939,Z5554,Z1939,Z1939⟩,⟨Z2707,(R (R Z6712 u64 64) u128 128),Z2707,Z2707⟩,⟨Z3726,(R (R Z7817 u64 64) u128 128),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),Z5064,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2024 103),Z5578,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2740 117),(R Z6796 u94 94),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4178,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R Z5208 u91 91),Z1182,Z1182⟩,⟨Z2225,Z5822,Z2225,Z2225⟩,⟨(R Z2911 u128 128),(R (R (R Z7052 u64 64) u74 74) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4354 u91 91),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1398,Z5331,Z1398,Z1398⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6078,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3075 u64 64),(R (R Z7286 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4610,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1787 u39 39),(R Z5475 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2609,Z6486,Z2609,Z2609⟩,⟨Z3424,Z7581,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5096 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2064 103),(R Z5679 u102 102),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u53 Z2757 53),(R Z6889 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z277 u102 102),Z4222,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u96 Z1219 96),Z5230,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2259,Z5842,Z2259,Z2259⟩,⟨(R u121 Z2938 121),(R (R Z7134 u74 74) u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4386,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1472,Z5384,Z1472,Z1472⟩,⟨(R u103 Z2438 103),Z6186,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7352 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,Z4642,Z864,Z864⟩,⟨(R u4 Z1831 4),(R Z5492 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2666,Z2666⟩,⟨Z3570,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3876,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1105,Z5159,Z1105,Z1105⟩,⟨(R u121 Z2128 121),(R Z5702 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2810 53),(R Z6936 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4256 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),Z5283,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2281 106),Z5862,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2974 121),Z7197,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4412,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u31 (R u15 Z1569 15) 31),Z5403,(R u31 (R u15 Z1569 15) 31),(R u31 (R u15 Z1569 15) 31)⟩,⟨(R Z2475 u64 64),Z6282,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7451 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z913,Z4670,Z913,Z913⟩,⟨Z1871,(R Z5508 u91 91),Z1871,Z1871⟩,⟨Z2693,(R (R Z6670 u64 64) u128 128),Z2693,Z2693⟩,⟨Z3651,(R (R Z7732 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4126,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,Z5180,Z1135,Z1135⟩,⟨Z2196,Z5801,Z2196,Z2196⟩,⟨Z2869,(R Z6998 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z396 1),Z4312,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1316,Z5308,Z1316,Z1316⟩,⟨Z2346,Z5978,Z2346,Z2346⟩,⟨(R u57 Z3012 57),Z7227,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4496 u102 102),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1698 65),(R Z5425 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6378,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3353,(R (R Z7500 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z969 u91 91),Z4708,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1949,Z5558,Z1949,Z1949⟩,⟨Z2714,(R Z6733 u74 74),Z2714,Z2714⟩,⟨Z3733,(R (R Z7829 u64 64) u128 128),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32568 ok32568)
