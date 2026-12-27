import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s35278 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 1153018272367902752) (lf 90117)) (node (lf 90673421238059478307602444) (lf 1144008871808729132) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698520779) (lf 1144050653250650224) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 7010438366023221690382) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 8560226090190170095654) (lf 81604190059559036492267526)) (node (lf 1450158) (lf 102266661453876) (lf 1450158) (lf 1450158)) (node (lf 44535523155985) (lf 124807857881114) (lf 44535523155985) (lf 44535523155985)) (node (lf 811059) (lf 936831191234035732) (lf 811059) (lf 811059))) (node (node (lf 10404224882845061103626) (lf 1035922479140667399) (lf 1153043562746331192) (lf 10404224882845061103626)) (node (lf 34638710399019) (lf 15435874358) (lf 34638710399019) (lf 34638710399019)) (node (lf 1549304248486510616) (lf 1022421581634715708) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141303956283609) (lf 828744798566563862) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 55528894341157) (lf 117658348077086) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228358193) (lf 136353267253326) (lf 4228358193) (lf 4228358193)) (node (lf 1144036915530023070) (lf 7969669056758351577100) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3416479) (lf 1153042460952985622) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3350935) (lf 7674728328156437577760) (lf 1597579)) (node (lf 6936768500368374268044) (lf 11677384750) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 1022439170599796748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 6936696425724523053070) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 3391851) (lf 7305757426680649449520) (lf 2214731789)) (node (lf 31339638464533) (lf 8412679166894570913844) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728707) (lf 1044959918857977888) (lf 1728707) (lf 1728707)) (node (lf 9224480056518695862450) (lf 990879885126008852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165851) (lf 12482723847) (lf 1153030369009254462) (lf 52229017165851)) (node (lf 4094124077) (lf 9298086856935755857978) (lf 4094124077) (lf 4094124077)) (node (lf 122610379350227) (lf 1022431477373730878) (lf 122610379350227) (lf 122610379350227)) (node (lf 2072827) (lf 8191075027137100775446) (lf 2072827) (lf 2072827))) (node (node (lf 88858040197222780681601030) (lf 6641611587432091074604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624713411) (lf 139652339056726) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 6789194529629104635916) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211535) (lf 828759092217905178) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204805) (lf 3375437) (lf 7674638258362913259556) (lf 204805)) (node (lf 91277957943850287122169870) (lf 117659421818926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 140754333843470) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 7674638246268285353998) (lf 7584211047) (lf 7584211047))) (node (node (lf 115460667523219) (lf 3424633) (lf 1153030368069730352) (lf 115460667523219)) (node (lf 1098981675520925860) (lf 8486529193584326639668) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134154915823812) (lf 1022420480646676518) (lf 134154915823812) (lf 134154915823812)) (node (lf 16443547829) (lf 936845484885409812) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282391) (lf 917511) (lf 1153040265822011472) (lf 105014166282391)) (node (lf 16980091061) (lf 9371972912422530613306) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 1022439175163199568) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 7674638250666331865110) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825606697) (lf 11543167020) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 9371981937213971415130) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1153024868095590412) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162395) (lf 140750105313306) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13624270987) (lf 3178841) (lf 1153040262869221412) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 9372080992216517935150) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609573945487) (lf 127558583386132) (lf 122609573945487) (lf 122609573945487)) (node (lf 62129856913457) (lf 1153025967741452302) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14362534034) (lf 3408255) (lf 7305766438277950718008) (lf 14362534034)) (node (lf 3825655849) (lf 13690830902) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881943) (lf 1044959919931719728) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 140750642249748) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214846481) (lf 783713204097630238) (lf 2214846481) (lf 2214846481)) (node (lf 69823216705591) (lf 138552156323916) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913148743045081579550) (lf 7674485122781442850828) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 9445881521099734106334) (lf 8191210135125922136086) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12550791339) (lf 9298122878036193493036) (lf 12550791339) (lf 12550791339)) (node (lf 1712325) (lf 17046683760) (lf 1712325) (lf 1712325)) (node (lf 136904835916005) (lf 675618010907705358) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162407) (lf 6493992592248802672672) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 7969822190140798730272) (lf 155655)) (node (lf 95119232770189) (lf 7527082325669036064814) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 124805710831654) (lf 13893197963) (lf 13893197963)) (node (lf 1941675) (lf 8191029986742780477454) (lf 1941675) (lf 1941675))) (node (node (lf 96217938911371) (lf 3424613) (lf 1153049059096592422) (lf 96217938911371)) (node (lf 3959857203) (lf 9371783757939645825076) (lf 3959857203) (lf 3959857203)) (node (lf 1513254010252525584) (lf 1022407286104293408) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007267) (lf 140747554865172) (lf 2007267) (lf 2007267))) (node (node (lf 14832607393) (lf 1144008871808172039) (lf 1153025970828460092) (lf 14832607393)) (node (lf 94905178124558541550600218) (lf 17046683702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711885015) (lf 936852083230507068) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185305) (lf 990874387567820822) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 99517413499043) (lf 9298140884738121613342) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228259873) (lf 9298185947122674466894) (lf 4228259873) (lf 4228259873)) (node (lf 843875) (lf 792710503452590092) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 828750296124751898) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106663500726410) (lf 3473729) (lf 8191291205416773091360) (lf 106663500726410)) (node (lf 8707709974640019669132) (lf 1144009971319881774) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 124804099424270) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 8560009904213916385294) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 3408241) (lf 8191201142220318539824) (lf 5436088337)) (node (lf 93091568007182266614972436) (lf 9298122882434240004148) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14430134419) (lf 1022413883442593828) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 792723697592205332) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121423) (lf 13690830855) (lf 1153035866567475262) (lf 34636831121423)) (node (lf 68723570860077) (lf 9150548933142830039098) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126021967399051466) (lf 140752723623998) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2072701) (lf 7674584207470803320854) (lf 2072701) (lf 2072701))) (node (node (lf 11678310562) (lf 8486285994806401679404) (lf 11678310562) (lf 11678310562)) (node (lf 1613893) (lf 9150621006130030886998) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 7674638245168773726220) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 972874282441244698) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740061028098951397380) (lf 3440975) (lf 6936804524210208047140) (lf 9740061028098951397380)) (node (lf 105015240155303) (lf 8486484154289517969454) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 124805575901204) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735143) (lf 1153018271159943182) (lf 8523735143) (lf 8523735143))) (node (node (lf 1243022085866012676) (lf 3539321) (lf 8560226095687728234544) (lf 1243022085866012676)) (node (lf 31339772698647) (lf 9298194940028278063156) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721043) (lf 1022431475763118118) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147495) (lf 1044931877552914452) (lf 8121147495) (lf 8121147495))) (node (node (lf 122608365609119) (lf 17046683655) (lf 1153049061915164752) (lf 122608365609119)) (node (lf 4228341815) (lf 9372080998813587701818) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 1022439175700070488) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 6936804516513626652694) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3154485291) (lf 102266124582956) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 9372081016405773746266) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870067985174806694) (lf 7674728317161321299980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408159) (lf 936856480001851418) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9887797105876965343236) (lf 3293529) (lf 8560081975002093977638) (lf 9887797105876965343236)) (node (lf 62125695688749) (lf 963869282075590708) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439694991) (lf 1022424877619511318) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488510992432) (lf 1153030365788028942) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797335) (lf 3539327) (lf 7674728341350577111096) (lf 2214797335)) (node (lf 66524279136281) (lf 1135020364117164086) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804653068439) (lf 1022421581366280248) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528305946681) (lf 972891874627551252) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 2617548835) (lf 918821190502891550) (lf 2617548835) (lf 2617548835)) (node (lf 34638307647519) (lf 9371972922318135263308) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202699612375) (lf 720652908340871180) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 8191237156723686408214) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6862972516324592599178) (lf 9298140892434703007788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1908945) (lf 9150621013826612281444) (lf 1908945) (lf 1908945)) (node (lf 136355080093924) (lf 846754799297921038) (lf 136355080093924) (lf 136355080093924)) (node (lf 3326247) (lf 6494001599448057430048) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3178809) (lf 7674692299359418548256) (lf 286731)) (node (lf 130304007577765) (lf 98967723868206) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1022405085738827788) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 792711602964217870) (lf 1859787) (lf 1859787))) (node (node (lf 95668115988618) (lf 3424615) (lf 7674674293757002055728) (lf 95668115988618)) (node (lf 12148170899) (lf 7896134304032744914996) (lf 12148170899) (lf 12148170899)) (node (lf 14027440332) (lf 846764697520144416) (lf 14027440332) (lf 14027440332)) (node (lf 2023635) (lf 127550328356884) (lf 2023635) (lf 2023635))) (node (node (lf 14765490336) (lf 918833285130780679) (lf 8560226102284798001212) (lf 14765490336)) (node (lf 105015911276715) (lf 1135043453861691446) (lf 105015911276715) (lf 105015911276715)) (node (lf 52233044189211) (lf 999902478013808700) (lf 52233044189211) (lf 52233044189211)) (node (lf 9445854497302812360920) (lf 6493974572352735019030) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 98967590576290) (lf 136350046027806) (lf 98967590576290) (lf 98967590576290)) (node (lf 3825606689) (lf 9372081009808703979598) (lf 3825606689) (lf 3825606689)) (node (lf 1892579) (lf 6493974566855176880140) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 990879885126008858) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3227973) (lf 8191345248612301635616) (lf 565253)) (node (lf 26941189349391) (lf 9371783754641110941742) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306960629957) (lf 846754801915494414) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484325) (lf 7305658328797149446158) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111379) (lf 3506545) (lf 7969849220534656024624) (lf 1812111379)) (node (lf 103915996995749) (lf 9298140896832749518900) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564352197) (lf 1022424878559035428) (lf 14564352197) (lf 14564352197)) (node (lf 16980582645) (lf 936839987327189012) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915351) (lf 13825064967) (lf 1153035866970128452) (lf 52228882915351)) (node (lf 68723570810925) (lf 9298140900131284402234) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605901) (lf 1022439174357893188) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020088513050138345532) (lf 7674593214670058078230) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 126455515504802) (lf 6862999537914772619308) (lf 126455515504802) (lf 126455515504802)) (node (lf 1459221259950268420) (lf 125358956118106) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 1892455) (lf 1153018271025725452) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 846777889042399258) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2885787659) (lf 3260753) (lf 8191201135623248773156) (lf 2885787659)) (node (lf 96218744414351) (lf 126455514972206) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 103360737280020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735087) (lf 8560117990604973473806) (lf 8523735087) (lf 8523735087))) (node (node (lf 30238650327059) (lf 3391869) (lf 1153042462697816112) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 9372062981116543303732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775720983) (lf 140752723427366) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 972878680487821332) (lf 8523800663) (lf 8523800663))) (node (node (lf 122608365592719) (lf 6420241643651337650206) (lf 1153049062720471132) (lf 122608365592719)) (node (lf 4228309039) (lf 963882477960216652) (lf 4228309039) (lf 4228309039)) (node (lf 52232909938719) (lf 1044959923018727518) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358953199) (lf 8560117995003019984918) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 3959808043) (lf 8043699245025388494892) (lf 3959808043) (lf 3959808043)) (node (lf 118211393151171) (lf 138553766936676) (lf 118211393151171) (lf 118211393151171)) (node (lf 66528037642343) (lf 8191291194421656813580) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244321) (lf 1044949469739221018) (lf 3244321) (lf 3244321)))) (node (node (node (lf 112711552835723) (lf 3440987) (lf 1153022670817132582) (lf 112711552835723)) (node (lf 3288703017) (lf 1035926877187260468) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 1130525562327777302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 1153042460416114702) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 810742494416699397) (lf 8117504242315940200504) (lf 3825410069)) (node (lf 8120639513) (lf 1035945568885194806) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 1022431476971077688) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466033208) (lf 1044953867785797652) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11476967587) (lf 837756399626174494) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866543) (lf 117661569302606) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612319) (lf 855760899175251980) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304291885304) (lf 1153030366324899862) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 26941055082509) (lf 11543642156) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1144039658134306916) (lf 5302231115) (lf 5302231115)) (node (lf 893003) (lf 972855590743343118) (lf 893003) (lf 893003)) (node (lf 3457325) (lf 7010555469509138186272) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3440955) (lf 7674701306558673305632) (lf 548899)) (node (lf 103915460010125) (lf 9371756733043346669614) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140365) (lf 846753702403866636) (lf 51132727140365) (lf 51132727140365)) (node (lf 9224444023323630321834) (lf 999877188910268430) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1140973581) (lf 3178857) (lf 8560118009296671146032) (lf 1140973581)) (node (lf 1482805) (lf 927840486801653812) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1022431475360464928) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 828750296124751892) (lf 2056371) (lf 2056371))) (node (node (lf 1302559) (lf 1116991671687872519) (lf 1153042463503122492) (lf 1302559)) (node (lf 1126003273486450858) (lf 918836586081779770) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 104576584825608357357961242) (lf 140752723607612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1024123) (lf 7305631311597431685142) (lf 1024123) (lf 1024123))) (node (node (lf 125356406571173) (lf 9150611968144450551838) (lf 125356406571173) (lf 125356406571173)) (node (lf 1441184869865881632) (lf 126458199326806) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 57731139018789) (lf 1153009474932572172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244301) (lf 792723697592205338) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3211591) (lf 1153049058693939232) (lf 581639)) (node (lf 34637904994319) (lf 927837188266770478) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707800064226900869260) (lf 1022425976594284558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 6936768483318561112078) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570224147) (lf 3539315) (lf 8560172052492199690288) (lf 5570224147)) (node (lf 9002857885867424759972) (lf 12080513076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443449541) (lf 140752723410980) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 846773490995822612) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882882575) (lf 1135026961187028997) (lf 1153035867104346182) (lf 52228882882575)) (node (lf 12685107373) (lf 12483166266) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 1022435875957178438) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 6789194535126662774806) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7046766631) (lf 98967589650476) (lf 7046766631) (lf 7046766631)) (node (lf 15369543875) (lf 138553095848026) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 7231970430594467725324) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227927) (lf 1044936275599491098) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9597722763) (lf 3424599) (lf 1153030367264423972) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 139649654702126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644899552838074382) (lf 124808529051668) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 8560136005003482988558) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 3506557) (lf 7674692312553558081592) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 981886979388424246) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 1130506872374657072) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1044938474622779412) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581619609742) (lf 774706004842872862) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341871) (lf 125358016593996) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418639) (lf 5903597691702104670220) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304358887615) (lf 8560136009401529499670) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11611234467) (lf 113261241024556) (lf 11611234467) (lf 11611234467)) (node (lf 1630405) (lf 138553901154406) (lf 1630405) (lf 1630405)) (node (lf 62129454227497) (lf 1153040261258608652) (lf 62129454227497) (lf 62129454227497)) (node (lf 3195173) (lf 140752253059098) (lf 3195173) (lf 3195173)))) (node (node (node (lf 25840603766799) (lf 3244381) (lf 8560145025396877279270) (lf 25840603766799)) (node (lf 7583703081) (lf 1144013269854765108) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 124806918242330) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974947) (lf 738672804676943892) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 11543085061) (lf 1153040264211398712) (lf 5973155865)) (node (lf 16644513972) (lf 1035947767908483126) (lf 16644513972) (lf 16644513972)) (node (lf 1777753) (lf 1044959920468590648) (lf 1777753) (lf 1777753)) (node (lf 141303956299961) (lf 1044957166320730132) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8338730055520019054755) (lf 113260301500446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139650796044462) (lf 9298140911126400680014) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699514015) (lf 1044912086343385100) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162371) (lf 8560226081394077073430) (lf 3162371) (lf 3162371))) (node (node (lf 90673421238059478307651620) (lf 9371972904725949218860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 1144040757645934694) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 5903633721598635327502) (lf 909355) (lf 909355)) (node (lf 3457327) (lf 7969786161343779700768) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 6936804522011184791584) (lf 155653)) (node (lf 103915728511147) (lf 9372080991117006307372) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980235) (lf 1144052852273938544) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 7231799294908138962958) (lf 1958125) (lf 1958125))) (node (node (lf 81605370651179753903570950) (lf 3514795) (lf 1153035864956862502) (lf 81605370651179753903570950)) (node (lf 1450156) (lf 8412553066105004310580) (lf 1450156) (lf 1450156)) (node (lf 62127843434513) (lf 124808529051674) (lf 62127843434513) (lf 62127843434513)) (node (lf 679987) (lf 972859988789870612) (lf 679987) (lf 679987))) (node (node (lf 10404368998033136959498) (lf 94565516541959) (lf 1153049060304551992) (lf 10404368998033136959498)) (node (lf 34638710399003) (lf 917558) (lf 34638710399003) (lf 34638710399003)) (node (lf 1549304248486510616) (lf 882808887701962812) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 141303956283577) (lf 846759197344481302) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88253503491431971867082756) (lf 9150548917749667250206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228358177) (lf 138552290541646) (lf 4228358177) (lf 4228358177)) (node (lf 1144036915261587614) (lf 8191029985643268849676) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3514795) (lf 8560289131788860375062) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3375425) (lf 7674737335355692335136) (lf 1335443)) (node (lf 8707709976289488486564) (lf 1035923578652377134) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 1044959917515800588) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 7010483402019495477262) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288473613) (lf 3457387) (lf 7674692308155511570480) (lf 3288473613)) (node (lf 33538661720085) (lf 8486466143189543338036) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728659) (lf 1130531060557086752) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 999887084514967572) (lf 2007157) (lf 2007157))) (node (node (lf 18144022421519) (lf 102262098051079) (lf 7969930293024530235454) (lf 18144022421519)) (node (lf 8389107771) (lf 117660227125306) (lf 8389107771) (lf 8389107771)) (node (lf 122610379350219) (lf 1022439173955239998) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089211) (lf 8560009908611962896406) (lf 2089211) (lf 2089211))) (node (node (lf 88859811084653856798556166) (lf 6862972516317008347180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 8486529212276024311894) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 6936768482219049484300) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244303) (lf 846773490995822618) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204817) (lf 3457357) (lf 8191147092427720228900) (lf 204817)) (node (lf 91277957943850287122137102) (lf 9150548926545760272430) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784587) (lf 124804636262420) (lf 52232238784587) (lf 52232238784587)) (node (lf 8523751535) (lf 7969786151448175050766) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182836929063844724740) (lf 3449251) (lf 7969930285327948841008) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 1026919678603984948) (lf 31339772796967) (lf 31339772796967)) (node (lf 134155184259268) (lf 1022421580158320678) (lf 134155184259268) (lf 134155184259268)) (node (lf 2007221) (lf 972874282441244692) (lf 2007221) (lf 2007221))) (node (node (lf 122606352326807) (lf 16912449541) (lf 8191345275000580702288) (lf 122606352326807)) (node (lf 16980091053) (lf 1135009369001164858) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1044959922079203408) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 7969786155846221561878) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7046832169) (lf 94565516623916) (lf 7046832169) (lf 7046832169)) (node (lf 56630687948871) (lf 1135026961187209306) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394310) (lf 7231979437793722482700) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 999903577189629978) (lf 3195163) (lf 3195163)))) (node (node (node (lf 909820592747806859) (lf 3211609) (lf 1153049058962374692) (lf 909820592747806859)) (node (lf 8781505959233624260750) (lf 837768490630168628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 138004279394324) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 7674728318260832927758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14362591383) (lf 3441023) (lf 7674701319752812838968) (lf 14362591383)) (node (lf 3825655833) (lf 112157702848566) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 140752723509296) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 936857579513495572) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297054836638023696) (lf 6862999530218191224862) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 34638576082975) (lf 139651667968076) (lf 34638576082975) (lf 34638576082975)) (node (lf 12913288357382577569822) (lf 1152999579327774732) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 9445881521099734106302) (lf 8560145016600784257046) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745452171) (lf 9371909854331165917228) (lf 11745452171) (lf 11745452171)) (node (lf 1777861) (lf 138555109113976) (lf 1777861) (lf 1777861)) (node (lf 15638257893) (lf 78067070566414) (lf 15638257893) (lf 15638257893)) (node (lf 3211559) (lf 7674584212968361459744) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286727) (lf 3424567) (lf 8191183119025716002848) (lf 286727)) (node (lf 103915460059277) (lf 7600869301964008489006) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 138001326563388) (lf 14698504387) (lf 14698504387)) (node (lf 1958115) (lf 8559964868217642598414) (lf 1958115) (lf 1958115))) (node (node (lf 113810124955787) (lf 3457381) (lf 6936804530807277813808) (lf 113810124955787)) (node (lf 3959873587) (lf 8043699249423435006004) (lf 3959873587) (lf 3959873587)) (node (lf 1513271052884099088) (lf 1022408385615937568) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 2007251) (lf 87963077918740) (lf 2007251) (lf 2007251))) (node (node (lf 14832607373) (lf 11677319173) (lf 1153029269363392572) (lf 14832607373)) (node (lf 94905178124557991190806554) (lf 126451354222646) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885015) (lf 1022431477239513148) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185273) (lf 999881586956779542) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 125905692565667) (lf 125354929586206) (lf 125905692565667) (lf 125905692565667)) (node (lf 4094107697) (lf 9298194954321929224270) (lf 4094107697) (lf 4094107697)) (node (lf 811075) (lf 882782497342177292) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 846764694902669338) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3522881) (lf 8560226086891635212320) (lf 106501)) (node (lf 8707709976289488437388) (lf 102266258800686) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 1022405085873045518) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 1153009475066789902) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436219409) (lf 3441009) (lf 8560136023695180660784) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 9371909858729212428340) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 1022418281489170468) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 882795691481792532) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 1035940071326973957) (lf 1153042463637340222) (lf 52229017165839)) (node (lf 4094074925) (lf 9298122885732774887482) (lf 4094074925) (lf 4094074925)) (node (lf 1126020867820241098) (lf 1022425980218163268) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 14020088513050675347548) (lf 8191093041535610290198) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 126455515504802) (lf 783720900679024684) (lf 126455515504802) (lf 126455515504802)) (node (lf 55530505150531) (lf 9298194958719975735382) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229092) (lf 7969786150348663422988) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 999895880608120858) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1138699) (lf 3457359) (lf 7674674287159932289060) (lf 1138699)) (node (lf 97318524477583) (lf 981880383795314734) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 124805710135316) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449927759) (lf 7010591488410552565774) (lf 7449927759) (lf 7449927759))) (node (node (lf 1243022086067363844) (lf 3187075) (lf 1153035865627951152) (lf 1243022086067363844)) (node (lf 34638307581975) (lf 9371981916323250487348) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587207) (lf 1022435873809694758) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 140749299908628) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014031999119) (lf 125351842578439) (lf 1153042465382170712) (lf 105014031999119)) (node (lf 4228341807) (lf 113263388508236) (lf 4228341807) (lf 4228341807)) (node (lf 1826911) (lf 1130525566756962392) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 7010591492808599076886) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3020251171) (lf 837764096207568940) (lf 3020251171) (lf 3020251171)) (node (lf 12027736550504854511622) (lf 126459138850916) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1908841) (lf 1153029266142167052) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 972891874627551258) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9887797121270329483268) (lf 3342681) (lf 1153018272770555942) (lf 9887797121270329483268)) (node (lf 3288719401) (lf 981883680853508148) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 1022425977131155478) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510795824) (lf 8560226076996030562318) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3825410071) (lf 10603446277) (lf 8560172056890246201400) (lf 3825410071)) (node (lf 3825639465) (lf 1144027563506122806) (lf 3825639465) (lf 3825639465)) (node (lf 135804116066455) (lf 1022424879901212728) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 1044949469739221012) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422855203) (lf 963857187447685150) (lf 3422855203) (lf 3422855203)) (node (lf 69823216672815) (lf 1035940071998275660) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245099679) (lf 738667307118788620) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304359002361) (lf 7674737329858134196246) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1417261) (lf 9371927868729675431980) (lf 1417261) (lf 1417261)) (node (lf 1908953) (lf 9298194966416557129828) (lf 1908953) (lf 1908953)) (node (lf 909421) (lf 855761998686879758) (lf 909421) (lf 909421)) (node (lf 3375405) (lf 8560036935707285307424) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 8191201133424225517600) (lf 548875)) (node (lf 103915728511117) (lf 8486313017503677579310) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 1022408384273760268) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 855761998686928910) (lf 1859755) (lf 1859755))) (node (node (lf 113260302033034) (lf 3457383) (lf 7969822198936891752496) (lf 113260302033034)) (node (lf 12550824099) (lf 8043708256622689763380) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1022420480244023328) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 17180082196) (lf 2023603) (lf 2023603))) (node (node (lf 120958896832652) (lf 12080021509) (lf 1153035866433257532) (lf 120958896832652)) (node (lf 9224227824150620029098) (lf 1144050653250650166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905947) (lf 1044938474623098940) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854497302812360888) (lf 6789122477532624715798) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125355869642914) (lf 138549069316126) (lf 125355869642914) (lf 125355869642914)) (node (lf 1441185969646010416) (lf 119861129461846) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1859779) (lf 6789122472035066576908) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 999887084514967578) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3260741) (lf 1153042461624074272) (lf 122887)) (node (lf 34637904994343) (lf 112161863598126) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793800333) (lf 1022420479036063758) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 7674593210272011567118) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422724115) (lf 3359091) (lf 1153025970023153712) (lf 3422724115)) (node (lf 103916265447589) (lf 9371927873127721943092) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832787653) (lf 1022431475628900388) (lf 14832787653) (lf 14832787653)) (node (lf 16712114405) (lf 1044926379994693652) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636696870927) (lf 113257214492679) (lf 1153049061109858372) (lf 34636696870927)) (node (lf 103916399665325) (lf 9371927876426256826426) (lf 103916399665325) (lf 103916399665325)) (node (lf 191321265094732) (lf 1044959921273897028) (lf 191321265094732) (lf 191321265094732)) (node (lf 114852565098911132447113276) (lf 8191102048734865047574) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2751782949) (lf 7527082324569524437036) (lf 2751782949) (lf 2751782949)) (node (lf 1614019) (lf 126458467762266) (lf 1614019) (lf 1614019)) (node (lf 57731273252903) (lf 7674674273965792755724) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326229) (lf 855785088431357978) (lf 3326229) (lf 3326229)))) (node (node (node (lf 5033271307) (lf 3342673) (lf 1153024869706203172) (lf 5033271307)) (node (lf 105015105904783) (lf 11677859886) (lf 105015105904783) (lf 105015105904783)) (node (lf 100948774286038799349235726) (lf 124807186710548) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 1153022669206519822) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832447049751) (lf 3416479) (lf 1153043562209460272) (lf 47832447049751)) (node (lf 93696104703966975552176150) (lf 9372080995515052818484) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 1022418282294476848) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1044936275599491092) (lf 8523800631) (lf 8523800631))) (node (node (lf 855771900802154638) (lf 6641602572536254922782) (lf 1153049062854688862) (lf 855771900802154638)) (node (lf 4228309023) (lf 119860458373196) (lf 4228309023) (lf 4228309023)) (node (lf 69825364451407) (lf 140753059471464) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304358953183) (lf 1153022669743390742) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3959775267) (lf 112161729380396) (lf 3959775267) (lf 3959775267)) (node (lf 127007486173379) (lf 139653278580836) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129454243881) (lf 8560226075896518934540) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277089) (lf 140751447654426) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13758734477) (lf 3473755) (lf 7674692302657953431590) (lf 13758734477)) (node (lf 62125695672361) (lf 98963563135028) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191291231262545068174) (lf 1044959918186889238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958563) (lf 1153043559927758862) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 810742494416699399) (lf 8191291218610912624696) (lf 5972893717)) (node (lf 94300641405253634983526424) (lf 1117010363385823286) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9076770979996205891734) (lf 1130517868027969592) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543862660726840) (lf 140751984590868) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12013838499) (lf 9297996769550045495326) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866527) (lf 9150548944137946316878) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699579599) (lf 891789696731086860) (lf 140202699579599) (lf 140202699579599)) (node (lf 17249059068) (lf 7969930271034297679894) (lf 17249059068) (lf 17249059068))) (node (node (lf 33538393350157) (lf 136350985551916) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167996995) (lf 9298276031209849946212) (lf 5167996995) (lf 5167996995)) (node (lf 892971) (lf 1044913185855012878) (lf 892971) (lf 892971)) (node (lf 3522861) (lf 7231916398394055458848) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 8117423164328507850784) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 918829986595913774) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458639373) (lf 1022424876948422668) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 140747018027022) (lf 1941613) (lf 1941613))) (node (node (lf 2214731791) (lf 3260777) (lf 1153022671488221232) (lf 2214731791)) (node (lf 31339638579237) (lf 9298086853637220974644) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107586579) (lf 1130517866417356832) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 882793492458504212) (lf 1859795) (lf 1859795))) (node (node (lf 18144022454295) (lf 1144013269854748679) (lf 1153043563014766652) (lf 18144022454295)) (node (lf 1126004372998078634) (lf 9298077849736501100602) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608357357895706) (lf 140754334220348) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1040507) (lf 7674566193072293806102) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 9150620975343705309214) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 14362214486) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 7231862344203410636812) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260685) (lf 936838887815544858) (lf 3260685) (lf 3260685)))) (node (node (node (lf 139271) (lf 3227975) (lf 6789194542823244169252) (lf 139271)) (node (lf 61026184060943) (lf 9298086850338686091310) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132620) (lf 1022431474152505358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 7010555459613533536270) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570256915) (lf 3252619) (lf 1153029268558086192) (lf 5570256915)) (node (lf 1098981675520925874) (lf 136351522422836) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269854691524) (lf 1022413883576811558) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072821) (lf 855780690384781332) (lf 2072821) (lf 2072821))) (node (node (lf 86441664369572614550798358) (lf 1135026961187028999) (lf 1153042464174211142) (lf 86441664369572614550798358)) (node (lf 16980091067) (lf 136351925076026) (lf 16980091067) (lf 16980091067)) (node (lf 1810651) (lf 1022439174492110918) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345131228) (lf 6936768487716607623190) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3288670245) (lf 810742498443296812) (lf 3288670245) (lf 3288670245)) (node (lf 1679557) (lf 139652607492186) (lf 1679557) (lf 1679557)) (node (lf 135805324288167) (lf 7674692288364302270476) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277079) (lf 140749836845082) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11476770955) (lf 3473751) (lf 8560226089090658467876) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 9298194936729743179822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 124809065988116) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 1153024868229808142) (lf 17114718415) (lf 17114718415))) (node (node (lf 118208171532435) (lf 3539325) (lf 8191201146618365050936) (lf 118208171532435)) (node (lf 3825655861) (lf 12482723894) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 1022424879364341808) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114800375) (lf 140750105313300) (lf 17114800375) (lf 17114800375))) (node (node (lf 999903581552427150) (lf 9297933719155262193694) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341855) (lf 126457528238156) (lf 8523341855) (lf 8523341855)) (node (lf 52232641437727) (lf 6493893502061884063756) (lf 52232641437727) (lf 52232641437727)) (node (lf 141304358756543) (lf 1153024868766679062) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12550774955) (lf 927836088755142700) (lf 12550774955) (lf 12550774955)) (node (lf 1712327) (lf 139653412798566) (lf 1712327) (lf 1712327)) (node (lf 66528037642281) (lf 1153042460281896972) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 1044957166320730138) (lf 3227941) (lf 3227941)))) (node (node (node (lf 43432789811215) (lf 3342685) (lf 1153025969352065062) (lf 43432789811215)) (node (lf 7583703057) (lf 7600896326860307644468) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 103360737280026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974931) (lf 792716001010696212) (lf 974931) (lf 974931))) (node (node (lf 50031738740763) (lf 11543085063) (lf 8560280143281303289912) (lf 50031738740763)) (node (lf 2031801) (lf 1117012562409111606) (lf 2031801) (lf 2031801)) (node (lf 66526426882073) (lf 1130531062167699512) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 140753058463764) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1351717) (lf 8486430102297896402974) (lf 1351717) (lf 1351717)) (node (lf 139650796044446) (lf 125358150811726) (lf 139650796044446) (lf 139650796044446)) (node (lf 1144036915530088654) (lf 140746883760140) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195139) (lf 1153035863883120662) (lf 3195139) (lf 3195139))) (node (node (lf 90673421184014633310388236) (lf 9298194935630231552044) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107521091) (lf 9298276032309361573990) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 6493929531958414721038) (lf 811083) (lf 811083)) (node (lf 3522863) (lf 8117360113933724549152) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 7010591498306157215776) (lf 548869)) (node (lf 97318390292621) (lf 810743594062610478) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198019) (lf 9372081032898448162936) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 7305586271203111387150) (lf 1941731) (lf 1941731))) (node (node (lf 81605370723237347941498886) (lf 3375461) (lf 8560262118987189125158) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 837768494254080052) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 124809065988122) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 999881586956746772) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894349) (lf 1116987273641295879) (lf 7305766440476973973564) (lf 12684894349)) (node (lf 94905178124558541550665770) (lf 16643981366) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 189124053770264) (lf 1022424880169648188) (lf 189124053770264) (lf 189124053770264)) (node (lf 136905641238745) (lf 855766396733440022) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274378863047984037892) (lf 9298122870339612098590) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228325425) (lf 139651802185806) (lf 4228325425) (lf 4228325425)) (node (lf 9371950412022486253726) (lf 8559964867118130970636) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3547567) (lf 1153049058022850582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3408193) (lf 7969930276531855818784) (lf 1597587)) (node (lf 8707655931444491223180) (lf 95665028251694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 140754333827084) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 7674566188674247294990) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 3285391) (lf 7969840213335401267248) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 963869283820683316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698602707) (lf 140752723378208) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 1044923081459761172) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636831121431) (lf 1144016568389681159) (lf 8117504245614475083838) (lf 34636831121431)) (node (lf 33539064504365) (lf 8486466146488078221370) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675210) (lf 1044959920871243838) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 1153009475603660822) (lf 2056411) (lf 2056411))) (node (node (lf 88859811120685952419553286) (lf 8043564137036567134252) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14161600707) (lf 9150611998930776129622) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 7231916387398939181068) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260687) (lf 855780690384781338) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335889) (lf 3359055) (lf 8560081973902582349860) (lf 335889)) (node (lf 91277957943849737030778894) (lf 9298122879135705120814) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139599) (lf 15233925140) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 8191147080333092323342) (lf 7584211023) (lf 7584211023))) (node (node (lf 1243006692703223812) (lf 3473785) (lf 8117504237917893689392) (lf 1243006692703223812)) (node (lf 34638441930791) (lf 9298185932829023305780) (lf 34638441930791) (lf 34638441930791)) (node (lf 134155184308420) (lf 1022424878693253158) (lf 134155184308420) (lf 134155184308420)) (node (lf 2023543) (lf 990888681219162132) (lf 2023543) (lf 2023543))) (node (node (lf 105014166282383) (lf 16912449543) (lf 1153042464845299792) (lf 105014166282383)) (node (lf 1135011022429913260) (lf 1144016568390123578) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810637) (lf 140751447810128) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 8191147084731138834454) (lf 2089087) (lf 2089087))) (node (node (lf 7046897705) (lf 7527109346167288709164) (lf 7046897705) (lf 7046897705)) (node (lf 12027664488512300269574) (lf 1144034160576168026) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 7674701295563557027852) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 1044939574134423578) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155085) (lf 3227993) (lf 6789194543922755797030) (lf 1155085)) (node (lf 1450033) (lf 918833285130797108) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 846759199962005526) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129454063665) (lf 1153029266276384782) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117658348609682) (lf 3473791) (lf 8560145035292481929272) (lf 117658348609682)) (node (lf 8120639543) (lf 981897974504865846) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 846777891659677752) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 999907975236206612) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319070) (lf 98966650126366) (lf 1319070) (lf 1319070)) (node (lf 69823216705583) (lf 8486529206778466173004) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357382309134366) (lf 675616911396077580) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 9445881521099733975230) (lf 1153025968278323222) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12550758563) (lf 119858310889516) (lf 12550758563) (lf 12550758563)) (node (lf 1908933) (lf 139654620758136) (lf 1908933) (lf 1908933)) (node (lf 16712016103) (lf 720654007852498958) (lf 16712016103) (lf 16712016103)) (node (lf 3227943) (lf 8560027928508030550048) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548871) (lf 3473719) (lf 8560118000500578123808) (lf 548871)) (node (lf 103915728511141) (lf 7896017207143898185774) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504331) (lf 1022395190134030348) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 1153003977508569102) (lf 1958091) (lf 1958091))) (node (node (lf 113811198697611) (lf 3359079) (lf 7010591507102250238000) (lf 113811198697611)) (node (lf 12550840499) (lf 112162266251316) (lf 12550840499) (lf 12550840499)) (node (lf 1513271052884082704) (lf 1022413883174158368) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 2007219) (lf 96760244682772) (lf 2007219) (lf 2007219))) (node (node (lf 12617777292) (lf 11677319175) (lf 1153030368875036732) (lf 12617777292)) (node (lf 105016045559987) (lf 1135033558256894006) (lf 105016045559987) (lf 105016045559987)) (node (lf 2040025) (lf 972880880249536572) (lf 2040025) (lf 2040025)) (node (lf 141303956054201) (lf 1044917583901573142) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 125906229436579) (lf 126454441230366) (lf 125906229436579) (lf 125906229436579)) (node (lf 4094107681) (lf 1135020364117442638) (lf 4094107681) (lf 4094107681)) (node (lf 811043) (lf 936825693675929612) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 855771894291628058) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3547567) (lf 1153035864554209312) (lf 172037)) (node (lf 1433647) (lf 8412553062806469427246) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1022408384407977998) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 6493992582353198022670) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 3457393) (lf 1153024870511509552) (lf 1204243)) (node (lf 103916265447603) (lf 119858847760436) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698569875) (lf 846766896543399972) (lf 14698569875) (lf 14698569875)) (node (lf 8389566517) (lf 936838887815544852) (lf 8389566517) (lf 8389566517))) (node (node (lf 17044242358287) (lf 112157702848519) (lf 1153043563148984382) (lf 17044242358287)) (node (lf 8389107765) (lf 119859250413626) (lf 8389107765) (lf 8389107765)) (node (lf 1126021967331868874) (lf 1022431477776384068) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14020088513050675347516) (lf 8560027923010472411158) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15436406946) (lf 9297942734051098345516) (lf 15436406946) (lf 15436406946)) (node (lf 1459208065340948484) (lf 1144031961552912470) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 9003056068993060733092) (lf 8191147079233580695564) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 1044931877552914458) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1006739467) (lf 3490127) (lf 8560118002699601379364) (lf 1006739467)) (node (lf 105015240155279) (lf 9298140893534214635566) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104534031) (lf 124806381305876) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449927727) (lf 7674674275065304383502) (lf 7449927727) (lf 7449927727))) (node (node (lf 1237015) (lf 3219847) (lf 8191327243009885143088) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 1144013269855240244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106587159) (lf 1022439172344627238) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147447) (lf 855785088431357972) (lf 8121147447) (lf 8121147447))) (node (node (lf 122606218043535) (lf 126451354222599) (lf 1153049062452035672) (lf 122606218043535)) (node (lf 4228341791) (lf 927853680941187148) (lf 4228341791) (lf 4228341791)) (node (lf 52232909938767) (lf 1044959922616074328) (lf 52232909938767) (lf 52232909938767)) (node (lf 14093884496544365527102) (lf 7674674279463350894614) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3959791659) (lf 9297996777246626889772) (lf 3959791659) (lf 3959791659)) (node (lf 15503777987) (lf 15301738596) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243941) (lf 7969930265536739541004) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178785) (lf 990906273405468698) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11610988683) (lf 3359067) (lf 7674674288259443916838) (lf 11610988683)) (node (lf 3288719377) (lf 12080037940) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 1022435872735952918) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488242360368) (lf 1153035863346249742) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5972893719) (lf 10603446279) (lf 1153029269094957112) (lf 5972893719)) (node (lf 3825639449) (lf 981902372551442486) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571270) (lf 1022425979412856888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164312) (lf 140751447654420) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2886000675) (lf 10603642910) (lf 2886000675) (lf 2886000675)) (node (lf 69823216672799) (lf 9150621000632472748108) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612367) (lf 792710503452540940) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304291885304) (lf 8191246163922941165590) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044953874766020804) (lf 9371981942711529554020) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 893027) (lf 882783596853755918) (lf 893027) (lf 893027)) (node (lf 3391789) (lf 6789194540624220913696) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 8560136014899087638560) (lf 286739)) (node (lf 130304812916909) (lf 810743597954924590) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140421) (lf 792710506875322380) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056363) (lf 936826793187557390) (lf 2056363) (lf 2056363))) (node (node (lf 113261375774858) (lf 3506535) (lf 8117396151526836600880) (lf 113261375774858)) (node (lf 12550824083) (lf 113261777895476) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022424878290599968) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 738678302235164692) (lf 2056419) (lf 2056419))) (node (node (lf 14765490316) (lf 12080021511) (lf 8560262131081817030716) (lf 14765490316)) (node (lf 1126004373065261234) (lf 1144052852273938486) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909840411) (lf 1044959920737026108) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302812229816) (lf 6936696430122569564182) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125356406513826) (lf 139648580960286) (lf 125356406513826) (lf 125356406513826)) (node (lf 1441185969646010400) (lf 9298140915524447191126) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1859747) (lf 7674566187574735667212) (lf 1859747) (lf 1859747)) (node (lf 3178765) (lf 1044923081459761178) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3342661) (lf 8560289137286418513952) (lf 188423)) (node (lf 26941189316623) (lf 113261375242286) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1022421578547707918) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 1153012773601722382) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570207763) (lf 3391859) (lf 7674728336952530599984) (lf 5570207763)) (node (lf 134702591025317) (lf 125356405981236) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832836805) (lf 1022435873675477028) (lf 14832836805) (lf 14832836805)) (node (lf 2040053) (lf 140748628738068) (lf 2040053) (lf 2040053))) (node (node (lf 52228882915343) (lf 1135024762163740677) (lf 7969930297422576746566) (lf 52228882915343)) (node (lf 12685107381) (lf 125356808634426) (lf 12685107381) (lf 12685107381)) (node (lf 191323345494106) (lf 140752723673156) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304224719085) (lf 8560036930209727168534) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3288670247) (lf 7600869300864496861228) (lf 3288670247) (lf 3288670247)) (node (lf 15369543875) (lf 14630649946) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 8560117989505461846028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162391) (lf 936849882931986458) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1812062219) (lf 3359063) (lf 7674701308757696561188) (lf 1812062219)) (node (lf 105015105872015) (lf 136351119769646) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364581849158054887438) (lf 124807723646996) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 7674692289463813898254) (lf 17114718439) (lf 17114718439))) (node (node (lf 84022336846697872777953286) (lf 3441021) (lf 1153049059767681072) (lf 84022336846697872777953286)) (node (lf 93696104730989123407757334) (lf 918836583665713206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641372183) (lf 846773493613166640) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 140749836845076) (lf 7986798679) (lf 7986798679))) (node (node (lf 999887088878010510) (lf 6862963501421172195358) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8523341879) (lf 981896876469731404) (lf 8523341879) (lf 8523341879)) (node (lf 52232909873183) (lf 140754334580840) (lf 52232909873183) (lf 52232909873183)) (node (lf 141304358953151) (lf 7674692293861860409366) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3959775243) (lf 918828889500385324) (lf 3959775243) (lf 3959775243)) (node (lf 127008023109831) (lf 15435956326) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500754985) (lf 1153035863212032012) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326241) (lf 1044953867785797658) (lf 3326241) (lf 3326241)))) (node (node (node (lf 112161729912970) (lf 3490139) (lf 1153024869840420902) (lf 112161729912970)) (node (lf 3288702993) (lf 1116991671687888948) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 124805307432986) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 1153049057485979662) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 837764092583575557) (lf 8560226100085774745656) (lf 3825475609)) (node (lf 1515700) (lf 1135024762163740726) (lf 1515700) (lf 1515700)) (node (lf 9076798002144061472918) (lf 1022435875017654328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956300009) (lf 1044956066809085972) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11476983971) (lf 112160789856286) (lf 11476983971) (lf 11476983971)) (node (lf 140200551768223) (lf 9298122896727891165262) (lf 140200551768223) (lf 140200551768223)) (node (lf 122609976598687) (lf 936825693675880460) (lf 122609976598687) (lf 122609976598687)) (node (lf 17249059064) (lf 8117504223624242528278) (lf 17249059064) (lf 17249059064))) (node (node (lf 33538124849165) (lf 138550008840236) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 9372081021903331885156) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 140747017977870) (lf 909411) (lf 909411)) (node (lf 3359023) (lf 7305703374689027883040) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 8560145022098342395936) (lf 1204363)) (node (lf 130303739076749) (lf 963865983540707374) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1022425976460066828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194661) (lf 6493974567954688507918) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473615) (lf 3342697) (lf 7010609521500759752752) (lf 3288473615)) (node (lf 33538930286629) (lf 8043744285419708792884) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761491) (lf 1022435873407041568) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 936836688792256532) (lf 1859763) (lf 1859763))) (node (node (lf 18144022454287) (lf 7516635143) (lf 1153049060572987452) (lf 18144022454287)) (node (lf 1548349) (lf 8043708259921224646714) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 1022424880303865918) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1007707) (lf 7969714098252183502870) (lf 1007707) (lf 1007707))) (node (node (lf 30239724216359) (lf 1134993975838375966) (lf 30239724216359) (lf 30239724216359)) (node (lf 5570601027) (lf 136353804124246) (lf 5570601027) (lf 5570601027)) (node (lf 107598678076773038304280612) (lf 8191093036038052151308) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326221) (lf 1044925280483049498) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204807) (lf 3260743) (lf 6936768495413189017636) (lf 204807)) (node (lf 34637770711055) (lf 9371873826633658515502) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 1022439170734014478) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413527748780) (lf 7231916388498450808846) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12013723795) (lf 3375481) (lf 7674737344151785357360) (lf 12013723795)) (node (lf 1098979476296319140) (lf 138550545711156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120960776290500) (lf 1022418281623388198) (lf 120960776290500) (lf 120960776290500)) (node (lf 16980549813) (lf 882802288551657492) (lf 16980549813) (lf 16980549813))) (node (node (lf 86441664369572614550765582) (lf 15301640197) (lf 1153043563685855302) (lf 86441664369572614550765582)) (node (lf 12685058221) (lf 138550948364346) (lf 12685058221) (lf 12685058221)) (node (lf 139103053766861) (lf 1044959921408114758) (lf 139103053766861) (lf 139103053766861)) (node (lf 9445872513900345131196) (lf 7010555464011580047382) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3825541157) (lf 9297969755648862617644) (lf 3825541157) (lf 3825541157)) (node (lf 1876165) (lf 9371972930014716657754) (lf 1876165) (lf 1876165)) (node (lf 128108608413863) (lf 8191201122429109239820) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293463) (lf 936852081955274778) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13624254603) (lf 3490135) (lf 1153035864822644772) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 1135002771931398190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 124809468690452) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 7674701296663068655630) (lf 17114718383) (lf 17114718383))) (node (node (lf 10604437650) (lf 3359103) (lf 8560136028093227171896) (lf 10604437650)) (node (lf 31339772813353) (lf 102262098051126) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 936845486160740400) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 1044939574134423572) (lf 16712130791) (lf 16712130791))) (node (node (lf 1318945) (lf 7895990176750040891422) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 13691125836) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364418591) (lf 6936615359831718608908) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204310257855) (lf 7674701301061115166742) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11611234443) (lf 9298086849239174463532) (lf 11611234443) (lf 11611234443)) (node (lf 1777863) (lf 16643981424) (lf 1777863) (lf 1777863)) (node (lf 13282160193960349040680) (lf 1153043559793541132) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260709) (lf 140752387293210) (lf 3260709) (lf 3260709)))) (node (node (node (lf 43432789794827) (lf 3244383) (lf 8560181054193896308774) (lf 43432789794827)) (node (lf 11879694508) (lf 7896044232040197341236) (lf 11879694508) (lf 11879694508)) (node (lf 1712209) (lf 124807186710554) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 828744798566531092) (lf 974899) (lf 974899))) (node (node (lf 50031738707987) (lf 1026915279751708677) (lf 1153042463234687032) (lf 50031738707987)) (node (lf 16644513972) (lf 1135026961187029046) (lf 16644513972) (lf 16644513972)) (node (lf 189124053770326) (lf 140749837197368) (lf 189124053770326) (lf 189124053770326)) (node (lf 136905775456441) (lf 720658405899059222) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 55528894275619) (lf 9150512888952648220702) (lf 55528894275619) (lf 55528894275619)) (node (lf 139650795946142) (lf 126457662455886) (lf 139650795946142) (lf 139650795946142)) (node (lf 1004422578034032798) (lf 6493929530858903093260) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227907) (lf 8560262110191096102934) (lf 3227907) (lf 3227907))) (node (node (lf 90673421238059478307651596) (lf 9371981911925203976236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893214411) (lf 9372081023002843512934) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 6789077437138304417806) (lf 811051) (lf 811051)) (node (lf 3375413) (lf 8191147090228696973344) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 7674674284960909033504) (lf 90119)) (node (lf 103915460059301) (lf 6862999539014284247086) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698537163) (lf 124805308178464) (lf 14698537163) (lf 14698537163)) (node (lf 1941707) (lf 7674521152677973508110) (lf 1941707) (lf 1941707))) (node (node (lf 81605370723245044590043142) (lf 3391845) (lf 1153042462026727462) (lf 81605370723245044590043142)) (node (lf 3691421747) (lf 9297996781644673400884) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884099148) (lf 127558583386138) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2023669) (lf 1044917583901540372) (lf 2023669) (lf 2023669))) (node (node (lf 14832377997) (lf 1144008871808172037) (lf 7674701321951836094524) (lf 14832377997)) (node (lf 94905178124558541550665754) (lf 16912449590) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777879) (lf 891816086956720188) (lf 1777879) (lf 1777879)) (node (lf 136905641107641) (lf 936831191234068502) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88255274414891845003001860) (lf 119857371365406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228325409) (lf 8486529207877977800782) (lf 4228325409) (lf 4228325409)) (node (lf 827491) (lf 1153003977374351372) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 792721498568917018) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3440961) (lf 8117504229121800667168) (lf 1597603)) (node (lf 8707709976289488486540) (lf 1135002771930923054) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 124804099375118) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 8191075022739054264334) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 3375473) (lf 8117414165925346115632) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 9150548929844295155764) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 1022408385884373028) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 140748226035732) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165847) (lf 13690830853) (lf 8560226103384309628990) (lf 52229017165847)) (node (lf 68723570860085) (lf 963872582355566650) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126021967399051474) (lf 1130531062570352702) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2056379) (lf 6493992586751244533782) (lf 2056379) (lf 2056379))) (node (node (lf 127005338427555) (lf 95669054717996) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 9371972927815693402198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 7305703363693911605260) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326223) (lf 936845484885409818) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335897) (lf 3408207) (lf 1153018272636338212) (lf 335897)) (node (lf 97318524510351) (lf 119858445107246) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 124805307432980) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584210991) (lf 8560081961807954444302) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 3506553) (lf 8191291214212866113584) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 9371972909123995729972) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 1022425978204897318) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 999895880608120852) (lf 8523817079) (lf 8523817079))) (node (node (lf 122606352326799) (lf 17046683653) (lf 1153043564356943952) (lf 122606352326799)) (node (lf 1564735) (lf 9372062984415078187066) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 140752723771472) (lf 2072797) (lf 2072797)) (node (lf 14093884496544902529118) (lf 1153018271696814102) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1400875) (lf 7600896322462261133356) (lf 1400875) (lf 1400875)) (node (lf 12027736546106338197510) (lf 9298276025712291807322) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076843046387410583718) (lf 8560145011103226118156) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277083) (lf 140750239547418) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9887652990688889487364) (lf 3277145) (lf 6936768496512700645414) (lf 9887652990688889487364)) (node (lf 3288719405) (lf 927840484519755828) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 1022420479572934678) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 7674737325460087685134) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910037) (lf 3506559) (lf 1153025970560024632) (lf 1677910037)) (node (lf 66524279136297) (lf 13825065014) (lf 66524279136297) (lf 66524279136297)) (node (lf 118211661586583) (lf 1022420481854636088) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 140750776483860) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 9371756724247253647390) (lf 1335331) (lf 1335331)) (node (lf 69823216705567) (lf 9298185946023162839116) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099727) (lf 76967558938636) (lf 122610245099727) (lf 122610245099727)) (node (lf 9445881521099197104318) (lf 7674728322658879438870) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12550758539) (lf 981879284283686956) (lf 12550758539) (lf 12550758539)) (node (lf 1777873) (lf 139654889193596) (lf 1777873) (lf 1777873)) (node (lf 16712016101) (lf 792711602964168718) (lf 16712016101) (lf 16712016101)) (node (lf 3309863) (lf 1153011675298037792) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 1153022670414479392) (lf 155659)) (node (lf 97318390243469) (lf 8043591159733843034158) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 124803965157388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958059) (lf 720654007852548110) (lf 1958059) (lf 1958059))) (node (node (lf 113811198828687) (lf 3408231) (lf 7305739412282139934768) (lf 113811198828687)) (node (lf 12148170915) (lf 918833287546896436) (lf 12148170915) (lf 12148170915)) (node (lf 14027448525) (lf 1022418281220735008) (lf 14027448525) (lf 14027448525)) (node (lf 2023651) (lf 114354578210836) (lf 2023651) (lf 2023651))) (node (node (lf 14765260940) (lf 918833285130780677) (lf 7969930291925018607676) (lf 14765260940)) (node (lf 105016045559979) (lf 139646433361974) (lf 105016045559979) (lf 105016045559979)) (node (lf 1794139) (lf 1022435875286089788) (lf 1794139) (lf 1794139)) (node (lf 136904835801273) (lf 140747554897942) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125906229502117) (lf 10604118046) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094042145) (lf 9298276019115222040654) (lf 4094042145) (lf 4094042145)) (node (lf 1876195) (lf 140746883809292) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 936836688792256538) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3195205) (lf 8560262115688654241824) (lf 303109)) (node (lf 26941189349415) (lf 837765195719196718) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 1022418280012775438) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 1153011674090078222) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 3482023) (lf 7674701315354766327856) (lf 1543675923)) (node (lf 101716973740197) (lf 8412697181293080428596) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832836819) (lf 1022420480512458788) (lf 14832836819) (lf 14832836819)) (node (lf 7852564533) (lf 1044925280483049492) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870935) (lf 13825064965) (lf 1153049060707205182) (lf 34636696870935)) (node (lf 8389107757) (lf 981886980865081402) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1022435875822960708) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 1153011674626949142) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15436464295) (lf 9371729710346070769708) (lf 15436464295) (lf 15436464295)) (node (lf 1459221259480481796) (lf 9372081014206750490710) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9003074083391570215076) (lf 8560081960708442816524) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 140749299908634) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1812045835) (lf 3244369) (lf 7674692301558441803812) (lf 1812045835)) (node (lf 131403519221903) (lf 125356003328046) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 124806918242324) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735119) (lf 8191183109130111352846) (lf 8523735119) (lf 8523735119))) (node (node (lf 30238650343447) (lf 3375485) (lf 1153040263674527792) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 9298276004821570879540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721031) (lf 1044959919260631078) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 936849882931986452) (lf 8523800679) (lf 8523800679))) (node (node (lf 122608365592727) (lf 139646433361927) (lf 1153043565162250332) (lf 122608365592727)) (node (lf 8523341883) (lf 117661435084876) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 140752723837016) (lf 69825364451415) (lf 69825364451415)) (node (lf 115457101795695841518534718) (lf 8191183113528157863958) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3020251147) (lf 9371783753541599313964) (lf 3020251147) (lf 3020251147)) (node (lf 15503909063) (lf 136354743648356) (lf 15503909063) (lf 15503909063)) (node (lf 66527500755045) (lf 8117504218126684389388) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211553) (lf 999913472794427418) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13758472331) (lf 3391835) (lf 8560118003799113007142) (lf 13758472331)) (node (lf 7583703087) (lf 1026919677798301748) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491791) (lf 1022439171270885398) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312604388730732592) (lf 1153040261392826382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214797333) (lf 783720896249823239) (lf 1153030368606601272) (lf 2214797333)) (node (lf 8120639541) (lf 14362001462) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 936849884207251512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164280) (lf 999917870841004052) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11208532131) (lf 102265185058846) (lf 11208532131) (lf 11208532131)) (node (lf 105015911243935) (lf 1144026463994773580) (lf 105015911243935) (lf 105015911243935)) (node (lf 122610245034143) (lf 846753699786293260) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304291885304) (lf 8560181045397803286550) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 33538393350181) (lf 126455380754476) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 1135032458745348196) (lf 1663051) (lf 1663051)) (node (lf 1007725) (lf 936826793187508238) (lf 1007725) (lf 1007725)) (node (lf 3440941) (lf 6936768493214165762080) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3391803) (lf 1153024869437767712) (lf 548883)) (node (lf 130304007577741) (lf 9297969756748374245422) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1022413881831981068) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 972855590743392270) (lf 1663147) (lf 1663147))) (node (node (lf 113261375897743) (lf 3539303) (lf 8191183127821809025072) (lf 113261375897743)) (node (lf 837768498751226002) (lf 8486430114392524308532) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5839151123) (lf 1022425977802244128) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 792721498568917012) (lf 2056403) (lf 2056403))) (node (node (lf 120958896832652) (lf 1026919677798285319) (lf 1153040264479834172) (lf 120958896832652)) (node (lf 1126004373065261226) (lf 112162668904506) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 104576584825608357357961290) (lf 140750105632828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9187586568371679461560) (lf 7010483406417541988374) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1026919682631049378) (lf 8486529181489698734110) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441185969645944864) (lf 125358687682646) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1876069) (lf 8560009903114404757516) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 140748226035738) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3162439) (lf 1153043561135718432) (lf 319495)) (node (lf 61026184060967) (lf 8486430111093989425198) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 1022424877082640398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 6789194530728616263694) (lf 16980484301) (lf 16980484301))) (node (node (lf 1812127763) (lf 3424627) (lf 8191237171017337569328) (lf 1812127763)) (node (lf 846777897163571364) (lf 126455917625396) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16443482329) (lf 1044959919126413348) (lf 16443482329) (lf 16443482329)) (node (lf 16712114357) (lf 828759092217905172) (lf 16712114357) (lf 16712114357))) (node (node (lf 34636696838159) (lf 1144031961552699397) (lf 8191291226307494019142) (lf 34636696838159)) (node (lf 139100906021045) (lf 126456320278586) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853197) (lf 1022431477910601798) (lf 14832853197) (lf 14832853197)) (node (lf 141304224653501) (lf 1153012774138593302) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825541159) (lf 8043591158634331406380) (lf 3825541159) (lf 3825541159)) (node (lf 13758931139) (lf 136354072559706) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 1153022669072302092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211543) (lf 999900278654697498) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2885902347) (lf 3408215) (lf 1153029267752779812) (lf 2885902347)) (node (lf 131403384938639) (lf 138550143057966) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 124807857881108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 8191201123528620867598) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517438318590189256710) (lf 3473789) (lf 7010609525898806263864) (lf 84023517438318590189256710)) (node (lf 93696104730988573316399126) (lf 963872580610506806) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 1022420481317765168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 936852081955274772) (lf 7986798647) (lf 7986798647))) (node (node (lf 999903581619609750) (lf 94568603549726) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4228243487) (lf 9298140910026889052236) (lf 4228243487) (lf 4228243487)) (node (lf 69825364451359) (lf 639588114645499916) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358887647) (lf 8191201127926667378710) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11745468587) (lf 9371864818334892130348) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575865442498) (lf 136354877866086) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642341) (lf 8560262104693537964044) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178789) (lf 999920069864292378) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1171471) (lf 3539291) (lf 7674701309857208188966) (lf 1171471)) (node (lf 7583703085) (lf 1135006070465806388) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 124805710135322) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958515) (lf 720658405899026452) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 837764092583575559) (lf 1153035866164822072) (lf 5972959257)) (node (lf 16644513972) (lf 14630469686) (lf 16644513972) (lf 16644513972)) (node (lf 9076798001593970114710) (lf 1022439173552586808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956299993) (lf 140752253059092) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12013854883) (lf 9298077834343338311710) (lf 12013854883) (lf 12013854883)) (node (lf 105015844126878) (lf 119860592590926) (lf 105015844126878) (lf 105015844126878)) (node (lf 140202699579551) (lf 972854491231715340) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249042680) (lf 8191291199919214952470) (lf 17249042680) (lf 17249042680))) (node (node (lf 90671650296583557193433100) (lf 139649520484396) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996939) (lf 1135033558256975974) (lf 5167996939) (lf 5167996939)) (node (lf 909387) (lf 675618011176157198) (lf 909387) (lf 909387)) (node (lf 3408175) (lf 7674638256163890004000) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 1153025968949411872) (lf 1335435)) (node (lf 130304812884109) (lf 981880382318624814) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827885064449117683724) (lf 1022431474018287628) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389533805) (lf 6789122473134578204686) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957263) (lf 3359083) (lf 7231970450385677025328) (lf 5435957263)) (node (lf 33538930286613) (lf 117659824472116) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794259) (lf 1022438072430329888) (lf 1794259) (lf 1794259)) (node (lf 1728691) (lf 972865486348091412) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121435) (lf 12482723845) (lf 8560181067388035842110) (lf 34636831121435)) (node (lf 4094124085) (lf 113262180548666) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825607806998102042) (lf 936853182742134846) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007675) (lf 8117288050842128351254) (lf 1007675) (lf 1007675))) (node (node (lf 56628540203047) (lf 9372080983420424912926) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 138552827412566) (lf 13356277955) (lf 13356277955)) (node (lf 107598382910851810972958756) (lf 8560027917512914272268) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162383) (lf 140748494503962) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335879) (lf 3342663) (lf 7010555471708161441828) (lf 335879)) (node (lf 91277957943850287122169894) (lf 8043744282121173909550) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 140752723230734) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 7305703364793423233038) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3408249) (lf 8560181059691454447664) (lf 14161207443)) (node (lf 1098981675319574692) (lf 139650057355316) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134155184308434) (lf 846767996055027750) (lf 134155184308434) (lf 134155184308434)) (node (lf 2007269) (lf 891809487940616212) (lf 2007269) (lf 2007269))) (node (node (lf 88521357582479) (lf 15435874309) (lf 1153049061244076102) (lf 88521357582479)) (node (lf 139100905971885) (lf 139650460008506) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832853197) (lf 1022435876628267088) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345000124) (lf 7231916392896497319958) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7046766629) (lf 9371756731943835041836) (lf 7046766629) (lf 7046766629)) (node (lf 15369609413) (lf 9298194960918998990938) (lf 15369609413) (lf 15369609413)) (node (lf 131407143297191) (lf 8560136003903971360780) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326231) (lf 999902477677985818) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11476787339) (lf 3539287) (lf 8560262117887677497380) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 1144009971320356910) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 138003608223764) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 8560145012202737745934) (lf 16040714415) (lf 16040714415))) (node (node (lf 117658348609682) (lf 3383707) (lf 1153024871048380472) (lf 117658348609682)) (node (lf 66524279136309) (lf 1135009369000722486) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748119) (lf 1022431476434206768) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 140750239547412) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214846489) (lf 95668115193886) (lf 2214846489) (lf 2214846489)) (node (lf 34638576148511) (lf 136353133035596) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364353055) (lf 7010402336126691033100) (lf 69825364353055) (lf 69825364353055)) (node (lf 140203773386943) (lf 8117423158830949711894) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11745452195) (lf 117659287601196) (lf 11745452195) (lf 11745452195)) (node (lf 1908935) (lf 16912449648) (lf 1908935) (lf 1908935)) (node (lf 13282196222757368004648) (lf 1153049057351761932) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309861) (lf 140753058463770) (lf 3309861) (lf 3309861)))) (node (node (node (lf 43433863667727) (lf 3277151) (lf 1153030367398641702) (lf 43433863667727)) (node (lf 11879694508) (lf 8043618184630142189620) (lf 11879694508) (lf 11879694508)) (node (lf 62127843434573) (lf 124807723647002) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 891795194289242132) (lf 811091) (lf 811091))) (node (node (lf 50031738707979) (lf 1026915279751708679) (lf 8560289150480558047288) (lf 50031738707979)) (node (lf 1531963) (lf 15301640246) (lf 1531963) (lf 1531963)) (node (lf 189121973370904) (lf 855787289937690684) (lf 189121973370904) (lf 189121973370904)) (node (lf 136905775325369) (lf 792716001010728982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 29140078370853) (lf 9298086841542593069086) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228358201) (lf 13825343566) (lf 4228358201) (lf 4228358201)) (node (lf 1144036915530088606) (lf 7674521151578461880332) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260675) (lf 8191345243114743496726) (lf 3260675) (lf 3260675))) (node (node (lf 90673421238057828838834188) (lf 1135001672419770412) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 1135043453861691504) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 6936651389728249266190) (lf 614443) (lf 614443)) (node (lf 3391797) (lf 8560081971703559094304) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35278 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ec43252c38f9a4b06465879ea57f058c95ec865257722ec3e852b9869e0d5456f52b78d9e192427984f10a960f043a7922b0b694ad6449881aa56723343cb4a83865a0c8c54152b180920614957c7d90f151e3e3c780c5114a1eba8eec04923ba219a956c8651176213a955c0490f1e22944338504a5531e8c3edc8bb0fb5458e8b18392a54f07341948308a54b03ac07c84d8903f1c842a3915c898b0c2440f851e897b12f434584c4874b0e941cf84baa2e30ce48b852a3852a0a4c918523f8e46197491f481f903e20b443b52a18e461b8432a8762a53f1c7c1b09252a5171b6494551eb8e4a14e48f55275839a074c0c1517b8e421aec8bd5155a4ea1d8a42cc8c310b1211e24f91548c03191423f8601108e1142426c88310994a76416881ea5372034449c8af112547ce30091f3103547c638f836123e14a661338240a52f1c7c145835f0609237646e88150e931c6c3a4867d06094a568d088cea5271c7c1a491f0a35b1c7c1a680fb25260c1c2ff91aca5270d348b3431b8e4e0dc432e8619081a102c917831aa523233c422c8df108947e62c491f8a51f1b3c3248746a45f0a4c917528d8c221a6c295528b81a60b5a944c3c30b694a1e3468293250b12ec1db8028a50717343345281865e099c1cb527f87fa10d293ec401093e14dc295527b8e4e228418c915b05260a5491a527986761c9c2a386bb0eea1cfa3e0c8cb0f8145668ee804891431c9c30b81e503ce4562423c8a111a6211a409c881102549de24a84d88f0f1e1c3f552758d260c4a939c6430e8d228e4518600a4e31b8c3b0526f8e321b443a552338e4e1a7c1498295246614b2468c7270a4e1a7c18d47818f022342936c47f0cd5485e38e83f50c56485a935c1e10c3149a639381e106e219743b486930635499e0478476a4cb0efc21a52638d1a1a7c25f525f8c76497a930c4f9097d497e039822690db237c436519b8e4e10348cd925c8e9b1c6c3a6525d8e4e079c18c525b8d76151c39f52598c9e1d328c9c7272325495e38c862d065e099c398839724ab23444698824a4a71b4c3a552518d7612fa927c4a1094600a2926c72706e61da2925d1e50fe9492603b847689eb229c33544ef89ea1a4427752478ca21c6c369836b0e9110162048405005149163fd92438e361b3c32487488b7316242dc52418b22195c1ea86e50b91486e1fe921aa47f0dc43b1523d8b2216540d5489f8f0e227c300523b8c0208fc45088d30fed21d630088cf11be227a3c1c78310e948663939218a47318ac29891918aa61c6c91c872b119e1e1c43688dd232148e62a983f90c9e1c6c33886750e8e467428b523791a621ba91ac40d2467102c014523188060ffc014519da33a21ba917c295005148b613b8668a45747fc47152298b26165401452278da215643a3522591ae210e4578842a44711f423b52218cd2487e46888d3115148768b088a6a43718ec8e3521986761d0a90bc8e10f0221bc46e8787119e14c439586750a2d485632192138e361d22908c2770cd5483e2c786b90c6216aa906c7270635482e0bb81b0a413023c0f0836f04bd481e0f0825ea40b163c31a91c6a40701cc11247fba3ca23723c2c7850ff548061c582cea3ff230c44851fd83a208fa8fdc1c904d208fa8b6d16d0c0147e61e185b8a3ef11f433551f58c0221cc8f9c8af114547c61458304a3df0744145830a8e8f1c6c3a351ed88fa199a8f5c6bb0e7547a60e8826f047d479e43691e591be233a3fcc8af0ff1478e3fc88af11c947860d486590359477e0d4865923614776452878e858305bc0ca42b7856e1a3416051db849206a28ecc7ab23af23343e751d5894a149a8e9c28d06254746349869f09d9473e8e78fed038a3ffa8e7c1c1038640322dfc5910b7e18628e6c16f0325472e36182ba88cb11948e4c3d907b610d2232c46522ad471e39381db0c310006009800107593f860e181bf1fc147161bb865d06f500460088001037a060a8e1d0392383199481651bf84260a0a8decffd0eb640028ddc5910e461b8435051b985f60bd435b82bea36f0acc17a51b5820a0afa8d9c70b05f51f6646687d8a36305bc0d64837919620da8d7c719102a20743c38783119e21d428c851b0cea17c439951ad8d0614728d5d1a70e6646a64678787102a22cc18285fd0d09469e2f685f30d0a0c148d2c8b7118620628d1c65f08f5468646f8814a33f1c6c14586d3061645fc3a4519d8f0223828cdc69f0a5912ae255852ca2ef161c357862922ed466616d8394a32f0a3415f51798e420d0c8bc51958b1e16a28c9c315062e1a343048742a3231c6c32783f90e8e19ec28b482b8f0a20aa8c7c3e30e21463607d830a8277034c09d518b8e6217cc18251898e4a12942b384070a49461e39284a50ace101c2965185831e460e2c783bf0b5d4606356862d06621cb28bac3070cee45d28bfc8e1102f234c40b517d85120c128bdc5470e7545e62a38742a2ef06042d05175861217cc39651738e3621b443787870f02233c470872b0bd61d1a8b8c1db062d45be38d865103921d2430088e122db234c450516b8d4a18ac39651698d520bbc37851678e3a03ec184516584ce19441ac83930e92458e411916191be23728afc62d065e1cc28aec6bb0e85456e295869f0631456629584ab895612b4014515787460f5a8aac5390a49) (ReplayFast.packedGroup 6 0x18cc8fd5037a06e434a9a9d1e70e654d463bd87a0a69f02bc06c934d8f6a1dfa9a5c6bf23294d2635c9194a4cb18cc93253478cba4d1636d8760a687100429b8524a68318c48bd533f8a6e14a299ec65d24e14cee32e8766a62318ac39552538c66494a29ec6370a7a1cea953c6370d764a9a986c6a525db18ac298928923ce1caa971c84b10e54b4e32d9270a56f18dc953c5490e754a2624a8531250f0fd428b527587f2145a929c6bf23f70efc8ca51ef8db646ae32d87609093212442c84d6a34f072444e44738c1a11ca8cfc5cf0dd94636357930ca3171c6c95b517d852a4a1a8bac02b25d9459638c92e28637078418d44c58e3e1312300c3f10c01457e38c91aaa2b71c648c544ab8e4a12aa2f7c5ef234d455638c917491bf1c6c8b245a98b1e16a2469c6d525112336391915491971c9c8ad48c38e3e4632460c361233d22ee392931091731c7c8be48b3806a4b4a457c02f24e922b638f92a6914b1c648af48a38c8e47ea44dc35d23dd223638d925286131c7c184459b8b0e166a2dac5890b6906160178184830f00bc0c34183805e060a1d6c03107590ebe01883ae80cf00ac0334069805601a2035c02b00d5036601a80d881af00d406b40d5806a0352063c02d018d02060198080810b00cc04240838066020a043c033010d068e01b81a2834300dc0d040cb805a032a1d8c0310761069601b81a4819300b406440c5805a03121e3c039078d0f2601c83c8878b00e41e243cb80720f2a3a5c71b0e9516de2c485b68fdb234c3f6488791a6221a3c8c8df0f21220e46f888c90ab237c42a480791be201a00dc8a5003520ce45288328fbb22943ee479b914a1e6a428c8a511351e9645287a4907b2294428483b914a20f23bec8bb0ef920c645d88308fcb22ec3f247b991761ee23d6c8bb0f5920b645d883a901f20b44074805905a20123f9c82d0fe51f2e41687ca90bb220c42e489d915e228a444c8af1159220646188c09003230c400487b91862222410c82110f520d6410883490d7208444e4853904221aa41fc82110a520be410883e8fcf22043f347df91021f7a3bdc8cd0ef51f86466882e8f8723343e1477991961de23c9c8cb0fc11a1645c86848f2322cc34240498f2601223c5c79100911e263c580488eff1e24024401b8efe006a3bec77d00351dee3bd801aa673155c1b380fb060e1a0c38d83090bfe19f42fc874f10df2384469886f0a3d496638d9258860b1c7c182430b8e3e0c2a183c71f060d1cae38c872a8e671c6439947318e321cc28b5c71922d51d3e38d874e8a371c7428d451f8e3a147a28bc71d0a2d146638e85188a3b1c7428e459d8b0e16722cfc5870b3d16862c385a0a2e31c9c8b852718e4649c28aec72122b9496e390925aa413197c90452278c9e489a8eac72523a9474e39391d28ecb1c8c3b247638e461d8a3b3c7230ecd1d8639187608ed31c8c3b445298e4a14a2293c7250a4d14b6392852c8a4b1c94292452b8e4a14aa423c725108d1cfe390873e82f316540bc43a78b260e9a2e4c5910b9116ae2c785aa8b5b163c2d645c78b22171a2e2c5910b89170e2c885c286271c9c18943158e4e0c5218bc727062d0c663938318a3031c648c045af8b1e16ba3a1c7210e851d0639087408e7b1c8439e473b8e421cea991c71926454c7e38c931ea4fb1c9493e528d8e4a4a323bcc77900354cde1be90b2a66b029c0559006a667024402f933180c21862061c04901861eac3c54a5da112199484149ffa1aa433c375909a935b27fc1378277135927fe52e826713fd4cbe35080c126514cb630981e703ca1a84995c4a7095200a2994c6130c22018c9145327a02e437c1c890ac804b009400e840ea64b018404953238e3a1c7c59853218c5206040fc531f8e3a1c6c5e45037a2020e4481b531d8d9e1b445d5518f970615645cf45a98d66463c2d4531b8dbe1ad42848714a633127426053179706154c5dc53158812022c03153138d6a12cc35053118d6a127c350530f8d6a143438848dd8b12193436b819f0b6d205638c88dc8f0f1e1c40a530d8b0e22143fe859d054a172c16c8712a6171aac312872d8e321cb2401c8030fe322bc3f8530990162352983c7c1020147960e892928e5f1c64397517d83a245f246ec72d23ca2372425c8af10954c162a78746a607236c4158392a48b1c64922872ca603066c12d52f583024bd297fc28905494bf694d92f2a5f7127c26152f9854a222e44588af10054bde0e6832125254bd635785870c52099c0e4832b0b3a07e43f7c88911861fba974c26725d14bce14382db059d4bc63fc881aa34b469434247f591be1fd2977c1b3199d4b5696a8048a5db012496a806aa5d7468441152e9839208fa448c89111862122973c50909d94b96457888a8f1b22ec3c680488fab214c0b188210fa94abe02492af03054b8e35586250b0e0af415d817b063a167439692e19112230c46a479f8f3e232c96fc7cd02c54b7612481aaa5b721843dac8cb0f6922d646988b50d091e3e3c78048a577058c95d87b8a5b3218c3d5c8cd0f554b5e2988b62a5ab4acc3c552d3815e035a968d2d1170a15345d052d18a9e154c5b852cf9776475e5bb855917251e5e8eb8796a59b1b3c36b8b14a5970a241458a76a5930b44963c8e31017230c40552c58d5e22de46188b70d091ffe46987fe90cb)) (q (ReplayFast.packedGroup 6 0x52de3ef87b0a9570134a5554b5a5661e82a59c0c728b2035aa58c291005152be0268084a957020ca5587a0a95b02dc08180d70f721f12a55d2b300d11e56027806702061f043ca54a980b2024a3a4d16123421d22a53c8251046205c8b08748a94b1c7ca51889d103623943a454a38cf21a04a50d213293f45fc182549d880e15bc296549ba4421caaa2bc40528ad52663618193057d525e14382db054952560a48164a927048c0749477016e1e8c3dc80d6a9232a1c19089bc939b0cac18f89cca91f016403a4b25964a0c8c5d5548d91021bba463c85d118d522e2a793b8a9131b0c92784c0a90f153c5d854858bd6484aa41c6d929030a2c8af547fa5c2166aa3ec67d060951ee05b80d4a8f3027404d8ff6a8ef015404154758152027c70e4eab805a00c40178eaaa8e734e466585b31a9951c65f285cf17a551be0e88240a8db2204471546b82d2060aa34c20f0325519e126827ca8cb0cbc191832d1361518e2a284bea77b0c649de8314a8c318b4398545f8e4e0a3435b83190c261a82a2ec1db062d516e06394598f561edaa2bc6570c31388e0968e22a8ab200415354538d7a0cdc146873d0c120c6228cc53b0a3146be1a991aea7f70a1c9fd45198a322ed29b5c1e126d551460df9158a89f0dc40f0923f0d264832a26c6a30e5d512e18a83170d26183c3b154498f361ebaa20c289063e0c1aa1bcab9179a06044f851af81a61b64a2348cd86e223325a6c285063114662a38518963318ac398451997be2d3428c8b030a5e46bc5a28b19286114665a694370a5e1514a208518a4af0d5c92b4b4d8a1e04645818b4d06da223490b854516b9511e16d9445850e0b42a1ec1e1241950de3c19437287946be1a980fb235d50fe0ed8339062550de4739436a87b50f4a1f544381a60b42a1fd441287e2c0aa20c0fb167150fe5ef83530a5e46bc59c543d8a1e04645a68bdea877183c9065155864645528d7c323235d50663639418a8731b0c3505437a8622c0aa1ac6570dca0f542e1543383021abc2ce543186da2232a17c5ff061550b633e874ea8570c9c45c54298d621c52a13c6c9116d50961b181d11185508e0eb8226a843075c30c541f83020a92a00c62b2801506e32e83710ed14fce0c782be969b2d345f053bf866a0a349df940aa6d70cd48e94b4d8a5e2c0c9b5875b06a615145ae862b07ea2d3446a88cf11b6202c436882b0a32145c33d868328162ae416d93f323312d36452872b0e6227c4356831d2835146628c851b0ae62d32a0dc1db23a62ae2a05c33527f15026146932d23a54dae58183530a8a4dac2be865b17362d7406986d9092a4a24438880b10b2507a9b5c54516060d4c38c852f0ae61b8c5a6923f16fe2d74529807f0c565024a0586750cf619fc341936b17ba0b9439588d711aa212c8d3880b284227c416783c122e21d7ca0d54098f0623649b5940917b946661969198a8430fe43298458a83f13741e0941f28361b6c9868bdca83748fca0d8a52a83f1b6416b867725d9507617286f0a837066c0cf85c917a9506639587fb0e952c6690b8b18a35f0a2c8d75417a65a0c629f0c7650ece1a4c9f054158dca1a82a09c6c123294e36359938ca82317ec28b53fd8d5a18b49fe540f8c562d72a06c6db0ec92c662a28b18a81714bc28b854516995026352872a98031b4c3668c00a80f0a1c35693faa80b063c15b53538c564d4aa01c18f0b55500631689d4a7ff1b5c0cf88dd25374a6c16753fd86621cca9fdc5890dae22da9fcc28d0629469e32991a6a7ef1b0c26053f583ce0c5a9f9c11b05a12d462e585c48a33146c28c83f5092a2d425a6c3f907ea2d328c2c6bf23094fc603f865304814fbe3c888cea7db1e343d153eb8c2e089a9f4c0d30db249da9f3c28b060d46be8d78306a7cb0a94402c8050d094f8e1fe857ca7c3183c18948cd8cba078446653df8d8612fa9eec5ff0a3d4f6e1338392a7b3127425f53d7851a0aea9b0c33926c14f563fd926e8437086c30c53d38f561e229e8c18f279f18d42d753cd88024e8a9e5c63906861d0a9e4c321039a0c229e3c88110314f161f184c2a787100429f852aa7830a3435053bf86324ef60f0837ca7770bbc15353b98d8e1a948b953b791c21e0439553b58c4a1aac39553b38a921d0a9d8c33b23254ebe0ed91d2a75b07949d5c1e7249d4e3636e938ca67f100499f53a98bc247ea9d3c8470c0e47aa9d2c6e10caa1d829d1c63b00e610ea9d0c62d065e1cb28b9d1730a2e17c42fb872b0ff61d1a9cfd17f0e954e768b085170bee1d1a9cdc5cb0e214dee36e859107aa1274284937aa733172c1e085c2a71b17849c65397a1de134c7a9538d8b86171c3018659271a06a29cac49f09754e4e3fd872ca72319642e1538f82e606429c6c16f0b554e2e144832727054e2629b849f270f0efc2615385823613629c1c72d27034a54183537f8caa1b841ee83eb0b854df624e84baa6f71a8427980bd01b94de641883b0a6ef48dc28b53758e221adc17a5373875a20d402453718c621ae439d536f8d4e166a9b6c883117916a62f385a8a6d71b7c28586b5093a4c3c1f284c0a6d3078413153498c624d229b3c781117d4d9635892b6a6c71a9c2e786eea6c3076c18c535f866a0c629aec6b50e214d6e12f826103be06b29acc52f0a2d4d5e26b885910e14d560f08312a3f7) (q (ReplayFast.packedGroup 6 0x6ac00f8094abf300c48ac55f780aa0202afacc4b0b66315aaf9d5f319ae0e4467355f3871a0e3c669549389a6026ca4955f1869e0d5456d55ef813630eaaf6c665193157ae0798c9ca2f318e43449178abd3105c052806aabcf041c63a55e5853e03c406352ef81ce32de05780d4994f329c9778cb6abc70a8ca3555e181ee03bc62d55df8f5e0312aeec0590121576e05095d9809e019aaebc14704c5329e0df81b9194d4abe0b492aeaba357443c455d5814202a460f55d38f1a1e243cc94cd8f565332ae8c7ab0195573e016803118a957361268280ab97016404a55c9ab9233840da8cceab93070c0dc8cbaab8f1eec06b4c4398ae134c62155bd8142013cade55c58902139aae1c0d72b834b6c27f55bf8142013c08d95bd80ce1e5e3cb8162ab770b9453655b9ab6e2f2c2eb8bd4ab6f173c2e88bccab6b46843fe55b381d2035aad8c039006a31aaad5c58f0b2a0652ad4c4612951569e40b8304a5fb1b5c1a888dd033e4bf2a88c8e1102e0c1aa01ccf9072233828eec19f1985475e3a292d123ad0fce69d8d4909a631ba1d5c62707560fcc2114e6f8686399635c87429c6b0d2497b92eb072d30fe32186c724252466360940289d7153c591403f806a00fc70644e7a3ba13fa25cc6030c12097a17cc83b10cd00fe6208c3f007200dc7348e3509ce16f42e084b9007e1c4438984e32a2100fe61f8c41006e38d401c8e6909ce170425c950d007e532c737403f89d6165cad380371c6a0be47298c3f188200e473484e70b8212e4a8685bd1cea16c401f86eb0bbe214443395a901c113aead380371c6a0be472980391cd2139c2de8e75058238bc27589191cdd0a5e0bb829689d700dc71a8c3f188200e473484e70b8212e4a8694ca897300e473480371c6a139c2de8e750b82569c6208c3f0d1a1ad435f82f90582394c71795ab1cde12e473284eb1be956be16095a12b5b18d48ca44e7806e38d401c8e69188230fc0d6802302ee56b427380e0ab5b00e473480371c6a06b401194cb1cde46c471795a70d6a0be472995ab07be39d2ad5c6b512331bac48c82a11be956a601c8e69007a131c27185011cdd569e01c8e6907ba0f6436184c12b4b127425180e0922f20cc43344eb8542166448b44e789ce13ac35055a38f9e1eac06355a182de0642acfc29303ca0c4aacec1a90b9154a631d8228a0a31a9ca944dbd9b7a41440f890a8ab371be438186a0ab3314fc93d5597a466565490652338d3e48caacac61703ca079c25555938da6484aac8c5910dca50e2ac7c7a50f8d50e624e9438a6a74a242989352ab1b4e4c3a3480583022012469c58911a5562e34f852111424832ac4c72b23ce49d2ac3c65b0af24932ac2d3a1243e48b2ac1c72b26ce1bb23c8c2870db21e42ac0c27719c555fe01181a8a56306fc958557d8ad21da2abdcff720320e14803557981a63deaabbd3670de155d644188ceaae7235c4448666a46714b42069232aae30f5437284eca60b1b44982556f8f021cb2ab6c635044d55ae2eb86ecaad3150c8ae5291a5221caaa58c1d903ba52c2ab3d29d11d2484a8c1c6bf230555961aa9212aac71734320922caac3549c376555f8dda4db42da555da42617e4182555b8dde556644088aaaaaf09dc0fc52ff85de4bfaaaac6e50b8548b6311922caaa751b49094805a92e0a1c4025551850e1e42aa7c69107ca1c42aa6c643069e5292aa5c5e10e2d55261e192270ab223944258450aa8f0334168554581f65102aa1c6770ce219d4351880b10b20b4426c82d909f21c52aa0c47d0cdd54fe172834925ee54f69758392aa7709dc1c95539839a0c12a9bc5cb04ca19a2a9ac16f03514eae34f950727560c628c2c63b23095476a8e88e48447063c31a8222aa67221c454548da91a238aa98c5d70b3a54bea9386eeaa5b15141df91fb2a570fac25e55298bae166aa93c887117d54968b09212aa4708ac113818903ba00a2a90c49f0a764f7aa8fc5cd0b3554764448668aa371a4438b55198d5a0c9c3965517a43a1d1aa8ac4a52785500e31a9402a8131c9ca044705912e203c16b46fb817a02fc38286fb0d41544e1508182aa231c1c37f950f81c2543605f80bd0d41542e1fe865f28411e9e41787a6aa13008c09f80dc887f02bc0634437887e181c21b47d581521f5424455078526079418c54e987360314a7483acaa0b16cc0d15503831618d42d547e98b66068c1e5882f0fd15406050802b006a02bc3c744798c12185c21d447388e611e27b6c039006a3db2a7fc6550ed14ac601b802f02d24ac4a7ec1a30f261dfa3cec3ad106a1e729bac3e907ce4dd417d54fb81aa00540d054f9a9d20312a7bc38b21ed53d624f94f38a76149aa78c79900d14f3629f93cca9df1a1c34884bea9db19741ba8766a9d7180c306843aa84318eca104795826214443ca54e9906a1ecaa73c0f3298553964118394a56300bc2e692b0a937187ca4d54e3a3324954a70c61f0d5a0cb439654df911220a2a6ec63929b71af43a154d9884a10bc30c54d7837a00bc01a80eb22b1036607980af09a6036225cc4b109721a82a6ac45f0129534e3d687a2a9a302bc062417382e60652a67c5a703295336063800f00cd532e27180e0a9931c3c17c54c78f32019aa62c1710325530e05880c4a9831e9443f54bf916652f63db94bb8f560312a5cc7930fad) (ReplayFast.packedGroup 6 0x52f607394d0a9134accb2b5183815a03123f4c0930122110411687e8a07b106466cc04d19b1368e319918299b302640344209841218623f0c4470789158628885608f2f05a40d045b18f2e01a22d3c0552c5d121eadb8bd481b303640568eb90fc2121c2d385b121451706099962e8b4f169c24387e11d720364056878f018a00e4003800d0f5e42843cd883307b2427cb2e94890759169e7d18eb91fde17042d390a28b833ae424387e101b202b42d8c78f00720f6c8504487890e428481e90a50fc23ae401680d90b62428c66c80a9099e3fbc85494bd02c916c624390a10b8242ac3f08eb9015a008c1f0909f0736585c41b8da30b620f226d1c01d1d721f8481e90a52c1a3e8c24390a1073659446d184cf215256a471c809b1fde59660a18164ab530534ad4565181420264a618fef1c721ea409f8093106e110423083c5099e42a266cd6592149121e3f08eb9015a031424383d9213d121e7d18eb9090e3fbc2d383db2145121e3d988530f5e20cc41e960d0b8242ac81e90a50fc20f6c85180a5013e368c71c850519b204fca5483b10882175c243560da07a42943f08eb901b202b479d80350f1e583426884d3215242841ed90a30152029404f8fef1b4638e4b26c46b028e52a2b13c82f009116c62d885b32cbd58968ac960b8fa6058a81ed6512c9a00e481e8fef0fc23ae406c80ad01521e3a380c7010dee5432ac8c11b02c5533e027965ca97b04640a38fa31c72027c02a84492c761e8c041503daca20f9c85187e11d7240f41f1909ea07b00e47d1802d01b240f46d1804f014a4b54b2e503d9f463364b0c47e19d7203cc8528fa30fc2368c02783e3213e0f74850839b2c9a1e7620b879d2cb91f8675c80e71e7603cc85280ef1fde1704855801d00460f741f183e72142427c851839b0fc23364b12839b2c4e0f1c83385b10359336620a903c8fc311042238449215238e40a6809284571b9c17b42218442182411545c19d7233643f085c11fde036405683e50f1e427c1ef83e92142428ca7480a5291310546d1903d820e429a66cc0f32cc91f8601187e08b8317041f490a28fc300e401b90a12cc2419a2e0cfa31d72169e05480ef01b202b400e878f2bfa00e401981190242428471c94cf21510b7600e80232911036601185a71e76170484581bd038a40f485583df07d60f9485090a5213e3ae4b05829905ba06542cb839b0fc2036266bc29123951706b3390ab037e40f401185c1032a1afc1de85ba8b83008cb3390ab0372419c0d681bf207a00749278047015a335c66c829905220ad4ac88eb90b82031c85087b310a659aca5e90a4acd7169c79d80472cd1599e75c966707be4282b33c5a71e76599c14c94c9214a134ca6490a5008e02b417b86e729771404a5d8862acd3134c27f56678b4e3cecb05966587d64292b05c4d3008e582c21f56618b7a06b2ad1d5a302c5533e23580928fc31edc3f083ae8b770644ad681948b4f169c84594cf05e9169e0118cd719b206dc0de81c520ce40f485581ad0b76543436185a6a99f598405f8cd719b2533c83381b32cca40f2a67d6672156598405e8cd719b216eca6791b8accf598405f8cd719b206fc0e2903d2116599615a96638dba0beab30c0232cc242ac0dc965eacc3335c66c96612a1a1b0435b85e8acc302f434382bb0dfa0beaa67c0bf0046543415a94ceacbf06b483354c18f5a03122b1c09f0896144404194c10ac55976052841700d1596e0a180e2acb33ae4b088fa2acaf013c034565581de049cb25564f8dc615ccb1152bb81d2046c95d80d6ac7b14eca5fc49f0a5552f6a5e81652c7952f6b278f3b2c7a52fc8548149213a52f4163908b2ca7143417d54bd9f460464b278f3b016e3ae465bc0e7297a32daa5fcfa32c9e3cec75c94bf09aa59461ee90a0ac9f3e8cb1e8eb92c9e368c08390a702ca02c408c8143027e42a471c851100aa040c3e287ad0192031414c80f105ea422ab27d63d00ca045425a909f01c604640a1813f215238e4b268099082e112ca555645809a0264041563d82223fbcb1e96452152046425b853b0afe3e8cb2290a90232335c66c811b023e3cec84e875d01bf543406f563d9fde58f475c964f1fde57f405680af01c23ceab27c0a92c9b0f9c851564b815e57f2b24c4150759591e26a83c4ac8b04847d15643893e149ab20c65b0ecd58fe26a94beac7b03bc75c563b80721e3215ac2b5055e1a82a66d2b3299958e620d8068ac6f22d444785b8ac6b049cad9563381de530a02ec05b00ba1862b18c44b0256020ab17c449010558b60968235010158ae09694768f1f00b43c75629805a03cc3c75627873616cc1e3446388ba118c30c5625875a1f8441c56238cb61da2a75c47307fa11c4a75865f2bb9588618f834b1171587e1ba81a8ac3b1a94396561b8ae6506aa6ec34f039a1d22969c57325a511b6369835505b6458c9094467867e5372127c46708da1862123c247049e1862b0cc0b129d1585e3d480c4ac2b134c06b420181620a8406341f783ee17cc10052bd82c64af427f45a78b4e0b02b09c02f01da00d4a2856118162583e079960d818a582e96c84feac1311a4992402187ae008404a5607836605a40c35605893a1424b01c6b5098152fe07380af026252fab00c83b22b200141e255ff80be091c04a55fd82c6476406255fb8496)))) (q (q (ReplayFast.packedGroup 6 0x11fc3335753aa66199aa9ec3212a7a54e28fbd1f708755d46a47810eae9f071c949574d86964272ba1c6470ff22224451974324595d2e32085d12ab15d2636a88b6ae8f206cba2c7f9111208fc334974383362d42ba0c1d104de54f418256e1851e5b82b9fc6550dc21712b9ec71f10e221dc45b929d0bfa0c2a262c0fb09895ceea9e9292adc30764b7057398c0e185c114573784ee54fa9f9c7d102c511de23b83ef1139104e209866a96cf188430e8b6692e70ff421d495b92e60c844ad46c18d824fca9b5c36f26d5402e7fe8f8702623c4272bc62f113938867108f150272404a70fc3a1081d37fe70f8f57025637fa70fc1270246395a6fecdfd20163c4c09c8e1e9c9f066c9794dfd9c9e3d3c0958dfcae6b3e2480581311e254ebe19993aeae67046c7a5526d8c8a49b2b87c127025637eab85c2e5033e5c3a588c5d10cd12b3eb858acf05b62c42b85c2e52e155cc67d090970a224252b97ce4501ba048c7a2572d86e2078418b4bffab2a48cc18c4bf78a4e14a434f861706312fbe5ff8bef0b9e2fda5fdc5d717f55cae906860f0c2e1da4b94c6910a595c9e1b8943caa631874a985725900e22f2b91c6030c1a10d2b90c3a9086959aeb358318ae3f191c334571b8bc25c5e36e85c4ae2b012441f84888b57172c0bd85aa96275c6cb8a8a0095a35c5c56882db16255c76306852c9107220c453571b84ee099c52f5719ae320e141c38ff8ae33424c1c49008ae2f0bbc1728a7891a3234430b8528ae2b09bc4d757138d3e14aab88c0dd09ed5c3e36486410ba216dc9b686eeae1b188c0fe5559a45a5564b56570b85de29dab84c3871d2d5c1e0c885aeae0b224c2dc526f86b6157493752678cbe499ab81c3552b255c060f0836f24195bfe1ad85570e954dde98284950a9e4ddc47056fd8d4e5ba49e393e6adf748b4b7cc89f114d5bde0e8828b2deb067cb79c2cf047e5bc63fc880caddf196412d95370b895bb636991612342484c2fc9292add71894355859cadd3175cb5656e78d3e0a4491a852cace7191cb3956e5880201ccb71c63b08795ab636696acadc306240bc56df851a4d82b6ec72d252a4a5ab6dd51d0d8e0e2cadac5d7291b523461f551d8c86187461f85d72a394bfe18f81812a7256d497f56d9863e1874b6787872a715b5e321832b04ee11b2b6ac32b04ce072499056d385b60d4486b56d186460744985929525255b3e0c081cd2aad5b36191872d119e46841a786d3252617e4b6156a5919e17e4b5256cb8aae03ec3a6874b0bf217dc33d84c4a50709bc94156c98e5a1feca1856c78d5e175cb605529832a54a2aadd55b0cd151b6a368c3ead8b1fcc46d56c3a726484aa15d519252a50aaa9cc289064a54e2b60c2df0d9a1bbab1bc5892c6d515e2c89456a82f1c9ca0b537b8d6a4dea8c5c589231545f634f917ca76f187c9db56bf8c3e5aba95ec0f72579592e074964aa97703cca5d560180725802afec0ef2bf9553e258954eaa5b1afca96532d8e4e4cb2300c6210c01559e3699566ad530c7cb54568981325a22b3ac61f2ce959ce30f9672a9bb0c84a6e52bb816e4aea2e0c09f0b81158e02a8562ab1b1b1cac6562d80aa58b2ac8c0e92b215af62758b2caa0303a4a8055498c9e5522a51c5f529454e2635f9388ad6f0a2cb5b56b58caa5ad2ac9c6432b25080607882008b4f027c2d3562f813e58bab18c09f2c6158560769614abc706ccaf155bf81d256fab5dc0ef018952ae04c94aaaa0b06e4a825513837a544a28cc54b0a314d8e3649362ad5718ccb555679868259e2b0dc6e32c3551ae0d9946aa0a318748284e6f8c6239ba469c64b11a552be04c94aea8f3027ca3c5475815651d2a00c61f28014ea635993a89167039c459489b8e3e226a01fc033007d53fe37094fea7a31b049e855698c6e55a28efc16f23bd5ae632f808f04c5559e1b0956723e15ade0e6836106095ad6370959cad670c7c13796a89c9f048c0938e4ead630cb4137930329c14ede9db9592ad030a44b4052a3a5460c62b57d3932b255ab617286eea5ff1aa497f56ab8a9239bab54c34b2a7a58823a0c3430e815a9e94e88db0e5d5a968d08304ad4717ac2f994a0922f083c141450181da0e6c26983af122e1402b50d507063207840d4569f916a202416744df89be03822d6c6bf0b590be626787e105f213fa3f0c4cf0fc15a7600f8074ad37008c0705699806a03b43c654138322504c0c95697837216640b48184ad2b1acc2d5566387b6598c2e1408580260212b49c1e304ae4cc2b48c60708ed5a3e32f8474ad1b071407c878c9063133c28143ad806220c43c6800d07595a2e307861708f55a2620d94aaad0f08d4afb568584a61862b41c11d2bed5a061478028acff18ac1fa853108394f0639393c0acfb19741ba8762aa7f0c84a9f567b851e0a4420256798a92536ab3bc3f1083959d613b93a1243f487c335567384de19a2b38c68b0d221c52130d2c10f6a020c00780d484b309843078258acdf191c120566d8e7e1ac435e8aba9ccb18c4732566b8c121d0ab33c8e90e995996470881727cd5986294852b094a160ab2fc18b02f10e7e91486b5073e1a841498028aca3235c97285a0aa3f1874a8f5647894a15a429256178c3e5462ac6c6a52b1923060e888c0ac1b180c3b455b78ae21d9265bc0af196d53461cd84472c8d) (ReplayFast.packedGroup 6 0x1b341b0828b2fd6528c440880b253e0cfc47d88f909914a7e18e86cd06c20a2cbf594a31102202c48a891309930b94b768f4b2d5a0b441678823037213340768393072a029c27340b9863a5adc94e91a111d2208c94f831d0d9a0d8414597eb2946220440582e51e960e5416884c901d2049c05c95c2b0c71f9c3ef81a326c60612930d2610de1618618e86cd06c20a2cbf594a31102202c40082df054e1bc416880af099a583a72bce571035617e1ea84f6b0bb193c2a9874eb0b7193c2ac874eafeb0a2c1b097f4b0b31b9432c85c491831944460556d83b655b2ab0c3a92ac1511616f9444b0af5a8cb615855a7a22722c29c80f05a150562c89414ae531964aaa5525850e2ab2a42c56d080e5ca4beb45f5817a03922f6d4850bda17d4a92872aa85750ac55f56bf8c865afa256c4ad01c9614640082a4b09f187c39553b38c6e4eca0fdc62104d2104c0fd584d8b0e4fbc9da584b87a20e9ac24c6430c9e2dfaa2ad45511a950562529414b08f067c40c880b059d4e661f8866727321142b82c52f26e1504646a88cf116e21b4a0856efae0a216a95ac1df2ddd226e2e8889b256a23729dbc643276d60e60e89838aac3175cab0905097ef0cec5fb51a586760c5a72bc71f039a230e1f88e568bf717fc2fd91a51185521638c88b5116e238446a9484b08b0d7c14580fb2e79610e2e885b4a33b467498258418c864c12c1fc5910bd2354a3f7c7ef2641222e44582aaa70b15749c254a186ca19440e894a08537167414d86eea9b70d04a6d583d8c2e097ac1dc07704c522168d08884b073194c1f8889eaefb0fe4bbe58378ec61d9432d857ca90b52143955835ab960562aaed16123425572c19c6490b7160c62eb8bcaadcb14fcb7256a7864e5a9ac17c61d113960b61b1942ab0572d845c1847f17bd608ec118a8cafb31b8cb3e97d8ad0f0274b435825b04a5f4ac14cb3506462f42c13c54108cd60963069814b0472ae423f8a94b0431b8c35057d9afb24714be9581fa9ba1faac0dc407303560760bd82a4b03715bc29458198ad64752bf7c2ef0d8e5fbac0bc2b10d41604e3bb8764aff309dcbfc4bf78a82464c5fb875b0e7e1a2c3469812b02b12942b4852cb027150418c98118c2e14aac07c64f07e25292c06c29905ed602e1a48b08b0131974abe57c7a4aa5f1ac03c56d2c4555f6371957cb00b0d64bf95803a41a1a4c3b4580191b24c4291dc5890c9a067c91d57ff8eea1cfabfec34313715206a4082b8aff75f144f897f984ce294abf3d7e715020cb459e57f7afce437abf5c71b2fd55fd6b5196cca423188c90857d18e3e205cbe857f38ca2484aa38d47117b55fc62ae8986aa4b549446757ef8656237abf6d19d24e9528e40c94a2afd717f434288b7253a528e471955c8bfb17f4a5157dfafbe2cfcbf4c35914555f8ebf197e90abe155c5bb57e9977615545c256a7ad4e22e2bf3c323063e2af2bf2d7e5157a0cac4fa57e5865a0cbc4dc57e3932a261c2a98978afc3154c58f57df869e0d2c52c575d8b120fe4bae57dd864227d2935c7230cba49aabedc4010a7e591abecc6e30ad21d92bebc56d23555f562bb8764afa715a4938572b8ae20dccb9557d1af2a22d2aa2c34d2a895f3e1a68304af9b1b8c2bb924caf9715c499f4309869a0c22be4d777148d5f1e19791a8a4bf075c92f57c584ee09bc4d348c985ca0d244648f4aaf87054c3ad8154919323244158394a8b702bc073945aaf830dd4bdfc5792c455ef613396a8af770d2497f5551aaa23d2abdcd73908795d5e1779756aaa3554445e535586e24d52aa8c6cd2aa15ede32a85c2af6b09bcb8f541d8dc61974a0e57b385de2ae2bd8c5770ed15ebe1ba97ad8af253fabd4c26f2f515eae17796b2a83b15dca0e57a98c8e19aababc32b2ead5e9e1b9940aaf4b057408657a38dc613b2bd0c37322e156ee17795baaf3f1974a0ec3750ed13d2e366941c9c9737f41a9875b200a392c0918f4a895b12b49e154278b12509abcec01b0f5d2586191834912c14f6e46a93a0a3530d449ed45ef86461c641a4828b0db217bc8d4872caf374684bca56e7adce5e6630886a08d6f1b7c35b828d265a4d7ab73c28f2dcd5e5eb4086a0af2b17f43408304af27101c29457918c7601ccbc7d497072605ec1328224addf069cb77578d83c25c4e9068293052a48d4b89551b8d16546a9afc28d26bd510e36c9442af17172c1d49194af130dbc18b578785b654eabc2c6dd0b85090e01b803304855e0e34686930e2d5e063199694aeff4a549d0577d8ca622729f6d47701ea4fb2bbdc2db054d52060bd81f89623185c1124a4b84de191cbb2946f023a0e5a50ac64116212586366948092b3256413389609377285413389ba93cf279c1338a4aaef30fd421053f186ae4fc2bbbc28d2e4d5dd61ec84708b6f19042e886c90b6d54ee9d092552a754d9e9b394e0aee71214050866b0bee10822d8c04f014216c2a2dd45b01a95dc605880c6ab4702c407795a2a3b347640b1576f8ba21b24377576d86ae5ac2a9dc32f2a755dae3228668ae931624ba4576982ba0442bb3c47f2ced5d961a581d106115d8e1d48065086d4f1e97b93c72d595d861a493e6aebf1294350575d8c96227abadc51d0bfe0c22bacc6452ea959e631b9678a02b0e2c1c89014aeaf188c0c085d72a62167433e92f8aeab)) (q (ReplayFast.packedGroup 6 0x2e434285b10a8e14ec5d78495179116c634284930d4e1b0c05c86cd2ac216c41a08c028d0b1a9c2c380b905161c7c36688b50d0a22fc94e96e925ee28022d8c6a70d8602e4366956111920c8450042298d8605b405c828b0e3e1b340eb8343175e300c0c78bf50b0e1a9cb7488bf116a124c24a92612ac105b617f86e704521ca43b7816d05ee0b9419190df120e0d140f586e70e521dbc17b80b905ca0c8c86f849d0d4a0a2c17f83492966439c1bd81192d9616c4297810b02124e0476a8db7201e58cca2495da8b6313e487e84bf0b621afc2988bbc8b6313e41a4828b1daa12fc07986bf158e2fc45b494e30c3e01cc9c185b11b6d241e05c832305ca1a94366930b11aa202c44086ef26c6172c2eb8bf930b22b341a48e4e82db08a435280b90d864d044eb831d2ed214bc2a2853b3052235446788db101622048d0882b0d4a02e414586cd06920b947a589612ec24bdc9498393072a0b5c16780f70176280448389eb00ae05b40da827b0f1212643bd5769893a12fc27c94b38d4a3d2c45f8b6f902e1e0494985f30e59275e14c849d0dce1ca43b786a5098e02e44eb8411296661fa4ebc0b930fe15144eb973716dd4d061148299093a1b9c394876f0d4a131c05c81d7067a4d04bb48411310652ce297982911aa233c46d880b1102468441586a505161b341a482e506463d2cbb082d11db60e54079811b2965620e19e987f8d4a0c8c4645769867a1a9405c8323119215140c78b6891931b0c25f84f92ed223229a0c2290d86127435280b90d9a4d04c3f852f3052235c46a92e51102620c1d484c109f23d2ac41c0b920a22f82c3fc6c30d4a55845f053418d8612742a293c528c508a605c82290d521a9cc3f934115a62fd460197371406075c0c753418d4e1aa405c988126822b1ac40c34124b5618eb9b89bea6730d9c99c583f8b1e60fabaec71d2eb9170602a85c08ac704d42b1562d813a58b2c2dc6d130b560ce3929414afab1b3cc1957bb8dc65f525b3c61f16cd50ce314943289bf02fc26f48cb8a820cec18c868d30c6232a3f4c1b90fd1498629d8bc884534984bdd418f8c6a0cf49e8818f04521b041dc806d2d015eee05c8be6a4c35eec2a3849d05ca1aec3669260af7702e41a189f6aa5f0b9436692f90bae54bc82852f981722b34bdd8a008a6b173c29a9362a2bb18a4a19818125f10d0e2a383430c724572ab0d3df098613e4ab05261a5ee498440c55278c52173ca19952726c561fe3738774b0fb0c74ab458478516611c8f252718c0649c28f9c1d123e64792c3dc0611c3d61ce05c8ba713c661cc55547418c721d02bdbc6e12f6d4f962c393e4b0f311f421d58778ec247143b2587581a63d92bb9c0a72ee52b0e2e885cf158561ae04791a2b0c7181c3a158618c82199ac2fc7230dc613dca8680dc92370ea42e5934885a71b3401b803512360b7c16958298e564c4430f8b6eaffb1dd49b853e583024f92a59c0af29655fde0e88304a4db1884936538186464e0439742a98dca617a05cc2a901721d14b60c6e72baf1aec76f542f8a8260629acc19b253d21a640594a28a6b549cc3542a98a6a0d841548c3f17bd0aa615480b910d21d143738edf8a8e5ffa434c6bb05511bce18f82a485530aa429ac32330c10aa629a88e3055221a4470881725ee2e7c2a78495246e220405c89f50de613e476f86a717a246143608b610d3e0fd49ac93de9dbf22041b086cd05161c7c17f96ad116e5fac2e58587123260a2460c817246e50ba434c0b90e8a1b9c17b82e510d121e635f95ac90d31dc4bfb42a9898e14d44708817246e238c440880b11ca4b9405c83610d9a0a2c24e82a905ca4bdc16882cf019a2af436189f50de613e407693df27ee518c29783a916c20fd443c96ad0b9606e448c84ff17a221a4c3a86272ffa168243cc6750d4e145c5e8854b0d821a4c27846f385ca1b347a586f30d4e172c48c8bd08553238440b88e31102202c40083610d9a0a2c16f86a92a725b0416882cf0de206e407684ff10d2218443187b50f5652f415497fd1182509407e80d68a6b2ee429a88e1102e238c40583610d9a0a2c17292f705a20b3c0cd98630172127c29d89f5173e075c06989932c8614ac30695d7022114d65dc88e310160d843a286e705160bfcb65853b06f61dc4366912b0a6a21e476f87ad05ca52f4168586386c21b9c3a2877105fe0de4c31853b093e1b0c9e29520abaf0524aeb58638dce618a930c88124c1570e07695c285af00dc01a82d6af17199cbc5841eaa6f2464a9b8222a85f50bc28f58758b0e189c38f865103a2227235ec6bd0e7d61ce353828b05be0604a9c832530a22062c38c6a92d8161be38f81cd0c462272ab5c6a72ad561b644094a2afdb61742a997ec972b26240698b94b0d71a9c313859ca53f197c94f586385ee0b9487357fd82d2618ab65c53b303102e605c831d2ffa618455e96cb063a02e4c30973717bd5b2e19e89f4a6734ce48bf96cab0d30b941685867a426490c3278b8ab0cb4a74474881d0f0612542a7874f0bee147abced79d2979618636686a52fe95ff6354986081730d0405c433f8ba2234a05cc33f063a0734ab3864301721aa41a08ab8a53f023c12e44c98a72590a19fc0b90d525ff205cc31d06c20a2c36694a311025fac24986bb01720b7c37884f90a8e12fa05cc0b9063a) (q (ReplayFast.packedGroup 6 0x631e36182fb0575631606e827d1e76048c71c58c385b62c12c60d23f04fd48ee0e48267247562fe36186ab179e0afc0c68029249e62f29c9c8cd13e62f8c31698b9063a0cd455d86ad27262232c5ec3b9098562eea4b8b04911b223458258b9b17662e452a81e1068e2c141aa8be5067648343498777247d47e632591f8b17762e452a8b0506a62e9c4c858b986a22c12c5bc54f0da245ca466c339119962d61a99198b0c30dbcc3048cd919a5b7c55d8b0505ee0b6c1a18be30ee20cb486f58b38a961554b118b80919b2334c58c3430eed2336466925b17c523364668a55160a5e844c883532dbe2aec16d96b117b962be1a896b0b15b541ca4c58578a862d7abafc7252ebd2246bea889108b15a961a796a330ae5a9439658ab86be2c12c54c347267629541ae8b04b14f56549af58a5831a628e8e685c58b920f7c2e2495184ee2542a6fd4df072d62863d6877d007a031ac4fc577313b1ddc9d2589385ca18742eb9892a84b1c7ca12571dae3a1da2a59c32329656266bb0834d0d9a0a2c1729898b1371ddc96957b98c765ee2c4cd869312f046c1ca589586460fe41a680fb0aaa62449c15839892a03ec28f52038c76480a456c329115a4a5694a930aa84b1554a1257558b0e60e44539754a84b03ec1fc981d103621ccc489424b12709bc323955ab1231a0c28f555f8d960f0c325955eb11f440c86a8385225d4a069d092552501406e80d988da0661d6c81857558c8a5d52c41c587310560e638f983883d305c40f44439886a042c21c575d84f61e22120c6472eba00cc120546d849609f2933c6c728d947b68f69266aad72cc405c8afca8db51b4ab5555f8b9e557ac45d161248d622629793b4aeab175cbaa588786aa1d2ac42cb2101722ba29cec86d273961fe363987eb10718a48d35811b0224d7ac3fc3232616233c8b0834f0e9561ce1aa888cb0c70d3ca3e47fb8ff61d32c30ca55248e2c12c2cc1c922d951f63a6874b0bf251f2c28c26504bd60a62b8979eb03b0744bbe58018aa22e72b9ed73d0a3d5ff62a99258afeb4a744749258ae4314bcb90542d8e36193c1f8889d10362394a168304addf5bbc26e499b8b9a266abe3c587065261bc46b930aaf3b190c3a6578984d259ba925c1cd06525b72120c1d1064609bc985924b04815dfe2a89288aed31734c30575d84de191c38c861d0b0e0c8c1a581d12616235c46788db0ff2222444e91a1105647f4a3797a92f6a5d949f6c393072e06e404f844527d956762bc91aa87a70f4cace55838ada560ab7ec6d32fe95baebe393a0ab07101c29655758d92187c2e895828e57187c2db95750e551d1e32785530e8d28f6322864714795b1e46b9673911259ca5f9c5d10b9a2fcaad9c26f24d91496203856d0a49559636f8716aac30ea425d553ba89252f2a98c2ef0d521bbaa97c6db0ed646aa2b7c4070ade211aa7dc57923dd52c613b926ca93b127ca4e52ed8a9a4bb29fec6c70e8d4f5e1ee83e708e54f1e3699564a703127428484f0a6c711c423a808f0afd4d0620b81f6a5f31b6c3b452e190961162957c1b3255d4a8e3dc87e529f5498602680809a2f038c06e86df2a1933f6091809b2b224b0cafb4c0386722e9a2d5c6a910022204a4b85ab30e1259e1a9896697f30e2487340c381e602c40614805865620125fac8cb0a8222825d3c1e12f112dbe31d81db067201cc1df92a308792da636182be93f34ff4198818130a223524f1c55125d9275e19a89378d864f5a48cc7833001241e24a854d24e92326bae88ce8fff5bac97093b48edf4b54aed46859112206a24bd5c30006139a169c54d26a5063e19e93d1031e1b041dc94b080af0b4c352872905fe015c1bc80b90dce0d2417283230452209424b83928b6302bc3c7449796261dbc8739109067a0bda169c2e506920bfc02b837901721b9c24b82d3068609fc589908d213a0d0417b4497863a0d2417f805706f202e437396c105a729843b78c0304de0a04859422986462dba0b6d77f25ed02ee1fa889c80af05b402b82290e520bfc373876f01720b9419182f719fa1a94145871f0d9a0d24a5990e706f6046424b861f0e5a4e0c46a88db1016220445b882b05a60b44b5680bb072a0e4c26680ed0bb656cc13d89372699125e05c8be084531b9c02b87290ede1a940b680b906920b9419194b309f208a4a9084972a76278c1ce89ea892f2eb45e2839d892a17ba114c32329660b941a486a501720a2c38f86cd03ae0cf468b8229073a187c39688d51016220445b82d10dde13342e58919174d0e760c78bf084530c8ca5982e506921a9405c828b0e3e1b3498588d51016220445b82d12dd213345d6417da41e56842e2405782fa08a405c80570d52618c566405782fa05b411480571192151c342831d01720b94373839d2e6e5ff44fc439d81720a2c5f88a01159a4f1c97b85cb1032483c400981c80af0b94145871f0d9a161c35392f92a5e175c01886ef117e22d41ce828b01721a9c36685d70dde22f440382d30e3e161c45f88b50b2e0d24b9b987300ae26fa0bec0b906862f9a02bc4972d8e22f440388bf0ffe205c36686a72a6205f41458349063e5bf418282a705a2015cbce422982da08a42d8890692c3151c732490791920d042a38684919302e4601973714051a1605c86852e6e2fc47328c028d0b280c73289f88b63) (ReplayFast.packedGroup 6 0x1a842e4950d052d022e204808b08f50c261848be326022f7406c8b3b039a1cd45f2830917c6188c3ba83212df6553239ac30917c6036459d92950c7218c431b89f3179e2f745af858707ea1cd4b7291f08e6b0c245f192950c6e2d7c1fa8631179e161c5ee863913e6036459d873523e326448f88b0530de206c97b4735a4aa2e04b27834701b22cec1848be3252a18c45e78bdd0c7227cc96983210e6a15cc0e686050232459c40d849d1112558cc2f83d517ad49561848be3252a18dc5af83f50c622f3c2c380d9167618e44f981cd17ba186c38f864522da22a492a8b9d2f5e4e1c4c857afa83a2954134926ca4ab4a541848be30c622f3c2c3863716be036459d871f0c7227cc0e68bdd0c0649543c189070a9a14bc30083c107862f5c37085c32f370f94a95451b8aaa146abbcc587305d5bee1fa92a716bd5b965ce849524aa1e0c06c8b3b01f6600428f56d38d761ceaa41c34b21654e1e06c8b3b064207341848be3069a459c40d88890fe2036459d8321039a2f74311986f2aae48b42c3817b0b96483c5e7529586122f8c06c8b3b17ba207c1a1834113e62aec13b88df318654f28f8c6450c8e19045c08a552f5e2f5a456c1cd0c465bea184d41729062d7c456852f06121a8c35686ab15762f3c31983bf1b46130c0c684a3249e48c4037843c86130c2458251858e3e1cb446b88cf2f36607243ac5870c4a21d49854309915a14bc1848991282e520c5af80d916760e745ce941d093a2954b688bcf20071afc9c348ad86122644a0b948316be036459d8323115a1cbc8f888cf173a468494a48ad81b22cec35686ab15762f3c8c289f3114a233c8d090028613036459d834d01f6505ca418b5f064622b44f9830915760a243569441270620643128801179e368c0bd98ba915b036459d834d01f6505ca418b5f0646073431693c9115a206c5e787f11b4605ecaab8bdcad9b19fc33986790d02457aa41c0d916760c8c298862b07ea49543c180d91676520c4c880fb0a361474c5986750d060d1c9c15483ad9a520a8f8c49523e15b36298862b01b22cec33b86ad0d562aec5e7818f13e6073446f8305253a236c39854838a6218ac06c8b3b06461ca439988cf2342520c3418495173a15dc371941d302629541a397f6a90718ac06c8b3b064614c439988cf234247c45ce9295a83a29548f28b04a3e3036459d88df29062c12184c33d0d8649543c180d916764ecc8c28be3179e1894355929506462edc1848a5517ba1ddc8f88d190e466254a858b80a52b5b941f093cc86131b0c19e93b317c646145e780d91676074407d8323252a0c22b5bc5a110f6235498555379322606c5c0549fac421a14bda54818c5614c4bbc508b8d86036459d81cd2116206c94e91a10fe2222447488230a8222345f28bdd069a0c8413b862303f20e4c0bd82d92cf20d045af82b929621a7c2928b80911b036459d8367111a157c2ae8b8123122e72a29d88b119d505e8f88bdca77f1aacb6653bd839a0ca41a78815902a4ef433b949ea77b484c3388814a3e32f9458280d916760c8c06c8b3b0c861b4c1b0921311c21e04b0b8abb102e4ef44f9861f067a239444491f12616071ca9b8bcea77b0ca4b5b539386c2564a92ac81d01b22cec92a900313e5495692a8be311b22f7406c8b3b06464c2c5e79617031e2aea980c34313e54a0630f872ca4ab0d0c40e89f32117036459d9003a5ee2c127d8c78311ce21dc94e986291bf036459d8349160923361ae91e5033e4bc411f41e58526079490640d981b223340f0836f062e237c7a4c33b0eed237e4668b0501b25c041468abb05b60bdc1b798b921cd233652a8f4911be3ec45828be50ca223344f9826708da4a027d8c0d92f4e2aec17b8b0501b20dcc46689f314aa099cc5c82db04fe423246fca551e92036458288df06e60c5414682fd2da62aea46fcb051e9223344f9826717ca194446f846d1575237e5f28651160a1b4c7a488cd13e6099c0e498b90d860a347d88be30c5a484c46f88e505b21fc4a404fb1851a0c543618be501b22c143698f49119a27cc13381c92ffe618446f88e505b21fc415c817b03f218bcc2b4f49919a27cc06c831d06560cbc55d8be30d865e9c76f40d9a6023d2418c81e7119a27cc92a972d14aa099c845899104fa02447d880d9318a3fba7d8c3190c122334c6489f29e9323344f9930121162c144c88295051a2aec17b832b05b63ec4801811b01ba3d22980d25521162c144c898b9119a27cc18e833515760bdc14382db06762f8c9c98a5503c20dc432e90052302235446d880b10560e4c1328fb302364c041665393866a2aec19d8be30d5a23344f98b0524af0b6cb755255a4ae4954940c3351575495692b8be5160a264446689f305320b6c17b92810ee249547dd812127254a0619d925797ca2c1446689f3277a0a3492b508b960a23344f9908b17ca4efc92bcabb2dae2f7292ad25517c5422e58298b9119a27cc92b8be306764a0455d82f706560b6c86b837104fe5fe4845528197ea2edc19d8b05132223344f986c3051a5ddca29940b14aa1d6c3aa826704fe505c5ce80e33002034c7a2525782ba2c144c898b9119a27cc197925515760a34bbb833526be29540f3826724ae4a0429798bf04fa036292ad8b524aa4602c65c609103d62cec5986e330016326197881f17c5))))) (q (q (q (ReplayFast.packedGroup 6 0xfa46948bd31292251c8ee82fb0e161c3c2ca81ad0b96182c30981eb22f22f9c6a78cd11a8e502413280ab04ba4bf465280f7071e4abc68c91b71971502630e94090cd134a658491dd05f61c2c2c88595035a182c309825b05ea0a0c9d78d29167d4bf60a28164a3bb4bf42c88595035a477297ec5cb06f2184c2c8935f25f947765ed8a5916120d448ee4d29869234a297ecabf17b6296497e8b08910b50cc4429538a8e3163c2c89470aae7163c2ca8192aac345e434e858f0b2a0d04a4c55418f024c2aa9bc31f169153ce19683231511537e34e8a8926c226faa55c69b0d12130296bd2d717cd31ce6118c732b7e321aa45cc11191a07c4644548583260acc113544d91aa460228dc3f90a3550b66158c2f071a30caa0bc69b0d12130aa0ad43d06894b5e96b8bbaa81322a43c088ab10f61a6c34486ab276a166c2979560a65f0a2419382a48d2b1a3c34d869d0d2a1a249975403820e10d29fec14102c94e1e347869b0d3a1a543448141265d4c06a018ca0a5f7199467152e3abe6324c647838b191908362c78595041a064a94ccca12bda323294bc1811401200e14486af039a0604990880305494a5634d868907c612fa3b7cc95183631fc05080ef0edd003e00796baa4af0fac38a52558882025a925c6c32811483e947922b2fa94806316961ca0bb432c82e81f11ba947e63019690a3e31424388519f86461cc28b9c495291544f631586a50ba255cc988508b9cda113c89c4e6f8d4a55d25fbd147227a11247394be58b56238a5f1c6c9233d2f3e32793fc971b173459b4a9987ba0f9c2384a5f84de537cbd44a3983924a62465c6d306aa4bca296cb390a5a2f7c19d854b17fd14b6465852d1472263c5f0855f230e2dfa51cc8cb0a5a2f845cd855d131d17b614385ec93b71a4cb88452d9672232c2a5852d179e0dbc587854b14be48ccc538acd0d5a0b6cb759361140114b659c854b2b2e2ce41b7852d0a962f5451c88e10f0248cc5ff831d13b528e652992471605276e392949d16fe15645cd9819282a14bca26452d8a96127c293852d0a5e10045ff9597063a0d1c92188e10f021cbc39886ad0c5650041998a8e91972f8c465899d86e62ce2465cb390a7a2f8c2a589db1472232c2ad8b9b094a1b8c8ea8a9917bd232e2a5899d2b2a232a54ccbff24661ce421d4a39931e2f8c394854b14721b8cc0a860d0ec21ddc37198150c2248cc45d4a3997ca276e58183710a9628e4aca8bf717fe4d7c5c683391532276c356925697c72f8c59c4be58ab62e6a5f1c54b2b2d2f76b9586930d3e5c725e7d59716892ede123933287f70fec28f48978832112ca55480f8ca60a2c1a486d9033e0d9c4478897102e1e1440791e5240247f25cec3fd076e612a3a1c6390e85091694596f104892e06c0a860d2af92d7e203849f0a592cee0cd983a960b0d3ca9c49f3850e5d22042c0490f1a20bc3d18085078d26460c498a48e0b0b6cb4f45b98e0a16e246fc2d1253a0e3418348cd8c9a2332446c6511029211e2a791728e9f0bdc87347358a624c42317c3f9120e4b8c22c4627a7ea024229ec49f2b050c2e2a7849530ca230418588e10bf21d3a1b3c6d523f1036606c877706cd103636187250c221034bcb443b8e4a5e6429643098d861c9425285690dc65b9cc0a40d986122edc06c8b3b0e3e150421d8abb304e59e41a094db13e62d7c7328607039a422c5e78bdd1322161ca17981b0a522e745c085710c8a230c5f288e5244d10ee46f93010c4e14f45af80d9167654e4192881b0fe222245ee843b2d9e2f3a21dc0d9167607341848bb7080218dc2a082772aae07f40bd8065241e10ec2e595408c4f189c4f9862317b9189e1848bb70a8239bc5e7861d17b914f61848bb70a82237c29e862f0c4e27cc7378bce8a7b4c041848bb70a82036459d81cd2a720c9440d929d111223a429e8be517ba52c45c084070ada211a29ec309176e036459d980f111a54da1b3c309176e036459d853d13221cd41b38be30a821d049b889f3179e18a458286af2a72060440d92e50b420ea435d92fa960b0c245db836717c6150455d83412cd90d9e1848bb70a7614f45828abb0d860d9c19e8bd782ca0442582c309176e2f5c306853d1322505cbe98b9d160a036459d82890e6a034c36c82db05a220243c0961717b92f5e18494bf176d1cd606c98ab16750d9e4f9862d01b22cec19481cd0a7a26441848bb706ce127c39a436786122edc06c8b3b094a46248ea93c30a562e042a5856916be102c2068be52d020d9cc19942d0b122f5a52ac62d24951cd61848bb701b22cec0e689912786149c2958b5f080e102c2068b810b065a048dd8b0517ae4a5c2c4864b1cad14f61848bb70e6a1a8c29e8be30d562f3c29d849f077a130a29ec7350d460c245db80d9167615049e5873b0a7a4e9cc0d873f13e6186c5af857117020c740e68bdd07e255345f2473586122edc39a8abb14aa2f8c2a086bd86821af252ad41706122edc06c8b3b0ae25214a7693a5160a2e0452a8bd70516194c36b819f23e260945ce51f186122edc06c8b3b0e3e0f0cb1b849329e51cd61848bb701b22cec18f873517ca15c4c5494ed274a2c1452a8bd705b645fe36b98468e6b0c245db80d916761d141a7941717c61504a17874130362e744f98b812a7245fcc2d42a98b221b941ea86570552) (ReplayFast.packedGroup 6 0x16cc00c83c8846b33140d28c6901ce145401b802d046a336c0518788846b069463487a1046a30dc04c87e724c108d60d28c69015e039c3db850b1a3a204411a80d702a2273c698450b998a069463487b705964bbc0978c7e846b093417a94672dbe0dda0d2c1a51a3a1f5c66d850b183608d461b814b049a2b2a285c7d719b61a742c7859528d246fc8dc42358f4208d417d8cc5006e00b404c92610232038c2858d2f01e62c2a3ebc1a51a3a184c3058265178209740a58b41014e1f5a5e0c1a51a3a2d0405180a7013a306c64a8c3700b205040484b41998a06d40d28d1d006e00b43c480ef27fa325211ac1a51a3a3314116837f19b608d461b814b1597037400e8090834b33140d2823306fe336a0d2cd35198a069466d81b5006e00b45658789014e027464a8a31186d2b2e07992971a5d1dbe26380e2834b0d1c6628037005a1a3c3058613034a08bc3b18769236634cc17a9297037234bc079878915960a0c1408d2d03d6098c0a695a902ca1dba0d2c1a51a692c2e28a8788834b0d1c66280370fc600b42c891b31a660bd494b81b91a5e03cc3c48acb1a5a0a0c1ed93af1a5616cc0d28361166d2b2e34e858f0b2a1a2405480a5192a306ca3491b48a2b06e428a8d32939f134426a8d2f07ba34aa408c11918fe046c3eb47e78232048c3ebc16519291ef601b81b90f1114562c785911a6a1c2c2f441a183420dfe116828083430b6415d8c5519620a8407895cf006e068495781eb050506860db87bd196205a44e78cdb15960dfc64a87930476068463482c527fa34721bfc7d70a2a20445658c95161630dc04c8c1b0fce2b2c64a87bd1962010c0db829d06fe0bcc68e82c927fa31a2585cacb192a1f5c28a88110f7a32c402181b725fa347416282f305423152565c387071a026c0508d1d1a0a30dc60d824d1293084c13f45158f7a32c40cd82ef05ca4b6428a946b18d209d466d8949192a0e1c04d80a11a3a30dc60d8ab382960934aee4949946230dc04f89491a5928c609f81648f7b1ef466d89cf814e028c1c58c9518361f9e0828d048f7b0b6415dc69d0d12083415d95aa8a2b066c17282ef036e32c496c816928d606840f587e70f7a145464a89491a5a029460d8967013e30da4b3c6110c0a500ca4749498b220fa469985cf0bae2c2a28ac16125de315221dc0ef018d0c4e1c88cda847706dc16481a0845f08bc3b98a30845f45e45598313068245e45598313161208bc2c78595032e10ec28a833b047514561a88a1888772acc584822f08762a2428a8966887716548bc858f032e2acc11d86130d3a08bc1a3920c84772c244a4858f168208ec4e74313961208bc1a389490c261a742c7859506262d044e7843b032e08ec544443b8d3a1a2421d4ab3b01608be584822f146325242c78591146217a4a384a318d1e1a2492b871293fb1aac0b645158d3a5c0211bc0cb00724f4a117c773045e0d0411b917913ed08de11b858f22f225242ca8197195632e413b828319a508de1178591046e0b6c5654237a2f2163c16d833b156508be117823713fa340428a8ca514621a248bc89490d3a163c21d8ab3951226fc56392f710362b3444495628a2b32945188ab318ce25242c785910b2a0dec08c8141029631f49718c93285a015496e809b198202043d187db0a2a2b1c5698a892b561aac657816d28d52ace4a48ce70b22165416481ad198128c64a482db19cd27f64fe8a3122f22acc4df8321194a2a22559c32b063e32944e74a3194622b4c18f8ca5169128c61968d4e93fb252428ac69d0d120aea11bc6130b2214545fe89fd064608dc1968b3726be537a4fec59112921a743448ce705b60aec56545158b2245e44fe868912921a7411b8ce705b62b2c21dd573057108de2c883211a3108be2c88595045a06c411783791986067c51882371a020c8c1908bfd22f227f211bc5910b2a08b40d8822f06f2330c0cf894919d20b6c565823706822ff211bc5910b2a08b40d8822f06f2330c2c7819f17da5b44518422f8c261a741178319041a08dc0cf85910b1e2fb434e86130632252419a9361159627f411dc2db030232aa11bc69d0c260c6418e822f04ca16442ca822d036225242c78cbd05b60cec19a9361137e2b2c5638ad30392193411f95410fed08be11d8591033e08b44a486130d3a48341be822f19a60b6c9af8aca845f1a743098319063a48342c8858f033e2fb44a4868f0d361a2411b8235045e099c4fe91792dbe2ff4565871905b631e4617815119ee10ec28a8bc0847716442ca822d0362330c65d837d2b2e0c742c88595045a06c463b8c09129232f4347869b0d3a163c34482db0722322c0a28149185a333421d823104762c4c8bc96df158e2b4c55985158a2a21d2acbc949197a0e2c6604a31966e067c51855618dae19341ae96f6a8e351c46a953ef892a1b649f75473a8e6141443187ab018e57d463049499292558417a5581ab0234daabed57d192d565634d8689097d56066a185b3199155f664585b3194155d631286ab2ca24ed2a04c69b0d1214bc25f52d99962581c66252978e1a0bea8eec5910b2a06b26a7c32f0646537a694d2d90a0925264a4868f0ee64c3c17d4d19994a2cda668c70d05ed32e65f8929715993296309869d063125265f082fb0e1625244fb82832b01252617a82990b222f6c5f086410b1e)) (q (ReplayFast.packedGroup 6 0xf6469e803912ef1e243d59633190d0c4e03c87d701660fcc1f0831319e2313c054802d07b233b401c87890f5658cc63c431380f21f5c34786890e2e02cc1f983e112ee0c4c69f8c5b139f02a43c780b1190925de03c868907b21a3c38b8039062634e24b3c0b10f1d1f5e2c885950fae07140dc81ad19791f5e2c8859519f206dc0d68cce8f7b122495684fe8d2b134c2734611a3ba329a2c9c039006e331a1f9c0f701ea33d2117c11d0f3e5a0a113c0a92bdd031e2c7859116d62db42eb8b64816701e494a80c700f20f8425a80b3044e041c4b383d90d1e182c34d86130b2a164c4bb81650052051409f814701124c54ad884f30ed20fcc91e822f139e33345858d411a9231bc6a88d2318ba06e4165802b014a03cc9a740b3818e02cc03c868f0c161844309869d252a0f8461d81070212259c1ec8c2900c630cc18c8695187211d491481650282050c06d8c35187a1da418192d1088e2c72113c3e500f1031e059807918560f941f08c99188e031c60880a50fae1ef41138c891022322c01b8ca1037e00bc3c487ab298631d23ebcc99018e30440528ca1044e32240df802f0c26181494c948b044a240c6088c4718ea57643cc810f0f1a12d4af540c7988e031c3dec0f30f79031e2c9859500b200a40568c47193232841138c890fae02ac6468811191605a45f6822d180e031c3d487932a0a2d5a603cc4719120a8c8df8c9297db164c2ca805900521a6c34e95cb012203043058611029a5dd23ebcca1044e32240df87d70b26165402c8029015a1e3c62347d780722d5a113c22725291ef61f18c9c844f32841138c8f0d1e1a2425a87d71939089e65083e11932163c2ca95ab03260a641598c47005a0f8c64e80f3252a089ca348c8d07b2579c05581c3192e00e40614227805a07ac30986051822089c05294cd0f7a204464549b58f36219a4bbc69b0d3a059409f80c092cf14ec94640b380f202cc4da807917da0f644b3897700ee1a6c34483e3097e041cb2c869497db0f8403c49c7816e570a4dac3d9192e11244e340b380f202cc4da8b5787b2325a4dac07907c201e41f28bed00ee0f6462b86110c1611d45ab809f00663074026929507c634e407981092652320465280ad0a8e530c4da87af03d62e1e3cd806696af0f6469b40b380f202cc4e383e507c218441e0860b00ee11d4309859116ae34848ee95811992098c11e8a3696af01dc1f1869b0d1212fc083938702c916c607385b094f7144426a94ac938f0f8464c40b3938e01e423e86110782182c03b847507ca163c2c88595016629ec5c340b380f211f430883c10c1601dc23a8b57138e327c6238547096a0f946508c9d180e027c01985910b2a02cc5c58a7b835a55f2059c0f3005a1aac9da957511aa06fcb148049002e02d4059882f078e5d241e249c780f218441e0860b00ee11f423a809f00661a3c309869d0b2a164c5f69295096a042429d80630632151c1f28695005202b44da81eb02ca4ff408c80db02861da41178b0b009a019ca5a962e936b1a742c785910b2a064ca4c89b5138e32d4b1481ad194d271e53d8d0f1a2a06fcb1449b5981e314c62481f5136a277419389c697db041c94a4b5796ae01e253dc2a3136b29ec54d832913692f063ad858096af0f8ca044b418c4a1aac9224b1b9aa64bec6a34b0ba3ae30824e7c22f0d1e1a6c1ec84f723ad25de6a084491a750fce1f98977099e134463549779a72135463649678896113c69b4839a96a019a3f1cb57163603ec4bb407980f2315215dc1a101b106965d98b5b0a622f620d0c58f0b2256e203cc1a100f233ac0e081bd19b60aec65841a183421ebc03c8ceb01e206946588c7f0162031c14c95aa834b06843d7807919d6080463f41a1834234b43ee87e30156027c0d28cdb186e3314408c24b24791f8e03c8ceb01e200b4347868922b200e469583dd07be34bc69987d78e2e0c4e37580d8834301e467580f1005a1a7434487d718fe02c40d08299057a031c15d87af19b60c4c61b8033013a4562189c0790d3a1a240d082bd0576336c6758391070a325497e8d1c834301e467581a1192a0c4c0d08c9518fe02c403c8ceb01e21f8c06387af0fba0aec6588839102230da41cc5910b2a0e1c68e92dd049a09fc66281eb28d520460d08c9518fe02c403c8ceb01e21f8c06387a92582026c1bf9682834301e46758811034247746624811907232c463f80b100f233ac07887e3018e1ebc3cd8cdb1022306c0f887e69023336c03c8ceb020a204241ccc7f016201e467580f10fc6031c3d7879b0b1e165415d819719b607ac3f38c1b043220461c58d048fcf013c05180668fc701e4675858f0b2a0a840ca8cb08faf07141f48d328a2b013403340798a1601e463f80b10f560322285c29905e910ee3d59632846b02c421d41a59a5a163c2ca80ab013e02940548cdb186e306c64a810528d2259c6828cb103d6578a03cd1dd005a331401b81a518d2039c28a878900f234b405287d7183501e611a8cc5034a31a40738515005a00dc3c480af045a1edc41c83e707b60fa46978d2b1a66585426985b3023201e41e59255186d08d666281a518d2039c28a802d006e1e2411a8c1b0fae142c69647d78d3a163c2ca80ab0152336c64a9469020a46e2285c1a518d233143f1883907ce0f6c1f48d2f1a5634cc2698019aa0a) (q (ReplayFast.packedGroup 6 0x774038822496d71a7cc25802896cb26544b6836112dd2d5e68b86c305e92c7617a82fb0d86345a585c02f28a1273e07680d692ef078c0468062929f11fc58f494d8d62172c2e687110dba2cda4a5c337232d24fe0f0825a927b21b48d091ac926703cc268813909fe4b6c459492d8062105c9b9492bad8e538248ec91d1ce9248e3018762923b44bc11e908892131ab4c274905aa7206048d0918c92071874baa48cd83a22332480c6472e8d23fe357941e891b123486e82a31da523de0cf836682eb18a40ba489f8c3a0d643289283243a490a448c29f1d5d22363a2877290d70a24a50448d853a1232432c323107f0d940e8888c905b0ca440a4811833e232a3f7c2870c091fae1aa827722c65c0a3ebc6430cd11f568b087fc8fa3190c91645b1806a16c2309c643245a4874b81461187ea14c49bb46058b0e4b122e7c1f3208516fe30f87308b7b04d40968f208b2b389c0988df888bf1a1c34884c2884f3e347118f1684fb18ec112425781ea3b42128c08f2d165ae2127c04d013220e493041758b0e227c3f5932080c350cc19287ee807700dc7b68f3300c200ec0ba8d83049e094431991cd07be3cac7c1827d1e8a07c448188ff04ae16647bb84271ed109467b685cf02ea360c7b683df1f06095c128892c849f05d46c180611eda18ec1ef8f8307b609447bb8257125905d601d8061006638247b695cb08be3ddc0ba821d0c6a3cac1ef8f8304ae093c4a541758b2a3d5c7b680331c1200ecae5845f1eee577408c844100c2182401b8f33291e10442de8f21028a3d84785831728da0c0c7a2817511ed16f601e87d48b2b3db40198e090076572c22f8f772bba04642208061007a087ca47810508221f54790425187b60f647bb84171ed105d603080331c1200dc79981eb03de07cc7958d83239a18cca47403b8066382401b8f3304aa3d841258f4500760e047ab403b807600cc70480371e6609547b0824b1e8a0cf41c282f51e9d00ee01b8f3302ea46c479580331c1209547b0824b1e8a002401d825103e207bc6c18f57020a3c2c7908e85023e57f2128c1750066382401b8f3304aa01843018f6d1202240c128890925f224141ef85d11f05094601b8039241d093e2cc83d91ed105d67b680371e6616f47c180331c120954a7f8f6104963d14302891d06aa253a030c0331c1200dc7998f6d18e231bc1288061049e05d40d442578b2a19947a24061812a007c02f80610b7e06aa128c0331c1200dc7998f6d18e231bc128824b04aa095cb49824f1e8a3d8430c809307be3e0c3088f6d07460fbc499861322ae069ca7f891d0052253c1b089230d130a54b804613806600dc01c83cf283a25344a7864b112118467b686058cca173e1ed8f768b2b00dc79980331c12092c1404201aa2652dc1004593826657da2c8c6c30e060bda281c09f2bf112361508ed88867134405b81312b850fce00183a929550c4e00183a90d36130a15fc6d305160c2a113c14b049a0242059c39b078901e600183a9282d0126a249656800701e41f18002801f02c408e95fc800701e41f28003001e35340dc91dd1995003e001800f23ba163c2ca95c928d2329a007c003001e06e4189804901650836309858f0c0a165465494852b55012602380450b1e16548ee8c4b1826329cad58193053207acae494cd0f9e058c8ee8ca7041a33041c18cc30232184c34e85910b2a4b7417a8ca705660c6463b8377023a0934616400f8006011c02283130166163c2ca8c610c2256ac0c9829903d6003c61194cd0f9e218c0b1811918e6038c17d84c70dce140a007c0b30626000c30895ab056634542c7859528d20e3c67040038006316c05995e10fae0afc03c83e1139e34fa002d4890f11000e18995950fae0afc05980f7000a104400780030b261e3427387d1098e01246218163034304640714049857e03dc2c992ab0dce1e243d5980d0195000eaca87d7000a1044007858f06260afc1f980b301ee16440858547194a068462980490006250c48f893d127e0c9c2e791dd28e5012615f80f70091068607b802d00934aac37382fa801f01e41f080b30d3a164405480a7044e575466f948f1022042c2a393612b02342c59b832317b1001603c959507c21f5c0598591000a02a405382272baa337c21988112b022d6a002d59507e61f5c00282bf016603dc00781a10b2601243c492b32cae31120d0c0b301ee01e42c88433091a315c3e888650f1a13fc1e1892a80930afc05980f70b26012441f885310d60682246c44100f20f840598c5918ae112461394a9018f04640b1400fab2a01e41f987d7000a0afc05980f7005a1e2402492b30f5620fc429886b001e068421992ab0d121b9c24685d1018d068605980f700f20f842978591183e307424684490cca303460b828310220a0427f81a103d645e4609822d07864ac42ef957517b1003e059800f00d1164e016802b181d0afe8ee8592800b02cc07b858f057e1a24244884f0f5a2194282800518ae58cc6404005905a58ec00283c70b9e24f2344c0b301ee01e41f08d370072320c4b38c58857f01e41f080b30d3a163c2ca86890152029caea8cdf086651a40858c5919660afc68582a315191f5e1ec807887e701e41ec8d3d007202cc03c83e11a8602a407b8c61005a25da189c07907c202cc1f987d70626350c0548c61005a) (ReplayFast.packedGroup 6 0x5dfc5c2899526be4eac9b0920d157e042c4fb83470d5a0a1c16d931511fe4bcca4b924f17a6066c0bd800c91cf0cb41978abf2dbe27da423c73117cd1cbe2f6849d174118462f6849d17421b6458485ed908e239c66f853b0a8e12bc24e869109261a2c2a280d90a5e184454f8aef0d5a1b4c1aa85ec8c234c7c36886110e5e33d43558c79316e549457b472f8bc23382308c6110d5a0cb439798b711aa2bdc4f98bb28c232ab455b86111519211e6768547093a12bc66f80d919d6239c25984930a8a14ec29789c519ea1aac9da88cf22c26014647884715ed323e9378c8f30e6153cb5e8a4726d6261a67acbb116b22bfca439217310d271624e8ceb0d221a2c9e887730e22172c2f089c516022bdc57086118c9218424e2c355138a2ed430989e4938b153c3a59217138a2d72676ccdf01b2239c25784b3093a1a44345854715de33b45cb93d113be1dcc5cd939b0c2533b624e8c8f19ce2c8a675c6d319d31b4457749c58c3e124c9ce88cf0e620c74453864319621f449d589c491cf151c2a2853b093a124c34f88e699cf0cd49d54ce18ee61c42473c52f173e2ee45b086d119d20fd4673878311ce4ddc3a58651068e295ca1e92b899bf14ec2a38cdf0a8a124c34f849d173e33a42978ce111c248dc6734ce98a9e2ee2673cbb9250e2d82670c6c71772153c982874b0ca20d1c52b943d167a02e45834cdf8a76127466f8b930d8e1a7c2a2853b0a5e339cc028a4719c250f41a3836f2fe21d2a673c6a511c21e049888b5299c314ec59680b915ed337e35286c7093a1a7c24985450a5e4ee48b9855713022d3c98888cf22c2337c5919701300a290266fc0b915dd327e35c924f00da045235cd3c5097d0c3e28480d882f30acc0c8400d801a05e4304830f0b5e1ae41a2400d83b2597a005c1f12bb50026006800b0012001c64f94c699b700ac051915899a7188444484131139333e2c483c30c013336099824e98930c9c6244ccb816e04b4081458f8b1e1acc35040878896021a664c37327c11e7e04c879f1905331e36986df0a124c6c24e888505b2172c16880cd2315331636e85e5261d330e3418306998307343218277303e5c3265cc34b197132f605095fc99770744191864704de187cba2881b11ae5fdc33b928099730c8c8c24cb580ba01d245cc1dd00da4c52360c39725d622e2199c333051a1b02525d6cd03a21c6430f864704de1cc446b88cf11b61fe4444889d234220acb37823f2f525ed4bb28a4b27d909a6134971e81771c7405d43ff80e65ce49d143a787fe0e9a659c02b005e09dc0fb4cb186460d3c90988e1102e1e04397867722b53296912873291fb0d2cba048f5805600bc0189057122e372a478d361238e0a54202488b8db659f22d0c8d32456489a1b5c36b19490aae017802d11e223f447a86af0512222c2d041ff839a0a24015802f005a2c141a7881b10321fc440081ff055619c4b5145a1805e00c435785a0995f479c4834cab816e04bc0804ca98592516a58ec1411639212696a87e688a31b541e1864b0a9a0fe424a884908a11a560768694994b067c6524ca78e466082652c3672456616a3fdc7fb2501328632e865503551ef607684d308921ef264fc02d314109061a58240993b1884bb9462f8a9a18ba43ac71910e90c2e368830a93b71a7c4ed4c978d4e557a64ac6cd30d127e635689f898f31aac63c4c9380722c2a045c5750115303e23f8c0e8a0700cc2814c8f8c4a4efa401c3251005322e356932e991318342e24c878aa24fa2395c6a50e5532161ae917e98bb1a9c62e443f81ce10fa5eec0b12bc925de204897692971b0c4a54797865e48020d9c1b30f2d126604d968287f712641fd4b9d86e62f72253c4a7173928f63218a3c990702649304c818d864f0215cc6c3057100ee01a803a83f717fc0fd4a4b86c6292a63fc1192e5d31f6354955098f31c64c264c778e3a504263ac6d1270931ce36191648de70a243794c718d5a5a9a637c71d2ef931b6354975698d7188caab4c698d4e5b6a633c6c72919317636395b498b71a9cb744c5986aa5bb262bc3e92cc531561908e3498a71a2caa74c4f8c425d9a496d631258630721d6c417075a1e640348007002624b2609c4171825312e09c80e7015e135441d95c692b7256c191832f12a931263c08817051254642f983048317514c98840718c6a1afc1df8da30316130c1df84a3249e48c4038843c988f1b44b524c458d624862621cf81025a39c261ec33b1cc930ee3ba8c39893a142460b44758c06181c23a4c37815e039ca744c358c62536a619c0f701ea1bc203dc3f1090201ec22b420182d20802237c46f08d2186215ec6c3057930be04d87ab0f9e3072616c4e101c513a606e80e309d25432458c84d116130ae0f987e6800b00ac0024c298236035a007c09b001d08be04d822e984f36dc6ef86eb1bb120ee3d2883b0106004c1e24c23815e5852610c14301b9307e1cd9648983b04ac0b14c1b893a1b7c97344f7811e197c1b793688117197c37283d50b9261ac04581a7080a4cac06d84f6982f1ad425f4c138142595a608c6451112212c23f9398981f0fc43228450981b0f8425e48858dbe1ad48f840618d5e0c940e6806122ba0e144424c09839a0c84be74c07850e0b7c47f4bf997f2407c1c2900e97f30e445fc4beda8d64aa4b164b6d8c76)))) (q (q (ReplayFast.packedGroup 6 0xd0400a82650d864c041c88f23194640e43bb87730db61c5c284870101c1318600a8c61201a0e3c86e4c61802a40523cac3e107ce130228ac7170a1203821e7c7770eea583440f40158532005428a8ed3079e04140848db51f7243ec05180b1009e03243d7879b2cae58e420c90eb07c243d21e7ced32396437434f83cf19f63d446da81f301463ccc0278fb88a2b31840e08515068204140848c631c1635e47488ef5014609dc77d87951df21d6c3b94795816e1e5228acc61002a472c15b869f2a6a33ec6318255199a52f43d7879b04ee09ec1c58dbf0a2a3962666c38b1db1318e66694bd0f5e1e6c13b838518c533ee36181070d7133361c28edc98c7371c3f38fc498c300544eb86c30532333463080f101961ebc3cd8c63020a09dc9fe8cf99b0a1f9c7864c63879e0e2c7ac4c6198c2318c8308e86999b005414c8ccd01e2032c3d492c104de09ec1c28f631a4e34948978a312086397c7e281192bed333613286c31d0e3b745188df304720f3c19e81051af23a4466681f11d5e54d48e684b9077a46521e7ccd7056e03848d89535079e5ca200ac29919f20054769906f297a1ea49608cfb21ca3acc0b24f358a8e1dda759c1451f7258b4728401599f209947b680151c1709ec2d8423b809e3cca00accf901d609947b689d71d660b2413b826f04f60e141c58edd1db23bec0828d791d22013c03387990f721f94951801502621d6c77c4015859203ac1bd8379023208b406a8015047533ee165945b025e3ee267cccf918c2318c7698e87070a3b7477d8141208533e64eb829919f6416467c4cfb84f609dc14c838501e20e2c06587a90f5e4b043cd8cfb1c163d640828d852bb23c32705d3fd20c933ee4eb86c319f641a479a8f631c160dea834d06902820dea834d0791a4e34948348d16a0e7534c0644e0b8232051478696871c15419639190791a4a4194834c119027e397cb438fc4a0cb038c06e86e3052250e267dc9d719f60dec0a087751f0933ee3ba912e99f31b0c67c8cfb21ca3d44830c14106f6038c06e86e32a19416613b838104f643740828db51f72576405890578f321eb406450438d8603740718d170522128c6538774a03f3a942d88f229fcf18d47cfc6b32329173e2e78abe9f2722cca2c94bc8e431c8c39087729f1b01540814f83809e0e6c3ce47a78892169c3d380b29eeb083c03a4f6d9eda3dd40e181b520dd3dd67b69065037242627b6c1b7038a07048344f69a9b201d2042c033089202123c6c1c50f193d9e4f993f500513c1684b90f30cca43fa709c6e509e50ba617482d101da1bc2262c3f5098938267828f8d0246384a700ce010266047c0978df89c03109c08e811b1c0116f62ca85bd023604847044c4b889e312a2cacf670b7a16527b3ce0f1dfa04e47c94f6181d2039c74b4c8596fa2c7c51a8c8515cd38b60fa8e2c9e6754ec0334f2f81e21e3a795cf6b1e9a3a047b38d7f1e0e3dd4078841b2c312fb67588ec11d5a35d46f78e8f1d0207c45f64f218ec205243b14f1797ee112c2238e689e17180c768c761292a1d8a71ac71f03a2191cb7c97a88f0f073419092f70f0e31aa0c8c19f0ab60f0c0c84e2f892a4d5c4834e2781f621b48d093dd22cd388e9a680d49237023c32f837526b5107631088891086107448d8666857f03ec15f482d839a20b2406c6c3302d091624e85070981064603f86532516091440685ff25c105c60b881909c331a3434f84ba9bb303cc07b80f91d31170622485c10f4e0f1a6e5c0f709cd36f601695d280331e4c41b80189b3b134c05794ba988f0a2418f86ad188d366e24f86b88d830d2c18f86c09b0f552433285a09b071964b8d4d51a54a0e5407480f709b116f608e85bc9a9f38447c381231dfd353632f93629a6b197c69a4d4982ee06b26a3c9c101a6277a697cd2f13c9350e29c91eb0c0e52fa6a0d671098134fe36986cf0da22bc269ec0a3014e02746ca81471ac134ee69d8d7501463b0269dc0a5015635b269ccf2f1c5e3f9c7cf90592926418269bc039255534d6047935a9a6719ac90e92149a630a24482c325120928de32386450c8228da697c54f13bd34b6b028d2b87b2306a2e7caad0a9e2a7a0f7cdbd0b9e07bc0fa8dac8b9f173c6ce4d2394a611fc51a4d2188fe276268ec6df2701346659c8d15929e2c5a687cfaf1fa619947ef4d0b806200bc0158d9a9a0b1b4c1674d01a5a24b3a67bcf0b0246386219bc6c3051a0cdcb354cf58d5a0c9cb7e4ced98922382675c57129e91036144831f0609102e205840c99c31ca43bb4cdf8752000a647d665272531e636d9828916b0d4c143871d092a034c45a8809288d0186144806089971b2c8ff8881284e16d426586ec93e70a5418a49c58d4e21ec440859d0dde05ec16c82b891ff436488382c520e50b7e16f86cd0de1211e1d9850d0981104e32181cd04ee0d3c19094dd1982529445384128c23233c8cf45ed9ef6105c6c3400d8a8e17b45f3852f0a8e151424984b30a764c7c2f68611001a23fc5b18b3f17a618ac19185870d56211c46a88b705162c2247fcb63167e18ac1918847119e468447f8abf27a227dc97b8b0891ff0c8c35682893016457a473c1891172493a397c109275500362f6853b177615145b193ad0a8e2f9c3158b090e5e1844259869f0a5e239c42388d5119e2004405886d120e) (ReplayFast.packedGroup 6 0x46406582450f5e41547ae961322451be67478e9d1dd23ab42cc8e81014e584c08d960a8cc3070c053838f0b623d52299c38f1dad131605380ab205509163ad837a80b70f9c02d824502123032258c0cb087e03cc7be424587ce0912247c495098911ee3b987770df21c8c989424580b620e400882b3053209141ed84b108f6203447380cb0f5e09ec397447b89621ffc1f084bd0d861304006865b091e016c19e834100220acc2d6863d0d361a4434b88391a16091414c80a701de032c3d7847b08c2118c3b4825304ee09bc13c88ef22b111ee14c80ef01961ebc05383db08f6070c3ee85b122b200cc702447b87b65edc9ba8299014e1ddc373853301de032c3d587cf0f66214c0b1850508f616f40958e168a67196c48d44b18022016c15983e10b5a20e419e85331d2a35a475284b11d3514ce1ed83e1097a1b0c260800d0ffe196c247805b067a0d0400882b30b5a18f434d86910d2e20e412284410a661184231876904a65f12299c0a72f6e14cc0e182f30cc2246e132875b26b65f12473cd9701461f4a122c6c307c20b7412280e09073042c6064533814e3a1c6bc8eaf1be614cc0f88123107259123ffc3e70922151460647d39fca3c8c0dd85b08e5f203401681c30fba16c478c46618b32070c3ff80350cc235dc7778df119b61f4a330c0350e5e00ac33084e709a23b923ffce791d0a39fc6f08c930fa71f4c60e472f9ad635cc6b2802f0cc11a56bcf80948cc300d434a447b9fb640d42de95a280b71b0c692852f0a8e14ec2a2849100b61e541f0869f001a0f6c5b4872f264605ecbdb865b0d22099436181650af2246cbdf88e7028a11ec4d6860707de465467987ff0b9a4ed43308b3711ae5f1cbbc81d1135133ce13b89ec80b7016c0864cf18e1a1dda64dc6912356003264ccf85024639d2631c04d1e65318607791d901952086b40802902de2da2409c80d01961ebc8ac8cdb013a3562406c0f301ce3c722ccc0e901ee3a0a299cdf3009a35e2179c03f014e0bcc07785b112ce3c3a179ce931d123bcc77394931be9016e692854509221b0c3ca800d0cb60f6cbdb869f16d209948d8811700ea523c02d825d2f89045eb70806d249d005681c838f223900463618299002a199400882f3022e041c08491cb0d3e1e547678fb51b66436405890571855045e17985470022005433286c30532045c87b8cf119e63b3c80380ef01961ebc3cd853302161dcc3bb8fb51b661b6c38b800b095e20348254533a00e0e3c86c411785e6151c008801503860a6429981171042403c76a8fbb01de00b411a87af0fba0f6c87744b18b3207c44f642f38022005433286c305320c4c17990f121ee33cc7678d27102631841a081050ee61ddc6d98fb50db6028c058804f01921ebc3cd80672c7207c487484b12095318636191cb170f1a7c35c4813802a199400882f31d9e43dc13286c30532401c99a80ef01961eac3e7811106821dcc0b1811910263d34b2a812521c61d6c78247dd80724562179c01105321f7464c8ed521fa0bcc0828db71f76028c058804f01921ebc3cd963907c243b23eec011002a0a64179833d1932403c76a872181de032c3d5802d014e070c3c4827711f5106e0798007819636f43d78007170d045e05380a31b25004600a86650d860a6463080f101961ebc3cd81170022041c08491cb0d3e1e5413b838b1b761f9c7de406b8cca09946ea91131856343a008c11718c203c414c80cb0f5e1f743cd87a92582005433282651a4a318c13b826f04f60e141c58c9b022a0d0419e80111a1e57646ea40118d860c4c14c87210eee1dcc36d8db500d61f9c0338fcd0022106c7cd84b11f9136d66e28dcf1b1a1d6cb218dd10a22279264dc105220e3ef40b28145023257dc72a4c639a4a045c63080f10532032c3d7879b002a199413293df1a4e1a7c8e581051baa318c6874c9987ce349a08bcc61072200540e186650d86045c2a38db51932470464d87770ee61b6c38b84af04f61a842d882910a2a3c6a6dac1170a8e3184078829901961ebc3cd83910a6620846cc8f9718c7028c13b95d890431b0c3bb87730db60f9c38b47018e021452299c6c302161e5434f91ca822f3184078829901961ebc3ee879b0722005433286c3062634948e090271936349c29981171b2a0d0405187770ee61b6c13b806700d6004420d8fe3204212c6258880c8a67199481391c101e20a6406587b310421ea43e08c6306821dcc1c290190eb614cc8144d278d864f7ca7787170d3e1ddc1a091ca99470f9c25e4533867a3e3c05885110a661044a478e25026a3e32631c38b202131861c880150cca1b0c651854718c204248e5869f0f2a318a630c6c318c23a9a651c6c3002a199465183411a4a31847764d2587ce3032666c6c30d71328e00a866505e6318e1c58ed698c31dcc3bb86db0a1a1c5a179d1cb0d3e0bca409c3130eee1dcc36d8c390e46037a3d8cf3502210bce36183e10985005600a8c6106820bcc8068ed3014e09dc137827922060e2487287b11ea21dcc3ad965521fd1ec676980ef0532032c3d7879b0f524b040538fb90fce12646da8e5100b2052c048825520de00dc4b342f398c20cf41a080150532070463180eb070a0e4480e90391d4a52f43d487b12582204c3bb86e705e60b247f58f952f8a08b412a8e29013a04b4afb4c6398c2)) (q (ReplayFast.packedGroup 6 0x16c13280091a1e0a640da866503863bb401680b101921ebc0038f7b01ce09cc1ee87b5227109ce0da86650012016c77680071ef600d401681c304ca343c14c914104f6030a003c007020e14cc26f8cfa846f1b0c5c38b68836b06d414c805b00123bec1328d0f016203243d78833000e041c11b915107ba0f8c89f8c1f226508de02d8009229106d614c805b00123bec1328d0f016203243d98853000e041c25e83d9036a453489f8f8501e659a20dac661000d0026003805b00220a64004866504e606d42a381090b8633c43bb86e7046e106ca5e87af0f3612c48878dcd18563f2a258d4bd0f5e02bc0738035038652ec2d88cdb09a2374469e8164883700d40e182651a763a3c76b8d751dd230ac01580ed25a908de0e18e811afe08dc051841a836b09cc004801100b60a6408a8341056606d4ad28cf1038619942588e0b006a070c1328d3b1d1e35d47748ead005603b40f888488963070c7408d7f1e52028c0f8841a84e7001c00886c3020e04144738007020e00443ff81050012070c332805b27be12f434f8b6907b209cc0c984b1005a039ca5e87af0df244d43dac27b0fb91be605781c30b6202743bb81650dce3674a5d8e6709a2051c89b44b1820e04149ef869f16d2064c25e83d9093a3b5c7748ee309a612c40b24193acf20d0c7328075003e064a258cee30ee65edcbd391b1164a16cc7584273800e041c25e83d90386199402d8e811e0e3dcc7b5802d01e6539c01c87ab2eb90026003801105321be4055800904e6151c0848cf10b861ed425887af0f361f4c13c85b090731b0c9fb8cdf0d411f4e67c8f5903e636123dac0ab1af23b647488e871de200ac615803501da4acc13c87888b87151c3b987230eee1b6c67895a50e424fdc06e80e1028634aa139c0090df2004414c811506820acc0da95a519e202ac2e184b10f5e1e6c3da85b1037609cc7ce87e71b3d1ed667c8d8503e23cb22e1c0ab1af23bd47438eaf1de2106401a81bb03e203b48ba41b599e24f7a004c00700221b0c083810511ce004400386f910721ffc082810701560a649ef94ef097a12c434f84a109461ea45b487b507b200242d881b50b861f4c84245c382ca0464611907d23be170c8d8400987b202ac7868f7d01623dbc01c800890731ffc08281070d863b6474388391de2239e38687772cf20d0c7328075003e526434f93c490733a442198ef902ca05241c08edc8fff1984082870d0eee05949fe96790686050c1e7807509ca007600e80e08df3016c00882991fa23bac05880c90f5e1e6c37c8dd3014630acaec911103e20acc82d46f984f6016c7758011000e3f4437c8f79020a041c14c80b101921ea496087ff0e1a1ddc0b2967906860464a47826f2bee39aa3ffceeb27be12f434f84a109462da42d881b521021f4e410816f077a01b4a4c46f9820a44449fe8381224d19860838533ab4a4f7a262c49d01c1106e7b9841b1afd08de6bf81f31ea9002613c9628800f016c00482651a1e470c05380070532131433281c31dda08dc11a91390f524b0429985b11ef514ce271826f071212648948e6d0296038a262c2651a1e470c05386c305323bec6a982350f561f3cac88c61023204846aa8f8509d2454a00ac3410eed002e6a491b116d1002600380110016001c00880090221002e2a38cf080130d04678400780b6004413282990a66001c00591c300120acc68787ff0cca070c7768dd52a023dea004d1c3002a19940e180091dd9002e00386610a8e14cc02d8011021a0acc0058839098a1f4c752400b8eee1b9c14c80a70df219940e188e701de032c3d7879b0b6235fc794800b1e0d239e0e180a71d1e35d47748e811d5a00acb4c879900151be637c84b101de1ebc3d9879b10a614146eb8fd50016417a41cc66503863c6c6ca8e9d014616c2004c0ef01961ebc01680a70b6245647aa8d7f03e60022003c6610a8e14cc02d801104ca0a6439791c3014e043468782b30ffe19940e18eed1baa417407780068fff377c77d82350f5e1e6c00590628e5f1dcc391810d055a1ddc36d872101c250e466f96048e431b0c16e8cdf2a191be67488ef11af23abc00580f7136a1412330c10f0a67016c29991c30cc2042c00a8665071e444a330c05b04ca14cc68791c305324f7c08884a3093a0cf407086610cca1c8477646618cc2046c7c24661814e318477d453380b6004441c866503861be4085872f0a663c6c7058e9c8a671984299472f8a8e1dcc39186c31352239a37cc8390cca548402d801127be12f408884a3093a0d0415987770dce038437c872f1e3640946ce87fe8e5f044415980e1066a0cf433286f9053203bc06587ab0f9e029c0b1872f04ee277c6a389e50aa23dda41cc05b00221b0c41c854702161dcc391891b11de26a624e86e327ee0ea4001950d01ba15dc1ec97a29237131414c891b135209e480f49a9896203bc3bb86e70f66214c1c785052229246e76c838f1d4923be2a388e781c20a4416e83a9000611ea41cc05b098a5484008829927be0444251849d06820cf419a82b30eee1b9c070883909621ecc42988e7205e203428248e798c209dc6a389c913ca03ec7864839898a3a947438ef11d5e166401a802f03764aaa11bc02d0386029c07782368e5f1be43978f1b204a3e3cb0884d30fff0f64811472f8532029c63080ef0712) (q (ReplayFast.packedGroup 6 0x16ce05285b2846f03cc0738d80801f003c19e86c3046e062464f4237867a08da67cc4a10946208408b4c0da0020f3e856838d2135064e1a18c7e801f0f3c606800e802b1dcc3bb86db2f7d003e0078193000e0a6414183cf002a3b2c86780f301961ecc0b28853028e04fc27f90d309a23d1a418cd6d1b5635f46ce8da68f7b3e647d68eff2c263ea200ac3cf29de12f4141800f03265e6c00382991a4e0b640b292fd028e04fca0580150dce0f641dd948f022a0c741a082b30ee65efcbcf97b7012a012c69187bd190a1ebc4338cdf1d8639ec75f8ec701da20c2642c79b00d2321486490411e82584c8614c8588fe32123dec0a50f7a3e9a1e7c283001e064c00386c307ba1ae4286869102ca051c0a2813f031a005600a83ce8f7b013c02180a5218a3d0485e87bd218d29ee8e2968506ed1ef60988a7a832734940c987bd0229269604c80a51c811ef600782830326001c14c89a527be12f4251849d1a7a04641ec8d3b01c2001c14c87bd19be1ebc3cd8cf92f36001c14c80151a4e1b9c15987dd1617390c6fd8d9d1c7d1f7604c803319be1f743d78d0b008e432458590409a7b05940074cdfa97a032c0798f42934b5e6c4d280070532343c76580b120e6337a69dcd891ab635b46d48da701620154839962e9a733b0c7468e7b08663b1a691cd891b5636b42198d7c8fbb1ebc01580990fba342e3d487af25821e6cb228cfd88fe336267dccf31ad91f767a080e70fb933e672490cb207a4342679cd5b1b5235f404f85b08b6702646f740858b66021266dc48509062d2a649c099014a38520c9cd25001e0414649819316d21a7c67d4c93801e0a0cbcd80070532324c6878ecb016203243d492c119be12f40b290cb1c920f6408c8cda99bf0f740b281192196392466dc5a72181324e0828c7f27be12f434f83bd07765a74a4c4c7f8a1a1dda639cc73014202a46d44c739b2202947fb4c63880a468a62acc5518c6029404f8d5898c7365404c8e2498ab0284054809b1ac130ae4b7895718aa25b24dac9b51d6d308e8488387215d307e63080a9013638cc7268ca91c0d30767cb8e2b025a3c925c3ce9d1bca3a8475185631d15003e007810e8fbb1f7485e4b258b623c424dac3871d7526a607a80e91cf9003ebcd89b5291e1044003800f13520a0c1f38d0f07ba0f8c8008ecb218242ec077961893ff046cb2549b5800e003c4d4828300b526a608889a58a1a0052477c5bd1a9d239e7468ec51d82379c2b18ec6909351e4a3a8e408cdb1744c18400faf36001c361829927be53bc251849d11ce1b9c38b871101c204441a0833505661dcc08784bd07c246fc4d297c30e1e2644336875b06ee08b40078ff91e223e1c21991bc801f21243e98c61001e33f4477466d8dfa1f4c4b6896f069219b24c8ce7b006a3d844c849a58776523a4c8cec31d823aa4a3a802f123706fc95547bd9d8a3b046b684190f7923be0548e4091cf5e6c00388e70506036417d89fe91cf00540884849ae1e31fa3decec31d8234ec73d8de70f7a3afa409ceb72e123aea007ce7b1e22003c6fd47d39f0e3a347d38eff28ea592a387cfff1d92391c0078fac8dfb38046a746f99d963d1c6d88f33009a3922337c34f301519b675d8ff1001e38ea158c66f0bd619b2139d09b20020e1c859418da1823b2c7d78f472c7e434a02dce4920023b2c0078fae800f0994003805b05621be437e870f031a1f4c19e8273020e004425084a3001a3c2ca9147d3af8a063442482b1000e1be438786fd00b61b0c3e984c1001a59f40b247ff84ee09bc4d2418d831a0cf408682b10df21ffc34f818d067a2da4003805b0e1e54844738189102654d408b4813893a1bf4b3e93470afa493c036897685e736647538f331e490636be287ff109212cc2a288e705621be4251849d01c2128434d869f0d2e001c38795210dfa016cc408265053259f49a3857d031a0acc08583df12ee3aac220869b0d2e1c3c2f3863d249e077c2378d39007e06ec17988131d4d06365b4810d291e0632424c2b1000e212437c48e785621be400387ff001a21263878272901b13cc2bb80dc8fff0ac437c80070e1e00423e9c3e5000d1be617d82b1800e0fac158418d8cba1ed412e818d29891bd698586ab28fd169676a8f531b6e318c72944df84ca137a299cfd3205a046c7bd44dfa64e0e3c1c5900e8563016c00386c305620f946a042b1800e016ca9089d704ca0ac434f82bd23960f9419e84bd001a042cbe2849d0946128434d86910d2e59f432e98770afa25dc26f85e92362063226fc6911322493a158c011000d06d687b83912059016e00383eb000e016c3858f3504e5016e0da8341000e07c40da833d2f8a06d402d82b109be1c8c00380150dea20e425184a10d360cf41a085cb04ca19743da82770df206362d2818d0a6600a23dad1cd0bc246c237cc9ed18e627d202dc00700b60af2330c0ef101914ce0f1933104b9137e0da83410ee512c66918a3288370274712427387ca12f2004d1cb0d3e00242a381f100d506d600391cb0d3e00242a381b503e31c243bb41b5800e01ae8e5805b8d3e00461f293f680131b0c1f284c2800f099414c801100b600246878007036a19947768dd50162028c06487af0f3601acaec82b320b906d614c8ddf1df6028c05880c90f5e1e6caec8c2b03e2418c159911c800f) (ReplayFast.packedGroup 6 0x1274250869f05ba001c00b853b0a8e1ddc004870b0312043407087770dce212414c86fd2f860844b50882100da256c75c8c611fdd08464248cd7042215f422082370d3a3b0a11bccdf01de1ea415b92c11c863ea4b158f428423318469c4189801e151c004800100060b7436184c1093a1ddc070870b001a001c00b80c1867a0cd415986fd2f8616b44fe4009801e151c3bb86c30002000c260800d0d221a7c00b800713ae472c38b82bd067a042c3da86c30982127416e829901c21bf4be180c10311000e003801700b6002408683a90006003c25986c30a8e1dcc39187770db61a8400082ad07ca5e0a0c4cc1f1025030642486fd2f860ddc1168c2b18c2379c2cc879e8013003c08583a9000612cc00085470d861ddc3b987230db61a8464080090e160f6410897b70312002c0604211801e151c3bb87730db60ea400184b30d861c8c35082910422054c692815884230ea4001800f0966151c3b987230eee1b6c0008017000e21240858009056a1c2c3739043191a1bf414c884918c22644387418985221d6c1bb81551a560382060c3a90006003c2a387770ee61b6c25987230002005c003810b00120ad43858c8104b219743ad8d4706ea0974477860903ae5a544fe40098d86002438b40859a3219b47ef912f0606447200bc001001e1b0c108816505060a040428017027e022412596e1249e4fdc1d980292d020302042c5450f2a124434897c10019005e042821105060a0411681eb001e059408c96df020e042400085450d860a641d084c10d3e1a440068b692cfa5f041ba81890b86493c0258c27046e093c21f80670f321eb400b8def1e66381a00bcd190f3a005c0648de31bd20c0c6f5443f808616cc66d8c930196381c72a8c411cb908de21f8cdb1a32354c04087a30f5a08dc6b38d6f060635c211bc2370195354e6ab8d5d0606357a21fcd7f1b7637146ba8d8d087e310618187a90f8232aa613cc2719b63464620824f1c063ccc6f64c419b1636e41818dc2984f37241278e628743021410882830502075c11681eb001e059408c81070212000429d8547075212cc1ec80030742354c1f286c3184e31026a9c2fb05060a040eb822d03d6059408c86df0db61b740058d531a0215ec739824f1bb9354e0b296b9292a11ca620c6a1184b30941278c4087431ddc3b9870b0cba5edc1ba800b04c5084610880851aa60e8234ec599056d0e8634e8211010a0ab4086421184220214000800f07421a7c9fb83e5184f1a4c361871105f50846042800f04220e846138d53856604326a0c4172cba0eb43cc85d926f133c630481df03ae504a613c2110d3b35045b44699806637e21d0c10b122e2da2108c085001e151c3b980010d3e0ab49fb821102190ade95f850484231a743918283050201b410282170cba18641d09680810b1b0c678800f0a8a04248e5869f0f2a00049fb8693056e041c29d854705320a0c1409405042208b41ec8d590e2a0f949c8800b1aa61a646138d551af63bcc7768df51daa3b9c77d8eb5005603e404246998d3a1a64123967b30f535566b2803f184e35526b2c0f101e643e2613cd61184e03626b0c0a5013239b26acc77707ca1c5a6aac02d2ba133c60078cf11a8204326a9c00b0a0642240db91029a9f534c24c42579bb2095a3cfc22f0f3d351e391837520851e7e6f1879f1acd350619e82829a4b1c8c821857701c133c60858917056d32366468e971ffe0ad47f08b2499af3a5c7f48fff03722c92654c0a91ffe19b633680d8982703c407780e71e2500061f380008dfb1bf43ad88ee8003594c00045ed86063462000c00f0002041c08484b5000e17b46a0804897d339ec746812d1bcd012685690cb213642ec7658db11f5e2f740528417009123d676090c9212234947a045ed87d6003c25a8547000204248e5869318fe0a040b2967d11ea0a0c0f583dd19ae275c08385450a760a649c88d490bda2fa487b8eed2292375489c80f1038a00e46de4be987ba2fa47498d7b1dc23e0c7734be98a0e03845f48147028a023c6808d191fba446c181912c97d300fc2d280f101961ebc3cd9159038a0f3a2f6c00f045a046408385450532010c5f490f71dda3f4c8988dd52272420c058824f29d232a47368a310bd92fa666d809f014a023c6b145038bb617642e98be8879f377caf491328003594c00042f39cea12647ef41f19c56366402682f28003000419e800703e2350460641f180020cf415b820f02190006007854703e233c414184b50a8a001c14c83cf21963b2c80080ef01961ebc419879b1b6242ec20b80012cb90f3ea47805a83e30a0c0078547000e0f3c0f88ecb0506001c00784b5079e151c0f885030532351c07780cb0f5e1e6c0f890cb1f5e36c460990ba9a8f07c48004503801e001c0858c0c879f001c00784b505060f3c63985031a46151c6a34d239d823b246b68eb71a463af26a3c503053203bc06587af0f3631fc6d88d0f009e432cb2e90ba9a4f16c47a0450398e63fdc7f98fed1d2e473c6938d90879f0a0c00784b50a8a001c085948f0a060f3c6a0c00f1a7b151c63f45039fee3fcc7f68e971fde473c7c38e1d01e22f7428187ae9a4f03c41d64d25838a16c267ec7a90f5e4b043cd8cfd295d348e07a81c50759327e7008e09025204946fb49fd92ae264c4b7898b13fa25b260fcc1f1855)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5954afe8f05024a1d6c84640118022005e75b86651da5004600880a91826005c3328f5113fe3ee200bc0a91e7240ec84c8fa1006a06fc4b340119fda1994806400f8cca071475485b11e4d00360de80f5015219940068e7b1dfe0a8448a8966801b06f42d8813901ea535cb0540098b623c6a003c0350d31000e3618007001e000400b8003001200340258a310532433c76590cb200203cc05480cb18c21ecc08c88530ede13fa006c0090006003c2a38a310ee6003c2a387770e4600240018001001e151436d8721001a12441ed846118360382006c6e70012005c000800f0a8e001c14c800d18e61cbc0088ec31d2e3a3412b82b7023e048408b4011802203cc69480ca80233fe47d48c612e320484858875b2199003600080090e461b6c390800300b2038424e80108013000c00b8001001e001c3618009009600ac083804d001a4fdc0358ecb1e8e432c6d880a500ce16c2035c6e7219e3b2c7a38d9d07b24302026c299000e005c000800f0d86000c004804b0056041c02690cf1d963d1c8658db11f5e00b466f8035014a013c06187af0f36597485d806781b20f942ed90d4809b059497e81472819012e2a2849107c2118464d84c08057002400b80070532400476590cb1f5e02a400595a28013000c000800f0a8a1b0c026804b09220f8423084c10d22588c97e86c30002003c0018017009a012c2a283e10982124423086912c46339c34d83db07d211743918547000e0a643bb86e70e2e00ac4188009021a0cf48db85ad0c7a29ec08c8d3901423182025c003002e003c2a28547000e0304084804b1d823ae4746816525fa5e9c00a85ed1d75012e00785470eee030400181070db61b9c391801700021514003829919be1ebc03582d90e16059497e97a7028e00543b493812f3e53fc30580950042012c41883ed09660ad403390c31e82367485e40678f36029468c8067190a1ef418181f5207d01ae000800f021201aa060c00f0a8e1ddc37380170002001c14c80c10272337c3d988530cc2035a09cce971d1a046c73d40d781ae14147fc811b1e85035e2828fa881831c8c36d8299000e005c00086e7001e000c0158c7301ae337c3d988530f5e1e6c08681890e160acc15687bd107212cc060965703de3d8409c40c198e6030406b41898dce31cc06b8cdf0f66214c609813998c214147fc40d79d861a7474b40c198e631846c8402b8a8a042c02c948f19f200463618839108e5a02001c00f0a8a1b0c0018011005603043ca84910d22128c0068c2123550306008800f0006041c00b8001000e0a6406090cf21963b2c7248faf1b6203cc0658d0b19fa0464099822d266d03060158011001e000c08380170002001c14c8723219e432c7658ce31c923ebc6d880f3019633f4685822d023204cc8598b1d13ae0dda022c0451f4a04dc77f402b8022000c00785450d8600ac3ca84910d220034ace81648057004400b8007005639247d7812d1e8d00ae008800f0006041c00b8001000e0a648658ecb1c9236c46858cde8023003c00181090002151c361804d0056170c8e586930d3e1ddc0088716809b151c3b94045826604b479e402b801e000c0838017000215142a3800705321ddc373802b092211040b283db023215e441880450f4659145858de6808b1eb43dc8cdf1d863a3473d8ebf1d8e03b405b84cf01ad00ae00b800700562fa40038017001e000c083802b0182151c3bb8001021201ac02286e70532337c3d787b30f36214c02681391c8603cc28241398f36151c3bb86db0e46041c0848cd9031212cc0f7812d026e04e43ad8fa483df3cfc20b8f40827304e40968faa83131c2c08c945f10720abc3de8133026a04b479e824503dd03066ad8d7d025a3622026d5d900ce0134708402b801e151c3bb86db0dce1c8c00181070212005c000800700d61c2c02280c1189a3b0c7608d6d1bce39ec764802b009a00cc0768d411d7a12cc15a891b1d5103060038017001e000c08385470eee0004084806b0e16011414c8cdf0f521ebc960879b018211040c4817b055e083423d82372c8a51dc6c441898f361ef4a3b8d5b04225762060c299000e005c0008cdf0f5e1e6c00780030db61c8c08380c10966062411bce411ab63844a678e3c8313003c2598299000e005c0008cdf0f5e20cc3cd87a92582000c08380450a8a14ec2a381892f4e4c8c11b964519b201346418d0b0c8a0fc4936862100ce3374c2c88a8846f36ac6d48c1519e635f46d78d891b4a34642d389330bb257dca3b83b103a21802060c007002e003c0018107008a0424000883901820abc6ad8dfb1c22084411d4045808a269467d418982ca000a060c00f0006041c00b8001000e0a649fb8839055e0f643ee8d3a80d71b6c361806b0e2d000e0018017000e0a648008ecb1c92030408e8fae8183026c630400ba002046c7a3400380021b0c0c484c105ba1274070800f0002062400180170a8e001c3bb82370e16002c060810c822f3b1c3ad8eba81831b0c260800d0a8e0302005c5470eee1b9c2a284910d861304006865b0d361a5c08586fd2f860f6c62b8ce70016045c65a895b0c7a427c8528f3b2142165c2804237801e151c3bb86c300020624260800307d2546a108ce2d1c7106261f08003800e005c001805a80133a5c7888ff91b3a3fd2001c00f0d86000400184c1001a) (ReplayFast.packedGroup 6 0x403c08d8fba8017002c7d7439187221be2262d44929850e460f883910b4912e68e1900089673f5c08d8f7e88a3161c35593b50e3a4fba169c2d31f8a046c7b1441b9fe204bc7c3440387fa49920acc49f0a49055e07080bf0d71018e201806280cf019c06c401d86e649a40ac8157003a025220bd59f1ecd0a8e36586cd0d922bc214ec97508fe25e212cc16f194104e612c812702363eaa060c139018240ec0df9098848312c45b39823053a3454a4f824105450c4e1ec845e85a7047c0928f0c853f0ff4b71429d96f611fc5ac421d931a262c4c08979192e03620f7c60727d5032e92781ee8187032c061421b8d5a2aea103c2070435001e0018cd1000d07be35f98bd0051005e55e8a8d01b22ab49868a9e800f005c0b28006832709dc13789a0822f045c20d861f14be284c5078a0b08a2283208bc11714be140c30f8312822f105c3568a35148e29041698a32802f4dfc2868193000e07bc1f585790eae1d6c0a3850100061ddc1f382830a8e0f8c08b8199043a55a440f919309720a740d7829f002d087600181990a8e0574082833b086e4d6c2cb81af0966005e00b85ba8413087410441ef8a1a07ba246c607162107be00387770686140400183eb07ce0a0c1f1937f022e0664262881f0c06181c54c81ef053e2aec2d785b3222107be3bb956900061aec0f7866d19b61234c1145b3a1ea0e2c864429d8cda608cbe2904521560a7484c448d891a3abc2d88f2c898b4dfc00183e30d76045c0f7834303320f742a3811902ba041419d843708be5e7c0d785b30b2e3cac25985bb002e05142628e0b17d916ee53a8a6f14ca298c5338903140912ce33684b28b674f5c0a296228b5f2b0c2eb8ac08a03001c0b283eb0a01166684b8fa11c6e158c84a4501800e050c0a087230a021ad437b92f90c161c022cbd8231a3212c4281c26f0d811406003814302821ddc2a386bb00f214043b486912789140635d87230ea2543428380e0898b42d486290bd1c82431c6d4844f2d11130ec118d19096209bc18f974c854717345ec42a187d60f8cb4d85bb0d7e0652118d57b18460e441c490e283db07b4118824e800f34f4003429f853e0a8c76b82a1209d12ce87a905b05423baa003c3e308be01e428680070e461ddc35d84c32a1a1312250c10f04260442108c21113690a7e151829f053a3ab223dc43908e72a0c1918b8c887f10fc2468891209910fe196843997e62fec5f54427a15e3fdc08f8fa688372a6c5648ab108a22aa220bca3b148a296c2288a4c87db03bc4b343b18d5a4a02189cb3716562c842288b30856f03d43c693f28547412c76782a321b10abe01c8037006638c2033c0670ba22df423f8b5a822f0fac9a44075822e01d2061cc13018639da148c291023e046c79e42919f4a049477f420d8afa5824a5f41ef8bd203042819099027303040354117814e31ca03acc730156028c6ca40679a2a608c35486ed118a22fc4448781142a585c5ec400798fe151c003810e809b0f74239404bab760362006c00d133217444cb4017802e438c7ae82c920ed005e00b8f4d058a3cc200bc2c7059641b2004c9750012261a008d5dd0af2572a007cc9f055d00362eb899a801314c44c940078a1a000c17e83e70a1a001c3bb83430a8e0f8c35d804b291e55a4261849d0506016492780090c6e10443ab875b000610e430b83fd012a096cad081a70b5e11941f5804d002204e447a8017001a003a008c0cb02720042026c66d056d012e28687b1000e5f0c28687770a8e0d0c35d875707c61c8c39b84c30626127424f8cb50afa0ff41f384388013143400387770a8e0d0c35d87570eb60f8c0258059291e55a431b828307ce130c927849d0822000c21c861707fa025412d95a1034e16bc23283eb0012013414890211e3630dc811404b8a1a1ddc1a1804a800f143400182f7000e01d42a283e308be07d432d83fd1531004685c90bf1d9258647d64007800e01d428687770d76019c00883e7022d00462a2806700e60a0c3a2800307d60f9c8fd820d056a0664008406780e6012e14183eb07ce019a003d7c300ea1d1400380730a8a0a0c0f7847d03120832003c0750e8a11f42a2800700e62e1c609828301ae012a03ac50d00ea62c4a4742bd814e57f20fac0590d2a52a208bc2bd023604847bb40758a1a0fac1f3877706860a0c03a80672f86151c1a186bb0e461d1408883130e6e017432e875903ea045a033c0d7001300240264011872200440338ece825704ac6fb4117856a045c1d0c26f12a1012e02582791f0e38747fd85631ff9012e3c785b101623bf2004d1cf0096002216ec0a92c490af67e781271e0d0ade05380a921910ad60538848856753fc122c65d26b507d612281f483df07bc47742af884e380470781371df90a460558ca8809b013474e40d781ae212212cceff02423d12122c11b024a049c7e142379e9e0484780421187220e24766420d9092045a0face011c1204a46fb41ef872237f20c4c27712ad04e6132839107120044871411791ce1f4c075c0b12bf9035e055841a8183070c0dd81c101824132065c0ef1351030e0758e98805711f469185b1005635f2035c0c100d500ae2d883ad1e7d005e23e802b002d0306ad78f6c80d706f40e2904480cf3d3487a81c30b61013674b86651d49012e80f8665164900ae0548f39015e)) (q (ReplayFast.packedGroup 6 0x43c085800105020a82087c007001a53b400e810f2b96082c8d5410f801a0554024c01d001a001c08781070091043ea7681452c82572a024c007001a4e9428683e7009a0f7400e815d29da13e4140810505f6496c0008cc92c86056c1a381170b2e53dc0c64025814201a200ec01d0a8a043c0b2801d0a8a043c1f3801d004a0f8c21b40258212009200ec01d01c60124003800d048a0a5eb2083e72b9a0132122c007001a007402480c1048a14349d2836907ce12d41f5829705050306060933b012d0a5e43c829680930f9c00e80e3048a001c1f5802b00910da6122810e856b25fc4be8e6f12f5091600e8164809f0da43b2401d809e0074012404980ea12e403580eb1a1d009625a8007001a53b428693a507ce0fac14081af05f600940358f6d1a1e01240588a5d014600dc79791030cca43da027c115003b0fac00082b50a8e0034003801d2c820914a76811905020f9c03a802500d6343c25c80ef0162013a15ac007001a0074b20810f048b0f9c0a2804c803b0e042a380010a1a001c0068381092212dc15a801d071e53b408c93a5068a0fac14095ad1a1e091403a80eb00d50e3e25a8381821e0ad6003800d07c6042427c800129da4e9422f96430eca1d841a383730c065b4c15a43698ece1a4ca1d42f38e46543a103c61f243e4a02027c04f2b7a058c0f587cd040e0d12169c5950b7a3c3c0938fdc858b4bc4a3741398272402a15ac15d063a045e2cb811682e305c430c42a185ee019a14bc2450cda326414e9148848b19b481c423b813602846b1421194ae291c2988a3283230da40c8420da5420912103c2ff260d016e20093e2801b0f9c003800d254e081c2a2820d02ca038c039828324fa15f420183eb005627f40068207041a01cc1418165000e513c00883a100b5083600682070a8a05940874207801a001c9538545000208340a48373040e0442106c00d07ce001c2a283e32e46117c3b14207821e01cc1a241f38c76076411240d7856a035a0f8c2cb0592439a042cf651e6e0b147a940178f86040a006c1f10a1a14ec25a84b700020034003925b0a960bf40428165021a07cc1418917279e0fac9bf866d223a10fc00b41f3810a14340b2800105fa00340038066810b07c4286800d000e496c1f384b50a5e00042bc8085021a08341ba81f30502081a106c00725420fac10841f3868e0dcc1ba823a810b15e40f8850d00020bf4006800724b60f9c25a81070286051c0a483eb26fe512c1068049004a35840f980850cca21e4bf2911c8477608c2588d1518e22c1c137821f85b65aa20f9d1131ef637547e98eed03e608ea0f8c00d03e2044210cc38d21f90846003944b042221e42d6948f0542054a108c66d010a45220f8c50d07c64dfc1f583e700020034003925b02ca15e40a38149289607c4106c28310f20214889847b229107c6a25824503e1081e8169113071e432a0f8c4c3222644a41c090ca836b1ac439f40cb9cda3f4c0968f7a8187310c7ec40c1849a025a033c4df181900ae25c8d0f023614cc00586651f0900966d88ddf0cca3752006c0250a8e009400680070056019c29d820d0cb61c8c14195cd042a60dc347821e80cf00ac012800d0212143425a84b707ce042c07183eb18aa001c141828103d656b4116937f03e219b48a483cf296a0bca015c00d004a143425a84b707ce15e408483eb0056054400392a10002099427c828305025e84ad6967d0cda45245b386c500cd00ae1418281040619741ba826326fe054cb4d81ac801b00942a380070a1a00941f385bb096a12bc25b8723000214ec084810b005606d4071857d2c12196c23580c107d6343c25c800d0432046c3ae86a1040e16b43368f8481834a8437091bb0b920c3412a957f052d003617e80c300ea16ec39180cb2f6e1d7435082070b5a030400685a51bbe0eb489941b5800e04640a883eb019712e4687807505fa03ac108402b804a042428683e70216000425a84b705a6038c015406b81963b2a015c00705fa0fac0618075097206d41a2944f2f8a23d484d806b00550b4e01281090a1a0f9c08580750002001c25a84b705a6053c1f58d0f0972001c1f582fd007e0a8406083ed04210b4e01281090a1a0f9c08580750002001c0a98373068a0bf40dac1eb072100960038025036a09062508282843f11a45db41b5843e19741404025804a1aec0da80250d76001c39d86030ec6087c31c8d4307ce09042be83dd2ea211d2120d67d02a25f1402d421f87c6117c768421985a612e2012c3e7004a082e34381b58d221ae2065cefb0cca3bb2012c0250a1a001c0b2800105fa032c2b6820d00b6086414e81b48197009400380cb02ca043c03c854b0e4615f42e1820b0433038c091420b80b600242d740cb8ec660dc30694be804b001cace967d0bb2043c008850d092215c408c800100f2001c39182fd0bb61d7c1b98345043e0864105806d0c32103c0128e1f004e0e8c75580cb2d6a090428145db800e2fe402d45d98a1a001c0008f210292180c32a83eb07c60bf49a5866d311d0b4e687829105a6047c3329128840f081c9c745b3a28a43443329150824730742d98e1b02463c3a2e1d48f2bba087c0eb846e8b770fac58d45b3823a046c70645afa28a51d401f988d1fb23bdc13c83ec841b15f429d820c8b4b3dec2d88eec8a0706d486545019ea6) (q (ReplayFast.packedGroup 6 0x1964bc24891839a07444d54757a6da5dba376d54d0cd601941f79878883b11fc20e46858d0a5ea212ec1d106ca52920efc1df04b910e621c8bee8c5f4b3498e8bfc8b6f543c34884c0899b0d2426645b58d4a1bb2128c6410ba216dc2da819b07820942266c6a50999098e1e18589092a49d431787b510e601dc0e388930eae098a387cfb131221c3a437d885171d21a640d846890931acc38844cd85161334a59473f8bc21cfc9c642b982f60ae214dc8810d5218742eb829b0c0913362f78229099a202464a484784ee090241cc34b197520ce354974a9063395c97b47618ec221ca410c28b05ca23f2265ccc32eb50b0ebb782c309951ec631987b090271b640cf835125360d9a3fdc493097d1f765568af70fab0b6cc5747d38696292a3e6c6572e2d1f0e34987148f7b1e0c46c8b188f6b0fe48fa89068f630efc35f97068f3f172c04e479d8faa61ca3ccd1171eb6134488d479586aa1c823b7c35515ed1d9e570847f15cd0b2616484dc8ec31884608475f82f6368a185c28906151d6635280d88eaf066c1b34751851621a46824741a6161cb431689ec8e7f0f647f3473d8d5a1aac55a47378dba1accaa5472fabe2160a390c6ad2d7d1c3e1a795110e991c062a68b7e8def1a7c37b46fd98b20b6ca72466d8d261c4a243c0d90cda121a37dcf8b02623c5237cc23b013238aa37bd3ad24191bd6ac5852a83c7078c031469d8c3e503a34dd24f25091a664e98d2113e11a5e35296c88d2b2c5c5b180b915c112ee31286ab2d6d104e34884ba80a71004203849080a3014c028889c83d318b4209405d8c3201740f4425d834e0972347c6a528311986321919d0a3d182e24f84be8c030a2418f97d08bdb187c32193bc8bb709145f045d98d5a4e0a2e4c6b52729056eac7815a83b3076401445c3893e045c29345bd893e305a2ddd3d50e5916ce00189f08b5f0fe4437985c8b5b1e0c28f45a586aa2b622cbc0031671087610e8b3c8b2b2cb402b8af68b1f03645a28057161d160e59f853380ae2c22292cbd3166a02e457f450397c22ce405c8b0289bf5f8459644c38d8e0d3c144986d22d112e63bb98c0809b013458b44b796720d3c5f044b3978e55ac5e444af869a312441298b489430b9456d4497980a2d2402b8b1488f74a74b334475afea2c12239c3732f7511a61a597f688bf17847f3443fa6722ed2209c62513d9103e3148d30880749c439d43eda64a091a0ffc947123e23e40ff891280d714ec03543cf8d1a1b0ca0a43ad8c8611b21d1c61f244216fa120c61f243e16fa09bc241026e04bc0998e0c826f386c09b8f0e848339847b2812d1f8d01160228240825716f42ca8cf7024e04aa1cfd1cd067a0b02169c0b705a50aee15d983e872302a4496438f8c861fea1c0c54516dd0da66ff8e2084af03bc12b42bf86c20afa189c6250de9021e04f808684d3188c13442f38c42104a0ffc32b03fd0b4e0748c28856b15c45ce42af8c425e2a154c0ed092d0a862ba82a883f717dc0fd40058142001214ec35124750a5e320913c84e71c9c1cf4245970a11fc5b142419c7637ec0978e10843b015c583420b84ee274a100c6e32f6106c65fc8272831b18ec246843c82b701546654155815257f208bc57f0b06101ca5f410f8cbe60f4b4740d7aea61672060cd2f13ed027690a921d0fad01ae91a94be809b2cb42988b3c8093545c335401d8c3a188c4f6400d801a12cc09081271e1100367c88f1f026240c2000c007001a000400e964101c6052c9eb401d800e0034000804d0502000407183eb000e003400e8001022e04640248155009a572c06b809d1a1e01ac25c80c1301a568a060c007001a0004026801d2b964e941ee811701c2008c0d882af0232056a04ec00101c6001c006801d0002045c06086db268a182c17987070d621b0c35180e10e46008c05e80bf0b1e01240268155274a0f74297837303620634132810b28d209fc0f58a372b96043c04e81f508e6526a0facb21063e2a6a0c6c007001a0004026801d2b964e941ee811701c2008c0d882af02321b6c9a2860b05e61c1c39186fb02b701240aa806b01ae12e47b6802d02af03bcb124117803a041c024c007001a0004024804da9da038a024c01d009201344a4811081834cecc1a80e2813b414c83a90df1db608047e0404d87ce00040d08001003a001c006804907d601ac25c83e308be46ac0fa80e101ae02b4afe40498002003400380e302821d94343815680030124003800d052e012408b8001000e003406082d302b60074026800100920554003800d01824e941ee852f09f212dc141818d042e084c39e404d822e0904024c3e7000e045c02483eb005501260ad8007003a0134085811700910136000801d000e003404e91ab009a082c214845e84170c4ca75404d803a000404e83e7001a001c8d586910a4a01341f5948f0b661d04004409d82b6000404e8007001a4e941f584f924a6087204ec3e7003a0004a548007001a0f741f5829d013a01aa0c6c10f0569056e1f3800d000e47bc00e86db03ea045c0918007001a47bc00e86db03ea0f7400091ef021e25e20aac42d0921045e0008164821f3c5c8458bf6813b39b489c8f7b228e432c04e8c4a80cf027c0558e488003001c000800d003a53b41ee807304fe5f140c6404985f6019a000c007001a53b400e850d0092) (ReplayFast.packedGroup 6 0x2384421884b1112205c6248b05123610342ff85f313b20364359830f0a8e4df41d483bf13a61a64936841f03da115a136c0570aea15ac2bb854b16122eec1368be70ff70364299c547187109b61458349170a0fe406c8323093a0c3c13686b5157e1ab416d85332ec24bdc20680ff0be6546446b88d5119e210c400880b10da0a9c60b960528c614bc1d48b630a2e59dc211867b09023ccc16845338d5a4a7446d928117c109b60018be0843b1c7c8f940578aee14cc10e85770ad615d402b86bb02321b1c13687fb152a151c4b4c34f09851fee13684c70a961fea4b3c343160a27923fdc0b90dce0bfc4cd8af712ce0fe43fd426d8d761b9c13647fb979e2394425864f05de19842f587fa92372af458289f48d2b2d845ef85958c425d6210ec57705fe160c05c857515ce02e424e856b0aee152c17f8bcf160e2bdc90b86950a8a400cc3f852480af15dc17f86a5043a1aa437385750ad615dc17f899b0d4e0bfc29286710cea1b9c02b85950b06259c57397ed0a5e30d23a1ce650e8627b23fdd2bd13fd17ae04d80a908ad14a6144831f069e190c16d8c59191e26944119896837b316c4f6418595c20d0c5a78b5d037a119c0c2849500062a34b6b8bf513a1119e19d8960830b2d3c3688b5d030a4854471846709cf000c5464467850e1c6c30296d713d906f658b81bd030a2d3c36884e708ce609c2a094db0c0e17ac294874a8bd7275447088170bd5119e0de8185169e1b445aa854f0e96238440b854708ce27542f5d2f715c514a62a5852889cf2c5c00181bd89ce2d3c0c28a8f0da24854474882b11c2205c47287f1122217ac002c321039a246413b93c918d60e4c1cb81bd01ea00122f5c3431365139e0c2834316ba2d3c368921511c2205ca9c89d28987130c27c8289063e1aa43fd97ea830b0d541a7835906b62b5419d8969174e286a068c36d0da61ab4143832d05b6139c48d93a126161cb42f59213134a238c47480d11002202c4159497054e232c8cc81bb02d20614a5b96ba92370db436988d5119e236c40591611056511ca1881272331139e16d832d0d5a11b41c985eb2ade2092136c3411dbd09ae19181d12526468441188191102202c145834b12361a94a5982e904da09ac2734b8d86e62e1e8d2833b31952dbe36f86b5093a1a825b3c28916cd2dae3569181066251525b3c6ad064e5154b0b4b578c5a1cb20eec0fd2bf907660ee81d89077027c224883a905b0f0c41648b58b0e1abc45a49e786a60b941968287054e279c068960e8b4b0d3c2d24b49838e183c30b92492cdd2ceeb818ad893cf1b34a2247ff8ffe279a592c54d199d2c7643886db2a852c6e526826f17850ab636f86c30e2a0ab4553497f8aae094e2a9897e80f301e4129417180f205c22dbc0790b6d017603c805c962301e47b44b0b80f2543a06fc07901bd2bc603c8b1c91e301e44784ac380f22d5a274c07909d111be03c846e958301e46534aa780f25d7a54cc0791a2d2a0e03c921a94f701e49354a7580f2542a533c0791901118e03c8462848f01e41234a6580f250e2531c0792a19297e03c942094bb01e499948bb80f222ea18dc0790635186603c86188d4301e43504a5b81525c52399cc770e6518461918610949706e42734a4586da564a4acc68312b1271e64a89c71e9528de1a98c948eaf155c482472b8eae256a161c6a5309e235444087190c821744161872a92b71b244ad4611927a18421f6c07907d9273613f96df05e904ee1a9813a92b71904c21493780f20a34acd89368df71bec09081271e052546203919b05262daa3e1c68d0f8524b669f92128333256c0cc4661863e2542328c54f0cc10976328825c86cb19441b248d18ca224b237ac6f511a1130e18f84c28577191c15d4919864233020efc65903bd2416298921724e619c41fa867b1232145a314c62912090ba636682e88a2b1ad428a48b58db222d23e9c3230fa5256636a96ee905b153471743f38c5a20b215dc34b23d101e603c82bb07e63cd215dc2bb07e714341f94209a8ca2734a48405d841201721d0c3a112b1259e39780d8858f11842484085810a0b1c4b3441ba49e12fa092c41b025e04947c4441b9e26047c78042918522106c7884a0f88c2025a0f8d07b03e23d92506c5070001094e129846e941722141ef8c1a93ff1b1caa986f093fb0f94b024967859641c237cc56512ce21fa11dc23b0df236624ddd0cb2182392485d87a71f5d1a2e343868b09e10aa601a82a8936b34641a785da84af095c6ec900901e203d474f49ab8bca5c5a4d4cb011606227c57f49a586aa1b4c96493c69337036455f8a6d01722a024ccc34f2fd1064e0c989ba932f34743bb419994d20b945534171833218cc0b849918ae253b463c877692fb15e44bdc0152c81259e3d2964492b70b6c1778af292071b5c326890290270a1c16d881292a31b1c1778289069e5574a7249498d6a4e6a1b2c36508f65fda1d2c3dd074910e62e5843885bf1aa416f40d78c3a035a1dec5e7077a3f9a330c4950cc1251e2cc90909267174417283512e1619dc9ff491b85ca246a496c3592fe6478c974491b86a20e4a481c19f06a20a1c16d96f291fb1a943568aa691eb1a94b7547ef8db21fba1d2c3a507ad10e6929843891df152c944464b8c960f0c425889308b22cec1b342638a9a1c74325826291cf)))) (q (q (ReplayFast.packedGroup 6 0xdc44b687d512bd020eb5f896c80cf1ab4001896480631a1c209402f935a002a00bc0f90f15002e0059001002e0592005cfaf0016433c48d80c6801700bc00b80310016026c72480590125002e00580671f5d00c66d880311f5d00be869890b0016035426790c1005e058c3e787ab01063b2a017c0a9005d03567d796111d95031e005806781d63b2a018cecb0162002c65e4017802e019c8654017802e031c86780311e8e134c285401781aa1efc42980c7219e005c80080311e8e03a427f40d580623d1c08c88b2818f019c4864083ac663eba033c0311e8e3b2c0578017200202a408c95fc806300c47654043899e4af2018c0311c92052c85980172002010c05480a1219636c41f08067070642b408584bc80cf005c48d90008087010c00b900101de031a021c01720023ebc21d87ce80633ebc0218055002e400408c8ecb01de02c40188f4700ce1ea461787c121a604040a7948280633b2c05880172002015404d811901aa1e8c3e28083020200c421d87b68063010c0e8865300ee005c0668153068e4004077802d013600cc08c82d300621b64145821f046a1ebc07691fd2de61fdc1c695a681db06748ac40d58f5a019e00b83032001010e00b900109321e8c3d68302806303a4a3d40178232010c7a3882f21a60524859801720d60b2c01887a30f724bbc76540318232010c7a3882f21a6051c7d7814921661f1c00b906b0062433c724823d2bee019c48640319c9208f407684d301aa43043dd87a52bee019c017c3db2195005e3e384c700863d1c41790d31f5e02dc0a481471c9200d408c8897002e009c0b381df02de34d482383d7005e4304269839b219d005e44b822d0f8e010c7a3882f21a63ebc0a38e490292046400b90cf09a643041ed83df07b2432c86a90bb00ce00c4afb87a32d3206fc8f0904719e2097a00bc82f21a605240a38897041a1f1c2638faf1c9201540218f47016e04641f383dd2196430408785a70af61e842878016873701541f383e3219642ec2d3839b26a1225e41790d3029242cc0d481af03ca4a84bef47c78232010c7a38faf016e225c3e390ce912f20bc869814712cd20be0218f470232225c86783e707ba432c86083e309aa42eca68882f0f7e22ca4b3c11907ce0f8c1ee89ba916722cc76548979f5e010c7a384d1023202dc3e3c9cf0f6e1eaca738eca860758cc7654043a7fa28c47248ecb2166059408c81431f5e434c0588055112e42b418181010f8a1f1c3d687a517ba426c021844b089e432c285c3db2181010ea3b80430a165dc244bcfaf00aa02c408c8105021236c486888970a22432c08187c50f5a539c1f390ce923702a4486c3e72195002e0ae800b1f5e243448d84c71d965844867491b82320394486811901c6433c76580ad098e583a486c119185a2432049c0a901261184865490da1a604847d7490b81de3b2a1c0c3392a0e0e0243ec29526c10e060ed833900e60e04a944869833e099c0e496f28ff729dc5378a79168229c23cdc5092ac91df632e876281ab02dc16580d48e1f2c0c1a48b388dd30b4437484d88acb0f6cbdb426b899a09aa178cc3305e20e52289c62d16ae5b140fc44cb8dbe1ad426584fd94c60372265c6e7061e1c9439184c72fc6352c27e88630f56317c079918301b9108e2ad8a348757127435d8ac081ff593c1a38573098e196c22087450c3e0464be68a2b14420a2c8cf832311ae235446788db1086202c43691a11056132c97b830501fe03f40e983ab250e19ec0018d1d14220334a2343ab934e0fd4486890b0a26159443e887f0efa1e6c1d587e72bb60e5a1d5c71908460eac1d48a4f27a2117c508940714a10b0e52092892efe12542a5895f14420b0c67086db2b0e28ac2f786ad00062842161ca2129f64e9406c82c314a111c61f08470858b0d2c16284688ad70d1c1a587630cba257a1bec37d22e10016179800488eb1b7c553441fa34203ec1a68cc31c4d0fce8d091610646154cc31426d8646074465c86730cee31bc43441edab0e0dcc349833b0629015e2ba826d00ae15ac2bb854b03da0fccc24847516fe0d3c06c849d061e1ad43878ab9083e2f7c676874c8e1f4f7ca31854716ba48e45ef4475869e5e744708475102e0d3c0018ab518922c145e8834313d911d606c87fb08e91a5600189b88be7000c54a4475869e5e74470878130921dcc23a85f306464a022f9c4750c3a04645c183f9069e5e74474882b11c62004472888905fe000c442931b2fce2af42e582d90e1e0a243eb8395054e03f413d95fc88eb1aac357800315790fce2a585770ad615d402b826d03da2ed45d8834f2f3a23843c083f317720c8c20ec6ab25010fce2b5826d176a0d3c2a5979d11c2205c0018967155907b6c2480d90d6607b45bb8bb5069e5e7447288e1102e0fcc5568c49160a10345dc89e50bfe5aac9e58b530a5e10721f9c003176907b60f683f3068225821f9c00330920bfc25b8bdf07e6063c4f841ed82320bfc0f68b7f096e2ae420f8bdf19da496220fc34308ea27c20f6c1ed083e0d0c3b9834f01b21accbce88e511c222246248b83110a17cc2e586948be70c3c1df854526f9107e06c86b3152a107c1a18abd120a4644546852f061e0efc9be441f8c3e188455e96ab151907b6c2481ed152a26e41fc834f0642073431194a483db61241a7979d11ca) (ReplayFast.packedGroup 6 0x11c20b8c01502e21b8c000854329dd05c60b682510cb6005431b872307fa18640e38579249a588cbe0834702e208fcb9b81bd065659e450341bdae6e0b9413b83931052209c3f8888118d6316c0bd8da3145905c62bc9623068e0054be0865b249a0944391816d0c6e0ff430c81c72cf208fc4d189a1081a20640b88881037908fec3e893304de191c17281c710420e4c59b88290ff222245a4823f08fa066c5a882b084a315e400a952f01b105de1a4953c82db05b458180150af25f0436d86e10d8a0dd432d81ed15b60364580871f0686094431189c082db15e400a952f02ee05b451280d914e60bbc0f68add2f7a0d0c4e1416d82ee00542bc952f03da288456d816d01b105de0018b0282db5eac536405d8ba2256c44182b0802b15e400a80ff17be139407f805d16710566326850a80bb03fc272815919d62c0c5da96d10646479494e88db00ba229458c8bcd16ba0e6c4f8405dada214bc2988b5d0cb61c8c1fe805d1799056607f8a5280bb18cc1df8da300ba10f207fc5790cb61c8c27785a7064605640bb82c3074647bc5af8a21149e291c07f86ab073a05b452083d1134d0e8e23b8579074511de161865b0af213bc2d38177023211da161c579002b53b41ba801482ef09bc0bb415982b209942bc82c305670dd404782b28587056413784ef0b4e0c8c29585790cb61c8c5af817101ff28cc523821101fe16fc8f382c28a57056413785a709de04644be834708ef288406c828b0646187c35284cd04524e0c40488bf138d05662bc815907470d1c4bd415989de169c19181590746236c41583930cb615e40bb80d905ca0bbc23b8003140911de2bc877729d90e8e30f83232c3a03620bbc3230c3e1c7c32381d1069605da0acc5a709de0c8c30f871f0af2196c97c834702b2191c0e8817782ee1cb43398677058a11a403b881b11122274bd483ef244505de0e886470e3e235c46787f911124684b3797a92f2a01dc23e847682b313bc2d381770af2196c97c83470db65e7c35991ef0c3e14ac2d680ed0e2e172c1d1852f02b208421d1c3230b7e0e8c46785f90c8246849498a228b5b196c39181708a570c8c16c870b072620943c0919f0a5e5e4c929821082ef15e432d92f9068e1b6cbcf86b30646187c41c971b0bc214ac92982d90726587c41281770f0222ec108919e82e30ff4001839b02e1169e2bc85a70b5a1b6cbcf8a568b5b169c2bc877729da295a178c601104a22fc1ca839305e209e413d96248b4f08b42778b0714ae000c137821f157915ae35486a700062b1214fc073053d05c60b88da28a9306bc833452b8db650d400087168a171b5c0cf85b889df000c2728b3d09ca15e428584ef313a2cda277c4e515b6142c27780d88a1715e436d8adb15025e7c3ea8a2a89df1744540936730e1094612891ff1156023c2778a15038e6142277c5890c821744128888f23fe45b445583ef23d913961b9897c89871a14b1044a7ae4a46ba21dd5b31162106632283f108fe115a20bc4cb1a39104ea799536880753cc56943d18aea18ec1fe84a70c32265c06d81d8873701cc2a283bf053d0e0e5438a1714ee2aa454d880f15910cc61ee83df0e210c1ebbf85310f790c0e40d88e528f90b2e1fc82ca85a7190c3118277039a53741908919114e1bb2165c32301f6107c1a688cf22aa4a0440e86750b590ab6277868b07b24df2150d00f1f760484880428f8d76151c201800727b107060e081c50cd108d6354832b277508362a3849d0d761ae20f1cff11c7604747d241df86a60d244b8419d92461cea0cbc6bb18725ffa0c4c419250d05fe28482ac82df0a84920828f0351059e047857506de1a24acf841707a2318a0b1c6c712d1054e7ab811b2025043e3718a6281fb13f427280e281f31b1c26140ed8a120002041c5690001019e4c7806701da1ac4041896f01fa265436d876b0a8e0d0c00180f926e2255c4b2840f131503f607e8067010625bc476834f0c86484c47288e111d21fc440b882b000a0d0c4ab4005869e001207ec0fd132a019c4c78643010625bc08789570312073419082f31232188ca6e954d12ea019445383ef0a9218dc8fb410f8686019a07ec6c501f219f403380ed0d62020c4b7876b0a8e0d0cc40937112ae2594314898a81f303b4033808312de2d943b5856a81db019c041896f01b20d0c4ab898f2e6e25b206ac53b0c15019e4c9808312de263c0018965064e0a24033861f29c2235c46a88cf11b6212c444880122c2468441580d5130e03b418380fd12da0b6ca7182a7057a0e4a076c08312de0d244b6408d811a03a603781e281ab020c4b7853b093e49f4295964312ea101c2a5897930c6303cbac89950782172c2b497b713020f0c4c640c78a8a1a6a049c3f50ca1020e0418003131d020e4b2808313260cec4b083432a0e262c0cb8957030225b416d832b05ea4122041c729012645c4041898e812725944c787290126255c06a898b018e05ec6d1800912ea25b416d828716d605fc35693a111b620ac46b888910860cc447688eb03120e6464e815681ab0604063c3310d5a25b4a4b880127b5024e29d927d093e2fd493d981112ea264c18e83390c5614ac203860712da25e44c989650d5a024c4af831b2f1a26541a3864f2d5d024e4b282db13261ab4b7589568107264c033800312ca0d1c1968083132a)) (q (ReplayFast.packedGroup 6 0x93c04f8dc10102083c3d190530fb61f940d9846d28d5114e6ea824f1cd906460c880d30ab60f0c4ac44138e764dc431c89ec88071904aad43858152111cb0043638d520d3c1778c6686630d8c1fc855501f6509433f86730cf21a04b9e43118cb62a0a187c413080507e61c281f8828b1dcc0a2430786920b6cbc742e9816a02c428e401b8036577a16fc5513071098e25182950d4107f684e875b215107b6358833b276506262ab806681bf0f641f2939080f30c44996404d809a01e432e8b3d0ed6036459c80df0a961d4c1a1800305be27245408b2d04ee0cac35482ef18da2cd41068b230d9612540c485cb0ba205f459b41898c421bbcaad88c5117e17e43f88889246e07f40c482b081bf1dac06c8b3915b60a3c06f837529fe0d0c0018b37139220cc54040df96461dac06c84a115b62ce403380d303da000c59680e305ee15447a7404d8e46098c591941d0dc6019c0268adb01be1a9424e82df165a1cd446a8801101622047a584f913ce13c454080cd14ca0a1451b40df80f2098c591804d0dc6036432e8769283a1c8c39489970d6a043a026c2631646507403386e30e5210442a585730ad22c7c596804d093a0ba406c830f16720c1c35680de860f4c4446b8843189e0ea4b0142e98c561a94988958911aa19ec44082e909421bc2174c6a52622233c436851b11aa220440588d7109618acac486830cf62c8c24e891f12422b6c1f882e506a65ab422982cf05d2120452542638e52098c06c82df165a13b4986854d002a2c7a131c26300ce2ce418382df16590c1e394830700065f9a131cb390db618ac394865d08220dd463c80152f3e2cb40268b1f0a96098c4838761166d08fe25f8c53097901e627286db2cfa019c11f92d3164619742729345047e15b4596807916722b6c59a88b501bf000c54040798cba13949a2823f0ada4b4c36d8763068e152cb3e87230d66037c198806709de1c442d1807902ca048a198c0670662172c22f8b3716462cb436d871d092a2ce42858adb01a613f2285c49507ea5dfc28b9705167913f6320887310e22224aa193fb245a615454044ef80022ce2198c6b30db61c449a48fe70661117e35986db0bc2117c3889349066300044b88b2716862cbc4e5832f060d08fe16f84e506622cdc32e86db0ec659f49a287230afa127435a8509047e13f470943318cba13949a286db0ec659f439184ef066215f424e8509047e13cc27ec3d92c090cc6198865d2fa62c8a277c6b509c90cc627286db2cfa1ad426386db0e46037c1988b1f07863dc403380d315b513962728b3d01b20d0c2a393710d7a272459a8a8118da2ce2272c72905be2cb406c84ef167a2c7c35292ed09c913be06c8b3d165a005427284ed8d4a278c03344e5964613941068b3c89cb036431587290cba10443528b23283a5f6437192d3267a1d8c2a58347009a248448f8adb165a12840338b1f26221b341fa9589093a235c46a88cf0d06212c405888110da0b3c17496ad1e96146c0dc95c508a73d2c51b84f9019a04b427983c108a50b7e16f8b3d09a314ec35d8d9a85bf127c29d8ccd05be33ac03342df89a2139439480d915021a9456d97e722d62354400880b1102279c16f44e589a20364540843315b51346315872919d608dc59180670b2e5f9c54086ad0e5a235440591af15b5133e3529577274111de13b83d087a7195c1e94471830a2d8a22ed41b06e2562a22dc33524f50946321825086530ca40e685128877312440441b58ed606d2219c32d235e4c248b5438ba75e1d3a19fc61f0d4a0cfc1e1888f23fe1cac3c088ab25020e2c50a44098ed6222a1fec31d2b190f4613f800a87570a2c18243a384de002a12ad241286a0f5412a81a70e1213b42548c628093190c02442d38c3a5da2161c63705a5045e106811685674b1c4084251a9ba229c3e8410f81c60374087837a847f053c27442378ad21b8c39286b509fa34720f6d3a70a82127c0039250837b03b436d876b285105c62af85551791049eb9a8237024e046c7db416f87d650d20b6c07f0875051613f8b130015044e0f6801480bb044c00a814500ba07b459c832113e1044e1418112828b01740b78145133a5eb20a2c27f02de00540a2805d02da07b459b8a2f139607240cf8903150a0d042a4416f82da0d242bc80152a5e051402e80d911220b94b9d414584ca5fec089c579056501762bc801502264b4ca0e827f0cb65f348c3964f2a5e1c8cbfd86bb093a0eac0b780d9093a1b8c3a280070a8e000c27884ed05ee012c16183c12e6201745d94113802a151c2bc8251022647e400a81bd2f5a0dd4a97874529b60bdc13f97fb0096251a089c015037a5eb41ba827f0af200040b8952f291e05140a5823f2ff6044c1a082f70096425c8498f3908663e82128c1bd07d215920dec65b037a0dd4047828326b506f632d8579002a000412881bd03da09fca97816d0e465fec06c86bb000616dc17b804b212e0e8c8494251802a00042bc823f2a5e046432d84410e461d1430386170812536c1288b1108b6117417b827f2ff6012c84b90931c6e368484784cf0df1094600a823f29b609442bc80152a5e0bdc00081ed047e09fc0b687452ff6036402590972122424c16183a39e7213442198b991482226c59142c382961662128c0010af208fca779622847f151c00a41bd87b2) (q (ReplayFast.packedGroup 6 0x9401e8c1b01b1009680b8411085200946e0403d81fa444c2638507222e02c405b901701ee13fc43088370166442c1e58867007a580405380a1013642b46e080411cb500f62ea803c81fb131c0588507222e02dc80b80f7010e446c27f8861106e0f2c059910b10ce20f405483850916174c01e40b19db6110405b901701fa04647e080b10202055488941019db60324afe40fd816e405c043911b00ca019a079caf7165a0d845dd40c99a36029c050809b215a370472d80432b9610942178246817f02a495e40b7816e3f04043911b00ce04d45188e5a816f3f0405b8087223604fc0a08e5b22123b6c058911701e6015408c80c50f521f040648dc101323b6c0588055017e1e8c3e285930696040205fd1171db603cca6040b787ce3f0405b84e3221a131c043911b2226111c0b28119027e396c3d3883b221621fc2b084b5223102de07080e31f8202fc6e08edb1a36046409f8e5b013203f4a3b87a3016e437c17d87070dfe2c2a07ec0872236113c04a40bf817e3f04043911b02ca04fc0a089f31cb6442408391190a4e14442d2856301e30f9c88940c9820614440839118816f1eb405680f10189016604f8058810f5964043409587ba4432043d017012a021c76d8fc101620684afe40ab83d611da04acfc11db6138488b84c72c21021e05480a10136444c6e095a91cb501661ed9112808f02dc01a811b0152388a021c059008e024404a94d502321184886911b008604fc76d8f5b09aa3e4a021c04100160164023809529aa4434230911b0122046480b80a707ce010c88b404787c2011c80b81071945011e24884612236011c032c1211f81011e04780668083523c0f580591a363dd4102821720a6118cae583e9045a092c88e83e107b641d4885910d02d25a5ca5c9504807b0f9488e40398c660efc929854507d249fa019c0391a06053402080391a0600cc63284d3010d00e602388350f6600cc63294bd18a100ce6288c7b016200cc681803d29f2011a019c3e11a1200e466a85890b0e00cc42883e51a26070c33285dc80670194433803301c6131c628802d007233541f08d09015600f40e180c909fe3432020cc512c2231ea019c03919aa00cc6888143029e010464840338066021e1ec8d0680670f8468480331a1a00f42c582f8806731ec62880b10066324408c803919aa0f8468480ab2bf900ce08c83e11a1200e466a858d0b1616240a08143027e31ec67f8d111862170411c803300aa341c04394cb0f4202b43bd802d18a101061c48cfe80730f8407e83e30072131c6488d09015234346488c7b257a043408f811d19fe2acc618403981fa324468480a9007a16342c58c51005a01046188033007202b463d8055023a068a01cc041186200cc628802d01fa324468483e31a1a02a401c8ce5007a039408c93f32d1a01961f28d128083019460c80fd192200e46728059044e0102032c0fd00ca04320d1c77925bd03f607e814d87c6343207ec03919ca34242c5858907ca0f646898d0701fa226441b83c90fc2131cb2d8d1080733424605858b0b120f941ec8d1307c6341c01c8c9115e20bec63d8cff1586170409f8c308073314468480a9007200f42c58589005a068c60c814d186211241e388370efe06fc48b8cac829b163402c814d01c65774263824b0fd232fa0a6cd0d1a1202a408c814d008634420d1c0652f4903f62c485870dd607142ef40c989c6341c01c803d2c4e162c2c484c709c60f2468340478b16161c1d74041870e33fa01ec03d192203bc628403d807a33940788c50807b31ec62880e718ca03cc68680b1008200f4605858d0b16011c14c86c301fa04fc61880550ef21ea4064404798f631440738c6501e634340588041007a011c2c6858b045622643c9877900aa30c409f820f034632fa115d4c91a26011c2c485870456177a0d1c58d0b12068c1168aca841f04fca8483eb07ba038c0d691e12aa907561638a0f08c210ac1f641b38d6a13a20c7c6430c8a2e42040c34303aa06cc5bf8b5d04922ae4040820f031e1aac5e640818366092455c833d068612443b98080849306cc5ae8c0316722dfc0ea869d06861ab4a8c88cf22c2083c5f09849278e2c0a107d41d13222e6c9768bb48367099460181d503661a741078b4b0c8a093446b8889049219aa126c3b109cd092666d8b4b0c8a300c58b8927125206cc34e811915c20d241de88251892139a107c265180607540d9869d06860464107892f163e24c412488d7119e236c444886d234220ac1268cdb06020ef41a48ae6877b0e4c1cb80f503825892180c6430c82176c5be941d06ea2644a7f8b7111de2dda126c66b0bf24a4c5734249876217ca107c26524da22a43c0928126160ec40018759077a2ad20eacc03068612441328b6117be2cf4c158b8324da188438f864507e222ac45488a7108a083c6a281d522da0c74180808106ea44a2107cbdf16c21dcc3bb86db283a2644bcf8b9f1772152c24a8c0f07820f0c0018bd9157a4e345e887ef160d0756132834317be49b4453884518062cf408c822d03d6444c109845300ee093420c91290a960d3ca768be68103300c1a1811904ca020488981b316c22f7c5f38b8324da190c4539161278e2c1a0d9c3432fce0c8c2cb4081845a07ac1328d190bb626d4c1598490d3a0c8c40a910903aa092412690751cb6) (ReplayFast.packedGroup 6 0x17414c86e70a8e1aec1d28ceb05de073438f82ff0d525ef4078837505ee0a8c07c8bd516fe2e6c38783c321c103e613b86232e6e096458040f1948e28d45298a4114662c9452840b98056005c08c834319d623e447d89e513e25eac4d3941d13be08244e040b581e2368a015c01702321aa407c86c705de00ac144831f0cc20d3caae97eb0ffa208c1538393016a0af2015c34300560b0c05c80f880571b9c93c802b01f2049426f811706561aec56d852530e618c45f2412581f25fbc51582ef0056005c08c812515b65af41438355098e022c59b8649248626944718f93100208d2092c32b01f20bbc3638adb050e0d54c39824d11c609d41388801101608d42d88c94822f03e4bf78a2b05de00ac00b8b2d2a4e2cdc092808b09d6045c56d412581f200ac5968adb2fc2045e195879d180d03e637392790b0500ae00b86e70d76151c93c942f0ade13242a5802b0e5e0bbc37380172bae0c7493c834302321aa407c8921167e247c4e48b230d8e193c5e7824d13fe23a413a827109f620acb12839481f31b9c93c85470d7603e42c1402b970a058c58f4017802e00ac08b4017802e1b9c0158774802f049418e802b00ce1b9c14c83430a8e49e49b882ab002e2f4c4fb8c6d04a5005e033933906b62cd400b8b38824b5b04015c6e705320d0c2a3802b2f6627c41958125067630f440f9569286e2f343018b5d0a6a2f5417b86e131464122092c02b068627c419586bb00ce2ce4144834d25fe30245e688190c6216ac581402b8dce0a640938a0d02ca151c1a186bb00ce4f6425e81250eb60f941f080e3050600aa093c29902ca1b9c147806705ee012c0718126824b019c17b804b01c60492173c6c904b10b2e1d0800a85871b9c93c42b7869e54f2155cbb101b20d0c4f28c6d1769075638e81d48417082c00542a9a2023eec28890fc84a703645a2834d159a28045f892ff1689005e1298c69002d0a6e13f87ff0015098e13f83a284b3174420141f7875211f482895330561060e13b864311ca23a4444882b24221f441cb839301520ada0b5c34f0c86529c3a4954d072e0e4c45383f9038203d452d866a81270bcc1618184808f06048bb976303ed007624286d1012612540238c751a6e137200bc9ed003a1a9c2eb82ab04b20d6c61f951d24ce317447288e104f609e417792e5102e26c4479859d002e1f7c457818302d60c1212cc95306c625520c3c18703ed03a604480e884a709dc63685d72a3a09441ad8962849b458c3a54171849a05c45bc897f172109364c48253133d092e36a882c84930cbc423424781f60c2a115c109097d04ee1458353092a154407d88c10f9204ea113c5e9041f1b842e241c385121aa445b40a786461a94145834905ca1b3426694b30452202441288bf05a20e541c996ad014e070c15442098d520c7c36682e5069212541784205a1b61d6c86b41f1809a28aa0eac28b06be12542fd82df092a61120e2c60f04b257ec112409192d60b944c1405fa4d2025c048865b00be600a0d3c65d240d04960928fb32e664012094c129023e38420d1c6a70d9a624a0d0cf4b118e321a0c5c6dd0b8d05be00c877e82ab179432c88e713560f340d38028829b036405cc9c10172272209fd3a300e61232070c28d24ba1b0c39383150632541c5ff861701c21d743504135893a2b0208bc539022e590a097c75b2cc22f0208ec531031503f619680fc8207076c110956d06320a340b941018b0e1abc143870481fb1db400940f7a4a60fa493240f1ab421712075c6db109100be13f802e81cf0d14104801281c3148425540c98eca15e4c1b40c58d1a19b205ec555059502de393893681670d8464740598da60162058c6a717c502be39497e6815b009c1e940a38d221172050c72704c5027eb6f8380810b05bcab8406590f60a6a02cc3610ea1015638e87b480871ce41e74041810a07c201ec315052a037201ac0dd01c612a405e8ac08027004c7ad8edb01ce02bc02a9117006a00f480b804122361e64ae09634807b015488b80131eb600f43cc84d3221a016472d81472c9a010a02cc055222e004c7ad803d09a6443402c8034808700d468d8dc1022a0294051911303aa42b201ac035007b015488b80131eb63b6c057960e806b015488b80131eb63b6c05780e7006a134c88680c50f5e010cafc803c8087004c7ad8edb015e039c06287b310a6015488b85050086405c0328cb7012b04640b240658dce0b9c032404380263d6c76d80af008657f202ac0131eb6015488d8fc102623b6c7c984d5012901561f3911300263d6c76d80af1f82015480b80a9023657f202acfc107ce444c0508fc100263d6c76d80af01ce031465b87a925821f0403381470292396c8848055013e0d7465540a180263d6c096812f1cb64bf4884409f813e57da043cd4f2c65019617d90de8087004c7ad811b1f810106054809b2226396c23080c8807b0f648854013810e446c05b90171db6004c7e08025824203aa009c013016e405c05480a10136444c6e08e5b008610a40124013802602dc80b803d01c23b6c05695fd015203c201ec0b7202e021c032911a8027004c8898087223602dc80b8507222e02a426380652579009621684bc8027004c1ed910c802702dc80b8507222e03dc04384c701620f0427f886110c620dc95980b3078a442c00980fd2226))))) (q (q (q (ReplayFast.packedGroup 6 0x446001874524f214cc54f96d715dd024e0018745012501862a38060803b1d1400e82770c4613445408aad122a073419082f302d503c693c81ca81bf161c09240c18a8e0d040da80d88153151c08840a58686134415581ed26ca1dac5e289eb177a2ccc07996d881270d0c59f89c9150203c459c401d868607fa002c4d10a8e037c0028341000606d45da8be10a9e2c0cc3988e1102e090a002c54701be1aec1a184d1000a08d4049801d13ee27244f289f10e361b4419d8c45092a61043a1860911c62d34302401d8126037c11a800509a20cac00e8bb516722f8438e84950676119c3688033179a0824581401d81be00141958093046a1b9c26384d104ee188c060823f0da2190c90a96d7013a239447188e925ca1fc44448859105632cc9088393072e0bb417580a9014a2cb449096bd092a060c3c692ab18ea007442785af0911029613b832b08ce07b4052847103024d048bb423f865613445dd8b3f0e3a125419d846700662f4c58481258db20822060c235000a0d1c0608b87167d03061a396d7170e2b6a049c0df046a19bc06f8235000a0d0c268809313e22ed45f095390a9e0492049c0df0a8e001411a84c70182024c0e740c185120c7c263834309a203044fb89e511f623e44e086d10c865574a518495048e1bf4236882310b209e413d8d512c4908d600285470d760d0c36d876b036a4adc8bd9371033a0c74301861b068e4d142a58177046a019c02e8409049a2f34506823e849b0d0c2688587081e27644d389e513e227041fc8645043908d636d876b033a0d1c0da831d26e20d0c26882350826279445a89c082ef151c0da833b0ed64dc435d92b706862ce40bb8b35141a253211ac4d1039a103c5d8848f16b100162a386bb15720014506876b047d00162688aad092a151c55c83431372188c13b84c70b9e2afc36898410126012447288e1150211f444492370676119c62281ed0fa22ad400286030c0e2a34c1185cb0b9a28449438d4d156e2e9c20a83d92e2e15fc9d8950723b642da06fc0d9002e0d0c11a80031372037c19d81852e6e29b206fc0d9002e08d400185470d764ecc4b095d7156a283406f888118b629b206fc0d9002e2ad42eb84d1155a2a341fa83431372188c43888ab2ac652c4bda8ab7152a2844370805d01be019c70c82df26aa061211ac0d90d96005c2a384d115722ed41a094db186a1c7424a95d70c362f3411a881904870d0c4f8833716724bdc581423581b21a9c2c38343116e0a145b489c5239a172cb9f848684131abc40241fb814a27b20efca7d002e2ca20e7cbe104ee00ac58441cb9512005c5a341879522005c5b9418581b2005c540417da2861d6c892417795022c5c59a89c925ea07c20b1c6db0ed61ac42078bcc82230d04088412783be2c0a092c6d1273d045e00b80d881e35b5c56d40bb85ee012c15440b9817602e417b40bb868e5eecc0c814301722b441548bba81730d1cbdd940b0006163a05ad033070e0bec87e407998720362034d27b26c2148c9194005814a01a411680ab0392227c2c386230c861d1405a87750d6201e43e892110b96001405c82f301e250d44d48b372dae5c0c55b88e5051a02ec23a8bb281e30bcc311864315ce253cb6b9703152a239414680bb08ea2dda05cc22d01561d143ba80a500f200143e885cb0d6201a405c943527662d2a05cc22d01561d143ba86b1014a227c9d98b5a800b02e41ac80f111d220ac00240f18c864f1c6749214800b1f442e5822d01561d143ba806906b209dc32187f30f0a4a74b6a88a30486066c00287cd2e2e2c7c54a860f26bd02e644f83590b0e188c321892d1a7e239447088e911a245bc3f88817105600dc05c96d5000a05ec59b894b156d02e611680ab0e8a1dd435881fb2766061203cc22d01561d143ba86b106b2229c3fa88a30336458490a86d10ce2190c9e380a511521fb4b6a94dd115621ec11680ab0e8a1dd4034862300f202e4573407986b2229c8b092150d8a190c9e380a511521fb4b6a94dd113e24b459b8a71249601e49af40b98f9a49042e5870b14d22b5c2ce828d057102d6116888d015501a60e483590b0e188c321871b00d25ea445488a722da45843fa979d089a5e22034c1c906b2161c31186430e3601a4472979d0886112c8b687f7147101a60e487f931061114bc4405184ee1b4c1aa86432e062394444921111d220ac471880b0fe25b5c19796bf00a232cc3f583970cee073c0e582e305c202a416b878925661f640348186814b2bfcb6b80031569018613b8251056e024c2e582d90f35014613b86230c861c6c30987eb2e061b4c1aa82e311ca238cb6187f11112202c339867719665c3490882d7014a334c028878d29e100ae16d8176802f00ac00b8b8d05de01840158299002e1aa459c834300ba272458f82770c4631b432282e7166a2cdc32a86e102fa172caac8ada80c30bbc0158017017207ac030941d2ff65aa4a9f8a2080c3005c373802b0a8e33ac17780b9064a0a2438f86a901e202d407c82ab090e045c03082770c460b9c5e540f9a4a60efca9540b581e20a6401580b903d6195437080b501f103c614c802b017207ac07886550dc203e42f1817c81f3005c373802b19d60bbc05c832505121c7c15580f9022f1aa45cd8bcd0d9612549f240f9817231b4b9b8afe81e300ac00b80b903d6) (ReplayFast.packedGroup 6 0x38c26082fb07b2275c0259396816306440a186db01b2024436280b1051e034c1728353190e068442f867730a502c604881430aa21b6c06c86e10d8a1a9498681a116022b840f685b50162172c0cc41ed81221b6c06c81430aa24c3435281a115c21b8458084950d8a22fc45e878110aa1e5c26b89c107860c4457341918db6036437086c50d26064413a8b0105ca133c9b089ee832306440f6853d058507b60a186db01b2024436286a503f2034c172835303da3d2c45e880705aa067c29e97c9155907e629e8af683231b6c06c809103220a3c573833f160506460c8826703f10646048814301a61b6c06c86c5058608fc2ad81910786325c11a84db066e19741b881e110b64e2432583f10485099e0a183530db60364172809101a61b1435286f1117a201c42a82d5192a067c34184d92eee108a0fcc6c501221b6c06c814303da0b94349827b099e4d844dc41ed894e45a20a1c6db01b21b843498067056a0dcc08997a12f4e5c9c906804b038e068c0f681430586279447a8a4683db09d452888f513dd050e04884950e3a1b8436d80d90d26019c15a81132f420dcc90681c703465e9c2c4814318fa2a520a1c6e30db6019cbd3804b05ee044c04886e10d0e0f0c125852f074a050c87741a3851e2c0457b8ae7138218b446487968333494c57f41438db60cea048c6e30122277cbd0869302861d54a1f41438db603643718aef05ca02444ef86e100ce0d4c1c5837114822e6c1728933034607b45d196b106662a8a048c3d101225e9c37186db03322bbc520824711fa5baa048c3d10db61b8c048814305b2275c0cc41438dc6091c37086db0dc607e45798ba914860d4c13381c9028507e637186a505de28741ab81f885df1a9437196eb14810246177896b12ba260c04888f487a31a4cb9343418a7649ea0fcd3a1065e099c9814191833e19340c841df8e2e03043884163839a18b419681f91915052e143977a8287058c33b96ea82830d0400940a5814a093205fcbb50e022e6a05dd7fb0015005e0ef8017039502e61c383d0816b191497288890b3a199cbb5817b08fa099409f409b979a27c44fc82d6804b009498d82f5016a009436f8119013640cc8a584c7017e451205acf81004a050c505409b8d864dd438a40259f0202d48958141029e052c819914f1fb239c404d80251ded02d605a814323aa12749ef80b901761dba0b8d3ad23a5054e37d81531f7d058e32686d72de904464e081bd02c604441b58124800b00140b840fd800a03f20c7c005031d069600281a4828b00140a2440f800a15aa187c005061d03fe00280fe870700141c14409800a18ba201c0050ff50fb6002886e87c7001458d43e1800a619a1eec005092d0f6e00284b287a700144c843cf800a10e21e6c00530550f2e00297e68793001425c41f5800a07d2108c00504210f1e00292d68013001400443c5800a1f8a1dfc00531350ef6002989e875f00145ca43a3800a5f921d0c005159d0e1e00289ac870b00149914363800a4c5a1b0c005263d0d16002918e868700149654341800a1dc219dc0050eed0cde0028bd08657001449d4325800a24e2190c00516190c2e0028ade8603001457e42f9800a2bd2179c00514990bc60028a1685df00144c242ed800a24d2175c00516410b9e0028b7485c3001454d42d7800a2f7a161c00517710af60028944857300144a142b7800a2caa155c005150d0aa60028b30854700145df428f800a2c1a13dc005157909d60028bd884e300145f34259800a289a129c00515d109460028b14849b001459e4247800a2e7a121c00516c108fe0028b82846b001452b420d800a2e2a104c005147507fe0028a6083db00145d541df800a2eba0e7c00517f9072e0028b90837b001450141b5800a2de20cec0050689065e0028a76830f00145694185800a2aa20c1c005156105de00289bc82eb0014564416b800a27a20b1c00513c1049600289dc822f00144fa4111800a27ea07cc0050c7903c60028b8881cf22ec050829300d50356450971281831c0c38680d4815300143b940a5800a5f72030c52f063a49ea02ac4950ca6153402a86730d021cca02ec003005f00140734015800a005200ec0050ee600ba00bc00514c22c5447b8bfc800b001400e834313e1001602e801701b214cc002405d8686007434a4005800a00741a189de803b001400e805d014a000c0308bac814b001400e805d014a073c55f40a59742018429980f080c3151c61d988080bb001435d854700ba018424e86b880c301840bb806103be044450686bb0676151c9d584be80c3151c0018341164e06d414698c680bb00740028061041a017405281650151029608b8a9e80bb018419081cd0e3e151c1a1805d0182061c08882770c8a049407c8163014a0fe40ba8a9e814b13440528a9c82c72a8400b8ba4824b0444311834300ba061c32281cd0e3e2d3c24883f1296211fc454916d05fa0664677411181b2005c55240c180062e6a030c5470dce030429986bb0db61dac0ce834726e2018413b81bd05b22a7c4018b9680c3058c552401d803a1d1400280610a8e0d040cb8b9a80c31d1403081110a662e6a088d27903090186190834f00c2019c55c8017160a036440c880b1736015c68e8b03019a024e369944680c3134421f401d800a1aec0018111003a024c00b806101b1)) (q (ReplayFast.packedGroup 6 0x4436d87630cb62df407b877d00ce01fc1ab80971cc100865be8bb3120e14bc0d286b50e220eec1f48434802303dc09b86db0ec6196c31f940d0a961df4950819f05ae08fc00083c30042448407585cb11a622548ff884d115609a408b80110cd217c422c823d035d004632d8603046608e483f8e6900220712075d13f01d6009e2e68336804304dc16b86db0ec6196c301877d254200841eb83df004e071c0d583370b9a24720cfc6db033e0f7c987419f836603dc36d87630cb6067c5bf800303f1067e09b86db036214bc0f192a1281a152c0d985bd306e046436a80f70efa0f0c469889510ba305c24984dd1dce32dc0cf81ae83c706cc09b86db0ec6196c0008b7f07860fac89f41af835e41fa0d9c6db0b964c3a0d8c0f7026e1b6c3b1865b0c7e183c3be92a1036644ac0f181b1078644ec01083d71ce2009c11e81ab210d078e8a883df22760f0c5bf861f03d906ce07b86db0ec6196c31f860f0a8a1a740d981e316fe07b60f688dd15cd07e64958a9483db223c8ff878111564ed439889090cd209a45bd831d152a099411189d883c7234c4478781036f003439841b38a8a1a7409b86db0ec6196ca06854b0b9606c41e181b300021734075871116b21a8c9488c0e83671b6c3b1865b026e06c42e5940d26ba13e41258bb50ae2146403341b18b962dfc00085cd01d62dea07bc1370db61d8c32d8603281a152c3be92a1036200045288a35078606cc469888f112a48dc3c0884d181e28cc0db83df01ee241c89d8537148d03de09b81b100021b6c3be87630c06183411a92a114a2196c51a81b311a6223c4438781281a152c1e18895109a303c519863f0c3e47fc455866708fa078c527852f01ed078e9da86ab2e42547a0dbc23501d644fc527988908c906ce2e585cd01d6293a0d8c6db0efa294a09bd40d0aee019c0d8940d0aee1b6c3b1865b0efa025c09b41b1a81a15dc39181b2834734042bd910080d70dbc0f2868900d5062698583b1158d060635581810651047e149811e82cf140c06c415d8676002a0acc4c50fcd054e00680128147028c9e1414d801a4c2a0a1c00d250104f630f8ca5189d048629d85c2823b0384033811d13ee0034090813d02820cd40a6413d893a1b7c2848a672a42272499c89e4824327dc4dc80d11381038608e872300ce03845b78285024202bc00689f11392187c001834d01f617644dc412181c21b8c35a849d14ce1424087c6e3006a0bd427983df0f350386371833b01c20f2491f80ba81c30cec2d9802e8187025c06140af93ca02bc0878121134e03844dc89c10faa27c2070c45b066a0382090c10f001a27041bb88f911f6269c03389c903a24794135881b01b21fe436d98072ff64fc44ec410f8e460034033811d094a15a4371933d301249a49a189c1068e27244e9828b0c56605420589b9033a0b6c35684af270605740908153040a1644087411d80ce277c4e0811d0b6626e208ed1af10121e04a7089f0815f33ac4f2400d865a047400681f91519003619780af0b660032057c0af2dbe0036315800d027a04740d880af065a0c7455d80990d4a4c444679161157e2ab4363917323226014b7f8a9f152a28440b38066827b04f40fc83a2827b02bc18e81db062e003409e804b015e04f49b08285015e0dc41a3832d023a2a34006832d15761a940d8811d01324c4446a8881101629b450886cd059e5ab40cd819f0b965cfc55b413dadbe02ba08ec0af013e07b408e80ae801b07e4057800d023b0e041d14099951a14c4556400d801a07e408e400d83f206c41968aad001a07e41968189151a241455c400d83f200340548099026b0bd498d4099863a02bc5d381f9001a02a40d8832d02864d841428693013218d42d4409981320f1c0f1411d865a003455f4099955a1cf45468a6d023a2842006c6e7036202bc196831d001a14bc0d1806703f22ab41d1891512262ae453683810c3e0d4c54683f5026a2a7c36c977f13c6034c2a8887310e221dc33b8843101621643e5928b05a249dc0db838d05c64aac09e84850132108209ac38114da2ae409a972d142104d635a8135050a2a34033835302b2152c2b9816d1529056668e8c1b019a132c1e083d502b22ada0d1c1a3015d0036057800d03475e9c0bed7a1074500360fc83a3015e21f40068c3901c9003619680af03f20e040d88aad00ce29b41a98165151a14c4048800d0a9605f480d82f5058e0e3472581a282fb2a34298854b02fa608c2b98a9f2efe278c06988711ebe1d6caa1417d82fa45120fcc0af2dbe07b619785b283c72aac5dd8ac708a229e20e3c5e7076a3e7a0d8c0af063a0d020d1c219206502be0578323167102be00180ae83430ddcb274199851a0cd4b6f98ac8323000c1c04163a302235c46a88cf0fe220048d081632a71050e13f80ba82670d7448083aa8253204c59b411f8d3e0a541d380288163078c0948f8703c604a40998e1c81231b8436d80d90d26047c03381132f420ad41b9920d038e068c34880b109f21a1c18a822b2f4e012c17b809109f6050c3a98fbb0362403c87395ff06a208bc72941438db6047c033804f86e60cec027411f8db60cec3498143287e02c427c86db0d221a1c0c8811f28160bda08fc9d70096403c873811f1f75064611582fb0026275c1d14143823202c427c86db01221b8c34886870eaa) (q (ReplayFast.packedGroup 6 0x1a6423f83cd16a62d3c657946080eb1244008804302620184048872703ca013c11890c50e161c0c0bc90c92082042c76081bf161601d4693404f82620a0a021c131050604c409b944f0676013c61c944f067600540308a0d0086502c24e810e826f013c09b964f02e212440988035096202ec2138066826f013c0988283026e0cec0ae944f017504de09b806082e3151404881710ec630e419d40b1826202ec01ec291007a02c20b8c5450c1e00545068091241a1a7c14a8171101a47420b8c60d0c064722098c33900c104b645a833681931ab4bc340958052005407683b31c31018603080352e5a4fe4a2e8094817700541c382770239025613f8a2107465fec1a9909c80c3567c00a8055062e0c5430781e70d1a0a5403382010002031a02ac09100aa05c4533405580ce05f417a959f006a015424880612e5a12c40d488fe80c300d4b968a2080ab044c033403586fe00541378055012a00d202fc3a3068e3cec0fe81311f4501167a28fab025a391201ac061006a1d6c02a813900aa0464030833b0e4e1ad454c403580aa00d4058803500aa04641168291007b038cb278096806b015408c822d0e4e005401a809700be15cc32d862714ba0004084860924c6483201ac055023201840228035007a1ad47a440558176019c15a8113002a0184bd397a10676013c06487dd00aa2b9c3ea8a94819327043ea89b880ab0fe4006861f0e32191c0e4887501922a7c5368ab50db20a7402a8ab727520662064c1c9001a191c356892b0faa59d428985cb15fe11fc0bd978115c102ee0338091002a5e9cbd08117074609ec14781c905b6240c1a891a904ea20a432a974280c3018400a822d04de06bc00589cd2636273400a80010f864d8203fc0030029018605d8061036201fcbd0806701920bdc0258165054103262be806980d258f205dc1b100fe0244beb81132356032417b949501c6019c025850080c308b403080ba83630054b6f81ae80ff0054001822d08e64b4c00a82f700ce012c0d8807f012e394a0d8c23f2eda2a520d7c22d04c502de18f80b6834f003410341a5801a49120ccc09904f5064e352840e82cf00340fa4069867201a20a6c371034d0516006841c828300342df4127a89e5f62073c31f060d006e016801a817f1b5c43440b786aa1bf204dc6df04a9018604883c8802b02fc59c8015034a0cd4009833b275602da00ac01500c20d4c58140619572069405f82d70d5a039c46a8801024e236c41588cf10da00540308b3912822c0c16d8287292e052c8cc839302be05840dd809b16ba0fd4174878e813754b41c0809a824f0b5c35680610a622d7459c952d07022c0ca1b949681cf069416b81b30e5902fe030801501f60bfc0d2811905ae2c0c09393e7253a06cc46d8611017e14c4a968b5c817f0b5c0a68bcc810b1c648c08791119d00560338085002a2dfc05f8067010a013c0a2816701ce01840a082d6809f15dc696804e82cf50745294145817e019c042941d14a6019c04297a100ce021400a8b3900c20b5c0d9826d16fd05061368b38810b02fc0338141028a03640c98be105ae1a9424e8061157202148c087350a0627c404f8b5c810b018446791610e8e140c5818b7f248e021452984f71a925c02042c575010905060a2814102cd064e06c86c718022c3a0a0c33505ae00340a04145817e142435a8145263105fe19c80a902a5051605f80a907ca221205fc0bf00cd039e16b81af03d102fe03082d7173606cc24a80e716ba14c405f8be10a9e4a1c3c188d9036d02fe16b806101ce2d742988b9b092a143c00a80bf250e1e0c46c82d700c214c40d981b681cf2e6c16b952d179a1aac073814516722c0c030839d05ad0516a968bcd00c2125416b8719013e5e9c58189f115721fbca2640e797360184a968bcd092a0b5c38c80e7013e27c40cc8ab901be2c0a073c2d72a5a2f34355806117c2153c0d982d7096e00342dd4061976a49f40308b3902fe2e6c58180e701b2133416b4061828a2ed424f80e701b205fc58182d700ce2e6c5ae806117c202445338433157101860a28067176a0bfc29681b301ce036458182d706da1a5c030868e828b06cc5da80e701b20b5c675853b293a53d45f0850324f62dfc2a5864f07f9039e35a8bb5038e039c0a2811903c5051603381c7176a0ad416b800d05fe14b458180a9002601ac0a2987311c21e0419a833904fe06c400586ad0325039e36d80e6838f2ce40bf8b9b03da1b6c5da81c7093e102cb1e41c79572071c0338b030db2034c16d82d716060a2c0e3812708760b420f6c1c703c72ed40bf8120838f071c5da850d2a41071e5da8b0319d62f8459c82d719ea2ae20e2c0a9002505fe5da8b0302fe071419d9824838b05fcb65823682ff02a416b800d00262f840d9817f05fe14b4c3988e10f021cc4b0e852f00f105fe5f082d70a062ce406c8cf502fe2ae20d9c2d70c4a1a74a968bcc83630b5c3968741035f54b4a0041ab852a1b7c252856713b6466c1398950828b0ce40a241a5801a0b5a0cfc097024501c62a28070826f042461c40f78bea5c9a008c6db0efa0044075c2810015004600881371736004409b86db0efa09bc52040218fde2c02008d2a100222f5409b80010db62524950801104ea2f5409b80010db61d8c32d80f70c1a180c07595b7004259cc43940eba542) (ReplayFast.packedGroup 6 0x1b6004805c80d31b8419d967c8093019c07d804d0789010603f802280530ce40a94023802a0ce4004802301fa0024138838104860e04011806901b21b1c321862122e20d1c90988e3110254c4363887d0672076c39385cb0bae174419b82750c6a1afc43c95030772515c0148363079a01b402482652ad9008e13d83390676054a00fc0730a8a020c35a80910046007c1d4843707d202a41f38710803f008c00f8265011a0c741c080890c3a01042e583130556061c1a787d7013a22ac338887b0b350106041850d01221ad417a87168047020c07683810d6a01c42a28c3928c6124c13d8a810e7a29b42f78a9e803f0104041807100e618ec04a81d7044a065400f802302a902560208091011a0c74041808900e21514039863b012a0e7c04b8c890879025e0bd83a909760bc404b85cb07b2062a04bc61d0b3e54ccbda40958d6a151403981f3027e2db492783e728c50106048808d063a0e0404186b500e215140398095031a09f40f98b6d076e18540eb81d9249e298c3508c3928c6482c00080072fbe0de4b2980410805001e00380a8812b1514046817b063a020c044809501da12f41d484bb04f50256041809100e6151404a83e507d210da04ac6b501520bd43894091810614342a294ee811b15140398114811301c455a408380e22ad40388abb032615141c085d70c3a0234041808902f6167443d88ab01222aec19d8013061e26646344091870201cc31d94230676099400987d7061d023630e8abb0bae01c40c9854500e60c74048936f0b3a0ea40bd8437031a11f413282b1115622a444087810119024618e861d0bae21ec97288d5118a023639696ad032d022630e8abb0bae01c40c9854500e618ec041817b0582167443d88ab011211f49d1843712e607bc1f282652e7e2854bb58a9681132aec2eb861d02f6167443d88ab0582035c16982b10c7e191c132822724be5cfc50940838bae01cc11097b907fe09940fb40758d5e0cda037c6431a7e34ca031c1eb04ee0a0c00540618152017202fd02d1cda3dec7e9815b0931016e32196a3072e0e4c33580f503820b7202ac387046a045c12680a5051e07444668623026609d2027c3c305920d9a021cad914d6311c576403d83060b6c18040358d4a086a008c00f001245c400a80a90156269a007c0150006003c004834700220c7419c80150152007405589a10e422702008c0090152054c11a400f80120d1c00a81ff00fe05fc0ff8a29135e032450c40098012004413f97a10012004413f8035001e059419c887d01ba00f404b804300cd00f632d80090022059401e4043846a054c006875b06d100f613f83392a0e23c410b810c80230dc4007c06106720a0c004c01129ea003c004801100d202ec005875b00ce00f406a400f8022003c00a83710cba513c934893f063645c40f2833b0182020c07c873703590046004801124d20dc404a8011289e0cec1b88061067249a4007814d0cba24fc0f0872708de11ac07c938d03ca06b2008c0090022010c05d8067002a002c0ae8003001200f402780550212017a02ac75b0271013e04886b50142037201ec00900c2042401e4043802a0044001800903b60ce40308043009e1d6c02a82212ada05cc18c405590fa041caee80dd0245013e19c887d0012040c0b295dd01ba04aa021c00900cd0046008833900122f5a008c035001e002400a80bb042208d40338a21134e00341a990a701920cd45084009801e00d408982b52f42124400484b104220044bfd90c480230ad401a800f0012084408984b106e6046402a97a102125fec03a815c80130dcc00781190226513c934814d0676051c004400f80220dc400797270d1a1a240f28015141a03a4063400f80ce00441b88043002249a402d8a7b014615f407b837100c25c9c0278109021610c4007897708d6047a027c0112e4e0a54346837124d2028c2be8015141a01ba022c2c3051e091c096827a8023011400882b508025454acc84ad267e14fc19c856d0dea04bc13f80c30595004601a8235002a013c008833b013e00d40228141119e21b404480e100ce288403183530d6e03245084089802a0504467886d006a0dcc0218063948e28d44838a408023018c0088373013e09fc05d800a80c7027c13f97fb02b9011600a80450676513c0c8827f2f8a0572022c52f008a0ad420096470146018cacc84ad267e0ce43ad856d04fe0b2ca4a819e80c714bc37a4045808a018cb0d801500020dc4048852f0d6a0284037c1e5011a1a6a031c045009f196c5418113006a019c00a8003046a28844d38a1106a60322022c0b1009e022408c80350d6a0244050801501da14bc0c8827f2f8a0114a83869b03ce01bc04b8062808b0464393830d16de15f40728097008a28d42aa8a468163013c04481190d6a00540768061026209fc37b822b0161013e1b89269009e0256021857c809f0dc4027408980ce0dcc04a404f812a14bc00a8a0d009e5c9c0a6808922f90256021813100c200d411a80350e32290452389a7066a12545108a1103ca037c3d88a4e8013002415a8066801300d4087852f0012084434481e5009e5c9c0a680890129043e0218035002a043c09b8141119e21b451a8b7716962dc44779268826f08fc087c04302620054030831d021e01d413b8117002a27940a088cf10da241c4ef410f802a)))) (q (q (ReplayFast.packedGroup 6 0x2dda010c0030012002c00680210066017c46a88cf11b6014c40091a1105600a4039863b155a2cb4356828908d2291c0eb80e715ed017ea708aac80a7002446b88d51112202c93695b304ca07c45568a470cba0dd4a0e81d715ee096c5c9834900c900ce3228009001a1c64017819d015e0cec0198277155a2cb4356918102c606040e6958511ae05ec5d888c30b965e0401440218c8a000c004871907f20084a708141028a050c298867300522a0455a807124a626e42e588ac80430fe432280030012003430f871911ae00840ce8033113a014c02f826d039a269a02fca2b03922722029c61f07f2191438c889d0012507402989c915022c8c3568495010a2b6a029c1cd13be26e424a86ad0bde2702010c8d700a600a4039802080a707ac444884b10860fe4322861f023211fcad985950a6259fc21085cb0752093c22b84550a960f04bdb805f0cba0dd402994ec80bf294414b82d301b23f9c52740218006007c31d88db1056233c8d088d510020024006861f0042507402f40218006007c356863b11b620ac46a88010012187c0108b2304da29040eb80e715dd00860008003003e18ec46d882b119e468443688d510020fe4004800d0c3e1254483854d0a5e008402fc07d144209b456d402180e2235c44488d50c8a187c38c865d06ea075c074864b00be00845e5405f86ea1b8403492b50d6a106a029d2f90675002e001800d00d6002c00483390389002e93e8ceb001614ec014847f3036606468a82453046311c5b8400b801a33ac0e280a900d649f4005805f0a7658f4029914480bf09bc13280a90a5e606cb21963d0922185c306805f22520e24bef809d2059017e2878151029e052402f400b801a187c0058203042a02040d382410cd61ab429788a9114e590c5408abf102e45842a59862810349f4392863f0c32101c0408a3c80d7143c006806b005e0674054833b18f203fcbe5806d015e09fc2488277214501ae00480a9035e01ac008407d8d5a1f54515974f01cd019636c8e4e809309c400dc04919d60934147801b048e0124036806701a60194248823f0ab601f407180ab0eb655e4123407d81c63dda032c53d009101360558f770eb63dea024c2c30036012412385510a9a019c07f823e8093006c123828f005201340f8804906760a2c36c849500520fd411a834900ca034c07d82df0276230443b880911bd01961a4865d0db600a403380ff06ea5e7c1e68491047e347c32288310006045c0eb8081013a0bd4118404d851e0934137821f01410126147802900920934026806701fe08d41ba834901450136014804900ce03fc1e68491049a191c1fa86211a8a000c1e5821c80930fd4126835f0db2034c04181d501b22c7416f401b809212441e6801b014a00a43108065012e01f40338377009a0d4c1268d1f1c6a08d203ec01b046a093413780a5051e01f4ab083bd04e9025e1f883f5036901f603e800305e901f639180ed16de27f4bc14065b04a0cec0608065023260641848fb507964364506819d021604240f58db304ae56f4803406586ee2e02026c3010162094a024c01b01fe068200dc003014a507400d83bf0ae6461cb27834725a6026c0338029009a0d0c13d827500720b0caa286d700ca206200dd41d003615a409384170675006e014804d283a0a3c11f82bd00ce029416180a70092000c145834907e2025c1e59545083e206c40c881d0ffa212c40587830832147c1fd807d0cea19ec24d86f302960b441678169019e006a058c30b06620962053c5550585029614782db0141022617b90f68053090c044802916c5026636682e50d4a003414583490452029c26694b31012209445f82cf072a5ab40dc81611b95022600a808900122c5c04c80390516019c1a6800329ea2a342b482db18922d3c4049442811302640338009162e022405e8b528113002458b809900720a2c033834d0c3e00345a5808901f602ec9c1408981121ab429e80a48113002458b809916a6461cac18b4f0926022204ccceb0162030c0a188cf2342002458b80030132588451940c380122c5c35680030133282404c8911121e1f4a058c0b101771ab427340b1a83a2d3c1e98009162e2d4c1ce8ae081570d7c0698f5c805300a400a407f86b20042014c24300fe1d14054802905061d14054820a814b000c545407f95c22c5c121807f19ea2a32051c491079a44a204ec1470292097a046c7230cba297a036c08d2fb6023429f8015000216f419d847d011a4f340368014811b14f400a808d0006608a046cceb00ce00541e6861f0012345414c8327011a036401a88d5119e236c40591a11056626401c408d802a14ec35a80ed0c1502262f7803880cb202caa38d1c806b00d43964039811a0cec147808d00fe00d404e92d3001a1c6403380d914da2bbc29e86cb15ee154424a808900722bfc98588d500ca0052050c00304f5027600a80a1013a019c1478ae7017a2bda04bc09704f5028693e808d067601fc06c849101420bdcadd90f681431d9c00a409d80122b6a046c067002a0024147807f011a2b6c536834d0c3e1ab49c580fb15ed025e55680bd1529025623e93cd3045023600a8237011902463568a6c811b000436d86b50a76077c1f285c881132b84577935315ed009e01382748107154407d84950d960a2c0ea80d306be230440488570dd1) (q (ReplayFast.packedGroup 6 0x5c0c14382db06aa5b5c47189a5024a20044058f93180634141f681670336052c6c186af01e1003e1558c0300c605da000c027001e005c00382350002001c004801b0a8a59f41dd8030804f001c004801b001e005c19d8ceb070a000c010865d06ea0934147827b048e0b0c1a482db0db2125401393a9041e0cdc0cd8100804f0f2c123823f06761ad42a283a504ea0f0c88290e1033a1c2c0388027223d008600780070469005e003941d0469003e001800704de003c004802504f5003e0078017045a000c00380a9003a0084019c00302690086011824c802f003cb65826f045a000c00380a9003a005cbd596a905b24c6c06c40178696061c170818300425ff2008c35924862394444822d000e004400e400f8086003c1378003000e011c019801700a2061c170818506d605d200bc4090642094417c82530b12168438d835907c2552400b88e50cc6469c4e0405186a201440888017041a072c159924280a30b6c14383510c8e5b5c05f81ce802f08b4137809f002200a4455862108fe47fc0378016806708b41c182eb00660c2a023c409045a0bfc1c1831f043e21ac1284043801e000c003800904de08b401283828067087c09482b6804b093410f828e801f003c1168007004a002400d86e10caa01541378003000e007c10f824c804b09bc11680a901d5003e1168003000e0be41298197001e094491388e511c2222440b95b32c4200a4185809f0039003e003800300121954185800f0336083a010c34b03a223944708889102e56cc206807c801f07441a582bb0fee205c206827a80170d3c18f830310961b4c05b94470bd64aea003c003000e0034007928111ae00cc4679161004a5c0c444801100160fcc56d400b800e01840148545001a003c94088d70c3e00cc4679161004a5c0c0388aff016a172c2eb800b0042222400880471676010c57d86e500ae014468e4061801600cc0078025001a4a0446791612e0648e457b405181b60bd428a40118322300c01495b30021011e0069281119e4584b818047166e0fcc57c4047801a4a0446791610c3e4a3c0d2855301e500960038047004a04640068021001e4a0446a880111b620ac01986450c3e235c4448669034e120c9368029013e01cc31d847d0a8a11e4584814b05b6525c073802d073206fc4928156804b011c0078007001600845dd800d2502236c41588d5100209bc01285310052027c039863b14b22cfc0eb80e716110096137800700a200a404f8545001600845dd8033001a003c94088cf10da241c0548ba1167e141c02b82ad019a0092028c00b00422eec019800d001e4a04467886d120e0fe40f588d71112212c42186450c3e046423f813d0b2a10841d485cb049e21e422a83c114b22e845e997290b9a2f6a023c021157d001e006800f2502233c8b080330042002c0038bbb2e0627040069281119e4584b8188d711121fc4972864504ee59d4ac294b108fa172c01492530a8a07ec0238a6a800f0144006800f2502233c8b0803300c248e4bfe970300520d1c03581e52e021a2407489c10d1a031c003806280c300844fb8063004202a2028c02100c9003e010800f00a20182032c0a9005d014601980510042000c356806500fb007c0144065a4722afa007c05100661914006800f1806027c008802904de11fc2988240801f000c01980510d5a1aac01080650052003c0fd8ac680cb191423f8531247209244df400f800600846d187b1271e0794b80800f015206ba028c6ad0d5600cc010800b02322eec001806514fe29acb8188e5111201f44db94b100a101f6010817e80cb1aac3568003155e1d6433b86710d461914006861f10ca17b41a788152aba26dc90a85ff1082229c00f863511ca00a4425847f055e093c22b84550a9615641e08c1b153900ce010800b001a00cc5dd86430152071403286710d5a000c03189b70672007c53f81991961019603f8021001a0714054800b00662eec30f928111ae233c3fc91612e060194035829b242a0e3c0d283390da201f404092410336287c15d8b3a81035af44328a3e80cb002c01080331776003494088cf22c25c0c03f8065004202a40058033177616946018063138101960069281119e4584b8192150da201940458aec80ff002c01080331776003403f9281119e4584b818ae480ff1ab40018a9280fb292441f8b3680d701fc4cc405984ca4d6402c4065801a187cb5f81a515f100ce001803300420194034800d0152018c0358c03137227dc3ca89c080d700840068033167e2a041d888cf22c25c0c56d4069802228aa032c00d038a02a40d7833d06722a043ea8ada8067008400681c50152187c17f80330006018c01780652fbe01a441f942a80d3284452c8cf51441019608c822d011e014c014853100bf017c08581051ce23f6481980871ded017e02f824f1bb604246cc8d8f010e35ea02fce71021208ec7158e1b03ba37d2029c22d00e6309453a403380062a5400683b10512233c8d08469146a00341d888cf23420a2401080a905fe00bc03181d70066510402982db15cd014e00683b111b620ac46a880111ae210c35682a7054a0e4c1ca817b04ca03bc901802902b214c4a408245276e1d9a019c34f06922baa010c00b001a002407f8003004200cc54a8b1f0d5a0ec414488cf234211a451a941d16e20e74573403381fe) (ReplayFast.packedGroup 6 0xdec068800901c6124404a8a8101562a7a005c0050002019c0038a4511c21e040a0852f001a0d6c3a2837b01a200248c480a9038a0cf40719875153d00160008007000a000c033824d04f614a41474005800a000403380070016238c40588e51096000c004835b0e8a0ce4020809f26c200a491980a90a9609ec14786d3235e511c12380cd03560f34248823f019601dc20c40058002019c003800b11c6202c47288891096000c004835b0c861d1400880050026131c007830103060cac19281b50da6232ca238529019e0aa404f802902da01ec9368595181e09e40b7400f8026001c3a280010022002400780410b02105a009c00100ce001c00588e1102e238c40580030026005c00c801b032e0afc155401ba35e55141854019830a551415b40178002001c3a280110b0a000c033800b11c6202c009800511ca2224425800906b6190c43e809f01ca00a401d8017030a0be417682e711960b6c14386d302da01ec9368595181e0b4413c8019019e1dfa00bc35b0082002c47188591016239444986d1092a4d8414280450e7e0a3c8d7944305c2013c0ba40118002019c003800b11c2205c471880b000600243a2871b0022004c00b819705f25514368849506160ce443e93612a0e0df414284050cbe18149028afe802f000c008827b0002019c003800b11c6202c8d782468027019c1ad8301075e024c0c14011800e002c471880b0006004418081831196066c92082a3000e1d14004800100ce000c0c183010a520aa402082870016238c405835b0152331a008c00f0142000403380070016238c405800906b61d14393804101520a3c1438cc726f609d2007c003000e000403383cb26720932005d703051d0026004800b022d0026004800680170004003811d00131d140548062800f000c0008067001200e41a9800b0516001c30f800d001e1ab4c168c4905b6538c9c596dd101220945b3815f02c2046c0e98393005a0b34a238279006e1b5ca7e400f8002003c30f803900ce24544898099157600440cc861115590046033853d00da08dc2488a9501c62a7c2ad80d30099003e01c8067003e047452a87870ebe1cf2003c0090016001c02480010072019c1a9827b05b60c7cb59927d0586551440c91a11002208c11a839304ee045c31d807303ae01c403a80e680170024003824d000200e400580291502003403383530d5a53843ea82db0192235446d8a2b023a200441581d72f21002e000803903e21f54540400984e2001c00080090a7604842c180788013001c00080a9005e0c3c0338bbb001201c400f8189119e2cfc8d0954480130f1c30f8731119e24f459f400780020024003800d0152071403183390239001e00482708003003c003823f0016003c00180070232000415c82bd04f609c413a86cf00220a2418f834f2aba21ac41188a7046a016c0098345048e00746c34011800e002c13a800104e2000c13d824d00220a3c03496d71806045a009c00f0a0e005c00d4001801e001c67580210001002e007800b07de001cb1e8097005215142f8800300460b8400981cb00120bac0128125011a4e8c104847d09850096003800f00120bac00182e104ee00ac1294013800e003c00182e107de58f404b802906c6007417581910025008e003800f00160fbcb1e802187f20b0a00ec5f70bfe0a2418f834f08f60c12009c2e104a65b5c092400f81fe001c13880ff0152001c00780b9003a000c009839b032208d419b824d0796187412e4013801e01ac07f80a9000e02e400180290c4209ec11a826f051e009417a86d300464d843cf80c4801f03fc054949d0006001c0078c0303ae009c0248643049a004c0c1831f007a0c0402c846c8027001c07f80a9001e009c6018049293a023c014824d069e188432181d70cbe0d8422080030026152c2ba874d11ca238c444880b004219ac132929f033609ec465828e8043190c1a7854b0e9a23a441588e310b223944448029007e0464242827b063e0a2415c82470bfa1b4424a805b038635441328279013a4aacb12877f24ee02dc1308e2a8027001c0138c03009207ac047822d01fe02a408c83cb0026017c010851101660a3a010c1eb045a02a408c8e73049e377417a8105042640da007c0ff0006001c02e82ff174e4824007831d00c609940de83ad1381007607f949d0006001c2fb801d004202a402e82ff174e4824007831d00c609940de846d138100862fb85ff000e009c01483f50042060a013c1eb011e03fc08c80a900a5008660180ff000e2eec154831f2ace0c0200ec5f70be217fc07f949d0006001c00e802907ea0fdc1f182f303062eec1ac802102d6009c154831f05125aa4360874906ca0b1407a839109e9009e45c949d000e0bcc1f1936106021a4c9178903015a0a8a010c0072dae0c0200ec0ff000e00742a283bb053d006e19d800700420fbcb1e80970052009c02e808d0035008619d8003000e002c1d082f700420cec0038027079e017488180710bd1009e074854522fa5c0200dc3dd07b60fe41f64017a83a02a4019400b8016000400180070152005c00d8021879a12441d08088803749f4054800305fa012c0d14017800202a4662400b800e000c0008021002e5b2c263818f04f609c414783632e065b5c47181171016300c12683cb001602ca00bc4c7031e046417082530396))) (q (ReplayFast.packedGroup 2 0x4033800706b6003c008838f0aae2bda008c6ad003d003e0058007000a000403380290eae2bda005c00500120004033800701a2291447087810282002c001801f0331002e001800100ce001c00280d10012007c00280070c3e00040338a4511c21e040068035028214bc61c80070002019c002800b0e8a) (q (ReplayFast.packedGroup 1 0x243a2817e8003003c005800100ce001c001855f0aba2b9c8c38aee8007000c0058005001a0004033800706b602441c7400f8006002c002800d0012) (ReplayFast.packedGroup 0 0x5400380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35278 : (runProg 6 (evenMask 217) (s35278,get4 s35278 0) p35278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h112 h120
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35278 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z7433 u64 64),(R u1 Z4 1)⟩,⟨Z1102,(R Z5189 u120 120),Z1102,Z1102⟩,⟨(R u117 Z1905 117),(R Z5870 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z6908,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z302,Z3756,Z7621,Z302⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R Z5333 u48 48) u112 112),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2034,(R Z6266 u77 77),Z2034,Z2034⟩,⟨(R u57 Z2927 57),(R Z7047 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4171,(R Z7731 u64 64),(R Z620 u14 14)⟩,⟨Z1449,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1449,Z1449⟩,⟨(R (R Z2266 u36 36) u42 42),Z6534,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3090,(R Z7177 u77 77),Z3090,Z3090⟩⟩,⟨⟨Z882,(R (R Z5022 u48 48) u112 112),Z882,Z882⟩,⟨(R u32 Z1608 32),(R (R Z5735 u48 48) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2451 u112 112),Z6759,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3331,(R Z7289 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,Z7462,(R u65 Z30 65)⟩,⟨Z1123,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1123,Z1123⟩,⟨Z1948,Z6018,Z1948,Z1948⟩,⟨(R u53 Z2756 53),Z6936,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3803,Z7645,(R u4 Z345 4)⟩,⟨Z1302,Z5384,Z1302,Z1302⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6342,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2945 121),(R Z7078 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z709,(R (R Z4395 u48 48) u112 112),(R Z7781 u64 64),Z709⟩,⟨(R u32 Z1502 32),Z5540,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2322,Z6578,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7199,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z938,Z5057,Z938,Z938⟩,⟨(R u65 Z1692 65),(R (R Z5801 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z6818,Z2585,Z2585⟩,⟨Z3384,(R Z7332 u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3671,Z7506,(R u4 Z149 4)⟩,⟨Z1153,(R (R Z5278 u48 48) u112 112),Z1153,Z1153⟩,⟨Z1977,(R Z6100 u64 64),Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z6976,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),Z3860,(R Z7672 u64 64),(R (R Z436 u74 74) u77 77)⟩,⟨(R Z1340 u74 74),Z5403,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6410,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u121 Z2981 121),(R Z7112 u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z737,(R (R (R Z4659 u48 48) u112 112) u120 120),(R Z7836 u64 64),Z737⟩,⟨(R u78 Z1545 78),Z5576,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2384 78),Z6662,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3208,Z7232,Z3208,Z3208⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,Z5831,Z1765,Z1765⟩,⟨Z2659,(R Z6847 u64 64),Z2659,Z2659⟩,⟨Z3441,(R (R Z7361 u64 64) u77 77),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3725,(R Z7560 u64 64),(R u65 Z214 65)⟩,⟨Z1180,Z5312,Z1180,Z1180⟩,⟨Z2012,(R Z6162 u74 74),Z2012,Z2012⟩,⟨Z2866,(R Z7008 u64 64),Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),Z3882,Z7698,(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨(R u32 Z1399 32),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2222,Z6486,Z2222,Z2222⟩,⟨(R u121 Z3036 121),(R (R Z7151 u64 64) u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4933 u120 120),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1566,(R (R Z5691 u48 48) u112 112),Z1566,Z1566⟩,⟨(R Z2423 u48 48),Z6725,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3258,Z7262,Z3258,Z3258⟩⟩,⟨⟨(R u117 Z1064 117),Z5163,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 (R u68 Z1857 68) 100),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨Z2694,(R Z6884 u74 74),Z2694,Z2694⟩,⟨Z3498,Z7399,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,Z7439,(R u1 Z9 1)⟩,⟨Z1108,Z5196,Z1108,Z1108⟩,⟨(R u117 Z1913 117),Z5903,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2741 117),Z6914,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z321,Z3778,(R Z7632 u64 64),Z321⟩,⟨(R u57 Z1242 57),Z5339,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2052 u36 36) u48 48),Z6294,(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u121 Z2932 121),(R (R Z7052 u64 64) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4187,(R Z7740 u64 64),(R u78 Z694 78)⟩,⟨Z1471,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1471,Z1471⟩,⟨(R u106 Z2271 106),Z6545,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3095,(R Z7184 u77 77),Z3095,Z3095⟩⟩,⟨⟨Z895,Z5034,Z895,Z895⟩,⟨(R u32 Z1614 32),Z5741,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6767 u77 77),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,(R Z7296 u77 77),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3617,Z7476,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1127,(R Z5221 u91 91),Z1127,Z1127⟩,⟨Z1963,(R Z6038 u77 77),Z1963,Z1963⟩,⟨(R u53 Z2760 53),Z6944,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3827,Z7649,(R u4 Z352 4)⟩,⟨Z1312,Z5388,Z1312,Z1312⟩,⟨(R u121 Z2125 121),Z6354,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),(R Z7083 u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z713,(R (R Z4487 u48 48) u112 112),(R Z7786 u64 64),Z713⟩,⟨Z1509,Z5556,Z1509,Z1509⟩,⟨(R Z2345 u77 77),(R Z6598 u64 64),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3158,Z7209,Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5068,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1712,Z5808,Z1712,Z1712⟩,⟨Z2607,Z6823,Z2607,Z2607⟩,⟨Z3412,(R Z7338 u77 77),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3683,Z7512,(R (R u4 Z158 4) u36 36)⟩,⟨Z1160,Z5287,Z1160,Z1160⟩,⟨Z1984,(R Z6114 u74 74),Z1984,Z1984⟩,⟨(R u53 Z2817 53),(R Z6981 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3864,Z7676,(R (R Z465 u14 14) u42 42)⟩,⟨Z1349,Z5410,Z1349,Z1349⟩,⟨Z2190,Z6426,Z2190,Z2190⟩,⟨(R u57 Z3001 57),(R Z7116 u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z741,(R (R Z4671 u48 48) u112 112),(R Z7842 u64 64),Z741⟩,⟨(R u32 Z1554 32),Z5586,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u78 Z2394 78),Z6678,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3233 u64 64),Z7238,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5108 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1789 u36 36),Z5837,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,Z6857,Z2665,Z2665⟩,⟨Z3462,(R Z7371 u77 77),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3730,Z7576,(R Z250 u14 14)⟩,⟨Z1186,(R Z5318 u91 91),Z1186,Z1186⟩,⟨Z2018,Z6202,Z2018,Z2018⟩,⟨(R Z2881 u64 64),(R Z7021 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z3886,Z7706,(R u4 Z551 4)⟩,⟨Z1404,(R Z5462 u91 91),Z1404,Z1404⟩,⟨Z2234,Z6498,Z2234,Z2234⟩,⟨Z3068,(R Z7158 u74 74),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z814 1),(R Z4954 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1570,Z5697,Z1570,Z1570⟩,⟨Z2439,(R Z6733 u74 74),Z2439,Z2439⟩,⟨Z3263,Z7269,Z3263,Z3263⟩⟩,⟨⟨Z1070,Z5170,Z1070,Z1070⟩,⟨(R u100 (R u68 Z1863 68) 100),Z5854,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6891 u74 74),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3506,Z7411,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3581,Z7447,(R u1 Z13 1)⟩,⟨Z1115,(R (R Z5201 u48 48) u112 112),Z1115,Z1115⟩,⟨Z1924,Z5970,Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R Z6920 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z328 u67 67) u72 72),Z3787,Z7637,(R (R Z328 u67 67) u72 72)⟩,⟨(R u121 Z1271 121),Z5364,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z6309,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,⟨(R u121 Z2937 121),(R (R Z7066 u74 74) u77 77),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 (R (R Z701 u74 74) u77 77) 78),Z4267,Z7757,(R u78 (R (R Z701 u74 74) u77 77) 78)⟩,⟨Z1484,(R Z5506 u91 91),Z1484,Z1484⟩,⟨Z2299,Z6557,Z2299,Z2299⟩,⟨Z3099,Z7190,Z3099,Z3099⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),(R (R Z5039 u48 48) u112 112),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R u32 Z1623 32),Z5752,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6781,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,(R Z7303 u77 77),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3635,Z7483,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1132,Z5234,Z1132,Z1132⟩,⟨Z1967,Z6061,Z1967,Z1967⟩,⟨(R u117 Z2784 117),Z6964,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3831,Z7655,(R u1 Z392 1)⟩,⟨Z1319,Z5395,Z1319,Z1319⟩,⟨(R u106 Z2164 106),Z6370,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2973 121),(R Z7101 u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z718,(R (R Z4527 u48 48) u112 112),(R Z7807 u64 64),Z718⟩,⟨Z1518,Z5564,Z1518,Z1518⟩,⟨Z2356,Z6618,Z2356,Z2356⟩,⟨(R Z3182 u64 64),Z7221,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z5074,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R Z1738 u36 36) u42 42),(R (R Z5817 u48 48) u112 112),(R (R Z1738 u36 36) u42 42),(R (R Z1738 u36 36) u42 42)⟩,⟨Z2613,(R Z6828 u64 64),Z2613,Z2613⟩,⟨Z3418,(R Z7343 u77 77),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3692,Z7528,(R u1 Z181 1)⟩,⟨Z1167,(R (R Z5293 u48 48) u112 112),Z1167,Z1167⟩,⟨Z1998,(R Z6129 u74 74),Z1998,Z1998⟩,⟨(R u53 Z2821 53),Z6990,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z505,Z3874,(R Z7684 u64 64),Z505⟩,⟨Z1364,Z5416,Z1364,Z1364⟩,⟨Z2196,(R Z6446 u64 64),Z2196,Z2196⟩,⟨(R u57 Z3011 57),(R Z7123 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z751,Z4904,(R Z7851 u64 64),Z751⟩,⟨(R u32 Z1558 32),(R Z5676 u120 120),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2414,Z6702,Z2414,Z2414⟩,⟨Z3242,Z7246,Z3242,Z3242⟩⟩,⟨⟨(R u53 Z1038 53),Z5130,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1802,(R (R Z5841 u48 48) u112 112),Z1802,Z1802⟩,⟨Z2671,Z6871,Z2671,Z2671⟩,⟨Z3471,(R Z7386 u77 77),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z264,Z3737,(R Z7587 u64 64),Z264⟩,⟨(R u32 Z1193 32),(R Z5322 u91 91),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2024,Z6224,Z2024,Z2024⟩,⟨(R u57 Z2914 57),(R Z7033 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4125,Z7719,(R u4 Z560 4)⟩,⟨(R u32 Z1413 32),(R Z5476 u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2238,Z6510,Z2238,Z2238⟩,⟨(R Z3075 u64 64),(R Z7165 u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4975 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1594,(R (R Z5718 u48 48) u112 112),Z1594,Z1594⟩,⟨Z2443,(R Z6739 u74 74),Z2443,Z2443⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7277 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z1088,(R (R (R Z5174 u48 48) u112 112) u120 120),Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R Z5859 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2724 53),(R Z6896 u74 74),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3531,Z7425,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3593,Z7455,(R u1 Z17 1)⟩,⟨Z1119,Z5207,Z1119,Z1119⟩,⟨Z1939,Z5989,Z1939,Z1939⟩,⟨(R u117 Z2752 117),(R Z6929 u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3793,Z7641,(R u4 Z335 4)⟩,⟨Z1288,(R Z5369 u120 120),Z1288,Z1288⟩,⟨(R u57 Z2100 57),Z6326,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),(R Z7071 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z705,Z4303,(R Z7765 u64 64),Z705⟩,⟨(R Z1498 u77 77),(R Z5528 u120 120),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2318,(R Z6566 u64 64),Z2318,Z2318⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7195,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z5044,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5797 u48 48) u112 112),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2576,(R Z6792 u64 64),Z2576,Z2576⟩,⟨Z3375,(R Z7308 u77 77),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3644,(R Z7488 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,(R Z5264 u120 120),Z1137,Z1137⟩,⟨Z1973,Z6074,Z1973,Z1973⟩,⟨(R u117 Z2788 117),Z6972,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3841,Z7665,(R u1 Z402 1)⟩,⟨Z1336,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1336,Z1336⟩,⟨(R u106 Z2176 106),(R Z6398 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2977 121),(R Z7108 u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z723,Z4641,(R Z7822 u64 64),Z723⟩,⟨(R u78 Z1534 78),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u106 Z2380 106),Z6634,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3203,Z7227,Z3203,Z3203⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5081 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z1746 106),(R (R Z5821 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,Z6840,Z2639,Z2639⟩,⟨Z3425,(R Z7351 u77 77),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3719,(R Z7551 u64 64),(R u65 Z202 65)⟩,⟨Z1176,(R (R Z5297 u48 48) u112 112),Z1176,Z1176⟩,⟨Z2003,(R Z6146 u74 74),Z2003,Z2003⟩,⟨(R u117 Z2845 117),Z6999,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z517,Z3878,Z7691,Z517⟩,⟨Z1394,(R Z5423 u91 91),Z1394,Z1394⟩,⟨Z2212,Z6456,Z2212,Z2212⟩,⟨(R u57 Z3015 57),(R Z7135 u74 74),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z755 u77 77),(R Z4917 u120 120),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R u32 Z1562 32),(R (R Z5687 u48 48) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2418,Z6716,Z2418,Z2418⟩,⟨Z3246,Z7255,Z3246,Z3246⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5141 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 (R u68 Z1848 68) 100),(R (R Z5845 u48 48) u112 112),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2679,(R Z6877 u64 64),Z2679,Z2679⟩,⟨Z3489,(R (R Z7394 u64 64) u77 77),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z289,Z3745,Z7603,Z289⟩,⟨(R u32 Z1200 32),(R Z5326 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2028,(R Z6250 u77 77),Z2028,Z2028⟩,⟨(R u57 Z2920 57),(R Z7039 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4161 u48 48) u112 112),(R Z7726 u64 64),(R u4 Z566 4)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5483 u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2242,Z6526,Z2242,Z2242⟩,⟨Z3085,(R Z7170 u74 74),Z3085,Z3085⟩⟩,⟨⟨Z859,(R (R Z5005 u48 48) u112 112),Z859,Z859⟩,⟨(R (R Z1601 u91 91) u96 96),Z5730,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2447,(R Z6746 u74 74),Z2447,Z2447⟩,⟨Z3317,Z7281,Z3317,Z3317⟩⟩,⟨⟨Z1098,Z5182,Z1098,Z1098⟩,⟨(R u53 Z1885 53),(R Z5865 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z6902,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3540,Z7429,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,Z7434,(R u1 Z5 1)⟩,⟨Z1104,Z5192,Z1104,Z1104⟩,⟨(R u117 Z1907 117),(R Z5871 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z6909,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z303,Z3763,(R Z7622 u64 64),Z303⟩,⟨(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),Z5334,(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1234 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2040,(R Z6270 u77 77),Z2040,Z2040⟩,⟨(R u57 Z2928 57),(R Z7048 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4175 u120 120),(R Z7732 u64 64),(R Z621 u14 14)⟩,⟨Z1450,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z1450,Z1450⟩,⟨(R (R Z2267 u36 36) u48 48),Z6537,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3091,(R Z7178 u77 77),Z3091,Z3091⟩⟩,⟨⟨Z885,Z5026,Z885,Z885⟩,⟨(R u32 Z1609 32),(R (R Z5736 u48 48) u112 112),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2452 u112 112),Z6761,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3337,Z7290,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7468,(R u65 Z31 65)⟩,⟨Z1124,(R Z5217 u91 91),Z1124,Z1124⟩,⟨Z1949,Z6022,Z1949,Z1949⟩,⟨(R u53 Z2757 53),Z6937,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3806,Z7646,(R u4 Z346 4)⟩,⟨Z1305,Z5385,Z1305,Z1305⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6344,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2946,(R Z7079 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z710,(R Z4407 u120 120),Z7782,Z710⟩,⟨(R u32 Z1504 32),(R (R Z5552 u48 48) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2323,Z6590,Z2323,Z2323⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7200,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z940,Z5059,Z940,Z940⟩,⟨(R u65 Z1698 65),Z5802,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,Z6819,Z2598,Z2598⟩,⟨Z3385,(R Z7333 u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3675,Z7509,(R u4 Z152 4)⟩,⟨Z1154,Z5282,Z1154,Z1154⟩,⟨Z1979,(R Z6102 u74 74),Z1979,Z1979⟩,⟨(R u53 Z2808 53),Z6977,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3861,Z7673,(R Z461 u14 14)⟩,⟨Z1343,(R Z5404 u120 120),Z1343,Z1343⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6414,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7113 u74 74),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z738,(R (R Z4665 u48 48) u112 112),Z7837,Z738⟩,⟨(R u78 Z1546 78),(R Z5582 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u106 Z2391 106),Z6666,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3209,Z7233,Z3209,Z3209⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5098 u91 91) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1782,(R Z5833 u120 120),Z1782,Z1782⟩,⟨Z2660,Z6848,Z2660,Z2660⟩,⟨Z3443,(R Z7367 u77 77),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z225 u77 77),Z3726,(R Z7566 u64 64),(R Z225 u77 77)⟩,⟨Z1181,(R Z5313 u91 91),Z1181,Z1181⟩,⟨Z2013,(R Z6164 u74 74),Z2013,Z2013⟩,⟨Z2871,Z7010,Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),Z3883,Z7699,(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨(R u32 Z1400 32),(R (R Z5450 u91 91) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2224,(R Z6490 u64 64),Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z7152 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4938,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1567,(R (R Z5692 u48 48) u112 112),Z1567,Z1567⟩,⟨(R Z2425 u48 48),(R Z6730 u64 64),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3259,Z7263,Z3259,Z3259⟩⟩,⟨⟨(R u117 Z1065 117),Z5164,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u100 (R u68 Z1859 68) 100),(R (R Z5850 u48 48) u112 112),(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨(R u100 Z2695 100),(R (R Z6885 u74 74) u77 77),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3500,Z7405,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3575,Z7441,(R u1 Z10 1)⟩,⟨Z1110,Z5197,Z1110,Z1110⟩,⟨(R u117 Z1914 117),Z5914,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2742 117),Z6915,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z322,Z3780,Z7633,Z322⟩,⟨(R u57 Z1248 57),Z5355,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6298,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u121 Z2933 121),(R (R Z7053 u74 74) u77 77),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4225 u48 48) u112 112),(R Z7747 u64 64),(R u78 Z698 78)⟩,⟨Z1473,(R (R Z5499 u91 91) u120 120),Z1473,Z1473⟩,⟨(R u100 Z2276 100),Z6546,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3096,(R Z7185 u77 77),Z3096,Z3096⟩⟩,⟨⟨Z897,(R (R Z5036 u48 48) u112 112),Z897,Z897⟩,⟨(R u32 Z1617 32),Z5745,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6771 u77 77),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,(R Z7297 u77 77),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3619,Z7477,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1128,(R (R Z5228 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1964,Z6042,Z1964,Z1964⟩,⟨(R u53 Z2761 53),(R Z6945 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3828,Z7650,(R u4 Z353 4)⟩,⟨Z1313,Z5389,Z1313,Z1313⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),(R Z7087 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z714,Z4493,(R Z7793 u64 64),Z714⟩,⟨(R u32 Z1511 32),Z5557,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2346 u77 77),Z6602,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3179 u64 64),Z7212,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5069 u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1718,Z5809,Z1718,Z1718⟩,⟨Z2608,Z6824,Z2608,Z2608⟩,⟨Z3413,(R Z7340 u77 77),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z175,Z3684,Z7516,Z175⟩,⟨Z1161,(R Z5288 u120 120),Z1161,Z1161⟩,⟨Z1986,(R Z6118 u74 74),Z1986,Z1986⟩,⟨(R u53 Z2818 53),Z6983,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3866,(R Z7677 u64 64),(R (R Z466 u14 14) u42 42)⟩,⟨Z1358,Z5411,Z1358,Z1358⟩,⟨Z2191,Z6430,Z2191,Z2191⟩,⟨(R u57 Z3002 57),(R (R Z7117 u64 64) u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z748,(R Z4679 u120 120),(R Z7845 u64 64),Z748⟩,⟨(R u32 Z1555 32),(R (R Z5656 u48 48) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2401,Z6680,Z2401,Z2401⟩,⟨(R Z3234 u64 64),Z7239,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u53 Z1030 53),(R Z5111 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1790 u36 36),(R (R Z5838 u48 48) u112 112),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2666,(R Z6862 u64 64),Z2666,Z2666⟩,⟨Z3467,(R Z7383 u77 77),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3732,(R Z7577 u64 64),(R Z254 u14 14)⟩,⟨(R u32 Z1187 32),(R Z5319 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2021,Z6206,Z2021,Z2021⟩,⟨(R Z2883 u64 64),Z7025,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4093 u48 48) u112 112),Z7710,(R u4 Z554 4)⟩,⟨(R u32 Z1405 32),(R Z5463 u91 91),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2235,Z6502,Z2235,Z2235⟩,⟨Z3072,(R Z7161 u74 74),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z819 1),(R Z4957 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1571,(R Z5698 u120 120),Z1571,Z1571⟩,⟨Z2440,(R Z6734 u74 74),Z2440,Z2440⟩,⟨Z3291,Z7272,Z3291,Z3291⟩⟩,⟨⟨Z1076,Z5171,Z1076,Z1076⟩,⟨(R u100 (R u68 Z1864 68) 100),Z5855,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨(R u53 Z2721 53),(R Z6892 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3527,Z7421,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,Z7450,(R u1 Z14 1)⟩,⟨Z1116,Z5203,Z1116,Z1116⟩,⟨Z1928,Z5978,Z1928,Z1928⟩,⟨(R u117 Z2748 117),(R Z6923 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z329 u67 67) u72 72),Z3789,Z7638,(R (R Z329 u67 67) u72 72)⟩,⟨(R u121 Z1279 121),Z5365,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6310,Z2083,Z2083⟩,⟨(R u121 Z2938 121),(R (R (R Z7067 u64 64) u74 74) u77 77),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R (R Z4285 u48 48) u112 112),(R Z7758 u64 64),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1495,(R Z5507 u91 91),Z1495,Z1495⟩,⟨Z2308,Z6561,Z2308,Z2308⟩,⟨Z3100,Z7191,Z3100,Z3100⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5040 u48 48) u112 112),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5789 u48 48) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6782,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,(R Z7304 u77 77),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3637,(R Z7485 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,(R (R Z5251 u48 48) u112 112),Z1134,Z1134⟩,⟨Z1968,Z6062,Z1968,Z1968⟩,⟨(R u117 Z2785 117),Z6965,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3833,(R Z7659 u64 64),(R u1 Z395 1)⟩,⟨Z1325,Z5396,Z1325,Z1325⟩,⟨(R u106 Z2167 106),Z6378,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2974 121),(R Z7105 u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z719,(R Z4539 u120 120),(R Z7817 u64 64),Z719⟩,⟨Z1531,Z5565,Z1531,Z1531⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6622,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3183,Z7224,Z3183,Z3183⟩⟩,⟨⟨(R u4 Z973 4),Z5076,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R (R Z5818 u48 48) u112 112),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨Z2623,Z6833,Z2623,Z2623⟩,⟨Z3420,(R Z7344 u77 77),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3696,(R Z7530 u64 64),(R u1 Z182 1)⟩,⟨Z1169,(R (R (R Z5294 u48 48) u112 112) u120 120),Z1169,Z1169⟩,⟨Z1999,(R Z6130 u74 74),Z1999,Z1999⟩,⟨(R u53 Z2822 53),(R Z6991 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z512,Z3875,(R Z7686 u64 64),Z512⟩,⟨Z1365,Z5417,Z1365,Z1365⟩,⟨Z2198,Z6450,Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z7126 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z752 u77 77),Z4905,(R Z7852 u64 64),(R Z752 u77 77)⟩,⟨(R u32 Z1559 32),(R (R Z5680 u48 48) u112 112),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2415,(R Z6710 u64 64),Z2415,Z2415⟩,⟨Z3243,(R Z7247 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z5131 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1803,(R (R Z5842 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2673,Z6872,Z2673,Z2673⟩,⟨Z3472,(R (R Z7387 u64 64) u77 77),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3738,Z7591,(R u78 Z274 78)⟩,⟨Z1195,(R (R Z5323 u91 91) u120 120),Z1195,Z1195⟩,⟨Z2025,Z6226,Z2025,Z2025⟩,⟨(R u57 Z2916 57),(R Z7035 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4127,Z7720,(R u4 Z561 4)⟩,⟨Z1418,(R Z5478 u91 91),Z1418,Z1418⟩,⟨Z2239,Z6512,Z2239,Z2239⟩,⟨(R Z3077 u64 64),(R (R Z7166 u64 64) u74 74),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4977,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1595,Z5722,Z1595,Z1595⟩,⟨Z2444,(R Z6741 u74 74),Z2444,Z2444⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7278,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z1090,(R (R Z5175 u48 48) u112 112),Z1090,Z1090⟩,⟨(R u53 Z1877 53),Z5860,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2725 53),(R Z6899 u74 74),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3534,Z7426,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7457,(R u1 Z18 1)⟩,⟨Z1120,(R Z5210 u91 91),Z1120,Z1120⟩,⟨Z1942,Z5998,Z1942,Z1942⟩,⟨Z2753,(R (R Z6931 u64 64) u77 77),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z339 4),Z3797,(R Z7642 u64 64),(R u4 Z339 4)⟩,⟨Z1290,Z5371,Z1290,Z1290⟩,⟨(R u57 Z2102 57),Z6328,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R Z7074 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z706,Z4311,(R Z7767 u64 64),Z706⟩,⟨(R Z1499 u77 77),Z5530,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2319,(R Z6568 u64 64),Z2319,Z2319⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7196,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z917,Z5048,Z917,Z917⟩,⟨(R u1 Z1663 1),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6798,Z2581,Z2581⟩,⟨Z3376,(R Z7314 u77 77),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3645,Z7501,(R u4 Z144 4)⟩,⟨Z1139,Z5266,Z1139,Z1139⟩,⟨Z1974,Z6078,Z1974,Z1974⟩,⟨(R u117 Z2789 117),Z6973,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z405 1),Z3854,(R Z7666 u64 64),(R u1 Z405 1)⟩,⟨(R Z1337 u74 74),(R (R Z5400 u48 48) u112 112),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u106 Z2183 106),Z6402,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7109 u74 74),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z728,Z4643,(R Z7829 u64 64),Z728⟩,⟨(R u78 Z1536 78),(R (R Z5569 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6642,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3205,Z7228,Z3205,Z3205⟩⟩,⟨⟨(R u4 Z982 4),(R Z5084 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z5822 u48 48) u112 112),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨Z2648,Z6842,Z2648,Z2648⟩,⟨Z3427,(R (R Z7352 u64 64) u77 77),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3721,Z7555,(R u65 Z207 65)⟩,⟨Z1177,Z5305,Z1177,Z1177⟩,⟨Z2004,(R Z6150 u74 74),Z2004,Z2004⟩,⟨(R u117 Z2846 117),(R Z7000 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z532,Z3879,Z7694,Z532⟩,⟨(R u32 Z1395 32),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2214,Z6462,Z2214,Z2214⟩,⟨(R u121 Z3026 121),(R (R Z7136 u64 64) u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z757 u77 77),Z4919,(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R u32 Z1563 32),(R (R Z5688 u48 48) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2419,Z6719,Z2419,Z2419⟩,⟨Z3247,(R Z7256 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5144 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 (R u68 Z1851 68) 100),(R (R Z5846 u48 48) u112 112),(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨Z2684,(R Z6880 u64 64),Z2684,Z2684⟩,⟨Z3491,(R Z7395 u77 77),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z290,Z3749,(R Z7604 u64 64),Z290⟩,⟨(R u32 Z1202 32),Z5329,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2029,(R Z6253 u77 77),Z2029,Z2029⟩,⟨(R u57 Z2921 57),(R Z7041 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z615,(R (R Z4163 u48 48) u112 112),Z7728,Z615⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R Z5485 u91 91),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨Z2252,Z6528,Z2252,Z2252⟩,⟨Z3086,(R (R Z7172 u64 64) u74 74),Z3086,Z3086⟩⟩,⟨⟨Z864,Z5007,Z864,Z864⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5732 u48 48) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2448 u112 112),(R (R Z6747 u64 64) u74 74),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3319,(R Z7282 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z1099,Z5185,Z1099,Z1099⟩,⟨(R u53 Z1888 53),Z5866,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),Z6905,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3543,Z7430,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,Z7435,(R u1 Z7 1)⟩,⟨Z1105,(R Z5193 u91 91),Z1105,Z1105⟩,⟨(R u117 Z1909 117),Z5872,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),Z6910,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z304,Z3775,Z7625,Z304⟩,⟨Z1235,(R Z5336 u120 120),Z1235,Z1235⟩,⟨Z2046,(R Z6274 u77 77),Z2046,Z2046⟩,⟨(R u57 Z2929 57),(R Z7050 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4179,Z7734,(R u78 Z692 78)⟩,⟨Z1469,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1469,Z1469⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),Z6538,(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨Z3092,(R Z7179 u77 77),Z3092,Z3092⟩⟩,⟨⟨Z887,Z5027,Z887,Z887⟩,⟨(R u32 Z1611 32),(R (R Z5737 u48 48) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2453,Z6762,Z2453,Z2453⟩,⟨Z3339,(R Z7292 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7474,(R u65 Z32 65)⟩,⟨Z1125,(R (R Z5218 u91 91) u120 120),Z1125,Z1125⟩,⟨Z1954,(R Z6028 u64 64),Z1954,Z1954⟩,⟨(R u53 Z2758 53),Z6940,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3823,Z7647,(R u4 Z347 4)⟩,⟨Z1310,(R Z5386 u120 120),Z1310,Z1310⟩,⟨(R u121 Z2121 121),(R Z6346 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7080 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z711,Z4419,Z7783,Z711⟩,⟨Z1505,Z5554,Z1505,Z1505⟩,⟨Z2342,Z6594,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7201 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z942,Z5065,Z942,Z942⟩,⟨(R u65 Z1700 65),Z5804,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,Z6821,Z2599,Z2599⟩,⟨Z3386,(R Z7334 u77 77),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3680,Z7510,(R u4 Z153 4)⟩,⟨Z1155,Z5283,Z1155,Z1155⟩,⟨Z1981,(R (R Z6106 u74 74) u77 77),Z1981,Z1981⟩,⟨(R u53 Z2809 53),Z6979,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3862,Z7674,(R (R Z462 u14 14) u42 42)⟩,⟨Z1346,Z5406,Z1346,Z1346⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6418,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨Z2999,(R Z7114 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z739,(R (R Z4667 u48 48) u112 112),(R Z7839 u64 64),Z739⟩,⟨(R Z1548 u96 96),(R Z5583 u120 120),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6669 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3211,Z7235,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z990 4),Z5103,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1787 u36 36),(R Z5834 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2661,Z6850,Z2661,Z2661⟩,⟨Z3445,(R Z7368 u77 77),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z228,Z3727,Z7567,Z228⟩,⟨Z1182,(R Z5315 u91 91),Z1182,Z1182⟩,⟨Z2014,Z6193,Z2014,Z2014⟩,⟨Z2878,(R Z7015 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z3884,Z7703,(R (R Z545 u67 67) u91 91)⟩,⟨(R u32 Z1401 32),(R Z5456 u91 91),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2225,Z6493,Z2225,Z2225⟩,⟨(R u121 Z3039 121),(R Z7155 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R Z4945 u48 48) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z809 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1568,Z5693,Z1568,Z1568⟩,⟨(R Z2426 u48 48),(R Z6731 u74 74),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3260,(R Z7264 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z5165 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R (R Z5851 u48 48) u112 112),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨(R u100 Z2700 100),(R Z6886 u74 74),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3501,Z7409,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3577,Z7442,(R u1 Z11 1)⟩,⟨Z1113,Z5199,Z1113,Z1113⟩,⟨(R u117 Z1917 117),Z5954,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),(R Z6916 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z323,Z3784,Z7634,Z323⟩,⟨(R u121 Z1268 121),(R (R Z5356 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2056 u36 36) u48 48),Z6302,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u121 Z2934 121),(R (R Z7056 u74 74) u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R (R Z4227 u48 48) u112 112),(R Z7753 u64 64),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨Z1474,(R Z5501 u91 91),Z1474,Z1474⟩,⟨(R u106 (R u100 Z2282 100) 106),Z6549,(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3097,(R Z7186 u77 77),Z3097,Z3097⟩⟩,⟨⟨Z899,(R (R Z5037 u48 48) u112 112),Z899,Z899⟩,⟨(R u32 Z1618 32),(R Z5748 u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6773 u77 77),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,(R Z7298 u77 77),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,(R Z7478 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1129,Z5229,Z1129,Z1129⟩,⟨Z1965,Z6050,Z1965,Z1965⟩,⟨(R u53 Z2762 53),Z6947,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,Z3829,(R Z7651 u64 64),Z387⟩,⟨Z1315,(R (R Z5390 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u121 Z2128 121),Z6361,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2953 57),(R Z7089 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z716,(R Z4499 u120 120),(R Z7795 u64 64),Z716⟩,⟨(R u32 Z1513 32),(R (R Z5559 u48 48) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2347 u77 77),Z6606,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z3180 u64 64),Z7213,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z5071,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5813 u120 120),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2610,Z6826,Z2610,Z2610⟩,⟨Z3415,(R Z7341 u77 77),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3686,Z7520,(R u1 Z176 1)⟩,⟨Z1163,Z5290,Z1163,Z1163⟩,⟨Z1992,(R Z6122 u74 74),Z1992,Z1992⟩,⟨(R u53 Z2819 53),Z6986,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z493,Z3868,Z7679,Z493⟩,⟨Z1362,(R Z5414 u120 120),Z1362,Z1362⟩,⟨Z2193,Z6438,Z2193,Z2193⟩,⟨(R u57 Z3003 57),(R Z7119 u74 74),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z749,(R Z4695 u120 120),(R Z7848 u64 64),Z749⟩,⟨(R u32 Z1556 32),(R Z5659 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2412,Z6682,Z2412,Z2412⟩,⟨(R Z3235 u64 64),Z7242,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u53 Z1032 53),Z5113,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u100 Z1794 100),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2667,Z6869,Z2667,Z2667⟩,⟨Z3469,(R Z7384 u77 77),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3733,Z7582,(R u78 Z262 78)⟩,⟨(R u32 Z1190 32),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2022,Z6214,Z2022,Z2022⟩,⟨(R Z2884 u64 64),(R Z7026 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4095 u48 48) u112 112),(R Z7711 u64 64),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),(R Z5473 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2236,Z6506,Z2236,Z2236⟩,⟨(R Z3073 u64 64),(R (R Z7162 u64 64) u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1572,Z5699,Z1572,Z1572⟩,⟨Z2441,(R Z6736 u74 74),Z2441,Z2441⟩,⟨(R (R Z3311 u112 112) u120 120),Z7275,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z1079,(R (R Z5172 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u100 Z1865 100),Z5856,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u53 Z2722 53),(R Z6893 u74 74),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3528,Z7423,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7451,(R u1 Z15 1)⟩,⟨Z1117,(R Z5204 u120 120),Z1117,Z1117⟩,⟨Z1935,Z5981,Z1935,Z1935⟩,⟨(R u117 Z2750 117),(R Z6926 u77 77),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z330 u67 67) u72 72),Z3791,Z7639,(R (R Z330 u67 67) u72 72)⟩,⟨(R u121 Z1280 121),(R (R Z5366 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6318,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),(R Z7068 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 (R (R Z703 u74 74) u77 77) 78),(R (R Z4287 u48 48) u112 112),Z7761,(R u78 (R (R Z703 u74 74) u77 77) 78)⟩,⟨(R Z1496 u77 77),(R Z5508 u91 91),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2310,Z6562,Z2310,Z2310⟩,⟨Z3101,Z7192,Z3101,Z3101⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5041 u48 48) u112 112),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨(R (R u32 Z1629 32) u64 64),Z5794,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6787,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3372,(R Z7305 u77 77),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3641,Z7486,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,(R (R Z5261 u48 48) u112 112),Z1135,Z1135⟩,⟨Z1971,Z6066,Z1971,Z1971⟩,⟨(R u117 Z2786 117),(R Z6970 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3835,Z7661,(R u1 Z396 1)⟩,⟨Z1329,(R (R Z5397 u48 48) u112 112),Z1329,Z1329⟩,⟨(R u106 Z2173 106),Z6382,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7106 u64 64) u74 74),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z720,Z4613,Z7818,Z720⟩,⟨(R u78 Z1532 78),(R (R Z5566 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z6626 u64 64),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3195,Z7225,Z3195,Z3195⟩⟩,⟨⟨(R u4 Z976 4),Z5077,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u100 Z1741 100),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2634,Z6837,Z2634,Z2634⟩,⟨Z3422,(R Z7347 u77 77),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3716,Z7533,(R u1 Z186 1)⟩,⟨Z1172,(R (R Z5295 u48 48) u112 112),Z1172,Z1172⟩,⟨Z2000,(R Z6138 u74 74),Z2000,Z2000⟩,⟨(R u117 Z2843 117),Z6995,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z514,Z3876,(R Z7687 u64 64),Z514⟩,⟨Z1366,(R Z5419 u91 91),Z1366,Z1366⟩,⟨Z2207,Z6453,Z2207,Z2207⟩,⟨(R u57 Z3013 57),(R (R Z7127 u64 64) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z753 u77 77),Z4907,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u32 Z1560 32),(R Z5683 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2416,(R Z6712 u64 64),Z2416,Z2416⟩,⟨Z3244,Z7251,Z3244,Z3244⟩⟩,⟨⟨(R u53 Z1043 53),(R Z5134 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1808,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1808,Z1808⟩,⟨Z2675,(R Z6873 u64 64),Z2675,Z2675⟩,⟨Z3475,(R Z7390 u77 77),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3739,(R Z7596 u64 64),(R (R Z277 u66 66) u72 72)⟩,⟨(R u32 Z1196 32),(R Z5324 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2026,(R Z6234 u77 77),Z2026,Z2026⟩,⟨(R u57 Z2917 57),(R Z7036 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4133,Z7721,(R u4 Z563 4)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R Z5479 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96)⟩,⟨Z2240,Z6514,Z2240,Z2240⟩,⟨Z3083,(R Z7168 u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4995 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1599,Z5723,Z1599,Z1599⟩,⟨Z2445,(R Z6742 u74 74),Z2445,Z2445⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7279,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z1093,(R (R Z5176 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u53 Z1879 53),Z5862,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),(R (R Z6900 u64 64) u74 74),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3536,Z7427,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,Z7459,(R u65 Z28 65)⟩,⟨Z1121,(R Z5213 u91 91),Z1121,Z1121⟩,⟨Z1945,Z6002,Z1945,Z1945⟩,⟨(R u53 Z2754 53),Z6934,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3800,Z7643,(R u4 Z340 4)⟩,⟨Z1299,Z5382,Z1299,Z1299⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6330,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),(R Z7076 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,(R (R Z4355 u91 91) u120 120),(R Z7768 u64 64),Z707⟩,⟨Z1500,Z5534,Z1500,Z1500⟩,⟨Z2320,Z6570,Z2320,Z2320⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7197,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z922,(R Z5052 u120 120),Z922,Z922⟩,⟨(R u1 Z1668 1),(R (R Z5799 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2582,Z6803,Z2582,Z2582⟩,⟨Z3380,(R Z7318 u77 77),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3647,Z7502,(R u4 Z145 4)⟩,⟨Z1146,Z5267,Z1146,Z1146⟩,⟨Z1975,Z6090,Z1975,Z1975⟩,⟨(R Z2805 u120 120),Z6974,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3858,Z7667,(R u65 Z427 65)⟩,⟨(R Z1338 u74 74),(R (R Z5401 u48 48) u112 112),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6406,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u121 Z2979 121),(R Z7110 u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z730,(R (R Z4649 u48 48) u112 112),(R Z7831 u64 64),Z730⟩,⟨(R u78 Z1543 78),(R (R Z5570 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2382,Z6646,Z2382,Z2382⟩,⟨Z3206,Z7229,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z984 4),Z5086,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 (R u100 Z1752 100) 106),Z5827,(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2649,Z6845,Z2649,Z2649⟩,⟨Z3428,(R Z7356 u77 77),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3722,(R Z7556 u64 64),(R u65 Z208 65)⟩,⟨Z1178,(R Z5308 u120 120),Z1178,Z1178⟩,⟨Z2007,(R Z6158 u74 74),Z2007,Z2007⟩,⟨(R u117 Z2847 117),Z7003,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z3880,Z7695,(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1396,(R (R Z5427 u91 91) u120 120),Z1396,Z1396⟩,⟨Z2215,Z6469,Z2215,Z2215⟩,⟨(R u121 Z3027 121),(R Z7143 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z758,Z4928,Z758,Z758⟩,⟨Z1564,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1564,Z1564⟩,⟨Z2420,Z6721,Z2420,Z2420⟩,⟨Z3256,Z7259,Z3256,Z3256⟩⟩,⟨⟨(R u117 Z1059 117),Z5146,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R Z2689 u36 36),(R Z6882 u64 64),(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3493,(R (R Z7396 u64 64) u77 77),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z296,Z3753,Z7616,Z296⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),Z5331,(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨Z2030,(R Z6254 u77 77),Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R Z7042 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z618,Z4165,(R Z7729 u64 64),Z618⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5486 u91 91),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R Z6529 u64 64),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨Z3087,(R Z7173 u77 77),Z3087,Z3087⟩⟩,⟨⟨Z873,Z5009,Z873,Z873⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5733 u48 48) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2449 u112 112),Z6752,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3321,Z7285,Z3321,Z3321⟩⟩,⟨⟨Z1100,Z5186,Z1100,Z1100⟩,⟨(R u117 Z1900 117),Z5868,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),Z6906,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3563,Z7431,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z7438,(R u1 Z8 1)⟩,⟨Z1107,Z5194,Z1107,Z1107⟩,⟨(R u117 Z1911 117),Z5895,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2740 117),Z6911,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z306,Z3776,(R Z7629 u64 64),Z306⟩,⟨(R u57 Z1239 57),Z5338,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z6286 u77 77),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u121 Z2930 121),(R Z7051 u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4185,Z7735,(R u78 Z693 78)⟩,⟨Z1470,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1470,Z1470⟩,⟨(R u106 (R u100 Z2270 100) 106),Z6541,(R u106 (R u100 Z2270 100) 106),(R u106 (R u100 Z2270 100) 106)⟩,⟨Z3094,(R Z7182 u77 77),Z3094,Z3094⟩⟩,⟨⟨Z888,(R (R Z5029 u48 48) u112 112),Z888,Z888⟩,⟨(R u32 Z1612 32),Z5738,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6763 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,(R Z7295 u77 77),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,Z7475,(R u65 Z33 65)⟩,⟨Z1126,(R Z5220 u91 91),Z1126,Z1126⟩,⟨Z1962,(R Z6030 u74 74),Z1962,Z1962⟩,⟨(R u53 Z2759 53),Z6943,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3826,Z7648,(R u4 Z351 4)⟩,⟨Z1311,Z5387,Z1311,Z1311⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R (R Z7081 u64 64) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z712,(R (R Z4485 u48 48) u112 112),Z7785,Z712⟩,⟨Z1507,(R Z5555 u120 120),Z1507,Z1507⟩,⟨(R Z2344 u77 77),Z6596,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7203,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z956,(R (R Z5066 u48 48) u112 112),Z956,Z956⟩,⟨Z1706,Z5806,Z1706,Z1706⟩,⟨Z2601,Z6822,Z2601,Z2601⟩,⟨Z3390,(R Z7337 u77 77),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3682,(R Z7511 u64 64),(R u4 Z155 4)⟩,⟨Z1158,(R (R Z5285 u48 48) u112 112),Z1158,Z1158⟩,⟨Z1982,(R Z6110 u74 74),Z1982,Z1982⟩,⟨(R u53 Z2810 53),Z6980,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3863,Z7675,(R Z464 u42 42)⟩,⟨Z1347,Z5407,Z1347,Z1347⟩,⟨Z2189,Z6422,Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R Z7115 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z740,(R (R Z4669 u48 48) u112 112),(R Z7841 u64 64),Z740⟩,⟨Z1553,Z5585,Z1553,Z1553⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6670 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3232 u64 64),(R Z7237 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1023,Z5104,Z1023,Z1023⟩,⟨(R Z1788 u36 36),Z5835,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2663,Z6854,Z2663,Z2663⟩,⟨Z3446,(R (R Z7369 u64 64) u77 77),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3729,Z7568,(R Z249 u14 14)⟩,⟨(R u32 Z1184 32),(R Z5316 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2016,Z6194,Z2016,Z2016⟩,⟨(R Z2880 u64 64),Z7016,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z3885,(R Z7704 u64 64),(R u4 Z548 4)⟩,⟨Z1403,(R (R (R Z5457 u48 48) u91 91) u112 112),Z1403,Z1403⟩,⟨Z2230,Z6494,Z2230,Z2230⟩,⟨Z3052,(R (R Z7157 u64 64) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z811,Z4951,Z811,Z811⟩,⟨Z1569,Z5696,Z1569,Z1569⟩,⟨Z2438,(R (R Z6732 u74 74) u77 77),Z2438,Z2438⟩,⟨Z3261,Z7266,Z3261,Z3261⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5168 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u100 (R u68 Z1862 68) 100),(R (R Z5852 u48 48) u112 112),(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨(R u100 Z2706 100),(R Z6889 u74 74),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3505,(R Z7410 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z7443 u64 64),(R u1 Z12 1)⟩,⟨Z1114,Z5200,Z1114,Z1114⟩,⟨Z1919,(R Z5958 u74 74),Z1919,Z1919⟩,⟨(R u117 Z2745 117),(R Z6917 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z327,Z3786,Z7636,Z327⟩,⟨(R u121 Z1270 121),(R Z5359 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2057 100),Z6306,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2936 121),(R (R Z7062 u74 74) u77 77),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),Z4265,Z7754,(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,⟨Z1475,(R (R Z5505 u91 91) u120 120),Z1475,Z1475⟩,⟨Z2295,Z6550,Z2295,Z2295⟩,⟨Z3098,(R (R Z7187 u64 64) u77 77),Z3098,Z3098⟩⟩,⟨⟨Z908,(R (R (R Z5038 u48 48) u112 112) u120 120),Z908,Z908⟩,⟨(R u32 Z1620 32),Z5750,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6778 u64 64) u77 77),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,(R Z7301 u77 77),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3633,Z7481,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1130,(R Z5231 u120 120),Z1130,Z1130⟩,⟨Z1966,Z6058,Z1966,Z1966⟩,⟨(R u53 Z2763 53),(R Z6958 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,Z7654,(R u1 Z389 1)⟩,⟨Z1316,Z5391,Z1316,Z1316⟩,⟨(R u106 Z2163 106),Z6362,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2955 57),(R Z7093 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z717,(R (R Z4525 u48 48) u112 112),(R Z7796 u64 64),Z717⟩,⟨(R u32 Z1515 32),(R Z5562 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2348,Z6610,Z2348,Z2348⟩,⟨(R Z3181 u64 64),(R Z7214 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z5072,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5816,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2611,Z6827,Z2611,Z2611⟩,⟨Z3417,(R (R Z7342 u64 64) u77 77),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3691,Z7525,(R u1 Z180 1)⟩,⟨Z1165,(R (R Z5292 u48 48) u112 112),Z1165,Z1165⟩,⟨Z1995,(R Z6126 u74 74),Z1995,Z1995⟩,⟨(R u53 Z2820 53),Z6989,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z499,Z3873,(R Z7681 u64 64),Z499⟩,⟨Z1363,Z5415,Z1363,Z1363⟩,⟨Z2194,Z6442,Z2194,Z2194⟩,⟨(R u57 Z3010 57),(R Z7122 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z750,(R Z4719 u120 120),(R Z7850 u64 64),Z750⟩,⟨(R u32 Z1557 32),(R (R Z5673 u48 48) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2413,(R Z6686 u64 64),Z2413,Z2413⟩,⟨Z3237,Z7245,Z3237,Z3237⟩⟩,⟨⟨(R u53 Z1033 53),Z5114,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u100 Z1799 100),(R (R Z5840 u48 48) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2668,Z6870,Z2668,Z2668⟩,⟨Z3470,(R Z7385 u77 77),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3735,Z7586,(R u78 Z263 78)⟩,⟨(R u32 Z1191 32),(R Z5321 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2023,Z6222,Z2023,Z2023⟩,⟨(R Z2885 u64 64),(R Z7030 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4123,(R Z7717 u64 64),(R u4 Z557 4)⟩,⟨(R u32 Z1407 32),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2237,Z6509,Z2237,Z2237⟩,⟨(R Z3074 u64 64),(R Z7164 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4972 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1593,(R Z5704 u120 120),Z1593,Z1593⟩,⟨Z2442,(R Z6738 u74 74),Z2442,Z2442⟩,⟨(R (R Z3312 u96 96) u120 120),Z7276,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z1087,(R (R Z5173 u48 48) u112 112),Z1087,Z1087⟩,⟨Z1871,(R Z5858 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2723 53),(R Z6895 u74 74),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3530,Z7424,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R Z7452 u64 64),(R u1 Z16 1)⟩,⟨Z1118,Z5206,Z1118,Z1118⟩,⟨Z1937,Z5982,Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R Z6927 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z332 u67 67) u72 72),Z3792,Z7640,(R (R Z332 u67 67) u72 72)⟩,⟨(R Z1282 u91 91),Z5368,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2099 57),Z6322,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),(R Z7070 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4291,(R Z7762 u64 64),(R u78 (R Z704 u74 74) 78)⟩,⟨(R Z1497 u77 77),(R (R Z5525 u48 48) u112 112),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2316,(R Z6565 u64 64),Z2316,Z2316⟩,⟨Z3102,Z7193,Z3102,Z3102⟩⟩,⟨⟨(R Z915 u66 66),Z5042,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5796 u48 48) u112 112),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2560,Z6791,Z2560,Z2560⟩,⟨Z3373,(R (R Z7306 u64 64) u77 77),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3642,(R Z7487 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1136,Z5263,Z1136,Z1136⟩,⟨Z1972,Z6070,Z1972,Z1972⟩,⟨(R u117 Z2787 117),Z6971,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3837,Z7664,(R u1 Z398 1)⟩,⟨(R Z1335 u74 74),(R (R Z5398 u48 48) u112 112),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u106 Z2174 106),Z6394,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2976 121),(R Z7107 u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z722,Z4617,Z7820,Z722⟩,⟨Z1533,(R (R Z5567 u48 48) u112 112),Z1533,Z1533⟩,⟨(R u106 Z2379 106),Z6630,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3199,(R Z7226 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z978 4),Z5080,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1743 106),(R (R Z5820 u48 48) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,(R Z6838 u64 64),Z2635,Z2635⟩,⟨Z3424,(R Z7350 u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3718,(R Z7545 u64 64),(R u1 Z192 1)⟩,⟨Z1174,(R (R Z5296 u48 48) u112 112),Z1174,Z1174⟩,⟨Z2001,(R Z6142 u74 74),Z2001,Z2001⟩,⟨(R u117 Z2844 117),Z6998,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z515,Z3877,Z7688,Z515⟩,⟨Z1367,(R Z5422 u91 91),Z1367,Z1367⟩,⟨Z2210,Z6454,Z2210,Z2210⟩,⟨(R u57 Z3014 57),(R Z7131 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z4914 u48 48) u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u32 Z1561 32),Z5685,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2417,(R Z6715 u77 77),Z2417,Z2417⟩,⟨Z3245,Z7254,Z3245,Z3245⟩⟩,⟨⟨(R u117 Z1053 117),Z5137,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1817 u67 67),(R (R Z5844 u48 48) u112 112),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2677,Z6876,Z2677,Z2677⟩,⟨Z3488,(R Z7392 u77 77),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z281,Z3741,Z7599,Z281⟩,⟨(R u32 Z1197 32),(R Z5325 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2027,(R Z6242 u77 77),Z2027,Z2027⟩,⟨(R u57 Z2918 57),(R Z7038 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4135,(R Z7722 u64 64),(R u4 Z564 4)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z5481 u48 48) u91 91) u112 112),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2241,Z6522,Z2241,Z2241⟩,⟨Z3084,(R (R Z7169 u64 64) u74 74),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z851 65),Z5000,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5725 u48 48) u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2446,(R Z6743 u74 74),Z2446,Z2446⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z7280,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z1097,(R (R Z5177 u48 48) u112 112),Z1097,Z1097⟩,⟨(R u53 Z1881 53),(R Z5864 u120 120),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2728 53),(R Z6901 u77 77),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3538,Z7428,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7460 u64 64),(R u65 Z29 65)⟩,⟨Z1122,(R Z5214 u91 91),Z1122,Z1122⟩,⟨Z1947,Z6006,Z1947,Z1947⟩,⟨(R u53 Z2755 53),Z6935,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3801,Z7644,(R u4 Z341 4)⟩,⟨Z1300,(R (R Z5383 u48 48) u112 112),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6334,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2944 121),(R Z7077 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z708,(R (R Z4393 u48 48) u112 112),Z7780,Z708⟩,⟨(R u32 Z1501 32),(R (R Z5535 u48 48) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2321,Z6577,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7198,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z935,Z5056,Z935,Z935⟩,⟨(R u65 Z1689 65),(R (R Z5800 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2583,Z6804,Z2583,Z2583⟩,⟨Z3382,(R (R Z7319 u64 64) u77 77),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3651,Z7503,(R u4 Z146 4)⟩,⟨Z1151,Z5277,Z1151,Z1151⟩,⟨Z1976,(R Z6098 u64 64),Z1976,Z1976⟩,⟨Z2806,Z6975,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z428 65),Z3859,Z7671,(R u65 Z428 65)⟩,⟨(R Z1339 u74 74),(R (R Z5402 u48 48) u112 112),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6409,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7111 u74 74),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z736,(R (R Z4653 u48 48) u112 112),(R Z7832 u64 64),Z736⟩,⟨Z1544,(R (R Z5571 u48 48) u112 112),Z1544,Z1544⟩,⟨(R u78 Z2383 78),Z6654,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3207,Z7230,Z3207,Z3207⟩⟩,⟨⟨(R u4 Z986 4),Z5087,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z1755 106),Z5830,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2658,Z6846,Z2658,Z2658⟩,⟨Z3430,(R Z7359 u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3724,Z7559,(R u65 Z213 65)⟩,⟨Z1179,(R Z5309 u120 120),Z1179,Z1179⟩,⟨Z2010,(R Z6160 u74 74),Z2010,Z2010⟩,⟨(R u117 Z2848 117),Z7007,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z3881,(R Z7696 u64 64),(R (R Z541 u67 67) u76 76)⟩,⟨Z1398,(R Z5429 u91 91),Z1398,Z1398⟩,⟨Z2219,Z6470,Z2219,Z2219⟩,⟨(R u121 Z3028 121),(R (R Z7144 u64 64) u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u32 Z764 32),(R (R Z4930 u48 48) u112 112),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1565,(R (R Z5690 u48 48) u112 112),Z1565,Z1565⟩,⟨Z2421,Z6722,Z2421,Z2421⟩,⟨Z3257,Z7261,Z3257,Z3257⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5158 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R (R (R Z5848 u48 48) u112 112) u120 120),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨(R Z2690 u36 36),(R Z6883 u64 64),(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3495,(R (R Z7397 u64 64) u77 77),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z301,Z3754,(R Z7617 u64 64),Z301⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z5332,(R (R (R Z1232 u72 72) u96 96) u120 120),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨Z2033,(R Z6262 u77 77),Z2033,Z2033⟩,⟨(R u57 Z2926 57),(R Z7046 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,Z4167,Z7730,Z619⟩,⟨Z1447,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1447,Z1447⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z6533,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨Z3088,(R Z7176 u77 77),Z3088,Z3088⟩⟩,⟨⟨Z875,Z5010,Z875,Z875⟩,⟨(R u32 Z1607 32),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2450 u112 112),Z6758,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3323,Z7287,Z3323,Z3323⟩⟩,⟨⟨Z1101,(R Z5188 u120 120),Z1101,Z1101⟩,⟨(R u117 Z1903 117),(R Z5869 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z6907,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3564,Z7432,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35278 ok35278)
