import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s41619 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139104127525053) (lf 7305757417884556427296) (lf 90117)) (node (lf 88253503491431971867082756) (lf 136347495333895) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 15033172022) (lf 13758931139) (lf 13758931139)) (node (lf 17248821469) (lf 6125039685380314759180) (lf 17248821469) (lf 17248821469))) (node (node (lf 1646737) (lf 3326229) (lf 990906278371524646) (lf 1646737)) (node (lf 26941055131661) (lf 1144050653720461432) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531337228) (lf 9371927876426256826426) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16712081641) (lf 1153009475066789902) (lf 16712081641) (lf 16712081641))) (node (node (lf 7674638256168252850316) (lf 3309887) (lf 990906279982137406) (lf 7674638256168252850316)) (node (lf 1450033) (lf 113261241024556) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 963883575726997582) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718383) (lf 6789149498030877360148) (lf 17114718383) (lf 17114718383))) (node (node (lf 50029725442059) (lf 3359083) (lf 50029725442059) (lf 50029725442059)) (node (lf 16644513960) (lf 9298140893534214635566) (lf 16644513960) (lf 16644513960)) (node (lf 103972048106303450790821912) (lf 140754334122032) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121147479) (lf 1153025968278323222) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1204359) (lf 17249067199) (lf 7969930276531855818784) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 918836583665713157) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486430125394151096454) (lf 131948912214070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345441441) (lf 7010510422517748121612) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476885643) (lf 3244321) (lf 990896383437815856) (lf 11476885643)) (node (lf 103915460059301) (lf 139646432886812) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 13825114190) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811051) (lf 7010609502809062080526) (lf 811051) (lf 811051))) (node (node (lf 1220629) (lf 3391821) (lf 1153040265822011472) (lf 1220629)) (node (lf 132503030833297) (lf 9298167914032467279916) (lf 132503030833297) (lf 132503030833297)) (node (lf 981902380672499858) (lf 1144034160575987796) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303419347177) (lf 7010609506107596963860) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 33537051025421) (lf 3375481) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399583387) (lf 1080966172666970164) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558312547386998810) (lf 138003474776124) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 66528440164409) (lf 6936768489915630878746) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1613957) (lf 1157564759124345056) (lf 1153022670682914852) (lf 1613957)) (node (lf 3825606697) (lf 14630821978) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 1144050653250650166) (lf 14027399367) (lf 14027399367)) (node (lf 134156257886372) (lf 8560136003903971360780) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 918828891648401540) (lf 3457325) (lf 990895284463042616) (lf 918828891648401540)) (node (lf 8707709974640019669132) (lf 1144026463994478620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 17046683732) (lf 16040730831) (lf 16040730831)) (node (lf 7584194605) (lf 140752253468686) (lf 7584194605) (lf 7584194605))) (node (node (lf 84023517546404981246148614) (lf 3490133) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 113261375242286) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788998) (lf 9372081014206750490710) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 958547) (lf 1153040261795479572) (lf 958547) (lf 958547))) (node (node (lf 12819112079) (lf 3383707) (lf 12819112079) (lf 12819112079)) (node (lf 68723570745373) (lf 1117004865827602484) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553499295962) (lf 5903597691702104670220) (lf 138553499295962) (lf 138553499295962)) (node (lf 136905641238713) (lf 1153035864151556122) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 335889) (lf 3178765) (lf 1153018272770555942) (lf 335889)) (node (lf 3154468899) (lf 16912449543) (lf 3154468899) (lf 3154468899)) (node (lf 13758980291) (lf 9371864826031473524794) (lf 13758980291) (lf 13758980291)) (node (lf 1108013067185733798) (lf 6493920524759159963662) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 2214731789) (lf 3522869) (lf 7969849227131725791292) (lf 2214731789)) (node (lf 97318524510351) (lf 11543150636) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434513) (lf 136354475212896) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523751535) (lf 6051252713483388846100) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972959257) (lf 3490139) (lf 5972959257) (lf 5972959257)) (node (lf 34638307680279) (lf 7896134300734210031662) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430036119) (lf 936830092997951508) (lf 14430036119) (lf 14430036119)) (node (lf 2056371) (lf 990883187553255446) (lf 2056371) (lf 2056371))) (node (node (lf 1297054836503805968) (lf 112159112134684) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 17114325167) (lf 1080987063388209204) (lf 17114325167) (lf 17114325167)) (node (lf 1794255) (lf 7305577262904345001996) (lf 1794255) (lf 1794255)) (node (lf 2072827) (lf 1153012774809681952) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 548871) (lf 9445872513899808129212) (lf 8560136014899087638560) (lf 548871)) (node (lf 11342749859) (lf 112159112134710) (lf 11342749859) (lf 11342749859)) (node (lf 47834058006599) (lf 16912449590) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101272225) (lf 7010483400919983849484) (lf 15101272225) (lf 15101272225))) (node (node (lf 7379454317793767374980) (lf 3277079) (lf 7010591507102250238000) (lf 7379454317793767374980)) (node (lf 33538393350157) (lf 426012) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 9372026955618059157562) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 7674593210272011567118) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1812127763) (lf 3195205) (lf 1153040264614051902) (lf 1812127763)) (node (lf 62125695672361) (lf 123156845821996) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855446076609906966672) (lf 8855401038958056620110) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129722695761) (lf 6789194534027151147028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10404368996933625331722) (lf 3285391) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 136351858360472) (lf 9371954891426951331886) (lf 136351858360472) (lf 136351858360472)) (node (lf 123709622509721) (lf 972878681226281016) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800631) (lf 140752253534230) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597579) (lf 141304359002361) (lf 1044956070567280672) (lf 1597579)) (node (lf 8486285992611741450374) (lf 13825064965) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 1117010363385823286) (lf 1646665) (lf 1646665)) (node (lf 811075) (lf 7305703363693911605260) (lf 811075) (lf 811075))) (node (node (lf 24740957921293) (lf 3195173) (lf 7674737344151785357360) (lf 24740957921293)) (node (lf 97318390243469) (lf 13825064988) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 126457662455886) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 8560136005003482988558) (lf 2056429) (lf 2056429))) (node (node (lf 83417800140907063963435012) (lf 3359055) (lf 1044956074325377112) (lf 83417800140907063963435012)) (node (lf 1080961229026295952) (lf 11677384750) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 64327403610133) (lf 1144040757645852756) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419314385) (lf 990895282047123476) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 33537050976269) (lf 3506553) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224218816401005428890) (lf 688180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853195) (lf 140750105829436) (lf 14832853195) (lf 14832853195)) (node (lf 13872496543863466033208) (lf 6936804518712649908250) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 581639) (lf 3195139) (lf 990895283120865316) (lf 581639)) (node (lf 11879653543) (lf 15033475168) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 12482936890) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563847118798886) (lf 7674728317161321299980) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961593089371192508422) (lf 3457327) (lf 990896383974686776) (lf 9961593089371192508422)) (node (lf 26941189349391) (lf 117653516222492) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197967) (lf 131955757547606) (lf 13893197967) (lf 13893197967)) (node (lf 1974509) (lf 6936651393026784149524) (lf 1974509) (lf 1974509))) (node (node (lf 14429659287) (lf 3424599) (lf 14429659287) (lf 14429659287)) (node (lf 64325255864357) (lf 123156980039726) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384979) (lf 9372063002007264231514) (lf 14564384979) (lf 14564384979)) (node (lf 974899) (lf 990876590483390486) (lf 974899) (lf 974899))) (node (node (lf 1269911) (lf 3506559) (lf 1269911) (lf 1269911)) (node (lf 138551150198956) (lf 1144027563506122804) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101288663) (lf 7010402336126691033100) (lf 15101288663) (lf 15101288663)) (node (lf 141303956054201) (lf 140752253567002) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 598057) (lf 3326221) (lf 7674674288259443916838) (lf 598057)) (node (lf 3959775243) (lf 17046757502) (lf 3959775243) (lf 3959775243)) (node (lf 14698537163) (lf 8855364999165921312826) (lf 14698537163) (lf 14698537163)) (node (lf 62129454243881) (lf 1153002877996924942) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5436088337) (lf 3473719) (lf 8560172059089269456956) (lf 5436088337)) (node (lf 131403519221903) (lf 1080958476085526572) (lf 131403519221903) (lf 131403519221903)) (node (lf 101553310987325458780586000) (lf 138553901154406) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927759) (lf 7010483405318030360596) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393367) (lf 3408225) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 8855364992568851546158) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 972865487086747680) (lf 1777753) (lf 1777753)) (node (lf 8389599349) (lf 1153018271696814102) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625756950164750401552) (lf 11677319173) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13356277955) (lf 1144050653250650164) (lf 13356277955) (lf 13356277955)) (node (lf 2089175) (lf 8559955859918876213260) (lf 2089175) (lf 2089175)) (node (lf 2072701) (lf 7231916398394055458848) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286739) (lf 14093884496544902529086) (lf 7305793446681575456800) (lf 286739)) (node (lf 1368103) (lf 123154362794038) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1144026463994478646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890961617) (lf 8560009903114404757516) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5033271307) (lf 3195163) (lf 7010609521500759752752) (lf 5033271307)) (node (lf 90673421238059478307651620) (lf 138546787024924) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960662733) (lf 117661435084876) (lf 130306960662733) (lf 130306960662733)) (node (lf 893027) (lf 7674638246268285353998) (lf 893027) (lf 893027))) (node (node (lf 12013707411) (lf 3342661) (lf 8560226106682844512324) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 138550008840236) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839167571) (lf 8486511193479468286030) (lf 5839167571) (lf 5839167571)) (node (lf 111225344864161882050265136) (lf 990888684977258516) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14698111115) (lf 3482023) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 9372062977818008420398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 140749837197368) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114800375) (lf 7010483408616565243930) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 7158066364012550996100) (lf 141304358969569) (lf 6789194542823244169252) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1089620) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1035951066443415606) (lf 7047028807) (lf 7047028807)) (node (lf 16443580613) (lf 1153018271025725452) (lf 16443580613) (lf 16443580613))) (node (node (lf 81000834017446539126980612) (lf 3326245) (lf 1153035865627951152) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 15033171996) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920481182758551566) (lf 139651802185806) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958091) (lf 1153025967741452302) (lf 1958091) (lf 1958091))) (node (node (lf 83572884127876) (lf 3244369) (lf 83572884127876) (lf 83572884127876)) (node (lf 3959857203) (lf 1116988373153005614) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 8855419057754612645974) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445818464107210014928) (lf 990896381558767636) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10478020867438799912972) (lf 3375485) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 33539064504349) (lf 15435874356) (lf 33539064504349) (lf 33539064504349)) (node (lf 14698504347) (lf 120960238510160) (lf 14698504347) (lf 14698504347)) (node (lf 141303956299961) (lf 7674692296060883664922) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1630343) (lf 3547567) (lf 1153035864822644772) (lf 1630343)) (node (lf 12416524453) (lf 15436144742) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 126456320278586) (lf 15638143177) (lf 15638143177)) (node (lf 135805324288199) (lf 990906276626694156) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11745222795) (lf 3244337) (lf 1153035866164822072) (lf 11745222795)) (node (lf 25841409253391) (lf 1117010363385823260) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040714383) (lf 123159932829786) (lf 16040714383) (lf 16040714383)) (node (lf 2072813) (lf 5903651739295679725588) (lf 2072813) (lf 2072813))) (node (node (lf 1677910037) (lf 3227993) (lf 1677910037) (lf 1677910037)) (node (lf 93091568007182266614972436) (lf 138550143057966) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14564384919) (lf 9372081019704308629600) (lf 14564384919) (lf 14564384919)) (node (lf 111830139851395718072385586) (lf 6936696430122569564182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12819030159) (lf 3489890309) (lf 12819030159) (lf 12819030159)) (node (lf 34638576148527) (lf 1008923970718318644) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114603735) (lf 5682263784414951669772) (lf 17114603735) (lf 17114603735)) (node (lf 9445854497302812229816) (lf 6789140497428692369440) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1384583) (lf 3260687) (lf 7010609516003201613862) (lf 1384583)) (node (lf 11611234443) (lf 136348368306260) (lf 11611234443) (lf 11611234443)) (node (lf 8043708269824413548682) (lf 1008908577555513402) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108807751488355205487591464) (lf 7674521152677973508110) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11879456911) (lf 3277113) (lf 7969930291925018607676) (lf 11879456911)) (node (lf 131403384938639) (lf 102266124582956) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178595533) (lf 139654083887216) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449731119) (lf 8560009907512451268628) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563877013) (lf 3514795) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136297) (lf 981880382318870574) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348809) (lf 846767996055027750) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389566517) (lf 1153022669743390742) (lf 8389566517) (lf 8389566517))) (node (node (lf 11208532131) (lf 8925921332) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1008908577555300406) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 5903651734897633214476) (lf 53332287299617) (lf 53332287299617)) (node (lf 1711436586065690684) (lf 990888685782564896) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 1204357) (lf 17249067255) (lf 7674737335355692335136) (lf 1204357)) (node (lf 56628540203047) (lf 139646903238710) (lf 56628540203047) (lf 56628540203047)) (node (lf 127007486173379) (lf 1035941170838618166) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709890896033) (lf 7674584201973245181964) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11476770955) (lf 3473693) (lf 7969840213335401267248) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 117653515976732) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 131955086458956) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007727) (lf 7010591488410552565774) (lf 1007727) (lf 1007727))) (node (node (lf 14161207443) (lf 3260743) (lf 990910678565584966) (lf 14161207443)) (node (lf 132503030849709) (lf 8265105209906579554348) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 981902372551442516) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 7674674278363839266836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18143888236557) (lf 3473779) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559979) (lf 119852807667764) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454455960) (lf 1130512370738184252) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783959) (lf 1153009475872096282) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 565253) (lf 141303956250849) (lf 1153018272636338212) (lf 565253)) (node (lf 7046766631) (lf 14362386518) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 1117019159478976566) (lf 5973352521) (lf 5973352521)) (node (lf 134156258181316) (lf 7010609501709550452748) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 774698310208405636) (lf 3260711) (lf 1153049059767681072) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 16912449564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 15435874388) (lf 114912858300559) (lf 114912858300559)) (node (lf 1126030764565676202) (lf 990906276760911886) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 47832447000599) (lf 3375445) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824083) (lf 8264979110216524578862) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 9445818464106941382832) (lf 1153030366190682132) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1319067) (lf 3473789) (lf 1319067) (lf 1319067)) (node (lf 68723570860061) (lf 17046683700) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766861) (lf 140751984877656) (lf 139103053766861) (lf 139103053766861)) (node (lf 141303956283625) (lf 1153024869035114522) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 598023) (lf 3227913) (lf 6789194543922755797030) (lf 598023)) (node (lf 15637881001) (lf 16644087928) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 139650460008506) (lf 6107537483) (lf 6107537483)) (node (lf 135805189808295) (lf 1044956069225103372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140973581) (lf 3391797) (lf 140752253812792) (lf 1140973581)) (node (lf 91277957943850287122137102) (lf 1080987063388209180) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434573) (lf 138553095848026) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484269) (lf 7010456383720266088468) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 3359067) (lf 2214797333) (lf 2214797333)) (node (lf 34638441930791) (lf 8043699246124900122670) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134471) (lf 936826794463068174) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 1153009475603660822) (lf 2007219) (lf 2007219))) (node (node (lf 855771900466610318) (lf 102258473926661) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1432179320012849198) (lf 1008926169741606964) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 14698602703) (lf 6789068428839538032652) (lf 14698602703) (lf 14698602703)) (node (lf 1024123) (lf 6494001599448057430048) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384581) (lf 3195157) (lf 1153024869840420902) (lf 1384581)) (node (lf 12550758563) (lf 1117010363385823239) (lf 12550758563) (lf 12550758563)) (node (lf 12248998395249496195084) (lf 8855401027962940342330) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638257833) (lf 6493974567954688507918) (lf 15638257833) (lf 15638257833))) (node (node (lf 14026940557) (lf 3440955) (lf 1153040264479834172) (lf 14026940557)) (node (lf 8781442908838841073806) (lf 8855274919476792344620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132505178595473) (lf 9371873843126332932172) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194287) (lf 7231862348601457147924) (lf 16175194287) (lf 16175194287))) (node (node (lf 7969822190145161576596) (lf 3178857) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94300641405253634983526424) (lf 9150548926545760272430) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526963769429) (lf 846773495223779376) (lf 66526963769429) (lf 66526963769429)) (node (lf 2072821) (lf 990895282181341206) (lf 2072821) (lf 2072821))) (node (node (lf 12013854883) (lf 425991) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 13825065014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556703776) (lf 7010456379322219577356) (lf 193520556703776) (lf 193520556703776)) (node (lf 141304224653533) (lf 990893083829141536) (lf 141304224653533) (lf 141304224653533)))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345131228) (lf 7674692299359418548256) (lf 155653)) (node (lf 10773096719422698307588) (lf 442373) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13758963909) (lf 15435874358) (lf 13758963909) (lf 13758963909)) (node (lf 15101304993) (lf 6493974566855176880140) (lf 15101304993) (lf 15101304993))) (node (node (lf 1384601) (lf 3162391) (lf 990910676418101286) (lf 1384601)) (node (lf 24741897609229) (lf 11543085084) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 8855446063959214129210) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175145161) (lf 990882087504740366) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 3350935) (lf 8560226103384309628990) (lf 1204243)) (node (lf 26941189365801) (lf 11543412780) (lf 26941189365801) (lf 26941189365801)) (node (lf 8855446076609906966728) (lf 1080977167783460942) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040714415) (lf 7010510426915794632724) (lf 16040714415) (lf 16040714415))) (node (node (lf 50031738724379) (lf 3391851) (lf 50031738724379) (lf 50031738724379)) (node (lf 16644513944) (lf 9371927869829187059758) (lf 16644513944) (lf 16644513944)) (node (lf 103972048137830297584074776) (lf 846777891659677752) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147447) (lf 990906277297782806) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335431) (lf 17114783935) (lf 990906277968871456) (lf 1335431)) (node (lf 127005338443943) (lf 1080966172666970117) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 981902372551442486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345375905) (lf 990883186882166796) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624369291) (lf 3277089) (lf 1153025970023153712) (lf 13624369291)) (node (lf 95119232770189) (lf 12482723868) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 117661569302606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 614443) (lf 7674692289463813898254) (lf 614443) (lf 614443))) (node (node (lf 29139004465171) (lf 3440973) (lf 1044956073788506192) (lf 29139004465171)) (node (lf 797232803100295312) (lf 11677368366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972369429) (lf 1080987063388209236) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303419347153) (lf 7305757411287486660628) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 18143888187405) (lf 3408249) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 1144016568389681204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388194831515674) (lf 1044938474623098940) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 66527500640313) (lf 7969786158045244817434) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 122887) (lf 1157564758855909600) (lf 7010609514903689986084) (lf 122887)) (node (lf 7046832169) (lf 14630469639) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 1144052852273938486) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 1153024868095590412) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3506477) (lf 8560136028093227171896) (lf 1171471)) (node (lf 8707709976289488437388) (lf 963883575726948380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448463) (lf 119861129461846) (lf 14027448463) (lf 14027448463)) (node (lf 8389501005) (lf 1153049057485979662) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777044238889312262) (lf 3539285) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 33538930286629) (lf 11677630510) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788950) (lf 8855446081551400173658) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958515) (lf 1044956069761974292) (lf 958515) (lf 958515))) (node (node (lf 1319055) (lf 3408255) (lf 1319055) (lf 1319055)) (node (lf 139100906021037) (lf 963883575726948404) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135030266232520908) (lf 6124958620587021942796) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136905641107641) (lf 990910675612794906) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598033) (lf 3195149) (lf 6936804525309719674918) (lf 598033)) (node (lf 3959808043) (lf 16912539772) (lf 3959808043) (lf 3959808043)) (node (lf 14698520779) (lf 927843783457488954) (lf 14698520779) (lf 14698520779)) (node (lf 1108016365720617126) (lf 6936642382528994508814) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473613) (lf 3359031) (lf 990896384243122236) (lf 3288473613)) (node (lf 105015240155303) (lf 94563637559340) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418185) (lf 138553498501216) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211023) (lf 6493974571253223391252) (lf 7584211023) (lf 7584211023))) (node (node (lf 5973155865) (lf 3539291) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 8043708253324154880046) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 846759199962005526) (lf 16577650839) (lf 16577650839)) (node (lf 1728691) (lf 1153012774138593302) (lf 1728691) (lf 1728691))) (node (node (lf 10625756950164750401552) (lf 11543085061) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139650796044462) (lf 1135030259721961524) (lf 139650796044462) (lf 139650796044462)) (node (lf 2089179) (lf 7674512144379207122956) (lf 2089179) (lf 2089179)) (node (lf 2089211) (lf 6789194540624220913696) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 155659) (lf 9335178535360133824700) (lf 1153024869437767712) (lf 155659)) (node (lf 11611185315) (lf 113258623778870) (lf 11611185315) (lf 11611185315)) (node (lf 56630151012419) (lf 17046683702) (lf 56630151012419) (lf 56630151012419)) (node (lf 17248821457) (lf 7305631306099873546252) (lf 17248821457) (lf 17248821457))) (node (node (lf 1138699) (lf 3293463) (lf 990893084902883376) (lf 1138699)) (node (lf 59927477723173) (lf 5637570588) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793849485) (lf 9372062984415078187066) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803241) (lf 990883187016384526) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5570256915) (lf 3227973) (lf 140752253861950) (lf 5570256915)) (node (lf 11215841098488869093392) (lf 126455380754476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8855446076609906933904) (lf 9150548944137946316878) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129454063665) (lf 6936768486617095995412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550627475) (lf 3375473) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 8855473078959908634670) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 972878682836893752) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 1153049058022850582) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335443) (lf 141304359002353) (lf 140752253616160) (lf 1335443)) (node (lf 1035920284480454790) (lf 13825515598) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4899528773) (lf 1135024762163740726) (lf 4899528773) (lf 4899528773)) (node (lf 811043) (lf 7674638245168773726220) (lf 811043) (lf 811043))) (node (node (lf 42334217805837) (lf 3227941) (lf 1153030368069730352) (lf 42334217805837)) (node (lf 103915728511117) (lf 688156) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523106831) (lf 131955220676686) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941707) (lf 1153024868229808142) (lf 1941707) (lf 1941707))) (node (node (lf 83418980732527781374738436) (lf 3408207) (lf 140752254074968) (lf 83418980732527781374738436)) (node (lf 1080961228892078224) (lf 981880382318624814) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 64327135043605) (lf 1144046255204073556) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314353) (lf 8560136008302017871892) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10478020867438799962132) (lf 3539321) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9224227823600260169882) (lf 14362001460) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853147) (lf 140754334220348) (lf 14832853147) (lf 14832853147)) (node (lf 113643491687329514818043960) (lf 990893083426488346) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1171591) (lf 3260675) (lf 1153024869706203172) (lf 1171591)) (node (lf 12416524455) (lf 15033491552) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 117660227125306) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563297027211302) (lf 8560172032700990390284) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370723237347941498886) (lf 3522863) (lf 1153025970560024632) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 139646433132572) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040714439) (lf 136353804124246) (lf 16040714439) (lf 16040714439)) (node (lf 16980517101) (lf 7969669061156398088212) (lf 16980517101) (lf 16980517101))) (node (node (lf 14429642899) (lf 3490135) (lf 14429642899) (lf 14429642899)) (node (lf 33538661720085) (lf 126455514972206) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748119) (lf 9372081016405773746266) (lf 119311441748119) (lf 119311441748119)) (node (lf 811091) (lf 1153006177068728342) (lf 811091) (lf 811091))) (node (node (lf 12819062927) (lf 3539327) (lf 12819062927) (lf 12819062927)) (node (lf 138551150198956) (lf 117653516222516) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101288655) (lf 7674485122781442850828) (lf 15101288655) (lf 15101288655)) (node (lf 136904835801273) (lf 1153049058291286042) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 79791760605869320014184452) (lf 3162383) (lf 990893084231794726) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 1008918475777507404) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 9150512904345811009594) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642281) (lf 5903633721598635327502) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436219409) (lf 3522871) (lf 1153029269363392572) (lf 5436219409)) (node (lf 105015105904807) (lf 1144008871808237612) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553901283135817486237712) (lf 139653412798566) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927727) (lf 7674566191972782178324) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563877015) (lf 3440993) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 9150512897748741242926) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 120957017284640) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131093) (lf 6936804516513626652694) (lf 8121131093) (lf 8121131093))) (node (node (lf 123156108083344) (lf 11678031918) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 12482723894) (lf 13624713411) (lf 13624713411)) (node (lf 2089167) (lf 1153002877862707212) (lf 2089167) (lf 2089167)) (node (lf 1711436586065756268) (lf 7305703374689027883040) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 548899) (lf 1720444884832141374) (lf 7674728328156437577760) (lf 548899)) (node (lf 30239724216359) (lf 126452763508790) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 963883575726948406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474265) (lf 1153009474932572172) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1812062219) (lf 3244315) (lf 7231970450385677025328) (lf 1812062219)) (node (lf 90673421184014633310388236) (lf 139646432870428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 121510062301325) (lf 119860458373196) (lf 121510062301325) (lf 121510062301325)) (node (lf 893003) (lf 990888684574605326) (lf 893003) (lf 893003))) (node (node (lf 14161191059) (lf 3162439) (lf 140752253911108) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 139649520484396) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6107603027) (lf 8855446074954330406990) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510795824) (lf 1153018271562596372) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14698373275) (lf 3359091) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 9372080992216517935150) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570648) (lf 855787289937690684) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712130791) (lf 7674566195271317061658) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 106501) (lf 141304224751857) (lf 6936768495413189017636) (lf 106501)) (node (lf 2751782949) (lf 688135) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1080987063388209206) (lf 5436416069) (lf 5436416069)) (node (lf 16443580581) (lf 6936804511016068513804) (lf 16443580581) (lf 16443580581))) (node (node (lf 81000834017453136398098436) (lf 3162407) (lf 990910677089189936) (lf 81000834017453136398098436)) (node (lf 130304812884133) (lf 15435874332) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920480632667160590) (lf 14362001492) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958059) (lf 1153029266276384782) (lf 1958059) (lf 1958059))) (node (node (lf 10000416900) (lf 3260753) (lf 10000416900) (lf 10000416900)) (node (lf 3557187603) (lf 1135002771930923054) (lf 3557187603) (lf 3557187603)) (node (lf 102762974708232082422267924) (lf 9298140915524447191126) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9445818464107210014896) (lf 1153025968144105492) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805797015) (lf 3391869) (lf 10805797015) (lf 10805797015)) (node (lf 68723570860085) (lf 16107044916) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224362949183415074970) (lf 138003474939984) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136905775456473) (lf 7969840201240773361690) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 139271) (lf 3383707) (lf 990910676283883556) (lf 139271)) (node (lf 15637749925) (lf 16107044869) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 131953878499386) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 135805324288167) (lf 1153035863212032012) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13892968591) (lf 3260721) (lf 990910677626060856) (lf 13892968591)) (node (lf 34637770743823) (lf 1135024762163740700) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781587041621250719886) (lf 126458467762266) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941709) (lf 6493947549655459119124) (lf 1941709) (lf 1941709))) (node (node (lf 2214797335) (lf 3277145) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025196665124454420) (lf 139649654702126) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 138001326563388) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023669) (lf 7305631311597431685142) (lf 2023669) (lf 2023669))) (node (node (lf 1237135) (lf 8925904924) (lf 1237135) (lf 1237135)) (node (lf 69823216705591) (lf 1117010363385823284) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843415) (lf 5903624713299868942348) (lf 1843415) (lf 1843415)) (node (lf 9187586568371679461560) (lf 6936714450018637217824) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646727) (lf 3293455) (lf 7674692302657953431590) (lf 1646727)) (node (lf 11745452195) (lf 136347495596039) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1144016568389894202) (lf 1679437) (lf 1679437)) (node (lf 13282196226605859799080) (lf 1153003977508569102) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 14026940559) (lf 3309881) (lf 990906279847919676) (lf 14026940559)) (node (lf 131404458745999) (lf 837764094328520748) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858316945) (lf 138555109113976) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 1153009475469443092) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416458905) (lf 3408231) (lf 12416458905) (lf 12416458905)) (node (lf 66524279136281) (lf 1144009971320127534) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769431) (lf 1130506871703568422) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 7010609507207108591638) (lf 7852433461) (lf 7852433461))) (node (node (lf 11476967587) (lf 102258474123269) (lf 11476967587) (lf 11476967587)) (node (lf 945866985711370435) (lf 1080966172666970166) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 193520556769360) (lf 6493947545257412608012) (lf 193520556769360) (lf 193520556769360)) (node (lf 14020088513050675347516) (lf 1153018272367902752) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1335429) (lf 141304358953151) (lf 7969885240535582031904) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 12482723845) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 1117005965339246646) (lf 127008023044291) (lf 127008023044291)) (node (lf 141302345474209) (lf 990882087370522636) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 13624254603) (lf 3522845) (lf 990895283926171696) (lf 13624254603)) (node (lf 97318390292645) (lf 119852807667740) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629901) (lf 136353133035596) (lf 130306960629901) (lf 130306960629901)) (node (lf 909387) (lf 7674674275065304383502) (lf 909387) (lf 909387))) (node (node (lf 12013756563) (lf 3293511) (lf 140752253927494) (lf 12013756563)) (node (lf 132503030849705) (lf 9298122878036193493036) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 1008923970718318676) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 7969822183543728963604) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 33537319477275) (lf 3506547) (lf 33537319477275) (lf 33537319477275)) (node (lf 105016045559963) (lf 123151745204276) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 936852083230507068) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 6936714446720102334490) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1155205) (lf 9482770506747171700960) (lf 7674674287159932289060) (lf 1155205)) (node (lf 3288670245) (lf 14362001415) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 1135033558256894006) (lf 7047094345) (lf 7047094345)) (node (lf 134156258181284) (lf 7674692288364302270476) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 918813498284261508) (lf 3309863) (lf 7010609525898806263864) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 17046683676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 16107044948) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 1153035863346249742) (lf 1941613) (lf 1941613))) (node (node (lf 47832446984211) (lf 3391829) (lf 47832446984211) (lf 47832446984211)) (node (lf 102266595197074) (lf 9150422825756193669166) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106587159) (lf 9298167937122211463254) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445818463007429755056) (lf 990906277163565076) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805764239) (lf 3506557) (lf 10805764239) (lf 10805764239)) (node (lf 33538661785629) (lf 927853678659469364) (lf 33538661785629) (lf 33538661785629)) (node (lf 139103322218701) (lf 17181671523) (lf 139103322218701) (lf 139103322218701)) (node (lf 141303956283609) (lf 990896381961420826) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 204805) (lf 3260681) (lf 6936768496512700645414) (lf 204805)) (node (lf 1400875) (lf 16643981319) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 7600977394952135344186) (lf 6107553867) (lf 6107553867)) (node (lf 1108016365787996358) (lf 140752253452300) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 2214731791) (lf 3424565) (lf 7231979464182001549372) (lf 2214731791)) (node (lf 91277957943849737030778894) (lf 1144040757645852700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 139652607492186) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 7674539170375017906196) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 3391835) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930775) (lf 8265060175009817395246) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134423) (lf 140754333843470) (lf 14430134423) (lf 14430134423)) (node (lf 2056439) (lf 6936723451720333836310) (lf 2056439) (lf 2056439))) (node (node (lf 1318945) (lf 229381) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 1080983764853276724) (lf 12819325103) (lf 12819325103)) (node (lf 17114554583) (lf 6936642381429482881036) (lf 17114554583) (lf 17114554583)) (node (lf 1040507) (lf 6789149504627947126816) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646725) (lf 3227925) (lf 7674701309857208188966) (lf 1646725)) (node (lf 12550758539) (lf 1035951068658057312) (lf 12550758539) (lf 12550758539)) (node (lf 100344827885064449117683724) (lf 9150548933142830039098) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803303) (lf 6936696425724523053070) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879587985) (lf 3473723) (lf 1044956072446328892) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 9150422824656682041388) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579145) (lf 1144026463994544204) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 7674584206371291693076) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 3228009) (lf 1269787) (lf 1269787)) (node (lf 11511308765289750265880) (lf 9371909855430677545006) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426865737) (lf 1130506872374657072) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 1153024868766679062) (lf 2023543) (lf 2023543))) (node (node (lf 12013887651) (lf 1105972) (lf 12013887651) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 688182) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585320401054597152) (lf 7674539165976971395084) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304224653501) (lf 1153022670414479392) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 548869) (lf 9445872513900345131196) (lf 7969840204539308245024) (lf 548869)) (node (lf 10773132748219717271556) (lf 1089590) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 918844288368394372) (lf 16107044918) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101272273) (lf 6789122472035066576908) (lf 15101272273) (lf 15101272273))) (node (node (lf 1646745) (lf 3211543) (lf 140752253665318) (lf 1646745)) (node (lf 33538393350181) (lf 1080958476085461020) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 9298167921729048674362) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712016073) (lf 1153011674090078222) (lf 16712016073) (lf 16712016073))) (node (node (lf 1543675923) (lf 3547567) (lf 1153035866567475262) (lf 1543675923)) (node (lf 62125695688749) (lf 117659287601196) (lf 62125695688749) (lf 62125695688749)) (node (lf 8265082710607389065360) (lf 1144027563506171982) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9372026984762097385646) (lf 990883187419037716) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50031738707979) (lf 3457387) (lf 50031738707979) (lf 50031738707979)) (node (lf 136351858360472) (lf 8855446057362144362542) (lf 136351858360472) (lf 136351858360472)) (node (lf 103972048137830297449857048) (lf 855785090914435128) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8523800679) (lf 1153035863883120662) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1204363) (lf 17114718399) (lf 1153035864554209312) (lf 1204363)) (node (lf 127005338427555) (lf 13690830853) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 1008923970718318646) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9445746396616225063072) (lf 6936768482219049484300) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 7453250302387237781643) (lf 3326241) (lf 7969876242132420296752) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 1144016568389681180) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 119860592590926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 109412288176133264657432618) (lf 7969840194643703595022) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 46731190542357) (lf 3457357) (lf 140752254009424) (lf 46731190542357)) (node (lf 1080961229026328744) (lf 95663149187118) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 46734814781461) (lf 1135030259721961556) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347121) (lf 7674692292762348781588) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 33537319477269) (lf 3424633) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227824150620029082) (lf 13690830900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696388194831515674) (lf 1130531062436134972) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496543863466164312) (lf 990888685379911706) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 188423) (lf 1157563659344281824) (lf 7674692301558441803812) (lf 188423)) (node (lf 7046897705) (lf 14630838362) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 112162668904506) (lf 15638012103) (lf 15638012103)) (node (lf 57731273252903) (lf 990896381021896716) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 43433863553039) (lf 3522861) (lf 1153024871048380472) (lf 43433863553039)) (node (lf 1433647) (lf 1008919572671741980) (lf 1433647) (lf 1433647)) (node (lf 131405666967695) (lf 123159664394326) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 5903633724897170210836) (lf 8389500973) (lf 8389500973))) (node (node (lf 10268893331) (lf 3359063) (lf 10268893331) (lf 10268893331)) (node (lf 33538930286613) (lf 117659421818926) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511405016791359471638) (lf 9298167939321234718810) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974947) (lf 140752253517844) (lf 974947) (lf 974947))) (node (node (lf 1564833) (lf 3441023) (lf 1564833) (lf 1564833)) (node (lf 12685099180) (lf 1008919572671742004) (lf 12685099180) (lf 12685099180)) (node (lf 138553297944780) (lf 6493893502061884063756) (lf 138553297944780) (lf 138553297944780)) (node (lf 141303956185305) (lf 1153040262198132762) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 335897) (lf 3244301) (lf 7010591501604692099110) (lf 335897)) (node (lf 3154468875) (lf 17046683653) (lf 3154468875) (lf 3154468875)) (node (lf 13758980235) (lf 7896134307331279798330) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 7010429358823966933006) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 3408183) (lf 8560145037491505184828) (lf 5435957261)) (node (lf 97318524477583) (lf 963864884029063212) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192781) (lf 139653010145376) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 6789122476433113088020) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893333) (lf 3318163) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 8265069182209072152622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 846761398985261082) (lf 135804116066455) (lf 135804116066455)) (node (lf 1126035163149123762) (lf 6936768487716607623190) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 1297089471455658008) (lf 11543814188) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1597507) (lf 1144040757645852724) (lf 1597507) (lf 1597507)) (node (lf 17114521807) (lf 7969660049559096819724) (lf 17114521807) (lf 17114521807)) (node (lf 2056411) (lf 6936768493214165762080) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 286731) (lf 2089087) (lf 990896382364074016) (lf 286731)) (node (lf 11611218085) (lf 8926167094) (lf 11611218085) (lf 11611218085)) (node (lf 56630687948871) (lf 1008918473160097846) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101206689) (lf 7674566187574735667212) (lf 15101206689) (lf 15101206689))) (node (node (lf 1006739467) (lf 3326231) (lf 8560118009296671146032) (lf 1006739467)) (node (lf 59926403915789) (lf 126450682724380) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 113263388508236) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579047833768) (lf 1153012773601722382) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10134659219) (lf 3260741) (lf 7674737355146901635140) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 131952938975276) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8855446076609772716176) (lf 9371909873022863589454) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 7010555462912068419604) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698111123) (lf 3408241) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 9298194936729743179822) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043033) (lf 120958627897400) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798647) (lf 6493974574551758274586) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597587) (lf 141304359002337) (lf 1153049058693939232) (lf 1597587)) (node (lf 1035923583082487942) (lf 13825531982) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436416071) (lf 1144031961552699446) (lf 5436416071) (lf 5436416071)) (node (lf 15906709701) (lf 7969786150348663422988) (lf 15906709701) (lf 15906709701))) (node (node (lf 80999653353768227677749252) (lf 3260709) (lf 990906279042613296) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 14362001436) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920481182758551622) (lf 136353267253326) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941675) (lf 7674701296663068655630) (lf 1941675) (lf 1941675))) (node (node (lf 83418980840614172431630340) (lf 3440975) (lf 140753059414120) (lf 83418980840614172431630340)) (node (lf 1466419) (lf 1008901980485500974) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 1144050653250650196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 132506789224625) (lf 1153024868632461332) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10478020867438799962124) (lf 3187075) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1548349) (lf 14630469684) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 972881979761164350) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956300009) (lf 1153022670011826202) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1237127) (lf 3416479) (lf 990896382632509476) (lf 1237127)) (node (lf 15637749927) (lf 15435874309) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 119859250413626) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777095) (lf 990900779068473356) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9961593105863934074886) (lf 3178801) (lf 990899682509619256) (lf 9961593105863934074886)) (node (lf 26941189316623) (lf 981902372551442460) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 138552827412566) (lf 13893165199) (lf 13893165199)) (node (lf 16175177933) (lf 990874391325884436) (lf 16175177933) (lf 16175177933))) (node (node (lf 963853893275631750) (lf 3178841) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 131953073193006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384967) (lf 9298240000213807661152) (lf 14564384967) (lf 14564384967)) (node (lf 811059) (lf 6493974572352735019030) (lf 811059) (lf 811059))) (node (node (lf 1269903) (lf 1105925) (lf 1269903) (lf 1269903)) (node (lf 16912982188) (lf 131948912214068) (lf 16912982188) (lf 16912982188)) (node (lf 17114603739) (lf 990869992742436876) (lf 17114603739) (lf 17114603739)) (node (lf 9445854497302812360920) (lf 6125057710773940551712) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1187975) (lf 3211535) (lf 8560118003799113007142) (lf 1187975)) (node (lf 11611234467) (lf 1008919575289135182) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 9371873833230728282170) (lf 14698504387) (lf 14698504387)) (node (lf 13282160193960348811304) (lf 6124994650483552600078) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9731956877) (lf 3178809) (lf 990900782289698876) (lf 9731956877)) (node (lf 96218744414351) (lf 837764092583657516) (lf 96218744414351) (lf 96218744414351)) (node (lf 101553901350691461164236816) (lf 136355548954736) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735119) (lf 7969714097152671875092) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805780629) (lf 3473761) (lf 10805780629) (lf 10805780629)) (node (lf 31339772813353) (lf 9371873826633658515502) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882133) (lf 140748226584608) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131061) (lf 7674674279463350894614) (lf 8121131061) (lf 8121131061))) (node (node (lf 1335331) (lf 1008901983103090734) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 927843783054671926) (lf 14161584323) (lf 14161584323)) (node (lf 1144037465285902542) (lf 990874390789013516) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 14020088513050675347516) (lf 7674638256163890004000) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1720444884832075838) (lf 990899680899006496) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 131950321729590) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 981897974504865846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961569) (lf 6936714439023520940044) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9597722763) (lf 3375389) (lf 7305757426680649449520) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 442396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 123158993305676) (lf 130306155323533) (lf 130306155323533)) (node (lf 892971) (lf 1153018271159943182) (lf 892971) (lf 892971))) (node (node (lf 10403111059) (lf 3211591) (lf 8560226107782356140102) (lf 10403111059)) (node (lf 97318524526761) (lf 8265060173910305767468) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 9372062995410194464846) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363561) (lf 6936804515414115024916) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 981886983751221386) (lf 3391859) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124557991190806554) (lf 442420) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117012018962432152) (lf 882808887701962812) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16712130775) (lf 990879889286758426) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 172037) (lf 141304224751841) (lf 990888686051000356) (lf 172037)) (node (lf 3288670247) (lf 1106004) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1135030259721961526) (lf 5973286981) (lf 5973286981)) (node (lf 15637979301) (lf 990893082486964236) (lf 15637979301) (lf 15637979301))) (node (node (lf 112711552835723) (lf 3211559) (lf 1153040263674527792) (lf 112711552835723)) (node (lf 130303739076749) (lf 16107044892) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300615) (lf 14630469716) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056395) (lf 990900779202691086) (lf 2056395) (lf 2056395))) (node (node (lf 10201768068) (lf 3293521) (lf 10201768068) (lf 10201768068)) (node (lf 3959873587) (lf 102266258800686) (lf 3959873587) (lf 3959873587)) (node (lf 12544308434414017740820) (lf 9371927891819419615318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8892402629997261095088) (lf 990899680093700116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805797007) (lf 3416479) (lf 10805797007) (lf 10805797007)) (node (lf 33539064438813) (lf 16643981364) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977997) (lf 120960775381080) (lf 123709890977997) (lf 123709890977997)) (node (lf 136905775456441) (lf 990895282449776666) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 204807) (lf 3178761) (lf 1044956070835716132) (lf 204807)) (node (lf 12416589993) (lf 16107217008) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 136351925076026) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 990910674673270796) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7600842263877932630150) (lf 3309873) (lf 1153040264211398712) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 1117012562409111580) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 131956025983066) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 6789095454835348815892) (lf 1941677) (lf 1941677))) (node (node (lf 3825410071) (lf 3293529) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593222676) (lf 7600977388355065577518) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441649815) (lf 846753702403866636) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056437) (lf 7969714098252183502870) (lf 2056437) (lf 2056437))) (node (node (lf 1564823) (lf 9060122652) (lf 1564823) (lf 1564823)) (node (lf 69823216705583) (lf 1135024762163740724) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843407) (lf 6051198665889813790732) (lf 1843407) (lf 1843407)) (node (lf 9445854497302006923448) (lf 990882088712699936) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1187973) (lf 3326223) (lf 7969840207837843128358) (lf 1187973)) (node (lf 12550791339) (lf 1008923973335646294) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 8043744288718243676218) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145191) (lf 990876589946519566) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805715085) (lf 3359035) (lf 1153035866433257532) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 8043618180232095678508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132506252353743) (lf 139654620758136) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114734831) (lf 6493992585651732906004) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563942553) (lf 3424615) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119913) (lf 8043744282121173909550) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348761) (lf 936839988602601510) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980582645) (lf 7674692293861860409366) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013838499) (lf 425989) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1116994970222805046) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 6789095450437302304780) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304224719069) (lf 6936804522011184791584) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1597573) (lf 17249067247) (lf 990900780410650656) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 12483338298) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023109831) (lf 1135020364117164086) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345441489) (lf 1153011673955860492) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11476787339) (lf 3178785) (lf 8560136023695180660784) (lf 11476787339)) (node (lf 103915728511147) (lf 126450682740764) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 138552156323916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909355) (lf 990893082621181966) (lf 909355) (lf 909355))) (node (node (lf 14161240211) (lf 3342663) (lf 1153049061244076102) (lf 14161240211)) (node (lf 132503030849681) (lf 8265123224305089069100) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569923) (lf 1117010363385823316) (lf 14698569923) (lf 14698569923)) (node (lf 141303419363505) (lf 990893083023835156) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 15944730714125) (lf 3539315) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648939) (lf 131948911968308) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558312547387064394) (lf 972880880249536572) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1144050661371723990) (lf 990883187821690906) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1220741) (lf 1157564759124410608) (lf 990893084097576996) (lf 1220741)) (node (lf 3825541157) (lf 14362402902) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 1135039055815114806) (lf 7047159881) (lf 7047159881)) (node (lf 129757942939812) (lf 7969840193544191967244) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 7527046280383705464964) (lf 3375405) (lf 7674692312553558081592) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 927853678659469340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967751) (lf 16643981396) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389533805) (lf 990910674807488526) (lf 8389533805) (lf 8389533805))) (node (node (lf 10256632912558071889926) (lf 3424597) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 31339638579237) (lf 9371783754641110941742) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106488855) (lf 9371954913417183887446) (lf 48934106488855) (lf 48934106488855)) (node (lf 974965) (lf 1153035863748902932) (lf 974965) (lf 974965))) (node (node (lf 12819112087) (lf 3539325) (lf 12819112087) (lf 12819112087)) (node (lf 68723570810925) (lf 981896874993221684) (lf 68723570810925) (lf 68723570810925)) (node (lf 1135030266232520908) (lf 17181925596) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141303956283577) (lf 1153025968546758682) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 335877) (lf 3293449) (lf 990888686185218086) (lf 335877)) (node (lf 3154485291) (lf 16912449541) (lf 3154485291) (lf 3154485291)) (node (lf 6107521091) (lf 7896125300132025040954) (lf 6107521091) (lf 6107521091)) (node (lf 1108016365787996326) (lf 1153049057351761932) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3288473615) (lf 3473717) (lf 7305766440476973973564) (lf 3288473615)) (node (lf 97318524510375) (lf 1144050653250650140) (lf 97318524510375) (lf 97318524510375)) (node (lf 62127843434569) (lf 126458870415456) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 990876590349172756) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 3440987) (lf 5972893717) (lf 5972893717)) (node (lf 31339772698647) (lf 9371864819434403758126) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 828743701940862996) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023635) (lf 7305658333195195957270) (lf 2023635) (lf 2023635))) (node (node (lf 53328528777241) (lf 229383) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866543) (lf 1144034160575987764) (lf 140200551866543) (lf 140200551866543)) (node (lf 1794263) (lf 7010429357724455305228) (lf 1794263) (lf 1794263)) (node (lf 1007707) (lf 6936723457217891975200) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1253521) (lf 3277077) (lf 990896382766727206) (lf 1253521)) (node (lf 6862972516324592599178) (lf 1117015860944044039) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 9371909862027747311674) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789404873) (lf 7674566188674247294990) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14027071633) (lf 3506491) (lf 140752253845564) (lf 14027071633)) (node (lf 8781505959783715618958) (lf 9371783753541599313964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353741) (lf 9298167931624653324364) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040911055) (lf 990882087907393556) (lf 16040911055) (lf 16040911055))) (node (node (lf 32437539397651) (lf 3260777) (lf 32437539397651) (lf 32437539397651)) (node (lf 11511308765289616048152) (lf 8265123225404600696878) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769417) (lf 140749300326448) (lf 66526963769417) (lf 66526963769417)) (node (lf 8523817079) (lf 7674701301061115166742) (lf 8523817079) (lf 8523817079))) (node (node (lf 801734203301724323) (lf 8926167092) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 11953868501719538221060) (lf 14362001462) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101305049) (lf 990876589812301836) (lf 15101305049) (lf 15101305049)) (node (lf 141304224522429) (lf 7010609512704666730528) (lf 141304224522429) (lf 141304224522429)))))) (node (node (node (node (node (lf 90119) (lf 9445872513900345000124) (lf 990895282852429856) (lf 90119)) (node (lf 10773132750418941878276) (lf 1105974) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1630279) (lf 16643981366) (lf 1630279) (lf 1630279)) (node (lf 17248821465) (lf 6936696424625011425292) (lf 17248821465) (lf 17248821465))) (node (node (lf 1646761) (lf 3227927) (lf 6936804530807277813808) (lf 1646761)) (node (lf 26941055082509) (lf 11677319196) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 9371954898024021098554) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712016041) (lf 6936723447322287325198) (lf 16712016041) (lf 16712016041))) (node (node (lf 1812111379) (lf 3178821) (lf 990910678028714046) (lf 1812111379)) (node (lf 62125695688745) (lf 119858310889516) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855378520966094717072) (lf 8043744299713359953998) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1974385) (lf 1153012774004375572) (lf 1974385) (lf 1974385))) (node (node (lf 10404224881745549475850) (lf 3539307) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 136351858360472) (lf 9298167915131978907694) (lf 136351858360472) (lf 136351858360472)) (node (lf 136904298930391) (lf 882806688678707256) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 990910675344359446) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335435) (lf 9445881521099734106302) (lf 990910676015448096) (lf 1335435)) (node (lf 783718705347707014) (lf 13691297868) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 1035945568885194806) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 843875) (lf 7231916387398939181068) (lf 843875) (lf 843875))) (node (node (lf 1155085) (lf 3178789) (lf 1153029268558086192) (lf 1155085)) (node (lf 103915728511141) (lf 13690830876) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 123159127523406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958125) (lf 990895281644470286) (lf 1958125) (lf 1958125))) (node (node (lf 46732801187861) (lf 3490125) (lf 1153049061915164752) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 1144009971319865390) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 1144037459110920276) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057660081) (lf 7969840197942238478356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537319477261) (lf 3449251) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227824150619963546) (lf 13825065012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853203) (lf 140750105632828) (lf 14832853203) (lf 14832853203)) (node (lf 13872496543863466164280) (lf 1153018271965249562) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 319495) (lf 3162371) (lf 7969840206738331500580) (lf 319495)) (node (lf 11342766245) (lf 15033171973) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 113262180548666) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798918) (lf 1153025967607234572) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9961448974183116652550) (lf 3408175) (lf 7674701319752812838968) (lf 9961448974183116652550)) (node (lf 26941189349415) (lf 1080977167783411740) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893198023) (lf 126458199326806) (lf 13893198023) (lf 13893198023)) (node (lf 7315497005) (lf 6789077440436839301140) (lf 7315497005) (lf 7315497005))) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 119858445107246) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419007622332438) (lf 9372026973210245202010) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974931) (lf 1153049057888632852) (lf 974931) (lf 974931))) (node (node (lf 10403111055) (lf 3473791) (lf 10403111055) (lf 10403111055)) (node (lf 16912982202) (lf 1080977167783411764) (lf 16912982202) (lf 16912982202)) (node (lf 138553499295948) (lf 6936615359831718608908) (lf 138553499295948) (lf 138553499295948)) (node (lf 141303956185273) (lf 1044956070164627482) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 598041) (lf 3260685) (lf 7231952430489609371686) (lf 598041)) (node (lf 3959775267) (lf 17046741118) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 8043708259921224646714) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 990873291411587086) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 3424567) (lf 1153025970828460092) (lf 3288604689)) (node (lf 131404458762415) (lf 1008900880973856812) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 131956831289446) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735143) (lf 6936696429023057936404) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780631) (lf 3375457) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 8486430111093989425198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 846764697520144416) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 990888685111476246) (lf 2007157) (lf 2007157))) (node (node (lf 1297089471455625232) (lf 95666571755566) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4765294659) (lf 1144046255204073524) (lf 4765294659) (lf 4765294659)) (node (lf 1761487) (lf 990873291277369356) (lf 1761487) (lf 1761487)) (node (lf 2056379) (lf 7010555469509138186272) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548875) (lf 1720444884832141422) (lf 1153025968949411872) (lf 548875)) (node (lf 774711505958748292) (lf 117656670355510) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98530627489893313900199942) (lf 1117004865827602486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17248821409) (lf 990879888347234316) (lf 17248821409) (lf 17248821409))) (node (node (lf 1812045835) (lf 3162395) (lf 1153022671488221232) (lf 1812045835)) (node (lf 90671650296583557193433100) (lf 131948911951900) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 13690896460) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 6936768483318561112078) (lf 909421) (lf 909421))) (node (node (lf 10403094675) (lf 3293509) (lf 8560181070686570725444) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 136350985551916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 9371927887421373104206) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 7969786154746709934100) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627467) (lf 3457393) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 9371981913024715604014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570696) (lf 120958628094008) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986667575) (lf 6936696432321592819738) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597603) (lf 141304358969585) (lf 1153012775078117412) (lf 1597603)) (node (lf 1035923583015338118) (lf 688133) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 1144034160575987766) (lf 5973286983) (lf 5973286983)) (node (lf 15906709669) (lf 990888684440387596) (lf 15906709669) (lf 15906709669))) (node (node (lf 81000833945388945089052676) (lf 3309861) (lf 8560226095687728234544) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 14630469660) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364581849158054887438) (lf 138552290541646) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056431) (lf 990896381156114446) (lf 2056431) (lf 2056431))) (node (node (lf 83572884127876) (lf 3457359) (lf 83572884127876) (lf 83572884127876)) (node (lf 3691421747) (lf 1080959575597170734) (lf 3691421747) (lf 3691421747)) (node (lf 12544182333624451366932) (lf 8486484176279750525014) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141303419117745) (lf 7674701299961603538964) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10478020865789331144716) (lf 3219847) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33539064504365) (lf 15033172020) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698569883) (lf 972891875365814352) (lf 14698569883) (lf 14698569883)) (node (lf 141303956299993) (lf 7010609509406131847194) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1368199) (lf 3514795) (lf 990906278237306916) (lf 1368199)) (node (lf 11879653541) (lf 15436128358) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 123157785346106) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777063) (lf 1153030365653811212) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11745239183) (lf 3211569) (lf 990906279579484216) (lf 11745239183)) (node (lf 34637904994319) (lf 1080981565829988380) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532684431) (lf 139652339056726) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177901) (lf 1153003977911222292) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 3211609) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 136351119769646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577667287) (lf 9372026976508780085344) (lf 16577667287) (lf 16577667287)) (node (lf 679987) (lf 6789122477532624715798) (lf 679987) (lf 679987))) (node (node (lf 1564827) (lf 136348368306183) (lf 1564827) (lf 1564827)) (node (lf 1564735) (lf 139646433132596) (lf 1564735) (lf 1564735)) (node (lf 1843419) (lf 1152999579327774732) (lf 1843419) (lf 1843419)) (node (lf 9445854497302812360888) (lf 6493992592248802672672) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1253511) (lf 3244303) (lf 1153022670817132582) (lf 1253511)) (node (lf 12550774955) (lf 131950321729620) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 963872580610719802) (lf 14698504331) (lf 14698504331)) (node (lf 13282196222757367775272) (lf 7305586271203111387150) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10805715087) (lf 3227961) (lf 1153030368875036732) (lf 10805715087)) (node (lf 105015105872015) (lf 11543167020) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085573325) (lf 138554572243056) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735087) (lf 990879888884105236) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416393365) (lf 3490145) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136309) (lf 963865983540953134) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603545) (lf 846766896543399972) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566549) (lf 990893083158052886) (lf 8389566549) (lf 8389566549))) (node (node (lf 2617548835) (lf 1144009971319816197) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 963872580610506806) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1153003977374351372) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756220) (lf 7969786161343779700768) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529086) (lf 1153029267484344352) (lf 1138821)) (node (lf 30239724199971) (lf 136348368306230) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023060679) (lf 1008919572671742006) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345474257) (lf 7231862344203410636812) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 10403029131) (lf 3440925) (lf 7674692308155511570480) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 113254932594716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121509793800333) (lf 126457528238156) (lf 121509793800333) (lf 121509793800333)) (node (lf 909411) (lf 6936804512115580141582) (lf 909411) (lf 909411))) (node (node (lf 12013723795) (lf 3227975) (lf 1153035867104346182) (lf 12013723795)) (node (lf 97318524526737) (lf 8265069181109560524844) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698602707) (lf 9372081009808703979598) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074449) (lf 7010591491709087449108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 18143888236565) (lf 3424627) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559987) (lf 113254932594740) (lf 105016045559987) (lf 105016045559987)) (node (lf 9150593986187843141784) (lf 891816086956720188) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783975) (lf 8560009910810986151962) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 303109) (lf 141304224686305) (lf 8560081973902582349860) (lf 303109)) (node (lf 3825541159) (lf 14362001413) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1144037459110920246) (lf 7047028805) (lf 7047028805)) (node (lf 16443285669) (lf 1153022669072302092) (lf 16443285669) (lf 16443285669))) (node (node (lf 112711552868493) (lf 3227943) (lf 140752253747248) (lf 112711552868493)) (node (lf 130304812884109) (lf 16643981340) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448523) (lf 15033172052) (lf 14027448523) (lf 14027448523)) (node (lf 1663147) (lf 1153030365788028942) (lf 1663147) (lf 1663147))) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 7600896323561772761134) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486509076) (lf 8486511197877514797142) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445818464107209818288) (lf 990900779605344276) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12819112091) (lf 3441021) (lf 12819112091) (lf 12819112091)) (node (lf 68723570860077) (lf 16912449588) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103322218715) (lf 140751984681048) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905775325369) (lf 8560136011600552755226) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 335879) (lf 3211529) (lf 140752253648932) (lf 335879)) (node (lf 15637815465) (lf 16643981317) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 138550948364346) (lf 5302231115) (lf 5302231115)) (node (lf 131407143297191) (lf 1153040261258608652) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 3375413) (lf 1044956072177893432) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 1135026961187029020) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 136354072559706) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484301) (lf 6936669407425293664276) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 3342681) (lf 5972893719) (lf 5972893719)) (node (lf 31339772796951) (lf 7896125293534955274286) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 846754801915494414) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007251) (lf 990879889018322966) (lf 2007251) (lf 2007251))) (node (node (lf 1564815) (lf 8925921308) (lf 1564815) (lf 1564815)) (node (lf 69823216672815) (lf 1144031961552699444) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089185) (lf 6493920523659648335884) (lf 2089185) (lf 2089185)) (node (lf 9445854496202495295672) (lf 8560027928508030550048) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1253509) (lf 3178773) (lf 990895283255083046) (lf 1253509)) (node (lf 11745452171) (lf 1117010363385823237) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531386436) (lf 8265105217603160948794) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16712016103) (lf 1153006176531857422) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456909) (lf 3391803) (lf 990910677894496316) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 8264979109117012951084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573265) (lf 139654889193596) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 6936714443421567451156) (lf 16175194319) (lf 16175194319))) (node (node (lf 14564139161) (lf 3457383) (lf 14564139161) (lf 14564139161)) (node (lf 11511025036863824265240) (lf 8265105211006091182126) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287332425) (lf 846773493613166640) (lf 53332287332425) (lf 53332287332425)) (node (lf 2040053) (lf 7969840199041750106134) (lf 2040053) (lf 2040053))) (node (node (lf 11476983971) (lf 1089588) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 13690830902) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556769312) (lf 6936669403027247153164) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304224719037) (lf 7969822190140798730272) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1138823) (lf 141304358887615) (lf 1153030366995988512) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 12483354682) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7896134315035445444742) (lf 123151745450038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709622460577) (lf 6936723446222775697420) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624270987) (lf 3211553) (lf 1153024870511509552) (lf 13624270987)) (node (lf 97318390292621) (lf 136347495350300) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 139651667968076) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811083) (lf 1153022669206519822) (lf 811083) (lf 811083))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 990910679236673616) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 8486511174787770613804) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 1144031961552699476) (lf 14698569875) (lf 14698569875)) (node (lf 132507191877809) (lf 1153022669609173012) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 33537051025429) (lf 3252619) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399648923) (lf 12482723892) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558312547387064346) (lf 120958896332860) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2039929) (lf 1153012774407028762) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1351813) (lf 1157564759124410592) (lf 8560118002699601379364) (lf 1351813)) (node (lf 7046766629) (lf 14630469637) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 1135043453861691446) (lf 13490512069) (lf 13490512069)) (node (lf 134155989450916) (lf 990895281510252556) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 918828891447050372) (lf 3440941) (lf 7969840217733447778360) (lf 918828891447050372)) (node (lf 8707709976289488486540) (lf 1008918473160097820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 16912449620) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 1153040261392826382) (lf 7584194637) (lf 7584194637))) (node (node (lf 10256777027746147745798) (lf 3473749) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339638579221) (lf 112161863598126) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 9372062999808240975958) (lf 65426780905495) (lf 65426780905495)) (node (lf 958563) (lf 990910675210141716) (lf 958563) (lf 958563))) (node (node (lf 1319063) (lf 3359103) (lf 1319063) (lf 1319063)) (node (lf 68723570810909) (lf 1008918473160097844) (lf 68723570810909) (lf 68723570810909)) (node (lf 123160135155916) (lf 5460875833932270125068) (lf 123160135155916) (lf 123160135155916)) (node (lf 136905641238745) (lf 990906277566218266) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 204817) (lf 3326217) (lf 8560081975002093977638) (lf 204817)) (node (lf 3959791659) (lf 16912523388) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 8043699252721969889338) (lf 13893214411) (lf 13893214411)) (node (lf 1071984270166769830) (lf 6124985643284297842702) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 5435957263) (lf 3506485) (lf 7674701321951836094524) (lf 5435957263)) (node (lf 105015240155307) (lf 95669054717996) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192783) (lf 131956428636256) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211047) (lf 1153006176934510612) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825475609) (lf 3473755) (lf 3825475609) (lf 3825475609)) (node (lf 65424767508503) (lf 927837186387722286) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650887) (lf 846758100450377748) (lf 16577650887) (lf 16577650887)) (node (lf 2023603) (lf 7674593214670058078230) (lf 2023603) (lf 2023603))) (node (node (lf 53328528777233) (lf 1105948) (lf 53328528777233) (lf 53328528777233)) (node (lf 17114325179) (lf 1035951066443415604) (lf 17114325179) (lf 17114325179)) (node (lf 17114554575) (lf 7231790286609372577804) (lf 17114554575) (lf 17114554575)) (node (lf 1007675) (lf 990883188224344096) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384593) (lf 3293461) (lf 1153025969352065062) (lf 1384593)) (node (lf 1417261) (lf 1144037459715145824) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 9150566947541339553850) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132506789404841) (lf 990879888481452046) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14027202705) (lf 3522875) (lf 1153049060572987452) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 112161729380396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579089) (lf 9372062994310682837068) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911023) (lf 6494001592850987663380) (lf 16040911023) (lf 16040911023))) (node (node (lf 50029725442067) (lf 3309929) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416516248) (lf 9150566940944269787182) (lf 12416516248) (lf 12416516248)) (node (lf 103971162662587912732344344) (lf 140749300523056) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121147495) (lf 990896381692985366) (lf 8121147495) (lf 8121147495))) (node (node (lf 1351717) (lf 131950321729588) (lf 1351717) (lf 1351717)) (node (lf 11953868503918762827780) (lf 14630469686) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15101305041) (lf 1153006176397639692) (lf 15101305041) (lf 15101305041)) (node (lf 139104664395965) (lf 7231970441589584003104) (lf 139104664395965) (lf 139104664395965)))))))
set_option maxRecDepth 524288 in
private def p41619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4434e8816a4ff0c6493ec6f905f549ee0aa81630a8549e689d876f0d261faa2d2c39124e6169293bc5b30d72147c28e827104da00c293ac339066e486a917c7e30e0248ba939c8ff120a258a938c7e30f2e1bec413526f8fbe0f4c91f526d8bf245b68b689589293269c4a449838dc613643528983095949ae0bb825524d303fc04451838fbe060c8c15267920a23fa4bbc99112ed479e3ef83d323cd107620e865a937f26fc47a88118fb620443a4838ca4cb45cc4d852638a2a1672930c0870655497e3f388050eb20e8a490c92124bb26d44b44929938224a28f8c62723e1496e3c286e7101d191e2068646a42b25bc90a52598d8e02ac8b552579e620694806525589e2134a929c44b0111487626a86650e6144de3f39135075244dc19b8339243949463658842911f26b4447524f9146493642d806aa26b1f9c35b827904f644d2477c99f11dd260e4c189b5125523ce4b288f2a49714542a152498d9a1cc2429c853101d491e370880e930b261435251e98d9e11a4235484d909a26ca4adc4d90e25214e3ee89bf1386214c42689b112b647a434987f0a4071f7422c86c32405491613a86b8a48727044ac52158fba16842cf869b242920563ed8814a4831bb440a515f8fce457a91fc789102525be3ec89bf1386214c42689b112b648fa427c84f12dd48fe2d0859f0d261d043f552338dc21e2440745938ad6150a2c7c6c52466203a193c58f010a164a192c32700fe0c9291ec6cf079948ee37787db0f120f5c408446b8dee1ae2233c46b08ce00c291cc7db0fd6232c91bc7db0f0a1b9c408464b8c4e192a91ac45f240d48ce46587f0a46320ac413522f87ba209a916c24d048e18ea4c0c47d23be247c3a5892790a6260435248c3924e25c4461522b8eb244f48c5824d0c7548a64278960a44f1b0c912c7db24421fac911c9b110a625644df9158a443116c37687db0e7a1d0440785090b39487e4da895aa43b11bc2368030a43711942308030a433203c284c50912b5485e1e186d9057547d68fa89c4a42b1d1c40752138f0e203a908c9b9124b2644492520f8b761b5c404520d8d82136422b80ab08f9482e4d989b51319482689c898aa40f1b6c8db520588b21f6c901c9c3109a256c4df885313621fac3a0859ca4031b848ffc7db102147f63bc86d10c75403e8078f330346391a8fdc0d304ea0f6c17d51f984ea0bea8fbc6d5236d232e8ed89be90a3214446550138786404a8fac9a712e947ce13182d687070e0c35251f1881a192a8f7c0f70651476640b91d905ad47b6352895f132226128b2d165102d47ae0c19166a3d31f742ce87410fdd479e19a838ca3cb1a543518713059212c28f1c263066a0e528f0c5110a81203e3ed880ea3bf167423e89591382247a8eec95923b727044d848c9932223228ecc8c91322271a8ebc2270dfe08aa8eac04f044e1bfc8c548f186f601ac478885b9312216a8e9c3e90841474607d81eaa39f013c12482e3044d02e601d82ab017147360ac8107025207948e5c879239326bc44f51c781c207828e2c11302221d92810c6f9018202e4366809b04ee1ae209ac03d0269406e2a4854f0ec9406680c901b085a40828e1c11d0b5e148280cc42f087240628e0c03d02de02228d1c655088a468a8dfc6570d7146f60f8820ea37701441f7845f083d404e124824705754046808842d0856404a808d01908664042263c4c707de107a8dcd1332372109421184bb07d212728dcc43f08821272899c4c7226546de3f3826f0d7146d60bb8451235946ce37e91b188be1ae27e6c23504763f328d7c03b056a125405e51a3809e468a8d6c04f049602228d5c24106ed04be087816f025d46a613586db234f118c35c51a5810201fc03691a3845600bc21151a18abe15643b2519f888212ec285519d8e5214328cdc051088a02228ccd02d0e1640928cbc2ab065546563bb8380a3270ac48c65191821e04ba8c7d18d01761b6c15d518d807602e2454c9af115146260279188a317091c02781f10455461e1719186a31308ac00d8088a30f013c124822c922726b448947f390a626c43f951858fb223d447e8853109e26c44b0859f0b421d0434987f2a3070e4c3a785a2a3031f843688779100945fe2278088a2fb45f43f989b110a623d44c9838d0d421d428bec6910d2a1d441c6917b932e269c47c5179821a04ca8bbc07d0b2145d6288856b0a8106360c68191006145ce4e088f4a2e31f6c19a8789072a4534408516fa2a617ca8b6c9c112cd142642689c28a07140c0408508a2d7135c22b847ca2d3135c2fc48f78fb623dc47e884d109e270c4b0880f0d36168214bc6c7052d459e3ed83d50dde098c40a9165a29a0e428b1c1270a6145862b585f2a2bf0e941d387590d5a202a8aec887133e21ba8adc7e508c616ca8acc7db0dda116c40787470b39455e3f086d708c6202c3ab85b2a2ab11243e65153a272259a8a8c7710d8a0ef43f6514f8fb6204c40a873d0d1e1fb28a6c9c3229726d447b429781560a5a8a4c3310719451e26b85f2a28b112c34651438fb625644ad8853109a26c44e187eb0d1e203a8a0c6a513860e0e4da898287030e0c0418380a27f0cd41c9513d866e08aa89dc7dd0a26167289cc9c1137d44de2d98763075144d62d9851d0a3e00c2899c3ef084d44c622b840d095944be03e80830655) (q (ReplayFast.packedGroup 6 0x15248e1497d81ee465a1c8c7df072104a601a8128840700dc1014205806e0812100c03704010fee01c83fa87f300e41fc43fd80720ff2058c033016102b601980ac815f00cc05740b3806602ca0a0c045028104fe022813e828701140a1413d808a04f2096c0350259031e02180c68197010c06540c980860322066c04301990876023821c843f011c10f421b808e086a1ffc03907fd081e01b82068443011c110412b806a04aa4bdc7df227d1046024841088270124209440f8092103a20ac0490829204e3ed8812927726d449d485d938221724a2c9c11289238e4e088e2802b262400a490d9312243245cc989117122b64c488ac90cf26244334971931225f2469c98911a521c64c488709233262448c4917933e25ea485c99f121522de4cf88b6910f267c443487b933e21ea482c99f122d23ae48288ea91c3241447048c5920a231244dc9051135252e4b8894a928325c44a04985932226124bfc991131d24f64d389a491b7269c46d4911934e24f2481c9031221255e4818956926f240c49b491d920624724b2c96512fd24064b2890091ab259446a48bb92ca22ea457c965115d21264d78848921326bc4844891935e2242423c9ad108d22ce4d688b28ea326743a8498793361d4242fc9990ea121764c987508d4b261c352406b90be01aa42bc85d00d5215642b806a90972154035401590960052424c849002945961ea86ef0fb6060c131916491ff23fc48289cb23fd49063ed9240871b1f7c1c643958fbe0e521c7c7df071d0e4e3ef83928fd71f643f547f18fb21fc22d0c7dd0b4116763ee859c8b3f1f742cf45a38fba168a982c05126094c1e028930689f31b3c27c52dd8fc64b7295cc7e325714b8e36692e294a31f84528527f84d649fa8eac24723a9475e02791d6817303dc05c51d380a2474a90bc26f242d47ee38191faa41f1f8490753178dda484a899c0512265131e02884c6825f00f409751a3849a468a8c8c03d232146be07c91aea62b025c8c94227809e089a114c04f045108ae027822a845f013c117442380a2108a213c051084d10860288420883f014420f442580a21092413c7e3104d08b6027822ca27b013c89e43ab8fce0eaa2d9c7e50b65455e2dc9156900f1f8440340bf807602fa05dc03b017504ce01e813281ab012c06a5179807a45e20a6c04d029902f601d80bc818300ec0604131807a04c2107c03f041d1016020840487471f9c1d143a58fce0e921d3c7e7074d0ea63f383a8a2a31f648a8480b8fc2202a404c7e1101120163f0880490071f8440152b58d924ad295ec6cf2579211e4238014813f027c35c531399de2d441828b10a62309ec13c8765261f146428d8030a61b402c87a85f121f14c2e82d908706ba3d92324c6e70c914c2613580f301f20be48c582bca60f12d4982c3ef08414c0e025804f05f14c063bb92ff8c761f3c12892e6a5fb1ddc34087cca5f71e5437b867b08394be622b84d7096113e619084f8a5ef3ac4166907ea2ab1ddc8aa8638a5eb3e9c0cc8e30971b3c7c0cb8fac8faf1bbc3738b8c8fab1f543a987d6a5e7391479881a320194bc60ba81eaa5df146c97552ed832e068c6fe52eb8b1a159a974c75f0eb24b9e3e692830f9d4b96674840d199918960dc8624a5c71bdc278873689f31bdc27c87368fe71f643f95189a3120bda92ec6270dd61e3497149b3a4ba26ca971c2190c914b860ad88f0a5bf0c0439d47ed8fb21fb296ec79125714b6e8c481cd05fd4b661808732a5af1e4491748c19322230296ad04b1e5a0d1c86252d388b644ea968cf8d1dc6067470147ef8fb21fba8a4c26322914b3e779819d1c254b3633d8793256d4b2e14e86b8a5934b0c108830105ad4b1e77992c59c2606747cc44f58dee13d439b52c38cf61bcc39951db8a2a167a4dfd1db137d24be4c8892e9bef23d4703819d1f1d23d60cb81a31bed1fce3f988f4a5830cec3b252bf8fbe098c1e8838ca57b00ec01f831904d60af295dc8c911f545ee8bd8750a54301ac95080b2a5731bd441352b78de619724acc9591382259c2f9497592ea269c49652b58eee1a0431c52b398162ca41ea8bea9267079c4998989114521664cf885900d5229649b81e312062292943d28700d54ac60b48088a55f0b8c114529783ce4a5c2c152ad929a220e4d68882a55725dc4af4d7382e635ca4cac9b5132a1d42954d2a915e20ecc57052a9876e0ef45cf52a780d621644cf88d106214a960f19295a52a221a951c94f10f326bc43c52a19b4a215a94fc8a103d14a7618880c7251f23544b28872a393041409f4863a392218a531ca63251e2e4a473c9a711cd265e4d389970ea123664da88d892a3267c4a8529b913a21ae4d6886aa533078c94bc951252b267c4504b339666315a949c97711f54a3e1e88c429b4b26bc4314d9982ea35ce07d808896670f4c6044a6387a60f545994a51a5261d6c35787e70eaa4a2494786810e661cc431c87cf04aa03fc0208089235a014432e8a63143e29446b983b313f535ce6d28d730c8a3662949c75b0d5e1d543448731089a1f32948c0fd01114a3e340875b0eaa1f340bb87cea51b218c4d78884a51724e429852898fce0f1a42dc06b10b6254a943c859133e24c2942c7cd04aa4a0e0bb837e9157267c455528181e602224b0c1770111205e3c385150b3e25844b888fd1392) (ReplayFast.packedGroup 6 0x2eaa52c4210cea141a453c8b3114d528e457887ea9430d740f7821ea93f023406480af293b3694436549b8daa1ae4151863aa93304a4a1d813ea92f22bc445549584d6083aa49c08d0195224e0848189027e221c44954918a9a107a47dc7df291e20464c288fb138e2042a47c7450e9a52368ff914d0719522e04c948981f202eaa43c467287152160a9946d021221bc443813ea90707bc10252538082494aa40cbb716220ebc62b547f927a1e9aa3ec5210ec951ee3c085730a8151e634791fea8ef45ec4e05475866a45f2a39c749071951c6084813ca8df037406d8feca8db024c064546b81d2037c73c50a5887210cc852493592ca24d2a34c85728cf2594339545f80fe517aa32c5150a223482a31cff1216742cc2f890ac97d3518c5f487731a59518e3b5876d179d51869ae87eea8bf01f41c3522b887e48aaa2ec1ef0401516e1da8a8895e32bc41d783b115052bc657883bb154551661df8a82a8af20548a985f8a8ab326426b8caaa8a71b143f8545191964f3a0d8c1b11136250aa27c26f288e5062a26c13304de510aa25c1710269512613783a6a88f1d641d4544591961fc2a21c339075151062b58127287f1444298543d81ea0302a1dc879110950e637e86b8a86f03b406054358dde47faa19c127069d4f86197878ca027135c92c90131252247a2c9c56b0a22164c3b9812727c150c611f924ca85f0f7413a922f0ebe0eaaa16c7690fdd50ae03e8328a85309d41d5542788b211faa12c1270a69507e926941ea847490c44a54218efa204aa0fc9530b0150763ba87cca8374c441d154198db20f0c40254178f0e204aa0ac6c30fe1504e4e489bb102a204c34794118e7a1faaa07c6d910094e5e2b49396a81b1e2460251c98dde4722a05c0ab08fd107637e879b083950261978996a80f204c34e8749072950163778814a807490463454018ede1fba9ffc26b057d4ff613582faa7f709ac35c53f9880212829fbc5130b3d4fd622d86f10965340e2cf85a10a26116c68153f3873e1d929f8c5090b414fbe23386b891df2344477837ca7db1fac4658812a7d70b0424b8640a7d324ec4e153e78772060c9e153e58eee4e429f1c69f0b394f8629893df9276251a5e6c7710ede2f325c5c6ef17154f760c18816a6db1dc49b64b698dde2da29edc56d0a854f662b6852ca6831b0c9a051438ee2450c90a53d7a3ea49729eac79b0cb94f4e3c4939a8f1b189c3c68996a7a309ec1d353cf877e1dc43f753cd8d221faa9e5c85d1361493e92781e0a793216443745938a22164a9e3c6b7057d4f1619a838ea78746141c753c1849608b29dfc6650c754ef60b98386a77701f428642b385661ae29b4c51126d14ee636a8640a76f0cc41c953b58e061ae29d9c5110a594ec613783a2a75f244449e89970a620cfc3d452878876091494384eaa75b1df43b493a2a757270c42687eaa75303e49d3c09923194e6e289939aa7231e4c9c853a587da10129d1d1430b3a1a4c34d87eb1196203a9d0c773132d4e6e3b791b9228616744e1939aa73f25a44b3884d22721fac347880ea73b44e42ce939b8d36203a9ccc4070a814e5e33287cca72b009c19d53938cca101c32d53918cee4e0a9c7d2290b3d4e0e32d86610d4e1bfc9169383044d4e3646587eca7171bfc32d538983ea083a9c3c7ed270b25044dd538383e218ea9c0c3e9083d4dfe99984d7263e26ea9bec925127d4d964a58986a6ab1da43c093550ada44ec203895d26ca196a9bdc5bb26694de637d87970886114432d5377a04a407c2558e80922b245448483faa6eb0934113537382de0dfa9b8c1f9044d4dbe90f859ca6db0efc3f6536b87f2240c03553698ada15029b3c6d10ef2200a9b2c93d0cca1e928aac68522a9100e36984030c714d8e13a82fea6c348a44c353378da24cda9afc775261211443e8535d909a268a9add12f26b309541bf535785f60bf4139822aa6ab14542b6913b26a715044a4895ca6a31a4c3f6534f91aa215a9a6c23910b14d2e0b78130a69309d41d15347a38a04c29a2c0e7254d4abe95791e2a687270c90f91e2a68347743f6533f848a08dc32451b9a43e21348dc533d909221b299dc1412673220c42553378ef218e299ac6d710054cce36187eaa6631b5c2dc8802a65f47743f7532d89ae404a995c6c3263a4ca68ee87eaa64f49941c85325925e257a991c6d710094c862bc85f2a63f213c2f9531d8a2a4c6e22c859ca63324bc25853098eea1f3a977c12718414bae22d859ca55f14b4950c91112b94a763b585790f4949e642b88d5062549de2b987a4a4c7098c1ca523f84ae1a32918c511125b24b44a48540a4570fa42115205908e212a8f2c56d0f49478e22c913a93031f744c051df81ba4a728edc033254147663f292768b4b1f7c2d2498388ae260a8e6c6f123c947263ed91d8a3871f748ef517d8fb245f28dec3172611163e3ec858ea30711648c148178fbe205a8dcc7d924f1465e0cb91cca04300ec810518f807e46f28b8c03b231d191e3c58646a2931af4902513f80a246e2898c3d322e1404e37491308c93189c3244d73828e4bba47ac1a511e927063ef9148936b01148e449af809e4aba4d6c2551ae5269e3ed91da934b1e54975499f8fba498a4cec04f2455266e0b4837e93331b6480949938fc648c24c8c3d123c5263e3ed923e9313))) (q (ReplayFast.packedGroup 6 0x21409a55c381c2023c05655c182e21662a6cc08529b156fe07d95bd82da07aaaddc083026956e624980baab6f025406a55b58c0216faad9c92508f956c60b68134ab5f04fc956857eab5b043c09955ab81b24932ad4c86b018d569ea7c889cab4b0dbc54a55a386de3002ad0c0250175477e02382cd23bd567e0a9813eab3b03541f181d8ab372434444559982ee0e22acbc0e724f156560128130ab270e4cac8c6a30b45563e9508530ab1b14542cf558b92ca215a4eacda50159274e4e989d50111562618f82590e65561e0b78134ab07111c07c848f0a1953ee8a5838ea9c703e4a7154b590b2015a9a7d34f061546960bb808904aa094415e4ebf81f2141275bc8b310953ace18c87329d0b09641bf4d5b80fe07aa53ec96324ce0e3a53cc45b0b4129ce227872d14b703fc2854a018ef2202a4e7c6e10efa47fa029c04500a639ca42dc85b0afd196635386ad05f5195e21783e70a4e104c2c0891912a518de8c785658daa18e22aec16b2969014e0248eb70ac2014c0238e8d00923adc8d18ec30aba3afc2b28085010e10fc0a68eb3021a39a43bb852714e61e8c1c38e9e8acb157475f80491d6e011c74691a31d8615940a6816502d239a474f87d50f4629cc53c85270ad63acc53e85d527011596029810d1cd21ddc02980471d1a53ec74f87a314e6280429383471d6618dc742455d80923adc029816b08861ddc2ca4053808e3a340248eb71ab6014c0b585550886053401695130cb2108a029c0471d1a014c125824d0faa3a7c75f8a5b1d85014e6ad80491d6e011c74680531d02059c2b28e9f0aba053401595130cb208aa2aec0471d1a059c0248eb71ab615740fc822b2b060e1a2b2c0531d02059c0238e8d00923adc6ad85650ac205348d286592a2515960298e8102ce011c74680491d6e356c2b2822b005607e42ae814c8acb3afc0238e8d00923adc0268d5b0caa1964ac18ec32a261e8c0a689cf082e02222aec55d0aca1d92029c65700a5296e3d18a5a8caf01242b08eb680b3227c43c812880a73afc0238e8d00923adcac386430caa560c0298ec280af22840f340538cae011c746805300aa016402b94fb1d3e1e8c0f388a1122e19baac3c0471d1a012475b922b2316468c31f5585821a05940a655838caa19643e64657808e3a340248eb71ab617bc2f88ebb088212eca568561098e1094016802f0caa195c0a6808300fa089c8cf85050d9a1ccc16e956eab0303dc8c64e879d0e0b3c16a905a9d0f3a1c165957f839a3a3a743c1cd1d0d55f612482570cc151ee28a947aaaf70cdc13c83a2aaf3198c9ba865aaaef1904129863896ab139426f8b549f373e6c70a819d1ded55d636d82c0aae705c48c8557181ee03fc25047b18f621ef43b255218af21df4a9085f6aadf1c9c38f86b8aadb03ec97854ef82e653baab5c78923fd5496a9289a0aa934b34961956704925522ab4c7752831559e379867b0e614bfe3bb868125fd55960e783a8aac726843d453a38f0e14549d15561a452272498b5341a6824c7239dd38d101d1ce639d86a70e7144d636684fd0e61191e31386468b5f1d8c2d385af226a0eaaaafc7eb23ba4baa8b6d16d264155763c0857326bb1fac9ae87a4aab70cbc3c7885caab31dd44149330aaaf26e44bf870caaab216494f555388ae12b2aa8c6650e19553e04b83a6aa9b44e492d48cf81c60c2c0568da5119d552e46c89a2aa9303fc1915547a3fe1a741c6554591b624f44cb834f0a461ea296fc6c7124a230423b829109aa4b7aaa1c6750de61cc242fc98510bd5506197885caa7f19dc3e9553d881a4c5c4e3953b925e12b2a9cd2eb2a6f48a44dd87f0aa6b0dac2b487d0aa6707fc32055318dc21afc272870caa5f097c1c6552d84b20e1aa3fd47f138954ae89c91feaa531d743e9552787722a1aa92d139101d548e3b883b30fd954868a9880ea4134824407551f8ede1faaa8ec1170232546aa5fd4bf0809546e3df87b30ec954668e29500aa2f0b5410d551581b60782a1cc423083e46eca1c55138232045c3b2551188be1c0ca6a550f923a21d2a86c0df015e219448284ab081d542e2939509820a04b2253c6a70d62128224fc4a70d56127aa83c49b09161ae2452c0e9114a13a2a82c33704f20ea2a81c42b07ce04aca6983f8aa0305b409854ff85e25352a7ec645043953ee0b4824b070953e6441813ca9ef00cc072884a899f193426784208aa719442a98422a9eb03840198045020a215443c94f0a9e71ab435b84a2a4a705cc0779252a9e3068c09554ef8f8e0e22a76c107032e04aaa75c91d111953a629383e707f152be04694af018d539e043808506fd539607f850ca9c7124c28654e181f2142aa15c0832855537e09e8011043553760b981eaa9b7111421254d9810207aaa6bc6a70d62128aa6ac6db27f5534e4818880a9a3220c4da54cf810e01fc28554cd81f60ca404181eaa40b03d497842d988622162132c0ff0a16021c194426188761c2c16b82d904c2099406f9204a997121424a86b8a99308f401b804502aa4932a63c15d020a14f40a054c5897e0352a61c11b012e0e7c0ca54c192ee217aa5fc59109de107aa5ec11b0ec952ee082812aa97318cc8e254b7848e089aa5ac555029952ce29c8590a9631f2c1c254afa93a02c2a56c4bb2957158420f54a9884219d428554a7812e) (q (ReplayFast.packedGroup 6 0x529403e96a71fca065c3da811b1f415a9e03e960d01fa389423a90968f6b35ec0cb8fa1023a1ed43b254a582a201740128019233602ec0b98e2529ea3f92267c445003200b46bd80d7233605cc7f280e101d2036c71290971d1e0a8c25f84cf29965292b52c655261604f21bacf0b231e0dd484c964b0cad5a7e0729096ac97054408183e70a4e0ff48cb8906ab37040c43b91979106581a1bad18f06ea3c2c22886352126465ca74c1370042006401580d7011205dc0ba908726163f941ad822701b6592a8cbc3e702a2011409b803500ba00ac425806b1226240c1fd8473232e53a411594b1261553a622886430cee104c29c8594a32f114409b807d02ee421c985835b0456089c84886430cea0bbc2088e8f095212ac2839096a31f10ac32b43759e160544022803500ba0dd484c84510c6a424c8c79087232e53a484d85fd064e1e7c47854e98042006406b808902ea3f9407080e901b6389484b8e8f0c0a130c75f94b98926426a8cbc3e708a2011402e81030042006429c8141110a22244848919249a103c06b84a9011205d42c48fe501c203a4712909707f611cc75f518f88a2011402e810302ee1f2cb1a968b01ae14e499d47c1a9d6104a1bac3750caf18d4849421582a2011402e8025089e112c84b909329ee53a4712405d80d2463c7b28215210e091484e805d088a114422590952132424c32b8f0b2d3e0db41ba4657842a421c122909d047a40cc11b905b046200ac6bd865680bb08548438245213a08f4819823720b608c40158d7b00ba195e3e094b880bb0854843823720b608c4015805d0455194e8ae813c86eb149c1f394c72b360ff202ec215210e08f48198245213a18d48498f0b046e416c8c78f6500ca190c32a909500ba4264b4f853d06ea195a02ec215210e08f48198245213a18d4849823720b6195484a83e70cee194c32186331e16463c7b2806100ba35ecb528595064e05d42f78fe52d4e1d9408e9196ad4f0854843918f1eca018402e811b232f3e840cb95fd06da465ab52d18f1eca01a403281030a72104c48e888d027d5a8e0ba960cad430a8ca8380baad3f0f9c03480652a16149c43e890d07f94e46321822aa32b416c3e0c653045508568ca8231005600b46bd87c1042a427411f82392066416c10785650456089c8eb86d5272209ac1c282bf0d7202142448404842b1f048ca9095231e3d940348231005635ecb4e90990a7a5a7c115905b046640cc31a909307ce5a84785852707fa241c489888308260854a6356a182de47143dac7b507095a7e9c88380ad3b05dca5847c1a32a00ac3a9969d0f820e02b4ec231213a08e482d822b23ae196ab4dd09b092e38928cac381232a5a663e3909ead2f19541155195846200ac6bd909d047e08e4819905b232a083c2b2822b044e1b5413596972cc1016602c81e2ad2f0afc24491bead2b17c484b84410976107ab49c22720b55a462d585c0ad1f125c712968d833a5962b45c17708a25a26b2285968acb159410756878f92427ab42c19d1c4a5a0e07a9681892e02eab3cd6791c4959fe0bb87cb08a21652ad3d5a703c1463e118918f2cfb266c843567b804200642239290acf311ccb3bc0f50175463e122909d046200ac11b905b045608f48198227231e193c0ea81d327f959d60cb8fe4ace70e143db87c32a2559c609491cba3960782b25d64b1d1d59be07a918cacdb11cc23a966b81763892b34c6332a25599e115905aaccb149cb31c405212559861f4843f0809597e2478504acbb11242c8565b81ca11d40575659811e02bab2bc42d081d4a960a992a5027d595612c8088aca70554122813d2ca30decaf9c8f3111557460a895f32ba1593e125837eac9b023406c80c8ac970bbc84856498d02591e3648732a5bb20bc96e56458c0e427ab21c105008a00d47f2807f2c8604b40f3889d1142220c42c95d106da0e14843564390f2227c0f35641812a03b405d563f87b656dab1ec253233558ee086855cac73188484f5637889a187c2cb42d980920b62b1ac01900420222b19c1f5067558c600b801f011158be03e962d81021662b15c045249d58a63e4945f25e125ce4ca89730c95524622684bb2921589e00580aeac4b125c20256238f2a1e4c211562180920f9c9b5519d889e185c8ce561f8dfa1972a76c15929d9587604c809b0d71577e226816b2bbd586e16a80c6ac33091c8c7561789560322b0ac07f010e02f40148404ab9f00d4ae75613806a057421c95ceac230f9c3228410ac1f03b48c6560d807603d4044560b8972131435c560985c20ba435c54e98852020448394e908e602eab03c53d027d581607c8485013602f2b01c107068e04a214cc28701610a3e14786950531580642b88f306ed57fe01b8157008a10f4a1855fd82a60424952813cabf7186c3fe883eabf308f41ad8376abef133420f5177810245daafac233290557cea1d812aa96b039ca5a409d813a0b8406a55f183c657be8e5812aabdb10fc2669380a2ff03fc8bf55eb807210d492655e9888e579e2468404abcb024c06348f591ea37440cd8ddaabc70aec16080f7017557862d585beabbf15442c855dd84aa266aaedc0db2909576662795d787a63002aeac34502b604a2ae9c1512ba3041409e55cfa49a21f409555cd913e0782ae5d4d11095572601f803b0581571e0429594ab8b) (ReplayFast.packedGroup 6 0x4674a8942159c4a0854146c0e101b23f94141c1c31d1d085671280910026040c785918f06ea40cc02e802d2b9e10a410a8473050610d4b3142839e160dd481980131c4a024410a8473231e040c02e95cf085200b484c9663005a10ac219894f212908568c7810300ba573c214812b10fe23cc43e8867004200640168d7b015e023c0468fa11d1e045408e811b1eca1d9410a90990aa64254216909701e602240bb9087068e57e40e59090842b040c02e95cf085204ac01696132b36425c84a84bf0ca21082048d18f00260dd48198f0b006a01740818021005a35e46bb8d7b042a42640ae85270a52148c849909b089610143188473091a425c0728439249a215442c91db10fa3694498828d050604a405783470682023c0468091210e3e84747811d0236494c3b28fe50ef617c442f84ed0dc613a210ac01306ea40cc785909b08a235ec10a8f6502d613da10ac05d0206054410a879f06fb1f2c8438347025221fc479837c842b05442288035020604947f280e1042a04a41a3908702ee54b210ac04508a20174016887710fa220c92682150f6a4254215842d2126579c84b42158bfa1662092c61502ea1662009c37520663c2c6bd8013024a049c26790a51c4a06747d0909b022a047408d8f65042a465484c861502ea546c2cc5195842a011401a805d005600b46bd85272cca424c24690970c62039421c876510aa22a4afa9194a14b009401080f50176161484c852721262f0624b909a8b0b1144b5144cf824a00d402e8103004a00b46bd8fe5032e068c7d08e252136045408e811b05863d94022821501524264a8d96252126080484b8433249a228c444959f0a720c9c2f781e6840303e4249948b22e102a62939665092e424a009c37520663c2c01a805d0206009426786571eca05440098fe5032e068c7d08e252136047408d80a92132080484a82c30b0a10e421a909721261234a44458582a2011401a805d020600b4926887d12a62224096959f068e14e484396950b0a15f63cf83808587035c07494a70926425a100c045085e14f4b038889111a49344ab81df0afd02a67f28151008a00d402e8103004a00b46bd951b2c4a424c05490950856080405d807d01ae4934b2288890b2e14e4acf4201885611cc249962101d2425a054cd7b2a36054408180a90f6a05dc442908710f20d1c09640a9805a589484981512c6a166406b80f90bde425c219964280273c2c26786571eca0dd48198d7b00263e8408e811b213602a4b1a82012132546ca58420181fa425c06b8151008a00d402e81030872493443e812d068e421ca77909e81533c2c1ba84cf0cae3d941008e25213605440229033006a0174081802b00fa05d40b99099210e0d1c096887d115a02a4a2e905b2b365a5c84a40a980ba02a4055924d2bd610e48499097091a18645df850d0afa1a045e042b985721ab4161420182a240cc02e8103004a0084015960d01ea46340b9917104fe421c1358347025a21f4456945d2d25004e32b8f6502a201740128021033a389484d960d01ea463405d84932d0a05d40b9827f08e6425c8499099210e42941a3950b10fa22b4486820100260fe232bc021022a3e840cb819d1fca38940b3960c899f02042148445089e11442259095212e4264849815d042a3d9408a84cf2cea3e8210ac4512132057422290950852040c8cb8214899f00d402e8025022a3e840ce8e25037602ec74784732a050dd6785803500ba009401083751eca04547d084cf0cae3f940b394a529e252a40ce8e252136583407a81bb0176124cb4284451d1e11cc84b9093212a540e06f9620a9e3059c6bd86352126149c84c909b2a3a1144a58c6150b3152a678583751eca52948c786571fca059c267805d0206009401080190c6a573c84980d70112466c2279095212e540c07284732cd552966bd815d02b64264843951d2cd246762ab968aa31f00aca5246578cae0dd47b28021003246748c79097089e05160a28088a94b012402390952d2e416a8c7c3751eca04547d08f0b287242640b58451231d50e6074819702b2040c29385f12be1467678583751eca04547d0819702b2133c02e8103005a020403e80d7231e426429395cf0092010c84a8e8f0ac257da8c7c3751eca35ec27bd51d0aa21652267c3751eca00b4214918f212a18d484984350866426484b816b0aaa58d420f84f70b210dd60168375212a18d484984cf086a10cc84c894fa922425a1fbc08d0346018c6d28879015e0fdca78458982ea03f4b1a44cf86ea42547858151008a00d402e84cf0b1201f406b884b110652c4319458982a2011401a805d003200b48cd87b51112162492647b582ee18ce2228137020600b42a696a5084516260ba8fe5088a03a406d90971d1e12fc20f85892951133e1ba90950c6a424c2228f0b00564264293820f099e421c319862f0a4e11140a88045006a01740818025005a35ec3da83ff120e24244818883129e2154440950b233a0a8c05d94390a7205041b78580a33b389415f80e501b209ac84b94c51d1d1ed601284730176389423a909b212e467484f46338a4e0544022803500ba040c01080d7109601ac92695cf1106255c481887d07fe542cb538fe50346389407c9097027a17c41b78584899f00ac1078633088a0544022803500ba040c01084cf00d6573c48183ff08e6)))) (q (q (ReplayFast.packedGroup 6 0xb46bc8d770f460df429485232cca0d7c84b8581891a426a1afc04501ca53dc42b888312ca0504337867306ae0d741af86df12e50df609592a30b010bbe1618f65008a004c84e81e9213210f41468f0b00ba040c012802d235e0bbca638885110621e4095909b2d023894a7b9097088e1234b3242ef9e16004c84e828d03d242647b28045058646bc21e803500ba00ac8ed837d1c4a0bbc747885b212e12ac06f841524a72474035485b804a216a177cf6505de416c1b181c121210bbe0098f65080e00ac8eb822b044e0bbc32d90910f260d6c9de908686fb00ac009909d1eca07a484c828d1e160df4113925301ca036484b8e8f2cf60bbc0b9909106b6421a929c045087a00d402e95ca86fb4c2c1be837ea3b7190c3229666a35f10f401a805d020600b404080d701ea03bc16c95cf1c4a3a3c4328651acca0234229c473015d0b0e7b28045002642740f49099087a0a34785803500ba00ac32890950a7a0b0c7f291af2126114c06b80f501de03f416c884b1c4a3a3c84b886f122612aca498415058a1914b4951af83d24264009909d087a592c7854453802642740f49099087a0a34785805d005a114c84b967b088e05cc84387a32136186424696650a1a1604383946712a9216e24780ba88a7004c84e81e921320a347858045087a0174012909b2d023894a6894f68587427484c843d004a068c85282c31c4a426c22980812d0119467b280250ca20204220843f212e424cb36885b178303a41418fe490b707a484c8f0b0a4e0114009909d087a0a3401a805d07ff215448483fe8507037c14146519eca0114009909d03d2426421e828d1e162f0429c82c30ca23f92161c03500ba00940168197034642947d08e252136425c16180a90be2216a328cbc10a723d940228013213a07a484c843d051a3c2c01a805d020600940108019027e2224446924d12ae035c0448173210e1e8c2c085272126426cb42865097833d945e0802d008a004c84e81e9213210f41468f0b006a0174444924d232b107c25d95f7212e037c7474bc1805a107c2548f65008a004c84e81e9213210f41468f0b006a0174081802b027a12ecafb90971d1e037c425886b28da03347d082c5044e416c1b18589839e42420f4c28d00264274785803500ba040c015802d0b123f940f4909508862f0484b80e90876465432b8f65008a212c4358883027e04f429c841f084612a437e91af044e0b1406680d31d1d46be985865d02ee1edcb445195802642745e09097087616247f280e903d242542218569051a3c2c01a805d005a153420f84a9232a3d9408a8fa1099a46767478043279251b28cac0e9006a01740818d791aee0114425924d2b9e220c43e81290ee604fc09e85110f1e15041979364a31f228c0f14bc183d2217c84a487f880a11cc247949f1c49217e016949083d30a34009909d1e1600d402e887f212e113442f8f6502d658d406b82d9114207a4aef485f804a3c2c2c48fe510fe425c852844d051a004c84e805d0206008400c802b1af6217c06b80e129d2036c0448e25027a3a3c0bb888b110a421c45d887902520d1c81991af041e0a8cb0595b7058a463c1788bc0a31f1134a6585070a0a1874399485f8b123f9443f9097004a3c2c42f90a58346389484d8e8781f256e25e0d05b0c8a0882545d09f129f1eec3d7951290ff004c84e8f0b006a0a3402e85891fca03a416c886f0056217c0cb8fa1039a073c74790910956033416282271d0d217e024805d00264274218828d1e1600d42c4924f1fc91ed60cb81e283d317bc2c48fe5051a3c2c32b81e88b130a34009909d1e1600d402e8375212e16142c490948ca306e47d045898372070c7d08e8f01be024c25582d910de03222c2c44302ea15343048590812304547d0803500ba02440dd8e8f01be13de16c886f28d90a36785814f02a205740ad8f6521320a348434375889a1622146cd7b2ce508563db85572d11024625581d31d1d004e78580210122004c0ac815d1fca161484c40138122463c009837520663c2c01a805d0042006410a828d213211442c28fe509ee0224b4480d701da03e429c8e8f212e18cc4da8f65022a15547d09095012610b49e496168c67220c44e81e30bde166227bc451231e00d402e8103005605ac0bb8f65210e0d1c094887710fa21fc4358883115a23cc31995f9212a424427b865129d2089c92682c505de3a3c066840913691946081812929f221da27bd48320b50a3604880131e16040c0168341025621f4486828d08e62f04849843507fd0df60b3817326150a367858013231e024401683412b42017408180d701f2584c84b42158122004c1ba90331e1600b410a828d21320d0629390932136112cb12428d8f3e0174081837c842b0dd400996991e1640cc8438347151502467858013231e38940488215068242640ae8103025621f402e828d2bd618c48494341a31e01740818021003211443df863121260d047b28151025621dc44184f701125a2406b95cf0856153484a44f782a201740ba87b51fca425421594f4868311448c7805d0206008400c816b0112035c1a095cf08564254267c5552d110d0608a8fa1011e0064228802102d60224033815902b63f9484385892d4e03bcb4590971d1e14e42aa909507ce543210acf0b1af608540a8815d02b63d9484c90872a3a) (q (ReplayFast.packedGroup 6 0xb400982831c4a0ffc01c9093000a03b4291400587fe0014161909d005a001c0888113002600247f280e9021e3e840158e8f08a642541ba84ab10de24148ed841088a70ffc01c9093005a10fc20283ff0072424c02e8007021e3e840868f6500123f9401681110226004c141969a87ff00b400381110226004c0048fe501d204347b28153021e3e84022805d0206212c4358883027e14e41ff909508a63a3ca3684a92b8a107a2a9c4430111114e081805d000e043c7d0810d1eca00247f2802d0222044c00982831c4a03b40a9804501d2212c1ff9095110604fc29c80251af6133405d918d2136109cadb849b04d6122c37f86b887ff001c0868f65020600247f28153021e3e84441813d10d60b0c074802b080e581c84c817106ea3a3c0eb909106b60d8c843905b23ae08ac32d87b7070d0dd60499616858700b400381110226004c0048fe501d204347b28153008a01740818d7b06ea212c44182c3027e425429c9607213205c4228951b2d110dd601c8037212618d481942c3888a040c02e8007021e3e840868f6500123f9401681110226004c1418e2501d2054c010802b10d6220c09e813f0a725a5c20f930b09524704a3680ed1d1d004e214843b085a427400990948507066401980e902a658aa009cd7b086610e484982c3213100260038113022200840168d7b02da004c84b80092c6a58347128283087610cc21c842d213a424c84c9095058718c42a987648507043c7d0810d1eca03bc747808f0066035c022805d05064254b0b886f10b20554ac390868507043c7d0810d1eca00cc022805d020600b42c2909902ae212c435888303d351b409f84a90a72107a004c009010256f400341458f6e1f0c8e24009801258e484c40098852004c84b8007021a3d94022810f1f420174015802d02ae002484a843f212600e40a2853906be212c43581c3038a3a3c84895e5058a089c049961b20b5051601c810d1eca055c022805d020604fc444828324990026003810d1eca055c0099097020600240029197021a3d940ab8429028900260038013212e07a4849844b213a04347b2853d02ae10a4040804500ba009400494f7051b148c71241e9821a3d940ab84290206465c01c810d1eca055c0a2c04500ba0a0c4254013800e05b40868f650206008400c802b06ea03f4b3d90990112424c0ab8429089e110484e90950a7a0f9cb03888912324652004c02b12264652003c05d0206009401080191e1600d4009909d051a07a484c843d058604547d08d79028a059c003909701fa59ec04490930882149c84a80492c42573c239819d2cd5001e161814502ce07a484c8f0b000e149c84980090092010c84a8e8f087e03bcb1a4009804a3c2c16181151f4205140f49099000e149c849909b2d0a35e4009909d087a0a3401a805d005a21546d28009010203d4b328e25028f11ccb2c40099e16040c01282c3022a3e840a281e92132001c293909321365a141468013213a10f402e8d79006a493443e812910aa369401596811c4a023c056827f041e40cc1a3967c800f05146bc82c3022a3e84009909d03d2426421e828d1e1600d402e8025000e195c0ce80811c4a426cb3b81bb2d0211cc747909300860ffa003c2c3028a059c6bc8013213a07a484c843d051a3c2c02e8103004a008400c95cf025601240218007001221f484a8e8f10ce24340778089087e424cb2d967907f105166bc82c3022a3e84009909d03d242641468f0b1fca051484b81472872424a0a3c1151f42065c21e805d0206051cae780490086425474785612bd9051e2f881151f42065c01a805d028e10fc84a82d9253d051e84d85f1022a3e840cb843d006a01740169665015211cc712808f015e219443482d9126e425427484a92955051678582c3022a3e847f281971af2004c84e81e9213210f4146803500ba040c01681451c4a023c42d8447028e2154ae78da508a659920a3c021003200b40248043212a3a3c25f80f3083e051c044485b9af20b0c009909d03d2426421e828d1e160174081802d2126149cae78049212a1104a5641459e160b0c08a8fa11fca065c6bc8013213a07a484c843d051a01740818021003203e442d90930a4e573c02490950882051242dc0f910b546568ed84129af30b0c5e0c1d31d1e215e06d86df837e3f92328c5272126426c21f966101521234b4f8e248a53110425f841e85df15841af42c3802642740f49099087a0a34785805d020600b47b2804505860bbc84985272b9e194429c853d212a0d7e8ca84411782425a177c2c31eca004c84e81e9213210f41468f0b020614a41778fe506be194609594d110ed0d7e21e86df0a520114328835e8dbf011401a805d088e425c07485f12aa9194684d843d006a01740169665015211cc2468e25212e03842f894f705b2493448988651262254c05784ed0b06003c333841286bf426c21e8529008a00d402e802d212a10fcb3080a9091a389484b80e106be17c4926908712a615f42c14529808a00d402e8103005a14e429e9095087e107c8ca84a909762164ae79097126215acb32847309d10bbe01282ef1c4a03d4291d68121350bbe1779095087e0b0c7b28045002642740f49099087a0a34785803500ba040c016835f210e05ccb1a80d701de2154ae78e8f1b4a19421afd095087e10f401a805d0206) (ReplayFast.packedGroup 6 0x19940489095000a021c0168009023216243a98d1d0f46421c128863e8233045c84c80071eca043478580050496091c84390330f460d1c5e94009805a00140438091212a107c21186fd022e426433280130226001c7b2810d1e16040c3cf962306fa1974004824b20662f2c1a39086822f024484a80071eca00140418087005a35ec2aa96892c461ddca894013800e3d9408b8119000a020c043802d0026425c10a909d087a10dc84c90930aaa52fa10ac02d000e3d9408c81170026425c089810d1e160014081824d04a6096482d9033210e0d1c10090990b0204b443e88ad2be908060038f65022e04640028083010e35eca8d84ce8123001c7b281170232001404180871af60244217842b08624264849909d2a3618c4b4485572a25024608980071eca043478581151f420014012821520b6091c126909d0c46065c0ce8fe5213638941008091212d188e0038f65021a3c2c01a805d0092044c002821520b6091c819824b210e04547d0960310fa2f049264215842a188c7474009800e3d940868f0b022a3e840ce80091c49188e00381d31ec908560038f6510ae001c7b281151f42024c0248113021a3c2c01a805d10b221bcb0d81d52121044e0038f65021a3c2c0028083010e35ec0ae815b2132421c10a95130f861544b444007800a020c0438d7b000e14e4089815102aa055c785908721320514b444113800e001404385390106044c84c96890c461ebc84f46238c46421c0038539000a021c041811321325a243cf813700ba040c6bd8633049a094c3df930b20664714785834706f253e4476467fab1619ba319c0070a720014043808302264264b448d7b0c661ddc2294633800a04dc04186330eae1d6409a811e8c67001c3118539000a021c041811321325a243e786070b21188e0038539000a021c041811321325a1cb444589883e587c2114453823a52f2089c0070a720014043802d0a7a425420f84cb0846044c12582590cba588c1c0435f811a114a089d087000e14f484a802d000a021c29c841f0976425c21c805d008a0d7c0898fa1021e3c2c01a924d1112040c09e835b0b11044e003853d212a00b400280870a72107c25d9097087257dc74784a906be011409b805d020651b4437888710b204f401b903304a2091c98540078226001c7f286330c46427a2c0c005010e00b429396650b02424a319c0050a47020c6ad445381b202ba089c0071fca425c089815102aa055c78590872132001404380831af60514b1c859883d31b4c31d4113800a044cadd8f0a83cb0a8c35c411b87ce595a089c035008a001402e8113115a046c926843b213a0934129825920b640cc84381ef028f0d1c102411b81be3a3c00381c31fc90026002807f004a35ec8c696a12135001e022805d005a054c0038fa1023a046c0878f0b006a002484b80e90026572a089c889136900260038fa1021e3c2c08d811d02a6011400280870206009401690a52b3e22144448da510f204ac004811321261014239848f1c4a0384057808d2afd044e01a8005010601fc043805d0a4e426484d8611299e14142cc84930d16389484e80e1086e4932004c153004a42944448035008a0014041808700ba00b46bd84a909863a3c06d887f249a424c21a843721324274a8d8632800f054c02281032b3e2224441889d000e3a3c0048113212e051c26180e11c4a054c0f481e487ff07bc10d42c3a99602ea0f4c5ef000a01fc04394b90a09051e0899097008a054c081959f111200240038e8f110a3694002808700ba00b495285ef028e424c01c924d085610dc84a909d097e108433f94ce828f17bc002807f010e130c2828473091e59647124113808a054c081959f111200244428da5000a021c02e802d01d2426c01090932c4a38940a38404804300e4219924c8013001403f805d004a00b40cb81991e16389484d81110226148c05d9093092600e484b80e90011001e081959f1112054c022800500fe0174012802d01b6001c0cb81991e16389484d81110226148c05d9093092600e484b800980264932003c0db290a12a4081959f111221c44428da502a60114002807f010e017401692a50bde001c84a841f0a9a42642f895eb212e424c84d848d0a09001e2f7809300fe021c1ba90970a0a11cc05794b91c49001602e8103005a001c0868f65008a00247f28153000a425c0108e8f01b607a484c801901f2389401983ff212a114cacf8889249a10ac161909288a714e4302917687ff001484b81e910be42620f4c45300123f940108e8f01b6001484b8007021a3d940a9810f1f42011402e8103005a0ffc84a909b2bd2424c01c84352bd6212c444886b03d1195e254841e87ff00247f280211d1e036c003810d1eca054c022805d0206581c44495eb07fe424a229c0091fca008474780db000a425c003810d1eca054c022805d020611042268447212a426484996072bd62222010c005212e03cc0108e2529725902010c007000a425c00c909907fe424c0868f6500123f940a9810f1f42011402e8103005a03840cc845303c657ac444813f2c0e14e4b4a90948033008400c8171089a0222229c3ff212600e4003810d1eca00247f28153008a017445088a310b257ac214909902e258d21ffc005212e00b4161d5e9213500160048fe5000e04347b2810f1f42044c088805d004a))) (q (ReplayFast.packedGroup 6 0x112c202560f87d61012b03ce2503323e82b01c06b126e13a2afcc7770cee4f9431d863f087e0fa43698404abef1e042b687a8abe319940ff863aabd73fc478881971f4919fe21d867eabcf3c747d5819d1c69577e028841b0061566e07c828c9b1f093cacd4d8d9b1e363442e55d1a1a63c7429390ccab970afcb2082f4ab8b144c2d155c3857e59049fe55bd80fa0352addc0ff06550fc61f88520ab731d8c1cf85b2889755dc043844b041e18eaadbc49f0946010490d55a99b12268c916c7dd0a2626528a2d22d0c764514320559b81e20caa4b9c78f0c4e10344b9898706c6252c2a355778c8255dc107558b863247ea68ec77d0f0e34728c1c27507b60eaa352c4590d4a2614933895f23055626909936f8a2a4dbc4e1557fa4521682ab5c097017d45fe2dd917eaa9f1b3c39b48e986ca0b5c46488e8aa87118c903553d8d9e54be13782baaa5b51fc4e753c993621a749e452c9a5924b32a8ac26b0d9e1ae2a89c445083d543605f80992a9d497e36c826f24bd4e369c691feaa170cc41d7952eaa070dbc3c187a692e7189c4b9541b8fce506a4c0c459130145063ed9140a8731af4a1c53eb8da64faa1fbc15907ed53f60ac95f0a9f310acb1053118fce4c424c1c6bf1305470e22c91c2a9071e24a4153658da64d92a7ac07d232135ee21e8d7aa54b042495247b582a61ed2a78c15f2a2953be376953ca91f1a5ca4752af8a264abaa33c33528cd517637d945ca14b055c85246df809a1b7aa74c15b2c050dd606f83748533038c14c54d1886e5842a63c1572c0d52fe3109628a97b1b3cac4549f81b2527aa5dc1572a1552e611c94fca8b70ebca2d5459877a51628d7c0f7235d12f622284bca96f05d4b1b420188ca0802a58c0ed2c7d52b630295dea9570964b4e54a9849a5a5aa52c4492c49524e0cc95c28c8f1ba4323546f8d92550aa27c3c3289d51ae06f946ea67f03aca354d738f0a4cfa324c7850c9126d63ca8d72935f05444da4999849226ba4c9c26f1331264637a899293131f7c4c8497d87da2622466c25512f90c4606e83112b522332319c8350c65524604a960ea91305b48c8409d81e20272029c04300a5521607695b6a70310fc9c0530788824c1a528c6a914a147560f891d4a3a710fc8e9548387a623fc8f3546784be0f4c1c6545d8f2e55e28a0c627228248daa1cd3ab2ad54ffe0d18f14a7970c649ff53c9a2e60e32341c68308054ef60c185a0a6f720ccab453658cea550c2468638a61749cc1c952a38a1247fa94fc68f0d2a5232948c4510b31258612a8960a3b71bfc32f51af849e0aa4195519d849e083a472c99511ca0d920f4c1e90809465e21c80eb1095465607c80c0a2ff1b5c4055131888212ec21250a58a7a04240a050958f361982849c087010a089c015814ca12301140ab8858a0b708e40f782029ecb1ddc31d409f81e2035404e809e9d1f12ac06f886510c22414435840f001e032a6bdc2451af3058c42c4d5b8d9e1cd25e5c0f705192f0607e81ea951703e424994a6803305c400c813094031a9c35982ba91a7234c451495381fa4bc2456c25722fd21fe05180a10d7121ee07e850c897b193425e842090d30fa4a48486783e252da42fc3e92bd1216e261885781e614123a9c6f708be1b3435c46fd8d86116423b46df82ce4a4232bc70107c2209a329c45708ed194690587128c671dd49bd4631a6da0cbc9e546238eae1d743e845898882108217ed46d0212194a17ac2fd0d660bd22c0c6d11401155e4e58814822f045c24e44cf8da6128a1bec77707d21d9419b803086830ec41c742ef81ea0a3604b918c842b1af4a914201816a09c4052411984c644c208bc6db231a127a089c6f30cb502a689c931681230414ae8401382a252ea004d24d000f254c2c140059af600140438083000e3d94004853900264264545968880bb03a4aaa4013801214e408980071eca04347858035022a3e84002808700ba00b400980910b0259942b5909708e6426c0548e2501ca5a34432886910b224dc02484e90cae4252009c42f00264252048c113000e3d940868f0b00ba040c04890950092045c5e095ce822f001c7b2810d1e1604547d081970dbd024600485390226001c7b2810d1e1600d408a8fa1000a021c02e802d083e12a4048919d005a001404380090a7257da048c02d000e0bbc7b240098226001c7b2810d1e1600d4002805d020600b404890950026002484e824d04a6096482d9033210e011c1a38117025a085443e4117800a002484e824d20b6011c0489095040242640098113000e3d940868f0b006a04547d0808700ba00b432883412cca215471284731b4a5a32004c091212a004c08980071eca04347858035022a3e84002808700ba040c0168117213200248498119051a0944123908720b61e8c023837d0ca2599442a847321363694b47428d8012424c08c81172132024484a80130226001c7b2810d1e1600d408a8fa1000a021c02e802d20660a34328966508e6426c24b8e252d1a219443d88592c06011c843824b20b50a3600490930232045c84c8091212a004c08980071eca04347858035000a0174081802d02560df443e87a3210e092c82d8047042b0bbc9264119800e3d940868f0b022a3e84002807f004a06741464009812242540038f650ac2045c84c80071eca0434785852707ea) (q (ReplayFast.packedGroup 6 0x30043c1876b065a2ebc1c0836f2b5257dab2dc7df04be115cb2d49478f3e251cb7a8cd1189e300467283d3066a1f7c3c1876b24de27142ee8327198a14442b68dad132d5bd662789472de95d8637691ff1386487c96956f58a26300467287830ed60cd43ef968fa4de27144cb86972e6146e68a68394928f313c4a385e319a14426126822c928f144c6008335221249c466e968f128e30043c185e90bd63314b7a8ca6a213144c60083350fbe20642f485eb103a3314653976708b625742d181831561251667191b919ca1e7c41f87d918021e0c3b5939b19a217742f08327198a442465385110ada251498b8db70a8627141b0c361132d51e63ec8995132e270c4db9478a37317a46628c0119c6178c66891b9128e1e0c2b6924b13461e7c19395f706b65d824a2c94513423004afb836f175d5e163be9246af07269cbc0c50924255dfe3709212aefb21fc0ca57318fba203c4e2973113855dee8a689ceaddf1444b775779927a24443b585372dae1e92b76c85d12722684b7657338dae5ccabbac7812ee114ce2b685110ed6244449e97750a655dde0cb8f40a91b0f54377826329195dd6b6b91e4aee71bbc40757718ed614442b6885d25155dbe3779588aedb265cbb5c95d0b394a8629892a10b395da63768ca6aecf14443b5974b2d263372bb2c4d50e715b3633a8732924f1bc422b8926a2f7116cb6647a18a26049c3b5833103060ec43d085a30d461a7c8bd8392aec74a540a157618b82441abafc6b3057d5d7626a84b0aeb71b3c15e5759936e24442985479a8f21faa884c79f064e20fc662856d22115d5e376880eaeab1b3c15f56af8c4e5aba325c6e70c955d4e34e8392aea326ec9e75327a64e1fbaba7c26307251e86198876b12ba258c914891111b6499c298834f07261e843508986ae9b0ee43f7574b8f0215b42888949127a15049c991e4ae931dac288856d0f0236744cb4be197c22efaae5c3192b955d1e87c90ff0f464312ba2c7790c752f865f084d917895d0e8ca961f0e6d5d06ab58e5a9caf39543fe8e56a4a3201c928880aa43348648f1573f8cea1072b9ed22923c5444e7a2912b0a4e444ab9dc0f529b9570e13586cf0632570ab9cd0cb0ffa4322b9bc79f0a7215b419390d4ae6b064c8c157338b72202ab98c997243e4f8ab97c6f709e21cd23a8c7db0ea15cb64e29316ae5726c489c89ceadd313c4b749678ae431bbcb90552baa5626c2b94c7e50df246a2b93c50925d5551e47c95468ea3523c3a8899724ce551e4e29546ae4b48dcb4789c2a91f1a84a475723a4e6168ab90c6ed16c95c7e37c9244ae3b43e487585271e595c6e04680d90161545637c9514ae3311242cc571784920c8ab8ac7e30e024912b89c33117355c463f1870123515c3e8158f450346396ab86d32925a516960c185a4ae17452cb7156e5adca0eaab84c6750e6959e636684f12cf14efe0ff8779277d5bd62b696f4ae0f21fcb524df1835237c2b82d5df2af158b697881752c595c0e1e193b0918b59b44628962a2db137c8b692d2ae030f749a455418f065502b7fc6fb0cb54fee36c93faa23f43c43fe911eadfb1b4432056fb89ae25648f156f9808200fc32056f78cca10726c6c32f1b195a26288968880b3065c02c56f5881a1502b79c46309455bc631386e908b62612b77c56d2ddb4794b75d6d70a5926f647089bcadd3524426956e7ac3a02fa8bec3350ede45f2b72c26f07995b8e350874d071945f6288917cadc30f341d355298eee55da3abc7572a515b7e21d8858adb75b6c80656dd833a383ab6dc39b200d5b660c983a6adaf19941fa8638adab09d41ed83a6ada71e4c32d56d18eb21d7c3e956cf88ae2612b66c6f1130945f63c7917cad97060cb3e56c9832e14c2b63c04f00a2198ab62c6b7057922e610d88b9111151d63c19474ad8722440c356c18f060cbcaa24059820e056402c56bf806a00e429a56bd8da618f2b49c6272d255aee8e28132a58300b401792c0ad73250446f465389b2194ab5bc9770c8d033e0678100ad6b25044c356b38c4e1ba44c256b1a4e60e42b57c6e9124d5ab601784012aed47963b591e4ad57168c3518390abef1dacafb53d98a224f62b47c76b2d1d5aa638184690d715a9e04b8194ac73060cb1c5593a48645ccac951e58f024792b52c4530329508eb1c9423035d2406480888aad434c2cb1c569f832e3eaab4ec8f90b461a7c4cb569b9f565a66ad68f1cad2f144c0c196872c71572e13595cb2b865a568ea82baad271e2c4cb568f8c4e1dfc916568b8a261b9413187df0d7e58e4b3287450e9a5a1ab44c56d0a615a1e3ef895d12c6265c93386a1072955163b59544ad0b1124202567d8a26590ab32c4592cc959ee01f803b05714f6e3c093daacf3117c2515677a19e11d471a51a78d9a469ab3ac34f1b1a235aa04c783281159ce3cd92b6acdb02ac3638294acd7020c03e8322acd3115c23f566781ee02f2b32d1ed2c71598e7948e3f0346401ab2dc6c71309592e0d49006ac8b0fac238564388b6168a4adc6e312b558fe7888fa5033a38ba24cc48909321ae2a14c3dd285158e6289962aac6f3eac7fc81991c6937a60d281a71bd158ae22c85a2ac53587405d5625834a069c6ec562190d6465ab0fc0f70181585e35386b10939584e372870eac2319dc3c9865cac0f581c7f2444baaee) (ReplayFast.packedGroup 6 0x1e0caa388db291e1b2c1a787510a1e1f841c583c522d61a7436e97670ffa46e28b5c33507a64a7ca46948323fe096c4e389c3124a452c9e28b432e525aa45558ca1191e06748b557678d960eb41e983350f06551c49e962b2a061994a4684f50e660c645a156e3875a13d412f94830dc232eab15c4f5175156a65e39466a3730eb4a4186ed09ea1e0c8dc84691941523e1d6878307a60cd43a89547127a239c46d84f506de540c1a787a906ce04140a8843d0a7656ba98fc5b7196d36160c1962a978f499c4e5926e89eb13d41d6876b2ed2523c5db49c19106567a27ac9c10bc213d44e0c76b075a0f4c3c183350ea2523c2898bac89eb13d41d683d30f065b8c40d8579291e2f1c5d98ba711f3272426f931e89eb1f843b583ad07a61e0c19a84f5103615e43a8948d2a8e523c289893d0f4a2eb459186650df25e6ca8a831908d2356c5d384d50dda45bc8ff44f58f3e0e0436587e1075a0f4c4068335071620dcbcd95a90dee13d418c829d07c61d4c35c84692ece0dbc6c297a711f24f144e08a8703062d1abd3c76b0f060cd43ef88db132e5d242898aaeaecf2eb45448b23174a060c13196a0ab535b8c1e987832ece56a4ba488d7227245cc8f397a58d3a47faad4caaf2b522aa2bb3cbad2b522e9ab71c5c90ed60f4c3c183350fbe5d9c8f396e30d3a47fc4e288db132e1444bcf57678ed60f4c3c183350fbe23e493388db13965d9cbcfcaad2e922eaabcdc38b07895e2e26f85f2978f273c8ff86ed178d5bbe12f96eeaed31e0cb9b57678a22265c34b91feaec31bb48ff57498ed60cd4bcd5737866a0f4c94f87ed2f3e5e82b7ac26b05f15bbe3709482ad570684709550b89fa1ce2a60c6272982497220bc67d0f361bcc20b865a95230f4cb9c950b152104663778118ad0f101c256559190363002472c76b2ddd207e1dd825d060a59b240dc8e52d0e0f7cb558cd10a2633943ed881b0f061dac3cf881f075a2ac45d7838106de0cbc0938d912b21207e40f881b23015aae67287db10361e0c47283cf0f3e5aac1d68baf07020dbc1978d912e6e551466289c50bb25da48ff56ab8f3e207cb438ab1103617741938cc50ada43e40c9944f2ece2c22471c26f0645207e4729687103e0f7c672481f99c65a1c3c188e50ed6207c64a9333136244e4bc583db1691207eb43878311ca0f3c3b5939b19a2118c5588a4b19be1b3440f89c511b65e445d7481f8fce5e2cb8f8b4890375a1c3c188e5079e1dac3cf96ab075a2ac45d7836f065e049c1a788d711c244e447189ab06ca540cafb82110cca3314b7a83dd103e206c5a4865d04323372b7acce5108648dcb398cdcad575aac47283df2d0d5aaeb7a96ab19a2144cb43878311ca33941ed8b492f16270c90f92d3194e5d242df8580ae931e7c42186f70f063394472968707b62d24bc589c51292117c278878311ca075c2f38cc509a615b49cc56f5ad0e23943cf83df107d5aae47288210f3e5a1c558878311ca1dac67287db2dea0f6c5a4978b038a17744e289c3064e331448885110ada5d24b448995034a35a2b4ec821107d5a1e3c188e5079e1dac62787df066a5e941d68ab12ec2334428981832d0e5a74b5557a5af4a4604bd357618bc65d82bd3d761189e23941e7876b19c62ac41dc947522fa144c66285db19a15e96bb0882111c95d866278ce515625d845d757a387722ac2bd0d29f271951e62899478af3f26c434e917323cd251eb43969d128d5e463b59790af3b1c0c9fd429384ba0c14149579b86de5e6609383b1069d54ae2278ebe9e2f1bcc78b5479a8f21a4434b952b0fd55a263b59688af2b1a9cbca53e3a7c65e5e35e87eaaf2b535c25284470a15571634f92432b895e4e12a91c0af230dbc19783bf28655e3e37086ed1a255e36026804b03b15e2e1eb9434af135c8440756ed8ada1dacb7657878c7259849c157618762523e1b783d3066a1df43ef9547291e5b02b9cc3b528cd46e61e983350b6605ec8dc8812ad9b097ca415675938a47faad4c3d32ec1564642e9786a727115c386939309594f8e4db89b1132e490c9f145438f0615b4afb835b0a8525eeb64897a92e71ba44b953db877245f2928c2f5049a4d5a78bc6c92d99292e3709438928f060c4a2d591072923963cf8c01128a1f844a388e515622ebc1c0836f024e3c5c5258ce507ae2d242ee9735064e33143ac875f0ada5aec78d4f178f3e25146008f17175e0e041b797389e2f1e7c4a38ab118022ebc1c0836f024e3c5c6d6d5ad02660ce41d24a4b8bc623964a3894518021dac3cf8cd10a2623945d7838106de0cbc55881271496235c1a783ad0776497c5844a4b86de1f746c8954091cb334428987dd18021e0c3b5879f2b52339452588e5064e33142b68dad131e27144a4893d132e4f6c1ab95f694971e7c66895a9108633942898947128a30043c18a4b14921dac1eb8b4915625bd492883ad0ffa2ebc1c0836f024e59d2bc3c8d7069d494636587e126921d64928971f24ea16fa472ccd118025bd43cf95a91086339428987dd18021e0c3b5972519ba1e6c5d7838106de3614472922d0422268c95b86652a0556a64a28c010f3e20ac2f48327198a15b4ad497870ffa2ebc1c0836f21a55e1e4a3856d1562337cb8083a3169209bc5848325060a4264bb3c3bb175d5bd61978baeab5333142b6879f064e))))) (q (q (q (ReplayFast.packedGroup 6 0x333aa3ac69119ee16e46608bb915765a3c093879f07025a629fdc0bf2ad609ec1d453c58fba4c7428a9360a77f1c74b0e53b58d9a460c93a91689b1b1e0c3cf83812d1e36345dc46918d222aea924c4f10dee49229d7c27527694e6628a92ea8d231da43ec87e90f3e0e04b478bb9077e1a4441f8d910fde26dcb608cc08d232ee4b4787690f06469c1978cc1077e1f64a19851311ae236c42e89b70d224db295fc8d506154a760c18a78a4bf046402e8cc0a34f173c66d5173a3fa586432e51698fce5c7a89dc76f2e993a3e21b83fa9b6b068cb254daf8da65ab26b6c7e52d5135ae3f291a69ad310b47474d2f833653c2575c6c92dad2ba63c397608c971e143254acd8ede4cca546c7e127f525ee1e1925e92b71884ab642618dca09824a3c76d275d18c63b8863086fb01441be492388b211f240dc6cd0e651eae1d883b515d519b646d893d069a4efc3d545fb87622ee22a2c44d0a090dce3cb96fe86e325744b1899724ce1a841c9405da78a017428885132c56178c661405da78a1dac3c1879f066a17ec3f4805d10360c9c2bc916906e21dac3ef8997136e5d34544405d8bf658ac3b58783066a1f7c2a289b7136224444a4893d132e1e348b986a10d221a7c02e8dbb06e615b48f291691b6e199430a93991ada25ec5464545ae9a1fbc2a1c3b315110dc631386910c5236d46db87eb0b8e26dc2398911127a14b494e87a9086e0dc41fd890f12ca19b4383884486e71dac2fd87eb1362490cb1593c50f060cd41b992bf077251d41e792710b9a34ba1b9c5cd22762b3202ec76b0bf61a443f589b712225afc49e89490f06248c2b685452bee4794296837306e210dc02e83b90a8651d2491c5fb2c564f143b58783066a2ab495f8d688bf758ac9e287830f3e0cd46b586910d3e0e044a3881b064e15e46db8db51b120dbc5db8a8910561ff4574895b176636745d6892312d617ec2dc8ba4928f189cb1593c50f060cd44a3856d1b5e20b455c9499176d36be6db85fd1b75251e5568ccd198e20b49b392710b6e0f3c4a38cc29ad71dac3c183350fbe265442e89a311ae35ac3d4836f1b5e5bb45db57258bc633626d7c3350ed61f7c3c1885d11ae4f14bcf4d6ba78a15b4bcf4d698b9a330a02ec5ef1ad6184c30b861b1b5e01746b44d6b8bde36d430e86211b6201746b553998f2e4e64b7f56f983064fdab7bd21f133d2ba636887df03062ba2b76c7790da25bb24bdc3b912f5151602480450a892396488893d11c95bae28985111a695a3e1b78bb8ac5704649e28ccf0ada2aeca4c8bb8ab8b1b44b7c4921924217caaa5c6750c79551e03e8504a78b17749e2550392d217ca9e2c5e9278952663b5878306de5d24aa587a8a8cf1b8c26f870ca78b04649e28cda95d3144c4ad895d0b461de434f8ae8a78b04643c187df15761e845dc52bf8306144c3ef974d136e26c4ae28996a4df499c1c9495b8da21de42bc876b122224f44ad522d87ea199499b4ae98af2144c3b5922d15d146e65d98b23060a2b828bfc36f164545a63c1836f076651843d44bbb866a4afa574c85d134624e44add6eb253914ee082949889eb098c1c643678d7e256a08cd26f0232270c8a583670ed62aacb9c8b0286cf04644e1914b09ea2a0c1b38ae089eb516ca33411982321dac8dc4119ac560464ac8853b0db2270c90f89c5127a236c48884f507a61e0c19a87790b0245fc2db88e52a8e2ba4bcf89472e4a4b4ca818ab32dee2aa208cd62b0f06271449e85790f520dbc544968f175a1e0c4e2893d253a19942bc853b0db21f844e4884f1386452c4e3892509ea0f4c19a87790c725de4b9983f5174a0464a46929f23ce4f14591825b0d465aa45dd4119834a067c8b48119174e2c8c234979cac5709fc5558ba906cf271449e88e707a61e0c19a836f06cd551e5579547175914ee29d962b07660ee45444a9184da089a29dc9c322962a444e2893d11ce0f4c3c18335176e2ae41b7876d06cf540c1b38365047214ea4a2d14b243e2512bdbc36f176d3ace36786f91d655ed637b84d2af67137c38957b189ca1afc38957098dc21c328d4c7e50dfe46a2aa9c4d72aa55b5e3799708ab5f234c0f053ef8dee4fba8b5c1572b5d138627084ac88f71c34b6b847a8a77271449e87a911b60ec41a68751069e45ac29d888b135d0d060c18340ad9f1b0cb6757af8d621292b47c7830ed65a3abd6c7df0dde098c4c257278eda540ab47c3350fbe5a3a4a3c183128d5a3e289968eaa8f1b441e98783066a0dbc3b683b12a8e236c49e834d277e540a2fdc4e50bf6069c23e4bbb833a065c23f972717755e763f0979cae4f1bb4a9049478fbe1dac2898946a6874d0c8ff5697ae4e5d82574ca89174a5a5c5d64a85af5a2ba41d88a84af5b0ebc1da8a8eaf574574af25769aed22ae2bd4c70327f945ae0f7916aaf4f15cc2f9579b887a2162bb4c18319b15d9e13586f906320bdab71d267139623f4914851523fe1a6c2d14bc78df20be227acbc709ea0eb465f962b8f061da4b9b548f8cce191a5e3c4f5178e46e63b68ba8978f0eb41e983350f06551c49e88e711b658ac1b79503069e0d34a4787a906ce0d9411c81ef0ae62f1cb7189af111645ae4578202978f0eb43c184f522d646e434e8bc723cd46e61e991ff1386452c9e28aab030632d28b5c3ad09ea58ac1b783d3066a) (q (ReplayFast.packedGroup 6 0x2ca469c8d30615614e084916ab0a309648e0453b82a214ea6bcc42f1af114d62888534b09f01bc0f5584da2ba26bac25c35b2ca5527630f8952815b527405649e786c6279aa72c72f29c961261678310ab2b56548c65847892646525e0c16d178115fe2bf97bd0b0561161ac8b28b087039c0f04205811e038c0564011913e22a443c815b047a0d1c09480110409610606484d703c560de0839836b07f0364a26583d808e08e442a583b85560c92c1cc2b1292160de0ac8128b06b08dc1ae821ab0670f4c59a55af82be039cad7830ab0630dbc57d582f832e493a905c70f24164aea947c39b078d0c36947830ca3a305d430a91d0b05b0934115582b913a0782c0ad81519e160a60b9837f00fe5372c13c17323a160960bb87c9070d608e41c97ceb04320cc1c0581f84aa56eabe7d7cf19e95f4e62c97d319ed607662c83d11815606e1268228b03309040738312b02f057c0ef88f0b02b2d4c1828b12a0930d141a39048b0270cbc1b25811ac5e603e226850a9a4f349c670575d8df25d72c06c6ad0d661ccac05c0e102b2068c0f04d27ab22349ac04c45908b63232940c44d2501601e35e9224b00b56446705803968e0c145835801a05644ac2f89124adcb5b941d249d3877a0f044e957ff886e4ce2ab1c77d0ed65ef49ce9562affb5ef43d457fb84f603540ec4975a65a25d432357f98a2a4eb2345c6890d160222bfbd02b034606647a291911f91540ea81921f109a4c6c3a09332a4ab1bdc028804b08be4952bfac67718a153be22b94eeafe7394c7e0819d1e795fc6376958ea66b1dd499a57ef88b6562225bc6f70d5612dc39857ed8cf65b4abf5c3bf257526f61df93cf137a0d4abaec6cf063249fc39b80c32eb958f601f963cafd3110c2ae8555005a107abf3c32f06de5512bf2d33d01915f8e3fe8844946328c451a8088afc302ec06086cf2c395f7e1ae821e8aa701442a957dd8db2202a1a0c33106811baea2f94dc85af1bac16b51418dce097c3639140ae8b0e0486554478db20f0c137944710155b8eaa689b0ac87116c9cc932509654cae0d18e38928b1dc499543958a2a5b8c4a2839513865e92a89c5152c8546f68de85048ceb19d4ba251f18f1647c23a8c5110f0e1d429d0c51327411fce0c193b689031fcc1c9447989021a4c23c4c7198e226c295dc6bd0fd90ede1db86c504be23f44dd81830fda1d0c1c9465d8cc619741f7951285af0f445dd821925760b5a13cc33704f20eaabedd61d017159aeb358134a3e31ba48f857d98ee6049c1a95443826656b4a2157a18d864db247fc74f0e8e0f5447f9262a7934a7cbd093c90fd90d5e2a0924b08220d5ca75813cafaf178c65a52778f0249da9e5c6cf279513f636684fd08c616d424e57d580863af2be9c3b915755f46398873301fe14129b4c78126d15c5e07882e52e2d5f3e1a88c0a9823017460857cd880e0dcabe3c3d52f8d305660a811918cd5f2ebd689c6af9348ec5ff57c787ae2faabe2c3d7149531c689c923a983f31c408c8c1eaf87064c8ad4933926613b29ced24327395f0696997bf8a125d5abdec5792b212cde37686ef166d48560c19214a87f15aca1f57bba1363a9c1669076967709bc15f4b3196620f4c59d5473902a204c34e9472af73098c8bd493b927625a2bcfc3f52ef314442b5852c90231f6c3768457102122664928898aee31e2460357618f0e4e6aba6c7892d2d5d263708814ae73137ca8f89b322c15cde2b590b4ae3f041cb38c1592ce15bfe3c49736a3bb477456649bf8dde098c1ea83b9137e44eab76c6cd22d15b5e2da915aa6bb1dfc35e866726b94a8e95189a6ad83116cb47547f8efa51fcbc256ad8dc61b945b651558eee4552b54c6810e71455637a879122a95a6e2218422a6531b0c3a3873d26524c6a935d2032826204c91487472635455636486812c924bf48aa873124d61f3ab4cc0fb065559562279654ad1f1bb4ac451c38d8e02ac8e1564b89ae45828b1c77322c558ae26f86bd0be626cc3f5558f8efa203aa78d2d3024e144cac754df89aa0c0439b5499865e1dcc4ca4bef804e00ac0ca4bed97de2fb2a3ac24903ee0b741134bef883a2fba443c887116e537aa26c08d018d36361558bca8b5b1d9422985ad03293576239966093571dd440148dda16a3c4c29390a691b321f4096485d832e3c7a348c0f706550d463c1869119ee330442e88dd2d1e2ee41978abb0da2049c3bc880b06a216dc2bc8ce486a31dac3d489a31276236429b835107ea54ca46ec8dd1576330442e925f18b21e7c1c0968f1772430409383bb2d363c74589817b2899237655d8cc119b61f743c1879f11ba333c2b683812d1e2ee419781272ee23574a258d8891bf15b44d189a9243e24ec42793f72d12065c2fb48dd99822aec46e81271771237666d88dd1272490c6608cdb25a6179c65848dd9982144c42e876b0d2233dc298857919ca18048c0485d99821dac55d869119ee497c62c87e70f061e7c1d683812d1e2ee419781272866235c46f894111ba336c3ee851310ba5a246c686271aba333c3ff8ceb0f365aea46ec3ad1982497c62c869119ee2ee43b58abb2d1e0cbca1988df12822374492812707862c4c4d58c9f2d12333c2ec8cb124b2172467249ab875a33043488cf717721dac55d968f065e50cc47089ab0b7251d48ad85172bee) (ReplayFast.packedGroup 6 0x14be0d295d4895f00dca18442393b6493a1dec157027d0b1e29b87410a5d0b0641c950a819b005c044896104ae1f3a03dc01701fe22b44b087ce80f31bfcb0896192bf101de36486811ec901d600b804d2561010606f84ab019900fe2aa855d005a108a01ec35b2ba500ee36686f309f619f4398401d8d4e1acc160401b8bae211200bc017144e006c332863e803700f452a89ff002e27dcae286e514be289c3b886bd003627941de83052415006e00e807500f200f419495c5007600fa00bc041145627fc03b97390d7e27dc3ec87710fd6136435f86f108ae01d403d803d008211cc2838a13002e007406a801b00f226e44d8892f12fe1c4c386866513c212bc6ac8407124e0dcc16382291d11278626c86bf003a006c03c82c9059a249c1138d748eff1adc25044b58ee25e5a020c4b50082299a2f2ce99059a419203bc03d14a901062f289f72e721dc43ec803d0bbe295451c8a41140a1454197878f27c500fe1e3967a807b27dc03c807713c20e2400e8075003601ecb9c87d90ee227ac52c803f0cca282c5188229149e28143bf803d00820cbc1b794c10432419c2928f00807f00fc02095c894df068c0cb8df29497200c36c83c485af098c16b4a1d8f024f1250bc1270af23cfa509c4b514cd283e3fe8ff8941b08648f846a58fba1a92504c3d50b4b098c2d249fd833a3e9a4f8c34b068e38ca3b3c331291913f636587750ecd12d627e9738853b1bcc33d92c30f264b34bf69567053a1f348df8611096a120cbe847679066201231fc03f00825af227ec9f109fa1d9c31f44fd93fe2814be284fc8077007403a803b007e01e436d826f06520af24f8c9ff141e27c427e8a0d13fa282450b972b159927f64f889fd149613f2506c9f113fa13f43709439141927f63b4876f14e127c64f8877109fa1af401f9239149657e450949f189fa27c44fe8a158ede292a507c3d71409174637997ec89fb13f42e84a0b8d92282a27eca0514aa007427e89ea941700fc020954a93ff00744f544fd93fe27dc91d878913c213f452c49e180824ad227ec9c3109a2b344e2893d11b61dbc020836f2f221ea4bde84fd13c127fe3c4876f003a27ac52089f707ae0cbca3c49d7a3ba478a4e9c8cb2f2d1c3e35684a08c93271c4bf97088c7f00fc02086d30c8118f6370870e869f1b2cc3b401d8ba20d3c00e807700ea00fc020807900f627dc3b9863d2b8a4ad43bb863f0c8219dc52f8a5506561a9c3568a4f30e60f3c8c4463d869e00fc0208a1c883b0c048fd43858f2619ec3e6434f93a626c489c801d14b200fc02089ff0c7a1b243698a6f13ee274c4db893d003a5ce452c87690efa0d3cb8a87a8869f5ce495e83bd00f201dc1c289d3137224944db8649003a29643b4877d0fb601042b6834f1426283c50a8a09083a282c90689d6869f236c1b7832f2a8a0d3c2938d8694df5e1453749ff93a626dc49e973914b21da400e877d0cca1e9cb8a89f68c935ce495e86c514b21da49d5864913a75ce452c8769257a1b143f6807700ea01e403d89d28c930074b9c8a59257a1df43ed89b713fe26dc49e89b912ee0074b9c8a59246e1da43be87a70c920d6450249ff8c4e00fc02086650cce18f43648a1514de27fc1de97e6ab931b2431e52bd93ca4af452a826b003a5ce452c8769007600fc02086e10d7a1b5415e95c906020eb495d89b912fe1c3c332863c8e771af439d5739ab8a297ab8ac36f14095b7622c9588aba30dbc197834ca677011499d555da28e54e68a997f0a89b1b24320542f8a2a54e29aec6bd0fe129267e8834b1fe9007600e8a4914cd29f653e859e949301dc03a807900f628c42eb87910bd20f8432b85eb25ba20a45248a391456295452f92db8d7a5ce278dceef2dba3e5250ec777277128666ed8ee703323b5a3f4c15f1e35007652c801d0ba2287402e8a048ba301dc03a807900f628c200ec07700ea01e403d8a3114320f7413a801d0fd250bc96d85d104ea0f7496d8701003601e403d8819039a0bfc17d822b0e4a1cacb8a865b0bd2131a2e8c76f0fd21c0442285d11472296452a856d0d7a4d743f58a4f136e1e5cba5542f80f201dc1c383dd04ea00f4020942f2dc24af442286010c0e28144fb8a5906de574200eca190e020f7413a80750076005c00e804100f651341d3942f14be20ac41687fd0ff65574b8a82fb0992178c285849f08e1557603a807910560f0c195544d84ea28641ee92db14be51341e19870a5b71c0403b807500f201ec93892daa89b1c0403a807910560cac0e682fa95031da4aae4a1994320d4454040ad811a0364056944cb0ef20cc4d55875906a26aac39c6bd247157163bc95c4b0e309ac36c95c89163013c02586b70d620bfa455c0e3050e416c45888ab12062194747800f016152ce1f3806b123a52cc207586d81e661b2469c8d303cd61be0c58339230561b622084bf0a0d56ae01980432b5561ae03f80832b2961a68eb93fd044d569e0a995a6a52b4a540f052898fc24a22c33c29f274d61961ae9652b0c30aac1e647c18f8226baafac1ef00c6018445d88af12ca087cafa836f0cdd017e02f806330c10e563c4833507296186c30813eb0c70f9c20748b9917204f2c30c8891232103ac2fc88302856176394850ab0b710b4926585988624932c2bc1992549615642a8da52cb30664b2c40b390c6))) (q (ReplayFast.packedGroup 6 0x29743418a53139b27345328785273628ba4e6c9cd112b20bc8aa468393e628ba1a9c34f14a61a0c5128535123e44e41a993668d071b5c4d585179052299492d89c512225dac5174501858e177451b43539052496c53242c7939a291c01c803506a629742808a65105246048aa83ad14a6145c5129559147e28bc4ed856b0e820b1c50d893f2ad24b5c46089e313d21b0414945178a6a247c9218929263a4cb428b8a3e8a0314045174535806600e4b9545018ad6225401c8035058d0d4e523803506a628fc29a8a6524b6271448885008a6b1e2c2ef8a29081a28bc3b7851122ea4f7cb5f45178bbe28a2280ca2f0ede50fa1a9ca47006a14d4517876f287e24e44889243136e4d444cf42c186a6295c28b89db058228943618a23124a26e49b689f4858314d41608a2f0ede4e1cb8a42c18eee273401980350d7a1b1452989e3107201dc3408683041a0b0428082a9054e0224a918dda94471b0cb9c4a218dce484a4f9c76f2e2a4e14bcb49d985620f324e8c25106fd226601b80352cd1145e1a985170a6b276c1df89f48a2f0d4c5178a3f0ede145c51288990b9628a228bca2f13b61dbc5268033007200d42da85c9146e14d44a1889b035e05ec2e596d71452147c28b840d02663cda44cc6c31d6e48443f64895aa9a24e223cc899035d0d4e52e8a570eea18cc41a9791145e278c36c9569135620142db8a3f075a00dc01a847913b20d4c4e84479875a00cc01c8741144227cc3b9937d2e2a1afc49f8a23124a01dc3408479054e5d923a0c033006a060c3a08895035d5e465179795106a18cc5298a252f2228fc2db9366af231b04bc8576baed65c52bcac633069e16dc5178a25147e1b1cbc8d37d2ed71dcc4fa45018a020c8439c537d806600e4a13937d2e295d2e3c88656a3eb191c8fa93169c330f5c70c5739806600e4a13435386620d4ab95c4e508f10d4e28987732d7e5ae41a948978e9e0e4a44ac8970a262444b5f47418e861d040198035030606bcac98894ae2b144cb5f570d8f0e5a5ab34c91111b65afc3a783529d6f00cc01c9668852700cc01b829287ff00dc0238eb707fd46ae0aa835b2c2a57cc8d557058212061ab74c22d045e021c0178420a5031e2c20686e908b6145449684ac802f005c940468b802e1a2a2a9c0170aa5455600b9154a76b005c9da53ef802e4fbab67c0172e09063600b818cabbf005caef46df802e1b7a4b0c01712c10df600b837c915b005c45651a5802e46922d7c0170b5d521e00b9486a837005ca0d530f802e4c3a988c0172621366600b8d98935b005c4d65275802e49d28ecc01723b144de00b913688cf005c233521b802e486a8d6c017235946d600b91b4a337005c8cd4031802e00c2044c0170111599637792a29c330864b3248ef82aa23bc189428585120a1470c56bd90ce41e2598cb3107ae0f545fa4471814611c2b56d727295e2682b3dc0170ec20ce419b826f27dd59968f891f515d1596611693c1049a1f52b2ad32f0b3d145e28e8517084d454e3768787101e454cb255269802e1134934561582aa04f2065c48f041a5852058c08d01b2219443789310162032c18284eaaac717bcab15439809250e29d0c7dd274113462688866853308ec14c55f982be19f2ad3c1092b4d35e60248d78983f564460f52a38f0e4a8aaeac7dd2f7157263b7970ca9f31bdca7c4e9980923a62509c4d914254ebe3f393ae8cbb1ac432e55c58ee25faa47fc6ef11fd4f663b593d8a9831dcca60412982a204a2905c1072415552e2159862aa8b065cc1b403f888600faaa0c0db2bc954b637096acaa4705bc0b887d48c631f64318550b8d625e52a7cc45f2dd153963ee966489c31b8c27054c58fb25b3aa60c3312f3150ce3b994328f431f743d0517b8fba45eaa57c76d2a8150263b69408a91b1df4a965479807253e2329c6bf0ca551d600b845104ae3662a2cc241296904a60828128a8830aa45e5543981d2616aa18c47514813a2674483c1077e2b82993c3b9264d4f8e426914b0662548c34a838c98e331c499953c5878616029d5c6a30d421f7428993a12ed54e4e3b99440a6c71dd4405501588ea4052992c4ab1cfd4af60b0815f0f514ac698a81e8a5334c74992932ca48b0c64a485239a4924b8c12b86cd0dee117cb3c80f7246a45a419144d1a31619ec75996188993134426486b8a417067caea51dd832e53a28dfc03501ce60ba8c4d2990afd443e25284a3088e03cc28550678d9a17449668a512586559c01d9475237655ba832c0172ca93c06194832b058a09fca574299850e0a6400682029d3310c42574e8b80666152744d4591511103e43889190192003c207499b8496266a6c3c15b068e0dda1ffc23b05960ffa6bac3e708560ff26acc433007203a40af8854920300cc06c884a828b05c42248599028a4d2a1ecc13d12020f62538d19501760abcb0e4a67881a51ea52fc08100fe1a3252cc017115a1cb48974a5581a61c0c1ed9362949f1134a724a4181c2596251cc4330876443a515c0350066374a513c6e312fe24bc26c93929427115c37184ac941708dc1ae8a0586f657cc0a149ff859e0b3483e49f79d263a2c1658eae93d7139498e924312ce5e9a4f2c6c104ba0c1414849e1802e1d8493a9244924f3cb40d18e428dcb00a401681948cfb06648e3463f81e6531229bc43507f1) (q (ReplayFast.packedGroup 6 0x60cac98530a823225c4e1925aa72b057ca2c439983060ec4abf83989247249490f884f12454cae8b79748a50f114c3b29395032930de99185be850b0a1461b4fcb9f9638247fe81a91dd13f2e99581a5250d2d965c284d916c92b1627284d7158d2afe56c8abf09b22b1270bc3d7150d321e7d38fc10e163f2a61bd045050e38ea5f8c6e12db92e2675d983f1ca52ce601c80370066385a596cb2d190e30dc1e88b88965b2cb459c83d717e12cb61ea83d31659503616780aca80f060cbc154038f120d929f1c6110a894ef604380830b214eee21b9468912f452c90f8183277a167c3518896a71f1dc41d996fea70f0ec43b353858ee653c2821d04321760d1c790537d9e8a512c895532ba6563c82491c4590d7e139449185a0a6cb49dc38597a6a6a3098c1ea8390936717e44d987f0a64f1034a9d895ea6231dd44149322a617539ca67850b257b01f41bf4afd87762bf295bc33903160e92956c76b2ff94a1e77481a71bb91e0e1b787830f5138160d48e04a4ab089c125824d0f9d492609380ab28451a96352874d2d41484604293baa2ab1b0ca9b931c93a7274cbbf50a58ae649dc3338c1c9ecb12ec2f64b8b8dce1b845c54a9184d62a4279bc0f905460b0eb0e82c29df300cc071924c99cf0114852842f267130fe0ab842f0a7a15fa61ec1570b064ab41de4c3b81ca5a32615c3a92a0a0ce49f749238bf2066449149838c4e10344c14c2187664f8a60ec0e90f521e9495e928698331a6c34b976c97eb5f1cc198b2897e704240c44bed8eee1d925b4d38f00752cbeb9e803a8e7b1cf43a3965491731b547b2400d846a221c43780c70016003445c498f82e259720a1c35b028523f61ea94348b3b1e2401d92290fb6144c2ce869b0d3e47fca4c89c28077272401d8812902b1e4c33b87770f9d00ee4e49749282600eca0647d7888212fc42b47498a9a17b201dc9c9102a23f43a4803b13921bb4409898f0f0e1f5a47ec03b139248dc4c78c3a8fd724bcbae474980762724a1087ea807727244c7803b069e5084603439983061d2201dcb2f16d20e643fe880111fa00ec3c986f316f100ee01d89c9246e32e25bcc7750cf64b0cab396c726121f34226817700f523f64e4803b11f90e665b48b2f13925d2427e839891fb5d244c78c208e93272447e838f0e9e1d225b4c9c92842263c6034b2f9392508459787eb9376204c40a898f0e7a1a3c3f58c3e965f2724ba489bb165e2da45bc92411026205439e868f0fd61f5c61e4b799392505a5b4c9c9131d2cbe4e4898f139220544e489bb0d1e2cbca088812965f272491b8c3a807717bc2cd803b0b811f5e61592fb183900ee4e488130f0e263c92087d700765d24a1084fd2422508479b47d793925d241ccc98f18090a763c9867b2586286c973403b807612a44dd83ad28020e640bd89c9284248dc47e9473102620544c7877b0f0e0a743eb8bed18a11f5ea1085ef0b3616fc92a93b50b7e1b3459787d70ffe1ff44ed4b2f8b7e495436687e70dde1b742e091b3246a1ffc3fe839d2a924c445bc429d8dde5d2491b8ce717e64adc597403b93760eb4a0089c92e9223f401d829d28e6500a14ed2372e92339c95b8b68807726ec1d694011392508491b88fd0b3651cc9208813102a263c3c386ef17ea0a7460c859b0bde16fc3fe9421256e00ec5b5429d98a20a746354bf58bde17021ccc5ef0b3617044e4915513760eb4a00859b1df22fd498585ef0b7e1f9c3ff87fd1002492499391b307320e847de5327939245544dd83ad28023be45fa930b2e924c9c5b4d24116d22052993d1550b363be45fa85ef0b7e27244dd83ad28024c2c3ff87fd10024924a10803b248232b2924c9c92e9248dc67392411952276e1e187e70dee117c278924925c6095c19180f113b6134c3a9839d23414c2e2cd85ef0b7e1f9cba4923704ea4adc6738753256e48dc9208ca8a56f4adc2f7859b0b820f0c03c52b7ae92508467694210bde166c4c78c3f0ffe1ff49b285be97eb2724a10923718a25d249208813131e1e1c5f98bed97ea0a7633d8bec807700ec14e5155939250848aa94212e924904409898f0f0e48462f7859b0b82301427e8c1b2e7e30a28aac9c9246e17bc2cd9155102a1b8467384fd0b8145564e48f37a46e263c61c4ef9939223f4a0389c910291d2653e83910e925e92298c93911ae1dcc09394c12a6a14c275bd6b12cf92996b61886c94a7060c993429d8d961f843ba883309fa0a741a74a298fc21bcc36586b8944b4574b264a23ac3a02f214ec29d2a91286e12b8249256d27ce227850c93c74c740c1930a93b7117cab880f12456134a4e6c3052c2526f607f8a730806142a44cc46107e51d061ae95a68d071b4c3f386b9240e09ec6d780308a2f00cc01b8039006a3bf46ea84971df114063b889bc85274e4c3b9829286a71af4a22977e858f393471186451cb10b06340873085271444b5a428f85822934019803714ae0d4c1638a5d0a0228fc1498a5309fa20cc1d685bf13b628bc3a08a1b26f6278c4fa8773113222fc4ae828f25a60c049718a288527140451f82c714ba0d4c28b87fd075a00cc01b89db145e1d0450d956913c627d43608773113222fc4ae8293051e4b4c4f4830123f628a228bc51723010b1e1638a370bba28fc4e6868314a527364e68a3e86a7291c2808a3f06a6) (ReplayFast.packedGroup 6 0x2fe2b62c6ab2d8944365d384df175d41165a0830516013c660ac924e9dc310dc218910c85930b3c5a440ad85020b240564a4994923b8477283431dcd3bee77d8f191e4a0d1c8225557868e433a77dcf19068a0d0c77d51158d7a555c81dc77125753c6681d8f19069642f2834c24f054e4e243b24ddf806a00e40198dde9b97372c8345111a22a10ac8884e6f809239bac55d8ab1d8a0554772507ba99e56ea81bce4b206d39267248e269b97039c6e550699b9603ac0718e0ca0ab00d401b80331ba940f626f84e5191928e62168a389edb40f411e824520a93d7e7af90c71efa0d7483d4f5fa0d23db41ac8f5ea0d30d6c1b190689fb70d6c1b18fdab16f0d6cad358b58bd65212c59c0933055463e074804502a600848c758b19fe21c2c8144e6d808a39b2c57c0e903c622844518859287228e27aec0451eb93a460738e90afcf03a4bf358ad8e024d5ac50d609064940fe81f8e909d8f0564763576382a65d8c0f04fd1847609047e8503f81d66282725c2430476090431b903e93ab02348e3929b113e0c144ea4e499c961c2c724586581ae14346e550378c6e40da86bc10930c918de118863720b140de11e8245206d3d7602480471eb939b602380431cd940f681e823f21ad3f5e11e82451fad39ae0228e6aa92b013c1248088949329241a283471fa53ab60e485669d3709cca4a4e6b808639aa3f4d73d0fd139c674d8ead028639c2c55c15b02b205447a7584581d242c2a9dc04b2a7551ae7d38e312862429a99fc04f011142be3e28844a153131c1b94fed86ba0de273ece7d224e10c488b4e7d887610b488e4e2b9d2a527c7184dcb9b9603840748e2a9b97380c0728fec9b8b371473c80d91c0537066e58e7d01ca037c6e04e7d9c1a036473e4dcb81c203a406d8dca85fb61cc17e4f0da15e61648544ec782be054c7634eff809603b40444e91a8d64cfc7484dc581c2036c6e24e619dfe3c2478698451dfe0b5473058a98cee1082c53c6a90d6a128ac52c305169d628e37f96c69eab2bfc583915516092d960ac8f5496b713646534b558e0e2d545b28b5ab143037473e589f89c6139c64a589d82b20782c4dd1230be244a2737c0431cdd626606e80e31b813d560ae81511ea960ae064886b30553b2e0a981611d95625e4a7814cb0b30124c2c589596120c145a44e5f85960b3c72f589381f21432c48cbf516a5623e36a86398eee18e28e5c159032e472ca76588d808a00d4425988b9106164429c89aea87726bca1d80128b2f110c2aa816b0b2d4dae01c936aacbb05d4b2e588982ea03bc0f558878fc61abc35487e1107e21043e28734b10b0f4c1ea8b2aaa1f12ac1ba950f2a95599e072884b10b221ac432964d09ae02ba836c2a92ccd40d681a908b20bf08ec81e5035847a090481a5059a0be4164121823520d9416682f90590472423282fc237048a090482f5883a0de08d4847588183e2473ab6fcfdf046e3fe2a69d4cb01794a6e0f0929b018d35d6a698d74abe70914b6f44158a7a531ca75841480bf0f9c02f437782a20d6c01e95f306ed4f469e88030b0ff1c2c35191c8aac7144cab14b698a262da247aca19034e23d2619c79b0acd2e1661983d717094fc69f8958ea8070dbc10c9402b0fb1364bd256ad8c4e199cb564df7805e55da6e9c19f0342374a50ccdf714310036166800cb0f306640cb8dea941705545055855a2ee4bc2742c5d730f220a43c887751d0a614c3539854b0a707144134e85b0f220a43c8877530a63a143e6587b9d2a12ac85558538892614a0fec1fd261d61e641487910eea1f449af9852b0ef373c2558e4eb0e739a42558f38afe742c47298ebb220a5fcca065871847a090481c5863957e2b14553585dad86616e2ee85be85fb3c7c7348edf1d9e3c1c0aa82fc93fb27f471858559d0a18e2c29c5e92d853a160b98e8492b315cc4ac9398b06f17a455658338a263064b98582f81f25f82bfecaa9156a2ac45568aab25b62ae2bf6c4470a195fae3af87590f9e1a143438088afcf036c75157c7829a0762be2d21b07e600c29a9c51526a64e62bdcc79713215e964e397998d7e25fc4928477245a1c32a12c77328492de63c98b78af2b486c903506582e603f4832579184d61b5435c578b8dfe2a329ebd3d72475005e0258016aedb093c153832a85470a8cbb5c1f3041d5d96084843930a65ef461e573f848a00d40ad82d8ae7b05740b081631dc95ce625583752a1e1042b95c497294d597e07c84472cbd5c56227985cadaf15840ec450781fe1cb42278506ad8705d42c85539983a17daa3ed5392f152c963209529005607d4a3e4ae395c60c1459256bf84fa1ae2b5bc4d923854eae3c3833127563b62b5ac1fd00615ac6bbf93e9287d45be2b5916f2efd59f682690c9068e3cc2b2ad655130d508637094069f231c0ca104ed983060e4c93989a69bf33b647c881a31bf159a633296b6acab25049c956138a265112ac9d00d1e62065c7dd54f1804e53c2abfc1f9045555c61e88aa093c7098c4f14c278f121e143c38c26aa9b13948e14ee9833a0664774553b81e2022217ec35d05f954de78f8ef31dbe37ac7838ecf03321d02a9acffb21aa17c4868552384be278a13ec1fb04fa53c6012833aa8b3098ca415445865e1e24b985423809e0934044542181a64d5a4cdc2f513360762a09c3310a26)))) (q (q (ReplayFast.packedGroup 6 0x1704b0b465db0e2620a267c65d2aae17ac2f184cf064e17043bf931107be0f123bfc3270f220a849de87070cae45dc194944b1dea372c2b49271104e129c224859102d605dc116907e8cbb555c36d85eb0bc6133c15093bd0e0e0c9c3c8865722ee0ca477a80730ad21704a2593110ffe597441281d525ce1f2c548877f09420af4433865d30a52a4698887ff0f220a8497387cb0db61f8c2b4848727021ae41368a912af2614e6e5907fa58a41fab2ec6db0f22209c35984a7057a11248d286352611133e38383270f220a8432b9177277a0ca477a950b093e209c4c783df1e124cd42674f09893e53cc36d82bd0c6a44b277ac3270f225974253985286970d2c78483431de9626635c84911e3554de0739898a58b54dcc7892c4b1e706740cf8e42b1e354dc0cb97af834637fa7c5cf8b1ed21c2c7c25379a0c21914855503f8d4e5eba748ce91207d41fe976937891db2a4443382bc86f705541bd88ed1106574c09e81091db540be1b190ca9ec740bc783907f20de3d8cc77c34706ed4206856908101ba3ae2c76c36306ba432ac75c775281d2d6e5ad8c94aaaf175caab58e98eea201aaabc5e3054217acc74944b2aad63a63049854b1cf40acc72d0fd03363f22c67cdfd319e401a840d08121596326c728fc6822304c408898c8b1cb066472c58e38332394272ece311cba1c2c7294f479e8e3c4ac70c5d7064d3d1e7a3870b1e79637e0a98e5b13aa3b02c6ec241249d44b689290b70e1644b2c6dc2ab2c3d6366226850cb0c70cac19487011519555e2df87070a0644947ca9862a09f413caab8f3ab1af03c406658c79e261c2c7a34f1b88c23c6ac4fcfbf1e76065c8115635a04a3cf40cb8fc0a5c3627c9704f959e8a40ac0cb8fc897db321c8cc81971e79008e044963500460cec5f649ff96aa27de4ff89f71f2a4282c60d6e1079162f678981971f4d62c679d8e51033a3efa8ccd1991fe54236753819b1ce9417682e8ff09fcb3f948468dd7034e3c2a7f2cfe51c0606a477142a18bd60a82c4bc3c91b695f8e5cf8ba9172a01745da50819f06433c8408eb92a0705544ee508d8346069471240bd812e02f23bfc6ad0efd133e38397e2884b119426742a1884a55cc2128607064e20a41509691079a45dc14681b90e0e36d4bfe4f2ba11a1af4604482185f619643bf40a588ca0292212c607064e20a43dd87c510420a84212944b2a065244795917725e21c1cc0794f32dc25f8e1e488f52ff9540e8bb92f103b205ac2018590884b0a8430391770e0e4ef4195832710521f14a2580c10b8e4bc4383980f0ad210942f185c72a0611846f35103859e440a6fecdfd1c7e06647da4dfd833637f29e8c6132fc53bc67a181a31cb13b4e9e88ff09bd337a47784a6f9da629bc0cc8dd6ac1f065c0d18dfaa93762f473353d19c5e068c7884ec7abd61c2c763537995662abc554928115594bb655884df15514b2eabd92b727a11c3e1d292750e1e0e9a8fbd02321e6069c728505d834e38ba818ca83060a2a1a7cac2d520b90a861509030903b067c7ca42a1854247dc3dd87c50fc6623c244881d293547de8fb90318c0e0c9a1a5d03306960d14818407380e601bc2c851f7854220c48bb80bb00521f14b42988e93bb0d74006442393ba108a150c60722ee1c1c6f8944b0c0e0c9c4148f2b0c0e45dc19392f110520a843838db523ee630422f97fca3ef181c19387bb0f8a207440c87e3064e623c72491f708924e949608404a153068c55e42a18c0e0a82737c0451cdd3d4ec578ee12aa93926224960e9c1b01240228f529ba700e40198e48957f11241f681e88543207419387bb0f5e0a843e28dd3064e623c36d87e312fa1d941cf8abe9ba70c9c3e287e3103a374cc4742a1903a0c9c3f190a9104245dc15082a50fc60adc35c832725e21f1415593bd1052383496582f72afe631a965d8b503b142a60b5989685432074150508d97f62fe45ff95c9181140de15692ca9c9740dc7259031047e4232150c2a1064e1f14c474e0da6f242a26f3d8b1204511869768edd0332379a150c3270f8a1eec41484490fc6374c2c8806f054207a423087071c1a3cae2f185c09c1b45dcc608df18bd6603a150c7e305420f1c93a88212dc9374e224840511720fac1504a199dd606a470648f591ea28646e98df11da13b4e5378ed29c8337d40d18ed49bd337a472081a31e5563560d281a71bc5634e12b953aab4b2adcad28a88b1a3117cb204dfd834e37f2c67ce0f03423e52c66cded03463b32059c0b3238d27fe4ff89f6aa072abc5588ab92a062a9ac65c3b1077e315a08bc0b5016e045a478c35b11e1109655e95eb0e161092c64d191318f5b941e358c59c1a06847c9577d88a60e6cbbe58bf853e0abc35c58aba05239640d390faaebf3c940cb8fb0acc743ec0d28f42a78f1aac9e34f978d4e5d7a6dacf971b6a3bba7cbd663034e06946f34db59b6a383a778d0091de206a47084ec7a0523f1c0cb8f42958b3b1cc554abf8fc6114c2f1977c957b1c1c55f8ac509be2af2212d8bf1de238440ce8f968567110c21242a185420acac61c19d1c19630636d84a2b17f4bb47a158bd83463732c52d8a5161d0ebe95483af162140ce8199087068e3c2a5cdc4df173562ee67084df195962e619c8030856b3dac85d836320c5079615a81e49807300c5ff8bfd2502) (q (ReplayFast.packedGroup 6 0x379c2a5870730222754795c175252220924eac1c92ae6152cb878dc5158a40ac72d8ec113aa42da770c7e7031e0e841cf81fd2a35289672d8f451d8228947c44de78bce379a749ce7f1dde3d5c7078a25944a26ba6f3c1c91bce16343cf95730a9614e474981b703d6481406b8ee09e1b2d6c8924ee1a5c23e247a28ec1216e396c23993569d27379c3ca854b0a92073c74994c31dc21f84a8d93089dc3442c7c490d906b63caa749d5732e1e3a449bc4e2ba16261ec7154e71a1463da41ad908e9c971954b744de78a961c1c2819335301e03f42c594e12ae6073c1e6970f1cb63b0485b910b04fe50322a5c1cd0a95374e079980e9b671f841e196a48a9706e4ab985dd039e152a31bc6371c95152e2a785e70e0e152c4ffc7f70f7621122a5c54b0e0e4fca2a5ce930f8a27fc08a854b1ba64e2c0ca8097315a2af46d992869ba74e2cb5398a693ff4e0c749858b0f8a63ec2f4858d0a9a1c1c29c86e52d0a374cc7080972ad601fc0ca802b30d20bd44ff4dd39cde2b147488101315a374c55e8de703c222744418e711b665a940f088a3011658c494d8231249e3c347709102b1f715249c598a72986621c80d58a7884a629cb5253f38bd2210a749c5e71d254e2e3f393f29ecf62740f0815f1e393a4e383853930221eeca5685e90a9a073c9c187073022140c239844d29c2533c7b38ed31d254e0e3f3903f873e406a7b3c4731ece1ebc3e287bb089a4e0c979949b059e40fcc4840038006567a9c1d03f270663da959c707302a4acc5fa932a9ecf3bbc7078e7f26ae3d5a749ce2f1ece3a4c788835f251a26ba9abd8fb135d40fe17a938b26ae475c8ea903f005e07a2c80c9af31ff220cc7ec89d313963ee44288891b4a21c4b8d8305307d5df6bbe86ff07c5630e97698c297e7024c5f94f6186b60d647b04e21859a3882c7cd4a72e1d63de11698f593ee2a1ac70c83b1082637e3f08453318f025c14683c30329630e558932b157546ae7a290d9216e3e248858fc920ae041c1a391aab16b321c8c652e180a6442c7a2912521b242dc7c4835b006a09049704fd181b6039c7494c419fa23f3c11e8fe296632cc4c5a8c8b07a23102c5acb31172119e633c922a9f8f3f1c7df4e5982b204aa4adc317062a0222310c62112b64bc4a4e920501ae3d0c72c98789e873f1cc584e59808651b443798b11dba067472c8e349dbb3c443858f429cb300d40ce815b2be6396240ed8b5103a3bbc0cd8edc903b62d40d2881cb16b3ca480381971f6962be0af81531edd371e06d80e11b8d0ceeb19833b03f60aea7e3cfa50e163f1a81ecaff160a4c745834b5ba07a2d6a41dc7f70f7620ea80ad0151c1d5bbeb779022b15b3b4c778870b1bce5bbe79d81a31ca13b1e763989e841b083445c52b399ca48265848c4f2dde30027bed2090e253d7e7af92b31ef961e67338dcd033a39d2863c02703ee45c24ffc9ff21013df67af8f7d06f6431aa40d02b1cb606647e452a9a5525202c38c10f03295686ad09500a47f114491f58638eea2012c29d8bd1fe541268248376af5f037c0758e948c2b18549024ef19de240a29bcd02b26f242dabb5c0e301ca42c2493c9272015300e6019198a58f4b1ca9bd8792f5e3b7a525ca4b078d3716a9b8dc4acbb45dcc07560f834e06946f55379b1be3e22854c15902a63b3a822c15902be3c7a819c4d9155139067208199032e37626f1cfc91e8a067472d44cf899e3b6cb078f92899f133cb0781991bc5133ec618eea85430a84ab984ce86970d2c8194df1aed61ae2150c2a131c1300e72e81a31e8d0a862eb82a08fc705dc2c842a18e0e0a848bb8df0875f4aa41d78bb68b7b533c97342a1980616f43df8791099e0a843f187070bd6073c2f1865724e2209c159845300e64ef48bb91ef051a1ac404b9045140218d4105803107e61d8c9d88194a08b1efca6182b12a3625f49dc4e618d661a9cb1982bc98071e442de84cf0542073c41386b30d4e06e40e68dc10f96072493886570bc617ac2b487072152129c9de9177045a0ca431a82bd18061e4432b8e6098073d7c6014e61958a4de49768e61312a137c8224e619cc255e60d18e30a6f33fcc74093791eb200347f05111831e0cdc01850a9a152178c2df50a98f220a8426781cf037217ac41394d7215116f615084cf0f22195c2f185bd012e1e4415087e322ee44448c6877528325a92888c707277a47bc41245bd8b7a133c15081cf0f22209c32b85e30e0e129c224859102ee50ac98488248b7b133c2de87910542073c41386a70cae178c38393bd23de55e22dec7910542133c0e788270d621a9c2f585e322221c1c9de91772af2618c2de90a8aaf316fc4d58824a5334a646225557a04a394c0d18f3ca15340ac72d912521523d12888c1b9099d3d4ec5795551ea644429bccffb1eb20d747f043ed87da14829afd2713159133e2eb870722ee37c426752d183ee089a83fc01120ad3b0e3858ec29deb065c0d28fb8990f1b6c15286b897db05440ad8f7094df29bc9684a91a6f242e2267d3bd2506133a412c5c122591dfe8cc8c8717da065cc6344cf864e1e44150865722ee1f8caab84cf30aa62d42f185eb0efe20941ef8a91231a1b4cb0e4a9185420c9c3f186db15224c444d582a52a0d2a4615087070b820f1cc7397fc8eff0c9c3c8882703b205ac2c8844926be) (ReplayFast.packedGroup 6 0x37be0738ecf1e9637bc714968c9bd726bc09f81091da1374644e8883135e04fc94681091ba10d7e44e889f110636946f5835f251a39ca6f5cdeb135e37ba72ec9af1e9630ec6f74d699b963e148128ecb1f81209617592d08eff0bf40cb8f4b1f5a39dc4ee8f9e895f3bcc7098f99215a3d62058cff31de6384c7ac93571d01017e02f80b10e0e440a184c5dd0b8502c62a880b100be081c29c854f061217747c580452c5e2094a2587ff31be3d1c0a889af1112220c9028f4723321dfc44e8035308612ba184c0b100be58bca2592f10a723e2c7a389af1106227472e980b233102c602f82070e0e4f4202fc05f293a081c02f87951f8e163405885c70eea07ac03f92e68163154402f8fc70162481472e40b19f8e017c2a68e7d1f166224a258f470a725dac05890b130f642ac74a8307935e103c44440b19f8e5dac02f854d1cfa512c7a38f8b02a20114c448473006a14e473c8ebb224e447425580b110b20c1c1848d692e353aee7e3976b28963d1c0a880350a721c2c121911730b222244d74e799d863aea727c5dd0b81017e2a8805e9c533694713c89f301537ce79c81a31c9d017e1038fc72896162c383853900be46647ac94e31be6123451580451c263bcc8168ff3202e05444d7824301c65ffa02fc05f040e1c1c7e38df30922123431c4df38f2a38a4c6c44afa16242e4074843b109612bc11c903920c20ac4b0c405f9f8e3e2c29c820728963d1c4d78883113a017c6f987951c4e529c714c5c700fe1dd49734e27892e126c31c4df382a6397460191c680bf081c7e3944b0b1a162c29c805f1eb21c1c8cc94e31be6380c7c68ee3135e22144448da510e2246471380d71b8a6194c07848d095212fc7f4954b1fd5389eb46847331b2140c07984a928da39e26f9cf991c26038c5158e131de640b44d7815104862214444988d30b2369421b901f2d1a357480b405f9f8e1c1c2c58207289644b4a7185392152035c07080e71b8a603c2868def1be612a425f848d021238a402f8e26a153081ca2587070b1644b4a7195370a7242a4239853aa1534444854815303c24a3644e889f11063694b13813ea25b1dfc7a3912d01ce6112896cf8b0a726402887c15303c142a67a590a9221d44466f78ecb1bfd443e52091059b4a5732765c15302124a5409f48639d9626bc2728862a15b26bc946968ca0ff0424acf50518cc21c123b0c7612d7d3f1e10387fd0b821c1c2ed88409f07130c6e94f6799c2564465b4f2b831644423f4c1590fd13b763ee96f09d970384c2b4b798d962de20a1c1530285273636089cc9203010c4804d87847a361a745c233294139360a89508990f03d4ad04a4f82b23b2a33ac6cb0ce91a1e128820e8c3b1874527420d8d0e08321abc74f06ad11ee35f847a8cdb1b4433649c181b6610203dc44d00f51ede0708e8a8cb71e6cb67437d8fce0df22dec883135d0bdeb0e98b4840f0bdc10381770b7a4a442cc8087304a44b22dec2f7040e1f243e5912c85ef081c0bb844d0b321c1c3e187cb0f6e1f242f385bc840f512c7e3865b0bba393417b8f2b05ee196c72682070a723e548158f451f9244b47849045020e4a440f0816b113a27047c442f79dba196c17b8707089a624c2428c8729c13b767268fc70cb60bdc2ee87071dba3cac383820705ee3b7432d8f669c9b0bdc90285e91c993d9e7488f951ece40aa726c65b05ee081c7268f830b16163477f8f95205644b47a290d91e124114129907f03c13d9e7b3889d10d6014c8928f4521b242dc8229051006a090426e924e9f0715a4103865b1f2a179c7c14c87898a52446de8c869c9b1c1c2c58e4d05ed41467e4946d1d813ad602480431d693f1e32d936680233cf4868905100226272784c0e701d242b232dd44b1e120bdc90282070e0e17a442187c51d8e1e7c2a885e71f8e44140eb92ed0cb5441676385e70bd215a47c1c9d51e870f3cc614f098e0e0bdc76ec44d1c9b179ca7042f7a8960bda41dc7f10ede5d6229dc5e70a050bde2f3883b05ee081c726883b29e63b7429d82f7040e3c240eb98c08a7720ec17b82071c9a3b7417b883b040e11cc29d94f31e120714c604edd85ee4d9a726d1251bc62af241dc2f7040e179c41d4863a51a290241dc707220a374c28184730a7737147e4902b1e8a436472d968d10c657e217bc5e705ed0dee827853a85ef0bdcc44837a8cb73e0c8809123219e1886084984a86f70bdc0df82f725e258bc3d7879f00fe443c383910502ea20ec103854d06f618847a198b130f23b74255819d1c990dee32d8abd220242b47c19123219e090c1ad837a8cb753cca6b82fb0cb663da887c1c505ed44162268f5f81fa142a41dc7c5252114ee79d853b1f050bde88282070bba17a42f381d70e0e374c41d85510a9a153c02585691082210cc4387fb0f3e1f147af910f203649d417b83c49ebf3c6c5538aab15622abcb7d8aa885ef3c6c383910f29e6535cb62865b23160bdc82c92ed1ebd441610389d5079e3c6c2b485e90bce630a6f3c5e9108127562a881d8840f0734103454b9e7a4144868910531de3e12103c5dd2ae6152c6f3962f13aa025c8c993672c5e0a3413f8f4521b242dc82b8241068e4bc47a287070a7240ac10388252207179cc084207a52205ac7c48207020a525cacf49d593aa152c9b34d2799c2307c69349d58bce))) (q (ReplayFast.packedGroup 6 0x20cc3ba8cc115761e541d68cdb28262ee22a5d22124461fba273d13922b110962ee8011084a33c21f5c5dd07d600442b484e71976335455a8cdf176630149c2859d19560f5c8fd8b4c89cf0044212ccbb18a6335455a8cdf180a0f4c2a543eb802233c21cec6d12a650dee19a833117310ab640d873709fe1a2a011c69526d900462f385e90046109427380110e0e0e7415682ab054e07a478688430f9255b4a2585510a721ad41bd41e9a6ce128c24f89ff10861f141f5844903d10e7621287e10a9e512c011855109ce00443838539225e193c192858b0eea0b1480d839d0f8a19448fe437b957a0dea328c24f27110e763ba956d00964cd4c6d970f157a0e72011c5dd084a1ffc40080110e0e16fc41282a7004658bc35491fc8047004441282a7084a0f0c15585bf0ffa20043ff91d10a9e1f8427387070b161634025802313aa5c1c27986e5094e0c5c0f486770e09008e00888250a9e10943fe87ff07861f842a486510b1a162c12b83e3062e008a412c4250fc21ffc80d87fd002247442a785510a921c1c897864f0b16012c40a83c48a7714ec78f4815a7160e5c0ec46b596b65bba354c257247e0ca432084872f151a36aec8ce48097012cc6b4651a50a4c22212c5e70849193e897962f24c21662212c4e700221c1c21298db0b8e17a4420956d0ca1109627380110e0e193c07892f1084a03442f480b90bba17044208651a24a396c32892ec884b03c4a4280d51c9e1092327c7071bce139c00885391c9e1a34354854d2896154432746a99b1a48144ea468d8022139c72784730e0e1a341ed83c905560c5418b92f11cb63b046e08f008d1b00442738e4f08e61c1ca66983b2896449472d8ec12e1e527c255854d22351946b8781712fed193e760911b224a12ac51242e7b0e6068cc3b42df85be0b9c35c44f38fc21e542c6877508a6033400f819480f71e542c6807a89cf1c1c008844d0bce296a103c6bd0ca24d7202fc7750b310046103870700be00443fe90ae89c70d1c81c40cfa5ee0b2c1678e8c802300440dc80ce873b3cf45c4984d1f090bf68ae983e84fb423c7b48f1306ee428a067c05f0022081c228985d0c9e017c008820702ea4a4472781eb01de035c03f9205293a3a1440087e10f7e512c3e5853908e6138c2f381bf0a9a406c737827d04fe513cbf9957f05ea0bf401a8bed073a02c40678101165a139c42c884b10ca220c72e439d9c562aa427984df165909f638393892afe190417a84870e0a1ae41ce827c8c9f004402f817525221f2c40a44f39e663ac47c093571c8d138e0e28010893710b43e0435f885a5ce2067cf331c8e06747de40b193fa3c4a008c2070e0e033c9e8849b019e081c008962f294e5cac98a86d30c821ffcb484011840e126caf080cf0e0e017c228929101061a342f4879b02d605dc0a78207093657042b4853908e61b4cb4887e10ffe177422984e30bce07349c1901b30223714058970706be1bfc32784a7020213cc31a97cf002262ec60f947d17ea16b2271c79b07365df2257c6a90d6a128224dc0cf040e1c1c9e8805f040e12bcc2d85dd092e126c2e087e10ffe1904714901a895f154402f8451019e5704948882502ee053c38385391f323fcc7798ffb1c263d6496789af04820114257888908e63be490884e31ad1209610385dd0b7e14e402f8451040e033cae085510bd21c1c2f39811104a372c2ee854d2522020c3468177029e11cc36984af1bde39042678df3008a170412098f1085a1f843ff864f203607e443184870c6a1ae482a839d287252d444484df028616b2431c14f00de377c250943924362224081813e904b3da47d38e311e26218c85840cf8aa2033a3bfcbf5303a62422d6cca1188e32946538cb10a97060c5b444c587ce10ac2094491885a493a0fdc1fb006100468228ab10846139c00841018482620a067c05f0f7e1e5410380cf020215242ee938b012e1704a6187e10b590406103985b0202135402f87cb040e033cab987bf0f8a1e5438385690a7211cc24884c50a9217a42ee85e7039e5a449c594cf0fc2114c80d9707032a009c0588dc5158a14e42a5835f849a0d7a2a5d1d709e70eb417a8e61256513166e984510b1a13cca1184910f7e1e540258e4f002e13143f085dd04a63b84b83435f86be078229dc1a31c6d040610380cf00be1efc3e587c50b1a1e542a485dd2d2207349c587e10202114c80d8195003e5faa126d5791e25033e103985b0e0e017c2288207019e538c2a587bf28961f2c3e2858d0a7217742e087e10a9a179c80d8e290a2e125c5629635049a3fcc7ac8e0d2022310407593391bd5093656298bd01ce14ec0ec877f049a20940fc91d72a0d14ee0738eff29225214118824d04fe0b147ae830b11a623442738858819f152c103944b0e0e033c29d85bf099e17645ad40cf840e017c3df944b0a961f2c3e287070bba17043f080cf0906179c7c1901b299e37140ec92c5104a07e48eb9898819f1efc3e587c50b1a1e542288dcb258a508c067901b03f249522a5c20730b6081c02f944b0f961f142c68dd1092617a42f3854a9ce7405ca87901e9c53094c15893888a971f2c3e284510ad2152c7a181d88a973bfc0eb823104a64bb42a54dd188e612be56285391ba23fcc70980e3095d37466e88f691c623e9c0708eca9ba3039c6f78dd103c1) (q (ReplayFast.packedGroup 6 0x1c8c8ec830f103a1c84be94723801e178436787e52fa61c840d381a50e461cbc38e83212c5239542f88e508e4721cc38d8f97294e53d43918f3e90e71b3c35c95ad1b6a3cfca4587238be23cea390caab154e2ab48a98aa889d72fd4806430f8e361c7418744c984864932187c2890d621c542d9851f26961d5a144c6811ab506163f291e8801f06141448841205643f4007830f108213246628cd119ca338c66f8c9524065dfa274d42b26b11326137912b02c21f9c23986db0bda132425492351d82130426580db224a446c21c88a509d2639449881c912a230fc7c4400fa05644ac87e85f1224a17b4260800f31ca069c0c78e5b01f2463491a94a685130a2462044d3907e43f2187cce316120f045584289944206143f3828921ee401c0b085f121e643f439787290e361c8c2f684c31b1e426c87d830f09523a9c121843d1c7e5934233c86b1201003e5578abb001e2ae220cc0db31650c3e07c8a22851328840c285ed1b1e3734144902b31ca069cba04289830a28842f68d8f1b9a1bdc2548707107e372481387212ad607340e7818b031e383c73f957b201a119c018964d10e621d446a8937083203643978ff105120b3c18744198952408c21c8dc109a61064915901509d51c863f3881d319e5b9cbf0986b27f61c8403e837f2da137266e68dc92c3e1cbc0d391f70be239526e6ce891571372641f879f0bda1c1c8fd8dc9034e066c0ee8de703be17c46e887291eca130c8ca98ab0ba23ad482e98cf1b9a090c21e828f254e073c1678e449bcf3954ab58fc29ba347dcab58fbe9b932a9c5578aad15762a1c6e1c6ef2db9363e3f3826f0d9e59ec61581cf276128860c28d8f144220fa6c7d2390bd935a691093a294431b343f385ed0dee1d4cb3c923504f653e4ac0913f0cf616b20c2ca21030a315a599d229007506166208a21166643dc80385f10bda43f487984a9098621043978f651d4e3f448768cd902c206147bc853d199906160e48fb503060614c154b3399b23334be99769072b2ccc1ca8c08944331045108c4b189a3164bb08c489443288487b90070be2058487990fd0bda3d94261883f108243b475a85d11d4e1e7c38387290e5e10bc14780db21f6426c121946894430ee455d83b914422aba638c78917f928861d98bab12df5d845d4440f87a62e52007d02b225617b40b085f1095244947b284c322363b0421780db305607840078093113a228c4b78913081e28842084c41998a33446728ce32ec232da60fcce32f46313a18ec71b063911ae367846a8f9f1f3c56e46ab8d561ac439b44af985e497c64044a7895e129cb834b89b19a3d5a597cc530306335255ecced180a0dbc5d94aa5a93639fa547d7cf189a2ffc08c8cd6944b532c39b4a1f9c463c140d18fde93ff3cc47dd819d1c890b2e4ff82cb059e370a4ffce211b9127f672f8f03059a39924ebce69059a3c1a3e7c7cf1595218e38d9616902b1b4cabb47cf954a017455045578482417a279d605063b1c8c35c40e3863a3fc40718e0e863b039c0708e2e855b1144226873883d32fe41b78ba680f7499c2ab404b855a16343ca858b03d20c744198775009601ecab687e70a92154440a901a884b144c950431d83d20ab41e682a700ed07a62ee81e885af20a496b41e9855a01ec16b956d07860c943ca87e728961dd42c6858b002217a406684250ffa1fec55a831d2a76363ca4898a11e364e2c28c80d3299e07a4238431d8fce0c72212c7e70b1a1e542c5804b063b40fc4ea42d78bba17a4156858d002215a442083cd05560a9ca2585c12ada4d649be90d920ae5c3c1a38a8e819b0f6c192407b8bd217742c5858d055a10941e287cf143e0f1c41987e1069e1dd4190831f00f647443ca804b09e627541e792e70e3240dc22a89df13f60e64522407b855a10941e386cb10661e543ba83010b1a162c1d68a6918b2033403d831d2ace2d4c67582d71815209618d831d01111f3e18f8321011119461e98c04855b17a415643eb87ea4ad2156c5dd055a0fac3ca87cf0ca220944318bfb196a328465f91fb0c9e2d0c64783d724d5218e1d68cb50a9632fa328c3eb0f2a1944412c6cb10664bfa328c7cf055a0fac3288863104a30046538c9519c647ec3b78c71169120961f582ad0f9e194443183ad104a4bec8fd89fd0ede50044d8913913ae324c5ff8c71168d275e4eb925b192d27f66048cd9193a2d441eb8b2e90c7193c412cbf9195e4f4c65246518f9e0fac1d68651104a336466996e328012096969895d245226eca008c0919d22edc3c48627065e4e823e7ccc107d61f3c431834f104a16fa431c7cf055a0fac1e686cf19621bdc32791b71c924ad2412c64f1961206e9f08aa08f9f15a455d8cdb270a2ee235ac7bb271519462a685d08c9f4b8c3e285ad8d9a5cba156c3eb0b1a0eb432783c70d960d3c41985ad189217749618cb90f0a2aac51a85bf196a45945a186f9055916b61f583c70c9e16b42ee86cb10664b0c66e8785189e0d3c2df8cd125c6144c65395d72d2d16b62ee83eb078e0d3c419864f0b7e4b8c3288aa9188e16b4354c3d317f119461a788330f2a1dd4365858b075a15a41e286510d5229143408739301a1f3c24984ff23491aa637692d308b6257c914892f00760f3c1ea975d150e504c5914651973e2a8c9c28c4c8c9f0fac62c83c70bba) (ReplayFast.packedGroup 6 0x46cc35c8b8b0982300c6a18b85254516c63ba9419078648d43e28e651f2d0e462f693bd22ee16c4195817b19be32dc6688cc5189e2c2437093f725460ed44b18b2d24ce1c0c1c845b18dca5a443ba87e10b62114e22981950a4253c43b245b18eea1ebc69e940e832355cc8bb817b30aa1f942d585e1032606442d88a7b069e3a347308ce49d1b545481098969cc3313c73083b919c539866628b490f0e398253dd65d2ae645dc7468a7b15f246343ba91770db25f744d587c5232622e253dd4a714f65bba746d57310820f1c5d04e8999a233146718b090a2a269c3c386c512be257449289490a82101ca7c92b5192a0fd422c940a9cfb33446628ce31612269c91483b6902f0e2c6688cc5165a205a73ccce30772313a1c8c17b05f6096caeb83909cef329c1b38c949cd30eb41da97dd1611398673088fc9c1305c4aca4df99bf23ba470481971bb9399624b93369cc345349a84d4f8b8e63e26a6ccc519ca33446718baf0f0e450a69ec3ad198a33946688c4f0d1a4f725d0cba121f90b2e4fe81a3059534e631389972d261e1469e4d23866a4f9a689c0dd2a05320e1208dfc97a32f4468d4ad99a9e2b6469c8d4d1a26320c6919317119644ea72fcfaf1e42067471c4a7f8542337a53dcb5b19bd29d674b9087217a1c2c6fe4a6d9f5e42ec7b990e521ae41c2310d0fb21c63ed486086211ef128467198f15033a3ea24f6ca7b14ea284453f8a6d1c3227b272eca4f16ca3bb272dcb5b28a9394e2d785b29ca33fe477783471fa92516664894519dd392664e8cd9263a3332723ccbf0ad63332720ca490be23bea70ace2109be38026edc08500fa142a4f8cddb13e23852715c72f2fd938a6add981f1c47095c3e94e21997615ac664494599322ecc4a28cd49c23333462583b317552c966fb8b249c1f384c2f88e529c1b28cc2b58a3a9c17111c9d24e01994215ac6514dcf811e024c6e74dfd81266122052c277014937ce37b96469bdf10f421c91229bcf20fc2e888409ba30c4c42049f381fe1cb44f94dcd9f2e356a6e4c6ad0d661cd2322c0330c8a29326ddd06d0552009c8ce4a2381ee62fc5114d6b86b6585269fc09730e12f460938bd0990b5e3c4074af7990a0f041dc8af6990b2c841da8c8499fb5b7467e4d11868a59c2564c0ff1a21058e0ab81628af315e42b98ac8988303e4620919482c7058c7a74c2d985a3af2688ca71317e31069d394ca8c9319943244c3f81d2569a616ceb90be239fa3adc53d060d02ce07080b28c8b38043228e108eab1d543ad87d2974340ac0d28f4495f31b5cb794a85950a2be41dd8ba095331e1c3c48a988f5b1ee43d687648c931924ba44c25984e203a60fd89b20512d9e06d982a9443347c616805d1a7d0b1e01982c7149919163228e0a93bb309c4094951a77e560249dc22505f124de407925b0dda1bbc5b347a78eda1e9a498d107220217c480647a78efa54943d348d18f0e1e2461246718ce22ecc91489c92efd003e2c0800e914b1b84bc14875831a32cc2bc8cca90e72bc4a2d8ae0901313948b7472387622e9a338cbad263a2e92189c80926c6210a144c93b0be506362b9856b1979003e0078289062606344208c4f19c62ac41dc90fc86270c4c0c68841001e19c42f090fd22565ff41dc8721989615ac62446b187a62a52338c18d001e33dc6668cef0bc232bc26f916f197d063600782890319145e6718ab1077e2eba279c6ed1a2106360c6800f183e134c87b85e10d1a331487181d51ef214f48768423a7024ad20c6c18d06270a2400743119d122ae458883bb176d06360c6800f0fca1c1c95490f7200e05842f890f321fa1cbc394871b213643ec0738243087a108c1888dfd275213ca188c1cf039207348718f791d4e0b3c022831100024a9a187d0f7200e17c487942d9810a551a0c6c00f031a0a260c99136831b09fc383818d21ee401c26981610be21e7c87990fd0e5e1ca484d90fb01ce10f4121831311a2245c338864322620a3c16c90ec831b003c187846908de118c35886b708aa0634c0086cf0fca16c4be995e31e6e4f2cc67828915722ab45548aa3154e4c5c3618dbb2f9513ae11f93ba861f003c3f29515031a600426a97d305120c3c8158fc903362292187c00f039a073c187912b22160f54625857318a90c3e3f2951530021354187956f0e5a0a7c3ea812f1b6a2292187c6cf258659644fb4289966a549c5a8418d801e0634234846f08c61ac435b883f0d9e1f942d897d32bc61c84c6782a91e6e0a220c6c00f0fca545441f86cf0bc20634be9851709d6456c8ec851d0de61c6c38e830f1f2e109c811881d290a40749928aa889d71f94a8a84ea8a2f17843f295150d9e1c8427591d9061e2072275c1cf09d5063641f86cf001e1c8cbe9818d22b6476428f851d0e3a3e5c50080b5041600c20c6c5e10f3e1b3c13f8707039207340e7818d0de61c6c38a871d227e0a3c8598f0931363ad4121831311a256b4527959705b210f488c418d8d9e1f946b5826d031a145c397829f2de5145ea8a879f0d9e3f444398a4f10ea079428b8931016e356c34587c702f124c638384d50e52597c45281a52cc63b347888f35048601149dd48a595562ae4556876f22c21e1c9cf487588021292439cfd1025e4644c578083044e2fd47bf8eaf214243244ee907c8e47003c2f0883f0d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11a4693864f86321f84a8a86f90d961dd441983851d66193c35543f1998a349c4c785a50eea289c2dc8e6907e21f848d49511194e5cb43ef8cb7175e337428883310ee634e2513ca2716120ed41f84a27931e169434686d904d635b45134a4b980252645d74a27af1e1e1c8ff8a4b138e1e4c37f8cdf192a329c35f8a2694ff2f7c5df8be129de2f12525ccdf192a329c66e8b5b29dd263e662893596921e1c9c38bae91c74a4c8f848178a2a0dc44d347bf83063b6434e97828f770cc43b683718fbe0dc23d9c1832a251ebe28a8d848ea31344b624747949663a2327c6892379169662785a51a7635446928c3507a60cd473c87510ee62f8a2d2c5a519c9169e10891f08b4b23441dc868d165a5bfcb8993c88a3b0f54bbd935089db1e4c3bb953e899f0f1c47a43c9b0de04c21c8c27511c502d637c948480330c9c00c82a10f2202d4414865719be4b7427e83cf07be0eb455885e30bd606466538cd1198a313c5a4845b0a2a169205ac0190bc602d496e83cf07be2ac46688ce3189e348c60040b594fe006600c8ab081371e3c19a899680e7408cc718fbe803333940c883c9072200643ba883309fa0d3c365937b053a01cc8bb93bd013616fc2f085a927c645a419196a881371b2c2dc93b513b617b200cc3c90322615405a80190e8e06441e480b5003245dcc2a80c1231a1b3404d84cf079a2072156c43b0ce624d42764019b0aa17042e385a90d9a147415693bd22ee263c00c84a08a3b205c2e342ad879a23d205ac3910fce0f240c8985522ee512c32780b50bda170437b92392fc23c6a05ad44b277a01cc13798550f5e118c9da9067045a0ab489b8f1b22b60ac4adc80b50a3e1474b5a42ad8bc26154a2587af20ce0acc03993b52e42118c9de88d10d9e15a42d387b3240e0ab438f871909424ba41fa96e5079e47fc4e28911196e33145d7877327650ab6a25985500e617843d7826f20ce0acc2d387b322ee1b3c13f82ad234a1a0483393bd00e64ed411682b3055a16440b58f5d029e6154a258a6f2e422344383856925d21ce482c96e5091a0f3c0eb8ddf23fe37144e28949196e329c6629279081247823d9c26f0d9e125c24980b511321ecc155950531720ea23d9c7370e721efc3d98af88f5f171c7ca464f8722512c8bb807303221f9c1e498550f5e17b42e086f71b1e3c6c155864f2fc11ebe3dd87af0f8a512c03986cf30aa178457b8463276a2ddc89b8f1b22b647641588abf10c52dde4689789138a236c23180730a2e09bc36787e70b4e2ddc90387650e3a0cb415e81ff196e5f645d74b77892e02d49038af98fce1bcc3b282b306720cdcbe24af7a896171c89b8f1b10770ac403b439190760f2427e8d3d079220ec27e83c5079220ec419877526620d3c2d484fd0fca0644c2a944b2a2a0e442f0917727c60aacb54483bb0aa064441d944b078e207256cc6f90632553a4dfcf2d2016065c7dc483b8792171c0c8985528960f1c47a8817892e4ad21c8c3e307210f261e489bf0322615456c944b277a45dc2f68817065647ec50095eb1076614a500d89519bd20eec2a819115b245dc9de85ed102e20ec36b944b0eea1ff43729505092e55da40bd44b0eea55a41e19447102e1f1437295052daa48d424b85650652280256cc5c110822dda4dfc3c912fb337c3708cd1198a501c627483ba2ee16fc0608747a8963c6a267d3bd22ee263c00c849c879345dc039819130aa1f942f0965d099e118c1e487470eea512c2dc915726621b5c78d915b1ca6127417b87c50f5e0f6c55f938123aa41423a3c5e10ad2145c66f897d190a1d1c3c38d1b1a762f4435e883a8793133c23185e12cba0644c2a83c90eea16e48ab93310dae456c57c849d075a1f1455f82b107e10f268bb8841137e2bdc1e4900b1f723bd40cc8f2d1c12390a4dfc9bf15b12ddea258f94937f26fc4e1884d19c65e5c596c76f196d29ee01391d705f526fe6428a7b0f0e46a468d8d3b18ee26fc5bb4a7b990a496c3c38d3692fb270c42689c512224d7469d8d2517c614448b14817a8961dd4ab483c30f8a1b94a8296d5017647bc01492172d0a1592267c191099d1b9678d87fd11e9133e2f0965d30aa512c66f8ca7198a2d6c64a9317099e1afc22b89c7014e56ca35ad2f51fe512de1e1944888a7334466296dd19290fc69048cde87232cb46fc42c990a62f620c8cab119ca01cc0c885ed05921bdc2b483910fce0fc422984fd069e1b2c2df83a12361114e0bd96911d110fc60c587e70dee1b3c6c7967b236e0fc4a8d84b70f5e1ad21c8c1910bda0b2437b81cd0dca0e44419834f16f216fcb4d845f09e25ed21c8c19102f60e4473e8c4e8723073c1648191039a05ec93f8517102e313a164cce5032217b4ab993bd22ee07340e798550722114c164828d06564bcc8fd8b851da50b263f382c90eea16c61e197dc85932104b878d4f22163b045d08d8d2a220b2485b4453872206442f6957322ee073cc2a8453051a1a3497944538dca55cc8bb85b10fc21dd436c89ab0f5e114a2d8c8411b7a353c885951116590e460c885ed2ae64ef48bb81cd039e6154b4885bf0fc21b5c22f8391275e0ca42d8828d12fa29ec662497da77a45dc22f93af0652073c4be84a109821ae41d08c0294f729ec601cfe51f962e16c4a8b8494f7117c36b87e102f61ff41cf83a12a36) (q (ReplayFast.packedGroup 6 0x2ee216bc3b905ae30ba26ec3b90b9e137465186ed15ce31c41dc916516892b9e5ba945918451376573988509b92b9e1dc8abf97ea4f72537c33507a64f0a535ccc3168a32cc22d85131411292e9c391651759289e6499165167d28563c38ca522ca2d02465cc091c3233a2384c7df06621dcca3b466999fe304467d459fafe2232ca1645418662167a270ca5d19b233a42598cae872b06442eb839489bb2ffc9ed8cb489671034374878b0c4e145422d87b312be25744978977129212cc25684e10c8e15042a3870909ba19a484895d51dba21bc13480c693db4e6491489bb2859263ebc087b28a131424bc2497d92be590c4bb82d523e11cee288832f0ee625ca328c65127b90e560c883950b9e333c666873b1a6231e468483b90a951cee35e873b18ea4894632473b87721cec2a58d1918460f4c50a473b8772304c68383d30f12060c39d46abadfe2ff21cac191072a1aac67b44af895e3522355d7d319e232c435e85cf285e336a1cac1910d56315c2e79769072a3362468c9c3243e1fb665787b319b11aae0c886ab0b9e314c370874fa426270c90f8c472732313239dc6bd0dc248049c689c30e8653ea355c6ab077219d4b7f46ab87722fe498b89c3109a19d489d92bb197519d63b78771175118c628a81830f761eca2cfc1272ee90b5e690867517050646558800f801e06442cf83df0bc60b5c96e97b919c217ac6628cdd19a22ebc60086310c4e1f7428a86aa85af0b5c7b346aba81225721f7c3ef08e10b5e00781910b3e178c1ef882905ae17acab492710d563342290c5bf164a36bc24b8a6f031614849c546ab8fba337c6538cdd16922c24318845b0d820974b59895e8b3f003c2f5859e8d1f0c6493f97672a2a59048c596c48b3f003c34785e31ece4b741f0859f19891a3e34785eb001d1a3e6628c4f001e0644355868f19a21d3c6708cdf0306145466e8ca708b61cea3a7c8290f22195c2cf473b8b464aaca4746ab998a003c2f5800f0bc61aac1f0859e8d57003c0c8927110523d9a2cfcc4f19a2329c6008b490306145422d9723131106466718517001e167c0c883df25ba33843b485eb0d1e1aaa0c8c00f0bd6003c2cf868f1cf206443b486ab99a24cbc318419199c24b742f583cf07c20642318ccc52732329a237c51508de4baa2cfccdf19c6145c35e800f0bd6178c31844818fda26c492181830b42167c351874f09011a3e2f1800e8ceb0f448be4631998a3344a178ca6801f003c55845a98f1e18c2237d2292ea1003e0078ce488a7116c8f6939887e3189c31840198d0201dc34387d4801f11bc1f887e7001e1b2c00c86ab08a609d41ed96ed0ea622c49da817b198a329cab085a889e71b2c3ba883309fa55244ed445388de003c00c86ab175e2d2466286ef0e7510761fa942480330fc400c867509e62ebc6628b0908a6334464a87870a2a0eec34e86ed273a329c45e841c8ceb11bc00786cb07e20f0c33a83db2b9519d600c84f396921bbc229401988de003c36583f103260064c3783db149645a200cc46f001e178400c8675075a13ca33ac4fd1ecd13ce66287872f12271c4608b49161209746008c95194e386414b8cdd03fe19d200cc3f10326003c237937b288e601498f400f88de0fc427983cd001e0064164d86f07b65bb4abd88b12435006627983f10d1e338c28b82c8801f13cc1f8868f131e0f3428b80190b8623441ed96d52a1a38fc0dc80ab14d6003a468c3f109e61a3c4c7851711a234ec5c386ef12f9234627983f10d1e145c513468f879a145c0c996d511a2178455f44f389e62b9c23783f10a2e1a3c1648ce28d1f1b3c13783db0df20c6498189e12dca05ec6a642c9998a1e1c4f689b10fe24f3c34782c889e72b9c1f8851708de2be45138d3b170e35143c386ef09e5289e5138af713612be6ac585ec95ef27b46624ae787e2145c23788d10bc229fc55fd789138621346718b2d0fdd29fe0c987e730de0f6ca8a8a4b84f211b2513d415279e2efa4f6c7872272203c3778b7d0a2a4e724c7cb21163a2c642d28ae692fb1e1c40784f313863514426945288df33142378cde926b117c9d7441d883a59b2237c46f175e1b8439dccd10a2a32dc6008773288916a666885150b46115422d93af194d11be66f83f103261e1c39d87e700321b8449a8cb712fa09d4c3783db2e6a5b5413c832d0ebe178440789c511b611b4adc85b90b5111b6237846d131d16a61d698050eea16a43fe88010d721f4437f836b286629fa4bec3f10e7632dcc028775064a28044f683cf2402271c4bf875d0bc225f23aec1930fce16e4be181c50eba5aecaf549ed87e21cec65b98050eea064c37085e1101e271c4bf897d0b72118cb9995b91ca60eac02789ed0d6658424c7c8b1006125f65008e76926b064c3c387db078609bc25b915728860f3c90085e11386140c65b8511175e292c5ad81271ac11cee6628cdf0f0e145c67186e1165a1cea2d2c771274513ce4298cfc87e3313c67283f10b4a3d9c2798d3d09f913ce4be83f199ca16941f884f30d5716e41a78f6689e7331469383f10032169435589350d961dd441984fd070a0eb434686f90bc2263c51396cd0dce13ca513cc0d1862305c22b9140931f2c5458f8b1723ea4874a7749359ece1dd44198385169233746008e190bc2329a355c3f10b4a1f8400c89352a2a) (ReplayFast.packedGroup 6 0x60c40b451d87621e1c6508cb50c6232f212fc25f24dd114e41a87750c66114c28e8d0d1a3e34d43d08bd68a3b114c28e8bcf17ce2f245ee86f909fa2de4b6583c517ca257cb348eb28a3b114ca3285fb0eea0cc428e86a10e46351c37c84fd078a0c64b24451da8ca17ec6908d051a561ecc0c1845b0df213f45bc895f14fa0f14694892f079e1ba4bae445388a614745d587751946330c3d0c3b10a261c8a28ec4530f0e144428e898f0dda2ecc5d684fd2d96116cb4b83c512be0f3c3f5451d88a614443ba83b1131e1bb439189950c4e335466986f916f1114e6598ba907620cc465086ed0fbe32ec65a86f916f24f7476c8cb9079e1a54229440f881e14743d784dd94422fa44e787a117721f7c1d88cdb0306116c26e854119e9273e5e78d2d1a42341440fc3b114c51ebe41a87750c6617ec3d78d0d1a3e34d45eb96eb0e451ebe6608bb90eea17eca3286a119b61c8e3b983310306273cb6546a19a1e2f2467c818328260cc43b986a10f5d147620785b7103e5f3a207c5cf081e14743918cb319865b2c91489c913df5e146654723881e1b84a038a8e8a3b173c20786690e461472334cd011786342c3348d06881f20d43198775081e32cc5d58cc319221dcc1d883310306144cb1c89cfa8261a863bd8370881f103c1e29180881f263c3ba940f075a1a845d6840f27b91a863ba940f075a1b643708331139e265435086271db2334c3c986772f0d26563b9851106621e1c3ef8995132e270c4ae91ff0f660ab24e7ccb527ba0f4c5fd498f8e4632845d38ca52756328a40fc8350e8f1dd43a34811906a5f3a298d33d018d14763708cad182a060c28a92131386487c8a585a3174e1a8c9db44b38efa1e2461442d78b9e0b5c5a98b410dda263a16bc5cf096614c4660851d102218cc90783ad0f420b5c67a47a19a1a1e8468748119982098c2fd8c9f19b6060c57396a08f4334545e487810f4119a63be87a08a6312cc2e785310cd20eb48c04669942a29ac1ea82630f0e2ba49ee93871386452c8f38b988a6320dc41a8ced07aa1df4a1a89c3243e2cbc6818cd48a3b20dc67844b3aa5a173c259851d16a654b44c7451d8a3a17ec3198a6e8a3b18cc1ea85310cd2060c951851d07622eaa334c6330cd20ec45d6466994a61df49c38bac8a6318cc68e8cb522ca0ec45d444b38b9e12cc298866916f62e445c18b730f021e845934669aa5a2be4334881108b258e44af92291392207c461c4d92f31207ebbf8b6090232dfc5b1845709b25e94bf8466996be2dc45b784572b1114c6a9685310cd232c466d8cc108ae1364b65979912bd1a9640f88c3241914c6131952d07aa204429886bf0d4a27bc1ea8cd7194a273c22b987c8d4b1afc1ea8d1d1942480422b84d90d4927be0c1968b0e7e5392352c3d5138e270c49297ad229611f43a681a124c514c61ea8c8f1926323464885132e19147628e83d504c6599475b8d0a8967173ca9688350eea289c2fd86a516da2dec5ae89ef17062dcca3296390966490c5c787930a622c9a352c263193e1afc66d8cc103061a92513ca2715ed2be65ac940716ad2bde3ba8b47167e27a45a08b451686144cb1c84b324862d2c3c985311645289e3ba952d07aa20441d683b5281e2bfc5818b0713da2c12408c3d504c62854535878715d2289c4e186bf2e16204250aca15194529be67a82d71961263e5a38b41131e2d1216bcccf05ae336a531c7810c61294e8b3818319ad23ee13183d511f527b63c393429313402c72181991f7125f67fe8e391f960664c388fae927709cc49d48e3a85622b2468ca6319ee5da46668b512cca33623f8c5d503211d3e1ea81832cc903160c885d501891cc61e98c068e131df43c38c7a8b4f144438443958f0e1e2c67540c58322175c062437b968e2ffc669821911c62eea062c3950322173c062837b19ee1cc462b4453881a189c28a92eb2c86114c4af80c304b625dc2d382fe8e6333646668caf0dfb55843d9437b8df2173c1bd874f190231f4636939912be2494be989ed19161b2434092b5107244d439883f518c2135437e474f989a312cb608c4686f70dec3f88ccf30465f3c658939924520edc3a78b128fe3469c1bdc3b906f6060c3f88a6f17f91fc61dc818327ba5fe44d383cf07a6257c914892f076e2fe46038aef0dda116c41c975c8e9f1a04759437b8b9e329466182ad15d2270c426914b07720dec1c686950fe10ab61e98bfe818b03141568c568e8b14543c39697081a14544be931a895f1454b8642ad818a06442e782ad1726350468b8d4b0f66060c4b192671312310a156c2ad199a1e1c65787b32452272447e8b50855b34cc5c0878711a223f2062c1910b9e031415684af190231f46368c8b2fa627b2257cc4d095e31ec3be939b18dd12be59b97f92fde31aa168d1f105aa4fd2156c2ad05a212bc66744dd8e961d143a683710b4512be1dc8cb119ea0b5e3c0863117710b4615685cf095d0ab61dc82ad0a960b446858b610ed2098c1ea8a5285a30ee43c397f922ca2daa156c5cf194a0ee42cf8cd6818b06441ca85cf0e0e1e7c16b84dd167a320463e8c6d0de2116c9cc895f125e25dc95a93810ba23144313840d0c8e47c49fa84ad04720b4406294c50559137616b8c4b05ae2cdc2e7874e85af173c26e8ccf07720b5c0c1918516a6060cba78ae78662))) (q (ReplayFast.packedGroup 6 0xc9424e86b487d732c45dc8ccf16264d9c2dd85b7193e336c660946508b202ac36393990ee6049cb5b895f084a33c4492856d284e0fac67a40cd8322289c06686010b0103360c8860f01990896bbf89ee819b142406683a1073605ec4088191144e1fc42e787fd0ff60eb441a883716560e042598225014e52445e5956b2b360a342328e9100fa46440e48ac51cde22c425785a30dc2203c4e388c112fe422c7f881e7114227a45708b0f06de2bba4f4c6e10d82114c389863d13d257ca458c70905ea297c3ced61923f9168e2579803162e62945719803162e62944e289c3127a487c2d18305168a57dc5a145a396024b4c58142259022289c0c88509019a1fc42e787fd16562c6459395ad106a12cc1c083a10736062c0bd87fd0ff61fdc41b8b2d157a2be4370880f0c1607344e1921f1636128ca6b84551162486c17f85a3044a143c3ce938a964f289c0c88837064a56b47694b199022289c0c88509019a0e841cd87f10b9e1ff43fd87f7165656b458c4b1bb0121682257ccc919aa2d3460284af19552c66180883502f620dc58c81cd0e120bd4b0c9144963320d41c08b2d15f220dc55e8b17314a2b8e4e181e9243e4b4c22d8b490b4512765938b1a819b20440c88509144e1fc42e787fd0ff620d441b8b2b07022cdc5ab8b3d019911969c0849d08ca46ec040918c819b0f240668ae316b10f26192912f07912b8e2598abd0dc2203c4e1921f0c165e3413c8af916322b8cc3795b696332c641828b1b30de04ca066cabd09660f3c1ed80cd2402270c90f8ae316b33fc47d281991c5d2b8e57c98a503d24b4c5fd836f15c52d5e5959637167b2cf48c6807d02692cf60128132964f1bbc5934b37944e064441a84b307021ff43fd88370a121b94a488b2f157a2be43708b570f420764305880f313e27144e1893d243e2cf403e80f7029a57acc3798a50e1607a49698b36967b12cc1c08b2f157a1b8440789c3243e271449e827929221f9c9d3918d004a11940a686b9010644bc8eb95eb05ea629459e81e896af289c0c888350ffa0e045978af9106e2af428483db019a57ac58b98a5138a270c0f4893d243e2cf69698b3c969314546594b3d8c16627c3858b3797f65c9c5714b2f9ff25a7c78e4811832220445134b2d9e3a3fe40d18e3496572cac4bdc97b039e513a595cb2b078618040e797dd0eb25c0a595c601288d2c9e58f9803060a2c6258fccc9163e3352592ce3327fe3fd2590cf1b07364bca58fd6dd19312c7664f83d717ed2c6e5a98b4d168a2d1c5f88b3e96332c4c58296dd15fd2c5ebbf8a14962b50244e24af9975a2ffc1b78cd689671e1c2594af794422eaa573c3cd064a605484f4a218ee24f3c9d18a2095cb3354531ca6319910fc667583f1177129be9d197f90f6529ae535923b168d29aebe48b2a94c72f349d14a53980a48ec5a64a278fe211ba510c9b1227228565fe923b168927b61df8bb888df06442eb846e8f671dc45da446f88de33dc2378ccd0f6611bcb608cae939f1db409387a4934f2d441eb8c08932b1be43648681256a45a489a964487830efc1e08ae491875efc53c441da56a1074660446f8f6611bc3d988c3132a328a3c6c6ef07ae0cbc3c69674932b152c4c7c3bf1755230eb6093a30ee22e9a168c40d05a11ece0c888c30f66469c0c847b38f660642472c9c3109a23944c747b38b9e330c3d985cf175a514498b498fa82a2ef2472d7a1192516962d2846f99622ee42378cce8b4b152c5d385a51945230e2e78cd8902f1bfcb6947eba79e4d745ed47b38b9e32923d7c0252b791e962b684248f4302fc0609491004a01f4be3472397aa0eec58d47098dfe0bea257c3d7095d1a8609384248cd3314c6268bf1188914766298c5518925e1428e89c48a5b1b844f645098322175406244dda4be2fea207cb43270e2ea21dacb07076a5b345ff4357ae1e55cca4042d7975a4e1c5a340c58322175c16b819106ae03146368c8918fa31cc28885cf19024b4c4ae8911081e322cb4481271745103e95a83f5284a2e8a062c2d7018a064420784dd189214246328c7b25a648a44e497f08a13064406282d706ae103c26e8c492d8231a463588370a121b2c2898c5b2636257428ec77911c91376334851d0e12137462445098b764d9a26ec5110b9e31fc3b5856d262e2714488893d0a5a48b43d2440f881e312c31987232d1e311a1abc2d718b2064406282d709ba1a841ab8c6518de31ec28492d286af1c2437092131386487c1ab92d318910d5e37092131386487c4e2893d1292244428a8c6318d61dac2b695f726d247944d393d92e6249ec21883e70cce05fc1ab472388b6116462d46a185ae103c0c8451d8b9e319a26ec63309ba31b46308c7d18e6173c64092d312be2494497865314260fd435044dd8a3a1372350c40d2fea4cda28ec6e10c66147422d958918de317496988c312bd147628e86698b9e31d228ec6e10c6620d498b89c7124a14744d586d90b9e317c9068af48a3b16dc62f845711851376370863318ca316c2e796dd18cd114e360830504ba0a52207c5cf18990b5e0c885d7018a064416b840f0b9e114c26e82d7081e173c229851d0cd232cc66181830a265b2c91489c90d425fc45e946a189660ec4198877306e1147616b840f0b9e114cbf182d7081e173c22983b1066214743b98a8f0f0e) (q (ReplayFast.packedGroup 6 0xa562f0829509fa4dec1568cc319220eb46258b4508b2060c47f8a08852b178412fcccd19862eac648898f0ee21b0c994885309021bbc625958b168900ee3f88023073a178437b825f0d9620cc27e8745078a0a5c01d82950ea3295423fd61900ed0a5628a8adf08fe2cfa01dc83316f21b2c01d8aff192e097458e86ef0f0e47fc4e3897717ee497410c866525b2472201dc51509fa0eb441986cb263a257c91488c100760f5c57786c70156470c12e94df05290a5e27e85e10e8a0f1436588330dee5d0c1d68b7919262c1c66980ab0ea20a5c5a38a552c32387214bc25d052e22f489c923707ae2ffa3a8c1ff00ed1d1627e83ad0f0e4dec1568651157e311498e922917ea00ea388c7110e462cd2388c7870dde4594b6e8c448ca331345258b46855b1bdc3f0883309f25f84069979d06321d44b7a425f8fe2008c2f0865106221c443a28311055a392462b8b1112c65da4198825e855b1e1c3b88f5527461b1462682ad27d91d1618883cd0bde170c3d28745175a45545d247a58bde170c66c8c9d1c922c4405592291c7e00ec1e7950c8e8b1e1c3b88f5527461b1464993ed01560f3ca868e3e8ca31fc4011839d0bc219443a28753b1962e7c1dc8bb68e8b1c44342c6850e77336462b872386621efa342c787279e1dc44d893a32272313440982d7079e034c93f46518bc2562c3288685077e2eb45d28dc3164519462f086510e232eb45d29155176d1946ac585e10ca11a1666c8e49134e2cca328c65119b232746e18b508ca328844728a6a8c07312c9c38b4487830f04391439d80461fc42f0839d19863244664854724662ff22a3c9c71386248c4e4439d8bc2008c3f88671073a180c1dacaf1076a314c66a8b0d0a8e32621dac6e10cd2501c1da460384fe13646298cd50762194226cc7870dc25dfc33489c713924e1ca03897f109e28fc5218c932a625ec427282430be617e42b8857503be4d3a1cec02309b2178433887750c0618f466a8b0d19324c7436380ab12be2494460942707ea0e745a68a552c325bf21cec3bb04ba0e7414b463d8fe21b84bbf89c7138623044bf921f207a1b041dd849d0c7a5ec43328c932b121a8c14881ff23f9127618091fb0939180e3f885ef0eea0f0c2df97dc8adf0ec48f545478662548a26cc5e100461364271ccc3199a324466491492652491a26cc5e1004612be33889452efe270c90f884d2b8a392223bc787024e4e4c3b989392d6244e462988fd169910762078c48804717840118ccf1626336c23b86f7083a1dd4365883309fa2de41e284af193e117cb7689da895f145423fd1c309aa0b0220ec51516262ee467b9151136e244420e44778fe2333c2f08cdb0a2a008c5898bb9077633c4aa68c9f08be100c36b8cc10ad64e4c49f893912222304921896b2df256342fb8c5903324ebc2298b5288072c4c67886c117720eec2f783cd19ee21049ae877115ce26c4240924318b256340bd96d487d71ddc342840280471fc41f5802318b22ee466787df066211dc37b883316f233ac1ca86270526330223bc3eb004631645dc83310762333c3f087f119e2178466d8515030629f444b958d079e26344af8963124a499c1c9974f0d2a1a743518b5301a65444bd48c9f0602139423b871107ea1994c47402387d6008a1b8c3712b1911e6271908e88cb1dc4240426d9ef2430484d8d1320ed082e136820b27d5008ebe98cf718b22ee466783310bc2336c0c1958d230a48a41c989bb00450fae3f887e704de0fac1e186d9177229a46678c0b0f1e0cbc2f08cdb0fba145423283a92a0a0ce4a438ceb0c4e33043b9965488cb178466d8bb902f656344ae844b92224e4c66043eb87d60fc64f68cf687d7178413787e719ee2ee46678cdb0ee214549a08c9f0db61d4c8d98cf1072a1af41f88c0a835f1df490c41ab944e03340d59366835b14542898cb283571fc45138509032203342e78b2b07d60eb42dd88010ffe06ac225817b2ad656b40d684af08ca602458d847909b2257c4b192290d8e02ac492889b139211fc0d783f50a8e45a46fb84708a8f1b1c055847d09aa1bb42a3812716462eaca3787451761151e3768d1d101d11962fe8464835b05ec2e787db07160a740d68c8f191a2e946488c93192e4b4c28986ed0ee6049c3c392a33012189c206873b12be25742128997125e25dc4a4856f06660b441ec8546835b05ec2e78603163648a44e481ad0dda30920d6c18f075a173c58089950359180e6528b07175a330c65a8cd30156049c95a840d27023782225ca270322180c22544af991e2e946488c9319361dcc09398090f49112e2dd88010ffe112c25792c68c1f2ea465e836f17f513665708b0f160a2c0c3d087730f4911e66518ba7195a273c6504465960e2eb46618cd7196a02ac093856d1bc906b6c048b41194209748f192b50d0201dc4af83f503fe4b7a0d5c7ff100216ec2e78b2b07d60eb4257846502f655ac30784791636258c44d84d903b606b40d587a10156323c0938ba48f432b840938b0289b3173c1d685bb0c1e13641f5460f976633545868c99249232ea23ccca5160e2eb46498cb5241a02ac093847889b31b842ff95570c1e5e0c65184d91921183e65284d91925168e57783d715bd119630184af08ca0f6c3d092c688cb1194225c0bf0052009c22544af826600b4015844a88cb) (ReplayFast.packedGroup 6 0x2d1c377880f09e62712055c7f1004617840558c9119862eac22c82ad99961db443a86a1196502ae3f880230276178409c825d2f9e1b2c3f086f7015509863b68c1c81571e1c2f7832710ea16fcb738e55015614549ce89670bee06640d18fc32b5a3cfa055cb070156324a12ec5ef079a0c4441f825c844b2bc44398b9e8273008c3f885ef1086178419388751b7236dc13081391986332c6648bab196606b43be822504bf251c4e2413984c2008c3f8825f0bde210c09c8875064e1b5c22f85e102760ab49d783c504ba21cc28e42ad8f0e0c9485a82910a2a4e7449c8967134246e49c98cbd19761db49b24291b0063352130c0230fe217bc421825f02720c9c43a8db71b721b5c22f85e102762c4c6788cf51772333c5f48cc119b60eec3608781075e519446f8293024e251c9d787a9084a22fcc0a833d0d460a4209cc5e100461fc409c84770bc21fc4011813904be04ec33883b50c7a12745868c99163e33541dd931d0d3a231212fc7f10276178412f826108a5097e667840319b509762f7832710ea43e209dc25f0fc200ec12e86f700461fc41ab845f2a22481c2f082ad08be1bdc90387e12a221e1c16b83b70fc2544422f86f7240e1e1c16b8515273a24e409d42d785ae31321abc25f0076097401187f106ae17841ce8c911896330c6658bab08b20cc41d881830efa23dcba993f0873b1e1c1ce80d32f3a49fc22a83cf10264dbc547439d873a2eb41dbcb9f0e9e2c8a1cec39d168e2cd41d88710873b1e1c3779387188a5b7462643578fc21b3c37b85e104de562c1e191b7096611541ab8cc3199628f45a28c2b0dde05ec9f8435786ae0e745d6976f16450e762b9876d073a1a5c3778b47167e2ca41978a1c873b1db44079589138a2ffc49e878286af335cbb78b4e862724449c9425f8076097401187f10bde20fc12f92e30632178422e83b9055b332c1568baa84bf097401187f10bde20fc27c803b0d9e1bdc2f085c304be36f41db96290ae644ac978835684bb0c4c22f825d2f3a178401d80230fe217bc42183c10f0e25ec1ce425d88ca178401d831300460f0424098cb04ba33bc62b8cd92ed22292232c5e100760c4c36d845f00461fc425487e704de4ebc8d984650783330c1e08cc888cb2e2c2398787101e27144e4893d109e0edc2b985f7090211942f94481975a29bc5db44658f0e12043b68a6114ba429467443b799e629bc66b43af99ea2ee466d8c590f0214540c185fb0f765632189c27f00461fc401d85e1076e0ebc36c85ef06260eb4232847799923244661854704491196334867109b20cc43df8cd4875f00ec2f083ae876f17bc1d786d907860c4e2df8312875f12bc27142ad8efa180a09cccf5199e336c64f89eb19e100eebe780238fe2008c01d813908ca178415683b7078a312c6618bab09fa0ebc0c1847719990ede1e284fd0ade2b845d68b9f176e0edc91492148adf0c4439d93cf0ee226dc9d184f392224e4c65a42ad8bc21b3422f93af09e60ab46618bab14423332156c7870d9a117c9d784f3062215bc5708bb7055a2c8a2b7c7870902336428a939d12720a52240c787279e1dc44d893a322725dcc5a34465807604e401184650bc211741dc8cc31756312c6668e11030611de39e914288cb1bdc22f87e1106613f481b92e2877311945d68b9f176e0ee43df874327451196c65868488bb1bdc91a445399922c145d583bb0dc23334638858e827304e40118cc90bc2330c3708bab196606b43b9944517f90f065d5845f0db60f04bce93af199a312c70886bd08c90f065d58b4515ee33341e0856f18950f063f086db0fb609bc8d98cc7196606b45fe8c270ee61e32156c6ef0b1d04e609c87f10046178401d82610dae117c15693af078233545d98c53150a1c8a1e0c6e12efe0f045d69407173d0f064e2891113862bc49c98c49112e32d21cec41d08ee2eb45d99421173d0ab63c382ad19aa2ecc28a939d12724e4c65d42adaefe271c4e488c1109e0ab45708bad164622941e0845303360e721e0c199073b17dc160c56b17510ab6bbf89c51222271c4bf88c10dae1dd49c98b0307760a5e5a18b0313ca57c44e642618bde210418883cd04ba336467788a502f609840c196d518ad09861929313213d09761a98ae482731fc401185e10076097422f979d0f0e1e7c09c841d08ee2eb45d987870a2a4e7449c845f2f3a1b84a038b9f02774e4c20e413988be5e743f086db04de46dc8d986dd051e30944e389c5139223244bb891111ce213c09c8cbb27262eca09cc78702722eb45918bb1172a2ea4ac4821907ae4974c3f916e82731e1c9c98cb514662d0c5fd8cb92b120cbc10c83d724ba0da41b2813b02720db422e864b04c214f42f9425d8fe2008c3c385e104ba0a5c66c8cef0a2a22949ce819b12ce391c2fb4297877e25bc5d6425d8fe217bc42080230f0e178401d8297078e36aca8886510a2a4e744d8825d11a2315a14bc6db0f0e117c3f3826f275e46cc5c5880f138a270c488884d04ba2edc14ad393197d09761a98a630fd500ee01187f1073a1bdc2f0803b052a0a5c3ba86cb106613f46618c91160a0a741e28cc70dce09743a88b4484bb02ac363825d130213541564297852a178414b42ad8d920b0214bc3c10bde170c6668cc31756324458283cd0ee249ac36180ab079e120471f950d1895)))) (q (q (ReplayFast.packedGroup 6 0x388470a93172352271c4e18cb9125e25fc8a5817d17f50a762f78c8f06ce32ec27e864f078909a6066813b0bde081c01182690f3e0c9c2f685730f3e0a742dc81ab2f86285cbe783810a1e183c5fd87db262e362458a429d8ae61e7cbe793172aba27141898c8e84d3033409d826927322574914891113924e4c98b8cc084d304ec066826919ea0dc465e4269819a04ec1038023066609a466d8cb50f0e1dcc09383532d62101c2068cd50ba2334a134c77504d21b2c419937b053a4cc41ca833727260d4c49f840d124a2c2c92c8c9684d3064c13484630b725ccca2395b92e6a0c941b98cf119760dc61b8931686e7118c2dc97332b725cd40c9944709be0a2451a8b031686394c182875c84d317bc72d83730512323c1348b0286e712dc1e7828919824cac65d43338eea15a42b58cc1196a0ccc419937b070a4cc419bcb031972404c647433383261bb42b58e211c2a5dfc4e38925118225fc1998c8f0dae118c2dc9733288e0eb4adc9735052d0cce22b92590d7e5ec423e8b030602029c36c83c316750b0679f9027034639520d5d5ad0266147c8ad413b8356008c5d380cd0bc632943ee8e0119421dcc09384250d3e2fe43c7813a8357008c0668ba719621e1c3ed8e01194214443b99393024e0d4c2c9893912222504b588407227225ac655880f10260cdc2fb85d10d2e1bbc0ee8cad130e52bc2a0833307b1033610382c1019a06aa160c5d703210a560668207035706ac8c04207840e2eac1038bb7004611bc1dc8207052a2ec43c5840d076a2eb41609352852b008c23783b9040e0a542f18bad2732257c497845b0f2e1bec1b98bb526aa2ea21b9c9fb112a19dc5d983730dc6137cb4343b98046081c5d343b7a4ee2a044d186932ded0e3e0c1929d24e65d3a103c023071e328c2378207076a0ebe661845b0559081e1c78ccd004611bc51d8a37147a0a54651879f076a330c10388951991081e1df87710dc61af426f962b2b92081c88a89b3087a090c0ef81dd283d0a262b582888727098c3f9438f875e008c237838f052a0edc1e398cb18ae0cc41c98cef077233cc3c086312e490ee696e882f0bc6073cbb48fb8872711bc37184df0bc633643f6976909c2116c44b89631256263493384ad0726101c34a955106e50ede2f18cd92732257c4ae892f129224f41db8cf30eda2564533947b24ee137c67484070cca33bc3cb8112876f178c66c845b07be4b7467786e309be12b420393e525c90ed62f18294875f0e3c011846f052a4f3c4db8911272626c492193992fad0e3e0118caf00460a549e789b12486178c6528515133e1a4c34f85a917f10a5614a8bab052a0e3c5db439da3ca57dc1229600871f0a54011846f17722e9c98b89c513922444427838f17660e745da87690ae6167c5d485f7034a50fa1ced2b5175219d4bcf438fa5b62ea21b8d3e9272509a626b892124b1099ea6085f30bf235cc2bb981682fb1bb403d83d329064a7c1c786a304d2099c389817d095a12c420580dd0a6101ee1ea807b09e90d9ebbf89c9109e271c4bf892f124a1bb429a95310ca6284c97c8367228e496421b8049048603742ba934e86af10341a9428985124e4a14ac29500465f3c1ab8ca3199a332c4c7859e86af0a54be7802308de0d5c6578cf3262e1db42b989c5127a1e0c60443578ee24f3c4db89b1127a44e498b8cad0ae61e0c5fc4353a7264f7c8ba4337a4b64c5c6544295866e632c14a8ccf199a312c3b886aa852b008c19b846f06a60d5c14a8cae86af1e1c9e789b122724c5c40986a9188d0d4e011846f19ee4f3c22589b6866f0d4c1ed8275004611bc2f783572e6a064cb6c83370eb21d7cb7083ad073a29fc4208371075e32bc67491f50cca1b5498043af8ee24f3c4e989b1015232aa1b8c5ef108232c467b8ceb19e21dc437484df2c564e5c88a435786ae0dc46618ccd131e16921b8c371195e5b0466c43718ee24f3c9d189b1015232921abc37119b50cde3c998a30dfe0f6cc3782750fce17bcb9a81930b5e0cdcb70846d29aa171c2d9435386a60d5c1cecccf199a331cb7193ce86e30fc42d28cf686af008c237839506ae0cf49e789b9136225dc89c89371962302c5a98a0d19d50d5e1ab89dd138621349e78caf11962d421abc37119ed0d4e011846f06a60f1cc6583e30efe0e7487343538f26008c23785ef06ae17b40c9839d075e0efc9e78371136e26c41e7891122725b9413c93930eb249549668cc106a6294a1d7ccaf19ee0a5698b89c512220a521b8c371279d0e762f788410846379a1b8c9b71362244489c9393282e33021abcccf199a514450a433d934e33da130d4e70fa509760938f4081572ffc5f583b1015504ee197829282731db43c140238bd6008a055c5150662060c1b8403b8f562bf2011c0230fe2178443a803b1966333c6618ccb1756144c3b981270efa4e74945403b80461fc409c85e1015621d42398707095200ec3c3813b13f22eb45da89f51752145446f876b273a259ca9c932082771fc401d8787004604e405584730e0e12a409d8515273a24e44b389a1272621d465e8a2f146617dc13085f282771fc401d87870fb604e405584f108e6008c09d85e104ba1c1c2f784a9160e28fc5218cd7077615cc3b6833d064e32d46ce90f10a224e4c4a3894112d626a4a9c433d8f0e117c36583c5275e) (q (ReplayFast.packedGroup 6 0x2faa1b3cefb2c661d920f4c1e919590d5e7d48f15032e3fd20fed3c103fa1ec21a9c4390b050d06220850a866f3c9c1a3904686673ea485d8a7521850c162e082d39ef241dc50590c0855b09bc36c8f97278e1ae214bc0f730ce541a0cecf1f1f5a067471b42959d2e3dac0069062852701fc95e42919e1638940ce8fa08513094c3698df084d35c1c0e686db26b61962133cde313b246aa12dcc0f09ae306a103d0230ffa400a0efca0f1fe906ae422912482fb1be4ae1413b8372403208cc1b9038a12da066c06d309d031603b82a72c9102a636b893480f7137c2fc896912ce487c2734023819a01ec0548207004603144158bab19460464665877525ba13f41f083df0bc60f145a2817d1985046601180a919462eac062879f0bc60eba062c5ef00f602a410380231946333c0628ccb069e0c4c4198cc70f0a0464ab4813b192216e465997c1198504ee58287850fb61bb422b84d724b21b1c48f913912525abc8ff84b104b60b4c1e780c3168a1be423f82fe82330c4c663878509fa0eb4419834f17561b2c62583c50ece2d1437c8319151a3acc39b8689090646f2062c0a9199e008c6518bab0f3e5fc44e2893d10ea04e45fe407b8152081c011807b1986328c6648119199604ec00780c5106a18ccab481ad19225adc582413b840e02a408c8ccb0eea33240118ca300f6330c5d587e10bde04ec41487911d0a195c5a2817d160a0c94352830519221b5c98893352d7614841e2417da832503c62583ad06620e3a09dc02300f617bc2f641198232003c2eb829502331e7c01180a9194601ec661845b055a2eaa03dc5e301522eac65981270276008c6518cc909be081c08c8ccb0eea28f42f78ccf03be118c2dc81ab2e663ceca67965d1bb601ec1e181932f86394c582837f0eae0f3c360864880f70eb426f86e3146e2eac51d8c4b078a0cc403d8b452352331c3c2925b138e27144e189c9125e25dc4bf88db2296213c0be826683bf04ec0548cc9199e008c5d58cb3024e328c26f86e3023217bc103850304d20a243fe81df28963cf2144c0a9175632cc093813b040e332c3ba87e105120ec41dd8c4b160a064c25b826f079e510ca2b819b1db50a2679291792b0e56c4ad68133026a5aec7ba90bd20063ec40158025010601f43c98a0b033208ac05d8e1e84d33cecad895ad026604d48118fbf004a01f405d98e283bf17bc2819121224a3cf42d595b1026604d47e09025004a01f40cc80bb1c1d0636c2f894c8277173c00741198f3e02a40118ca3199221d4a3e85e3199d02ae88f91208153033409d8207015202ac08c8bad08b64e644af895d248624bc4bb88e71292259c0c6877510521e4432b8b230de2077c5d984df054212b43e88407081a0dac5d886fb24e2198c1e783df172a08445cf878f066a0d920efc7911052195c5918313176228345ca418d976a299c5d8879706a62ecc4c883df2fc502ae05480cd0276081c3f08023023202ac3ba88290f22195c0ef86d726220eb40c683df28324b74b5d82692732257c4ae88c112fe24449c98297197509a61928cd5196a0a44150856b024e3c3a0c6c7911052195c3ba818d04d24e644ae89631222499c9c98b4307263122134c791189a335465a82a127261f444a1836b11c253020c6c7911052195c96e8313079e06349cc895d12c624449339393068231220efc79110521dd42f7828907be506496e882724e2396c36e82690a2a116c9cc932703bd0a263c888290cae1dd42f782891cb60a4c9cc895f12ee0cdc2b487cd0cca191c33b8332866f4e64921896712c6499c4af892508b64a042fa833324e20f3c0e78341188a314c35f847d054206647e2433398a2325c5a583b10662278a149c791189a33546498b470fbe0a8413187cd130619dc66942898f2220a432b92dd09fa0c4c1e783ad031a4e644b1926706820ccc628418d86f63132055c1190152033409d85ef040e0c9c0c682930f0202ac1ef833705124e649c292431976259c1a9c4df2f4d0a2666a8cb509be0a2219bd7b9066e4e149a9840d19710cde6698357196902ae0c68293070202aa149ccbd270a335a055c7810eda02ac1b7832f1b1636241498cb5103e31220efcc971616135c8e141198bc602a609d80a917721bb408c97ef1759046608c80a9177204ec066820717521e1c2b581dd17660d3c18985b917622e9420692312659077626f916e8233033409d85ef040e02a45dc8bb50dda5fc42b989c5138655744888949127a487c5d29399175a16e408c81932f862ea4193850f0ed65484b648fc282332ee45da89f913ea2e7c08c8ba90ed654849b4977903ba077c215839c86674a64626431390661bcc5bc426999262c1c8098cd2815304ec066826901520a749c9893922725f3cbf88ae90e62315214eccbd09ba3122054c269019a04ec14e83130ad64e4c9c289390152336a189ccc1196a1bf4624429d840e033409d829d272624e489c83130b720d3c98b828909be33c2189d393127244e498b9393122225acb258c9e853b0c4c1038269019a04ec6608c490f0e4e1c14e85b9069e32ec47c9316853b3124066813b0f0e103c2f782070046323c14e836722ee151465d86cb09fa20cc37c83c506321cda189c2070eea09a4066813b004615a42b58e0d0e423304517833107621e1c2079387053a16e4b99834f078a) (ReplayFast.packedGroup 6 0x38f2125c161252d07d61ab80230ba614e414782910496065c0fa91a102850a3e7c785f11f6507d60fa8814840f3c941c2820684f72e5c5cd8b9c84cb14e47738f5120063ffc0a181511bd61534442900510f252ea12bc257318a066c0d38dfa84af38ec7d88199040d0016002837b0046179c106cbb9174e2eb45ca8ba904031e24be041439f1e39ec7ff950f200101b68868bb2800b008c1bd85d310861e5442087f50ff21ff43f085e70b7e5aec00281d703aa073c0e286e5092e122c03683db02860802105caef16262c1c584859d16050806a82837b0046174c42188410fc21e54b5d86e50bce0804105826f016e46dca9782fd0751082ea94884284031f1c99b4143aa0a0c948e791ef053e0a5c100825707521c1419c832880db008c2e985bf06f6210c42087e10fea1e54b5d8005038a073c37284930bce082c01185d30b7e0dec42188410fc21fd43ca96bb000a07140e786e5092607540eb83cf0ffa179c29c806d024e0a4476b8ec91cc63c9477387492bb612ac791406d989232d46508cc10063116c1cc401d83e2431a002c0230ba616fc1bd88430f2a21043fa87f90ffa1f842f38005256e00741dd806d062e05ec0e681c9031e00c424b848b066e050a03dccb51942330403d8cba828755ec42187951082050c0289703016e46dc3b18705041a577c90b957d23dd083613d91d5057d01465818b13160e2c241a48b6880630dec01185d31082210c3ca806d256e55ec2f38fcb00624d2413a876300a209941069575062a0a3a106d19d20f62c045868b0909be3bea018c7e106920ab410689bd00610d262d18b12862f008c1bd85d310821ff42f396d5096e1b9458987a116022c3458484930b46137c797406daaf6008c2e99829019a148c0dc81c30232506c9c496992daa2b7c3d0834b044e27f200ec37b0046174c42087fd000a4adc2df87f50ff21f842f3801d037207340e4818f00da125c2458317066f09d4a8386ff066e46bc9f58bca866f4d244ce82f4862f55ec4208317064a47bc8db899304ae1c14194d5df21290c5e4208843028606e4abd95292e0654bc05b91b705fb1d8c433827b0e0a0afe3a487c52129050e3e3863880db4adcabd802306f6174c42185e70a723f2c03682c526921d8c02882650286093c8ce828f862e0fac13d85690b1a256c5188a45270a28b213dc7950fa605e4b1e856682872c9452489f103463b2473182fd0285099613a934905ea1c244ce40518ec61e543e494e70ace01441be921b13c212840fc8a5b05e901b6011837b0ba6210c42085e704f60a3c1928265041a00c6194806d0062486c9fc428f8fc23f9415698150b460a1c1078daf00e200c2143ca4913e2068c1438ef6850b094c107427b80460dec2e988430f3e21043f085e70a721f243e384e91bd23f946e2827b149e0ed421e82ad252e1a1cc0a85f10b464c2c142427b84863b9c73d8e07200a2d94167983f087a119a00ec37b0046174c42087fd256e55ec3fa85e72daa0e9c1d286b704f61d8c00e86e52f1a125ca4280312dae0fca00ec3a7004655ec95b86b30d6e174c0668682800b008c2e985bf06f621043fa87f90ffa179c002801d076231246238c59189a2fac3b986ed2c250076011837b0ba6210c3ca88410fc20074134c0972d4900765f781cd0046174c0dc837b10861e5442087e10bce3f2c00e8b250efe1a3494397070a921d5c37f982d05ea29cc25386350497390419b401d8046174c0dc8fcb17de07341bd88430f2a21043f085e706d6539c3bf8269250e1bfc28781f905ea4d648978a5b003a129c0ff83f5057e1dcc09394252d720d520fcc24b23ad001601185d30b7e0dec42087f50ff21ff42f381f90dca125c249848b000a082e1d88395188e314c26f8c4e800b0dec01185d310821b94421879f0fc2179c29c820b06ce074ca4880ed012a5214b048ac504fe53fc135978b058a0d248b8874920361f147ae96330c6e001414783d92ebe081a1ecca3901d64d3a1b3c35700461e543cf853913aa07643e9814b0ab60d9c3d6963314920cdc0af97e71c820ee621c929684170dec01185d310821b9442187950fc214e43e487c704160d240ec899b02924d621a4c1d329225e2c1488127057f32d46608cb928223122148cf251dae3b247938ee704e717c4bb2420b8bce521427481d9029605242b0855b06fe092c33087050eca0cec3b041f98046179c2e9837b03b60ee40df81c30046174c29198290b7e0dec42187950f3e21043fa87f90ffa1f842f381f9240a1f4c10582732d3246bc14f93ea84e70bd4139826b2d2a4ff2139c2f501ea59bc9d38a7a8417008c2e99205037e60a42f385390416159c725877f1ee642ec50590708417008c2498497038614e42ac877f1f5e3a8486d90df2a1e43720fcd4d90a460334c1485bf0f2a0f0405281f92ada5a643e9820b258262a42b3420b84164c3a0fcd8290782029429180cd0f2a0bd413987652afe07e4c34807884e70a4417a8a110a1e4c3c13981f105f60afc4f88f9b0dba0a1c1a48b1315de511458343c18efe397a1dcc3b1188e31646298c4d00f6313a1dacf27034638f21d7cd1320e50e763268704872b0e540cd81a51db50e567c9819f1dd50e4eb6a97fb074d0e3e0c7837c870b068c71d437b8bd2008a1b9c80b1b6a1d640cac097074606521b8cc5506de))) (q (ReplayFast.packedGroup 6 0x12c3e9839d078a029c15595e713fe1a3406694cd29b2256c0a782a70f3e076c29c820d00f6049c7668efd047a0632053c37b07d62104002800907e2008c2f381b9038606fc0e283ad0ff660a43ba879500961f4c1ce83c50fc2148c0ed840f04d60dfc1d882f50e12029cabf87650c82143c1fa820d006206c403d440f86f6001400483eb07e2008c2f381b9038606fc0e288410ff660a43ba879500961f4c1ce83c5081e0ac4106877f2cf90e763f098290a46008ca239699023e0e74232d18304ea0bd4384957e873b148cb4c827929b23d7c066822713ee42045a68b552b6e03d49d3960d2cde0eacb0e8763073a269208fc51b0672047a231d2cb06ad11766d0928688b33ca486090491ef1114e6508c8f198232d49138cbe822f127c90d8116881f1dfc4ff41b1824e06c4a1243f39bde10ec89443e19e9239d47d28d131f390e6e594917f169d0dfe13583b105790d4e3c28c3885835f3c0ad82618efa5dc20adcaf92f9e230c0f440a1a1423abc8648f7f1a2641f2004c02300120fac05085e70147376c09a40a187d60284002837b004620741f983eb001200140508f1b06f6008c2f388430f2a21043ba80f929c25c5413040a1801200141bd802307d6210442187e10eea1e540508dd108a61b5c6da9211268d0286ad6802306f60fac421804b10821fec3ca87750fc20024002815b078a0f8405080a3012e21fc2f380230f2a140ca8584a501fe0af431a82930fa5056e011804b0f2a1e7c3ba85390786566c7148b211da607240ad94e70526179c285415b82b62cb4120818d1711071e5c48aa5001a287a0c6c35b14090026002837b00460fac0c68009103a210442187e10eea1e54b5d4009831a00241f5800506f6008c42088431ba2114c3f087750f2a1b646da912f268d06563b1851b0329063600483eb06f6008c42087e10fee210c3ca804b038e0634b5d86e4831b008c1f5837b10861e5442087f70fc25aec004818d06f60fac42187c710820a4cbb691fc84f705241bf418d839e008c1bd83eb0012210c3ca804b10821fdc0e380052dde4bcc2f381c9039a0014596837b10861e7c0c680230a720b045c485f106b63bbc749827b09be4bba0c6c0230a72056c59682c117120d4c1ad818c838f0aac4668e230d210026002839b001236d4ad698ce82773eec80681991c89002601183f10f2a00241f5837b251221043ba96ba80130fac1bd802307e60e6c00283eb07e2008c3cf8ed32dde3c6c29c82c100121f1c77882430e16337c2f881cd039228ac7778e6b16ca2e242de919680135bbc16084391da63c6c6e58b2d02b6090400485f1039e07340e48a2b027639ac0e34009804614e400441c791e22e22004d6ef058210e40ad8f1b1b960d4c94b894d00123bbc44181c7135e2e221cdc3eb06f600141cd858110810e6e1f5837b00460e6c1f9c04b10850e6e1f5837b00464a2442088430eea1e54b5d837b07d6210c1cd800507e61f1caf5989f004614e47638cdf08ba307c77790270486057420781d503a60102207c459008a3d5a020d593313e11748138eef02ba07642b0804087e70e6c002837b07d6210c3cf88412bd62cbc120815b313e008c29c83f308ba103c0eb81d51cd61162207d5eb165e0904207949103a60ac41a044599dde409c7ab8035232e220c6f543f3965e056caf5989f01d60fcca48827f288e0ac40eb95eb165e0904ac98ce5175e313c72883d511a50fce120815b01d6008c29c8009196e291c5d783f3024e10e479f4041b13e3ad4020440fab2657ac5978241313e03ac0ad853903b2158475a840f08b2010661682cf008211762f88f3f032e3f0a020d01d1dde409c02080352c4111660ad8009272a4a5c01a8f3e87370fac002837b0736114e4208dd108971b6436b956a8737008c1f88795012e0fac002837b0a720eb4025884107c21dd41cd83c331be524403e80d705264e2c09a850f0bce0724205820d0896518c4988c2d059e114c1cc8557209e17c4211445385ea42045a684df1681112e6728c0119a2329cbc792212889108e79f90d320a663bc7c3440f887210b488c440b82b65b6c7fc8eef20463fc48138f57048200d4082843908070d6c99d43f383ce228494b97d510b100260ad8e911ff23bbc8118ff1204e39fc1208035087200221f8c3eb06f6210a1f5c5d300450f863fb8db30789000e022889d1142220c001885887b3344c73d43779cfe3f7c7ab8ff91a263fc21a0cf571ca23fe4777837720190afe0798340850f0afc14343b9892616fa1dacb651cba055c7624009808600221d8d3fd23aa0bd20adc7e92e7a056a0b1c16102c50a3e802828f1f650c5e5988a6c80770eec18b83b1306200ea1a0c4bf06810ebe53690e121761e8c87243a5988e32b492f8bf882b73fdc0ad815f1dd90e6643391d523f10a461489098872b1dfc7e5438f98023394668974d194d0e16093807a86fb16342c5808886af08941ab436798122ffc5fc854b181500c65d7868d19ca329c6688031189d082e10683bb04150d5e1f183c086ab2e541d88bea86974d644e89170866f062c1c743298be20ee218bc3b107762bb2103c20731aa286218ad0bd1eea425c1d78ea285fb381477242bf949206940d38dd90686375201dc3bb076200ec5798afb2ac62bd20a1c5f102850a4685f8f771d4a344c83a428f8332) (q (ReplayFast.packedGroup 6 0x1461ad87a32ca5013e67095a3175d00ee5929625009d0076be7815b0efa1e241a940018046177400095b480132be40ad818306e22e7a000c01d004600043fe83c70326174c2e0400187d60004004801d2d221fd401d404f85fa3fd201dd5ad03723f940e781cd0046179c00288330bba1f840bd87150d9a0dec1c0820d007655ec15682c9050a0a1c028403b872a5c1c3cd92508013008c2e9801d037200040028715003a122c00481c9007500263fe928900120f3201dc02306f6001436680010e2a0074b48848b0fc2177441987f500760a3454681e507c61ca42f381cd1d22013a01dc49700fe00ea027c3812b5a2b143f0817b016e2a340f2839d2e0e349c3bd815b07e2421c15a8294803b0fac00e81bf00020074066852329b2013c002802306f6393c41987fd024a0634ad887e10e521c543668023038607140a584870d7207dc968982d295202949878c32829720840a5418dab62001439486cd06f6070c0e282f5029618d420082b908c5052e250870f278e0c5a027c001003a148c01180050e2a125c72787e10fea00ee0279506803b0004011801d009a45e401d8e4f0fc21fd409996bb00561e6cc16404d836e008a01dc01d00460dec00280011c9e1ff441987f50e521f8437296bb0d9a04cc0158135007618d415c814f004a512c12b8dcb0bba0e040268dad0abe349c11283b1051e25f421c85f11fba3d440c68fd31fb60ffa026c01d004600140008e4f0ffa1fd439486e50d9a04cc015803b0c6a0ae412b8dcb0bba11cc1e7800510660e043728135029e512c3fe870706f6008c2f381d70416581c147843906ae3f747a883d903bd00ee25093c72aed007600280010e2a1b341bd80230916125c00e803b0296393c3f087f5009900ee24b848b0e2a1b3472787e10ffa1fd435c803b05d60bb40ec401d892e122c00280010e2a1b34011801d0fc21fd40fa814b009b1ae4b0e804d0ab6158c2b0889903f61d920fac01d0fea1ff400288330fc2125c24580010e521c541bd8023040e2a341649491044a349c1c082f9062a4e9c03e962f026a0a440fa85f104c9081e00e87f50ffa001424b848b00021c54366837b0076008a027c2a3289900ee2f3948503b20f8c0f29505102900767278022800300ec0dc803b0c36148c00080050b5a008c2ee801d040e135427f84831782537472787e1063a07dc30d8523009e001411393b5056d081e36687350df21bcc116401d8c36148c36680f509261cd437c86f30b8208a43fe801c8077008c2e9800500760b2c1bd80050002081c41f87fd05ae123499b42d79b9a1e72103c6cd092e399431c883e8077008c2e9803a836f1b94727403b807600040118e4f0fc21fd43728133026a00ac04196bb0f3608aa01dc0230bba001401d88331072170201dc0230ba6001436684930e6a1be43578dc9004617742d6837b0b821ff43fa803b0926008c1bd85dd000a1b3439a85c10ffa1be42d6948500021bcc0ec822f2a0a0f8a000c001037e00040e4800122f2013400286cd036e1be49da873509261b9426741b78046174c011800505ae008c2ee800122f200142d686cd06f620fc3f087fd0fea1b942498dc9007745e40118381029607542ad8563074e1d94bf180310efe0cecb19803b2085000600285ad0d9a000437c873509aa185c27f84930906081c5e094dd22d20adc0db81b505e90ade00286f906f6008c2ee82d703b620fcafd8a8d1a4e08945088af90c1e07a493692d2840f001436680010df21cd430b82b70596001436686f9040e1cd215bc0050d9a000437c87350c2e008c72780050d9a000437c873509f6120c2468493058a008cb3985ad08e61c1c3fe87f50dca2a341648133026a561ca258225005a00ac041814f20b2581c14784210aca0ed47ae8b39268a0ada18bc22507810b2e419969080030014000861700460b2c16bc8331c9d0b2e0008207891a185c1bd9337107d0006000861b000a3724011870706f606e40e181c5040e393c41987fd2c5a1bac6e683a720b2089418b4207800207140e181b90046177430d80051b921c1c1bd80f5240a53742e0905910661ff41d38d27062e029e1aa97cf0f120b5a000c005004616b4383837b0bba174c19981cd039e3a4473683af2d2256b441987fd040e37347f28de91f9610ec1218381158a00041068349014e4a9c1dd82cb1cf50fc61aa82d7af9e5f8c16b841d0efe1672199c0230ba6177400285ad06660764a4283f102661ebc09a43338046174c2ee80051b920dec1d7833307e31b942e043338b821ff419943af892e008c2ee85d3266e1702199d44307c507963f381e52a5d0c262498308862f0a4419983af062e1e8c7db83f12139103e06e80eb1d450fc66fe8ea8856f3ffc15b9008876b10f421a90e887630ec42f88fa3033238b21d8cfeb1c063f9c7f18fef1e9a3e347ec803306b208dc0b18ce6873b4dd443390c686af17c449942b79fba3f4c4558e068467293c1da41b19e56506a0c6cfcd1fb208cc7e740a7859e4a9a000c035006600046ee8dbf3092375a002c0230bba001203dc1550319002615282b70d71001600295b1001100161f883eb001200141bd81b90386071442085230eea01ec8af8dd12fba1a9c35686d72d320beca1e835680f70dec1f5800500120fc401185e70372070c0df81c510821fecc1487750f2a) (ReplayFast.packedGroup 6 0x401185e700e601342ee87250e560dec0208833014a05ec5e58d8d053e49fc18f95ad06e600ac1139673003a060a052c00500821f8405f80010046179c039804d0e4a1c7405281d8808302fc00280010046179c03980f7009a174c395837b107e038c0e48bcb1b1a56b493f831f0306010407a858b06fa1634a4a8f61140d03d6b6893b10efd038e00280010e4a1cac38e802313aa07643aa80a5a2f25f6c40e4073a48a5212026c1cf0002071401185d301c601cc9ac816f009a3c6a039c00500021cbc0e281d701c637040ea81cf079e008c2f385dd0e560dec29c80f52c6e633c78d9289021e20cc3fb8af92f9e07a422d80a500e649040aa89c3243e4bac2d0850f021604fc444811f28960fca08fd63702aa0114c6794c9023e41a47b68e1b2b563a0a08fd6370f36157c8c382c7249a5b7c12298c8821f179c2e9969d036e0f1a07ac02301ea1ff405b40f581c6073c0e28023016e1f843fa80f52d7623d207ac0e3039e071400088f50ebe03d4b6a83a904de59aa07ac1d70046157c07181cf038a0014000872f11ea512c05b825710661f842e985dd0e4a0dec29c83e306320b7c112828f2b6a121c0a18d2681c7073c00081c5000a008c071838126b220cc0b780b730c22072071c001000a1c9438e80e325125f6a071c0bf03aa073c00081c50046179c2e9800506f6207407a969d2896038a07acb3d0632511c1f140e381ee1c94395871d0eaa5b444a8961d053e0c641d4959c817f008c002800101ee1c9438e80b70fc20a5cb1440b78ba6393a050c6553035010692b90e28003008c2ee8041000a02fc4198381106e1b2c000837b016e148c0dc81c3038a06fc2c080e32bce27fcc3c963f01420b3c232839a81c756c405b40a187020f1493f88ed0efe028205bc0230bce010400280bf10660e04000837b016e05ec07182c11659038ead680b78046179c0208005017e20cc1c0883700020dec29c8f1b16b258dc8bc824115f25f3c0f480a50dda116c0718155016e076409d826101860d6cbab815b140630044e3817f2676136c98c40b7800a20cc1c096370046179c0f4837b040e5f3a020c041000a02fc41b80f503d605b40118149240a536406680010bce06e40e280b7288e047c13c966f287a4e9c90d8029075628a43af87630842159a05bc37b000202fc0028833106e010407a81eb004648140dc81c5038602dc0538149029e1f841e282a5056207d41c080230a721dfc81a90a11efe3eec8269101220e0114084813f006e220c8cb40a7a2be349c3bf80a721c5010605f81c70fee0eb4002883307021f84000837b0046179c0878041039207340e794c3024a0f14acd8e912036008c00080bf02f60014419838106f614e420597cf041a09840ad8f1d21a63dbc8678127024610e42f8916a824b530c04b87f7106e20cc3f08db307860a9493f901b0f362fbc0fa822f03f6349a020c10f0046179c05f800510660e0441b87e100020decaf58b2f04822be4be781e903fa524410389d50c1e60140928040840f0f3c92089c3243e4b4c30741fda88e0e045978009af9e0984004410f838e02fc0fe9191021e01f4c6341fd804602fc0e3800500020dec0fe91790bce1fdc3f081d929225904a4282a505621be424c93b883fb179c0fe8b3c83f742040fd837683fb1fdc36587e1288e0ac41f186f92a2a58749dc84892c89071e0008581017f008c2ee80be83073c747fc81a5218102fe0c18001000a0dec01185d3039207340e781b9107e02fc6e295ad1b6a3b4c97983cd078e0e840258b890d9e0af41198399143e0d8c0e340bf8046174c1bd883f0f2a060c0e785e70002001405f87c90f8e1ef4a738293051a529c36781fd0fce09bc0fa87350de6218c8e98ead0a324ac40ca41fd8ea60f1cb53851b08b902fe01185d306f620fc00081832b5a1e7c0dc81cf039a07242f380050a722b1410681fd0fce02fc1e683a100960ac40fa9035068259f42118e910652413a05fc37b0002008c2f381830392073cad681fd041a025c0028207017e05f422986cf2a5e4ec409381ff065a140419e8f30840f0dec00080230bce060c0e481cf0ba620fc0fe820d0f3e073400285390d9a0b24103839901420c141df833c840f54bcb3e8311206a11620fec753078e43041b38f7906b6438a0fdd463185a17c47c390831a26434a0c6c0f90585060e011837b0ba620fc3ca85e703060004002818d079a012c36781fb038607140df852329b260a4b72827930d25b443b192cd0e2a159c98291b683f7008c1bd85d3107e00040c1818d0096179c00281fb00461e5478d81b72dca04443ac816f0d021f4a0fdc37b0002008c2e9883f031a0f3441d800483eb1c6ca65982e83cb1ef40fe91a10ba106de1ed8133026a00b401589b5010a020c11392cd084106363cf80230ba614e4b6a9505031a07140df852330525124113831105a5063601185e7319e2074a429179026a020c0b7822706ee42340c6819b04d906361f08faa83070f1c3a98001000a1c1c011909b1f6a060c2e981c3038a60a475390e3190643020c1c3c70ea63ed40118539319e207480391791ef241fc44588d5078e1d4c8038da1000a1c1c1bd80230ba6179c41f81350b1a05bc8609819006209fc092830e829753cc25192750755049638d8c40816f49fc9d3927c814b3d5c6f681991e91))))) (q (q (q (ReplayFast.packedGroup 6 0x3401185d30bce00140008539009a533407d94d90372070c0e282c503d6296c0a5816d1e5a3dec75590f51f7226bc06f97aa809b008c2e985dd000201340c74179aaca0e8a026c00d000a01cc0bc95ad009905e6000875321f901361e4826f2daa0ea4a1583390261003601185d3000a000401181830f2a0034ab687770fa1003601180010bce060c0068005033e0f340258321063e1f540bc919b0099067e2ee818e8307008c00080050306067c0dc8e4f01a261846f1419f804600042f485e70bba00140928143075a063e2e08ba0824b04940bf81351b1a43120c1c0052b7e008c2ee85c1004600042f485e70bba063c0c183ad028643620c1c023000217a42f385dd000a43640a1831131ce0c640c1418f878e1d4c26941838bce17740bd81cf031e062c00e957b0de6196a002c0230ba6001209dc48f2cc104d629d8ffa824b3fec0d28f1e82030bd43bf407b9c9e3e52036c7d10eb25b92006d1790266512c09a802d0faa0134042867b0841001600080230bba170400295b1037206fc0e2826701a100160008023001a17742e090d9216e09042f3879f0a72049402583c7079a09bc00281cf0392442c03d8f88800b000401187950fa21d643ea8f9529020eac8c19179026652c4026802b01420012006c06d29b2148c0808001004617a42ee85e70372070c0df81c51ebe04ec1d69289078e0f3413c96e5028661a43ac875f211e3dc474f906f2a320374c768f1f17da003209dc00102963ee47bd8eab218a427c873840f02120b3cbd58d6a80db040400080230a7217a42ee85e70276073c0e481cd03060eb41e6827f2f9e050c7fd908f21963dc474f80e7059e01b478f81a3135e38dc44582b111aa410411d830a80db55cc8c88ddb21a254d40368cdf19c21db4385947e8307000401185e90276179c2ee81832f9e09840bd80010a2e056c7fd90d9034e069471b8f1f077255cca9a41838286431209dc001004617a42ee8163024904060c1852302760f3413f8023078e0eb400085e90e0e17742f381b9038607140a1927f04f23eb484790cb1d3e089c06e82cf02020c34af240b5ac824b8c05a8a248307008c09d83c7000217a40c1928f2f9e064c1e683ad0bce07340a1927f1d3e423c86582cf134e2d3c2cf8b40830704ec01185e902c505fe5c68ffa82c7008c1d680010bba179c0a18ffb1f5a066471b90d9061221740a7c00121a23eb4011853922f23dc4a2590d52a6a5d920a1d7cf03d22be42a58cf32f6e0d9a09dc707027600040dc81c3038a050c0a5c75328920c420a1d0c5213e3ee47558c8321cd04ee01180010bba04962e08ba12b5a639a08fca8b021d044e727881c82233bd40cf8f98821f249cb078e1303523bca085c5f11cae068c7a040f583363b7a071d32330b6201a068cf451f92067c87e40bf82aa100a020c041216102de32c837e814f17c4bbb8fc4814b3e647398e80813f3a048ef8fe0813b1704b87404d8f2a188c2b34041a1563a54853950f1f4d00ee13e84791e2500167c4908521b242dc6898ec0800300140008023009a010401d809d0372027c6da80a5251207341c09359106601bc1e383cd031e0e7c1d0927f054e0792052c041013e008c2e9809d037200ec5968db502f6179c2ee800500021cac1bd80a50a9e1d24025811300390296020809f0046174c04e81b900762cb46da81c902f6179c2ee800500021cac1bd8179014a4a24395871d107e1fdc00e879b082e286cb63811327aa20949b891a0813f56b404ec03b0082013401185e70ba6177400280010e4a1cac397837b013a3c6c23080cd304e579c04f80a7106602dc0a597cf15f207a430798b10dda6014be095210f12096a05bc0230002174c020803b013a3c6c1bd80050e560134c13809f014e20cc0e183c524fe02fc4ff409f8076160401185d3008200ec04e8f1b00020014c1381bf2ada0134395837b107e1e7cb6896e50ea6188204ec03b0082013401185e70ba60014000872b06f645e4adf98cf03b20274088816f014d027604e92890e4a1c743fb809f078a0eac3af96ba813f0c6404f40a7907e0f1c02596d12dc900ee002803b304201ce05b80228077010402680230bce174c2ee800500021c94395871d06f617043f088330ffa1fd4039817b037256b401d801d0f365b1c0899707083606c2039c02306f6001400085dd0ba617043fe88330082179c03986e501f6148c05383232daa08945088af92f9e07a430782612f81029e01185d3000a01041bd85dd0b8201cc37287fd106601342f3811927960344053835515f25f3c0f482010c1d034672f80bf97ea5f3a053c0a7034206a476a40a79bb2067c6fa40738046174c00095bf289645e4011837b000a000439585dd0ba617043fa87fd10661f84020804d0bce1c94397871d0a72095c0ec80f1072601ccb8b82252ce60a3c04f816301a20c6c4be80a7087204ccb5d8d270056040c2af85f1041e19140ef8e071ea23f5c072933a814f0ad41ad83591eb501ce9e5809e8083013401185e70ba60014000837b01ee01cc020825504f653740ec98210ba62f2c1548077107d010600080050e4a1c7407187e12fb6008c00085d3008202fc071800510661f840dc85e700e601342ee872506f6254493f80a681c7010401185d3000255b4002872b06f620fc052c7950eee1f4a020c0bf000a) (q (ReplayFast.packedGroup 6 0x1e2454f400792e2001a0cacab71546497c54a418f8bde174c513405d80ba2a520c1c351154106063b78aaa82ff1b843768ac682f32fdc59f93d7192d05b60a981e682c71bbc47d415b832e5c7a089c32f0225008e3068022829f1cb4471414b81fe38aa066c1550199050e37f893a826b00e4a5941258086599a091c6cd13b504663b6866c822f05848c440fb81f65cc2089c3d72805044606d929a821f00dc275410b8fce30aa07dc699183103d60ac91be81c70904ad740cf885e1052066c2371fd902de07f844d12c102d60008a888097161c02540a782060532052c5cf0b89028e25d8504813f020c8c8409d91060ef2040cbf909be301203dc8012479009e07e919e803f009c00f802504e24fba039c441009901be4df811101ea3bca036c4470a0901362498ebe806347f499b820f005e1012011c4c11ebd003600882a0800b00344c44001800a000401185dd0ba600c4026812f03720e04149828d00de1dd4039804b004600141c0806f0eea01340188293051a1e54a7381cd039e06e409785e70ba600043e6825900da0d3c4d5832b0a1619647699801140101b604e804d0062008c036800505260a340e681b907021e54000806f0eea1f342e985e700f629cc6e085dd025e01cc3f3839f2342072429c80812aae0b9c653409d804600141c08795000201bc3ba87cd0ba601ec2f38a73009a00c4011806d000a0a4c14681cd037237041c0806f0eea1f9c00085dd0ba604bc039839f234207242f385e90a720204aab82e7013901ee011804d000a04bc1c080010bba174c0dc803105260a34037877500e620043ca94e70bce01ec285804d0062008c036800505260a340e681b91b8a0e0403787750fce00042ee85d3025e01cc1cf91a10392179c2f485392aae02041738ca7013b17c4106825d1941020680c8ef31d023d649bb8307203d01ee97f838080e730dc6da406f809a00c40028293051a06e40978001079a043a036c031078a01340dc8005025e000408782930519013e11c9858809b01340118001000a561c2e99829258d013601185d3000a5cec02780230ba600140008073009a012c3e180e30225013601185e700e601b43f3804d0eea1e5400087cd000a096413d803105260304991949103b20e5c03785590a1e0f3c99a8497308e013c2e985dd0bd214e4b1a80a5014e0e3a037c7950ec901b601180730062174c000806d0eea0f14071406d809e00c401185d30796044a027d587000900c6000806d009e06e40e78005025e008c2ee806f12f601cc2e985e90bce1b64c31804b0f2a1dd43e687e12e0e073403d871914e6555c018820d02160e14779407ba01e02dc3bf406f80da008c02781b9000a04bc2e985dd00020272036c02300e61e5402785dd000201b43f0897b0eea09a2036c04f00e607340e481cf03720014097827f0046174c2ee80010a7201ec0378d8d056217047a28ec12056442c7c490b720ae26bc7e882cf00d901be14994a704de062c04b87950392073c2f385d30bba05e4abd819506961d640378177134a1f34bca83370b82045c38b8dda80f7013c0dc8005025e008c2e985dd00020f1c0c7407387020012036c23b257e222a027c0230ba60014c1480230ba617740028001009a25ec36c958707021dd4c3187470b7e4b1c24b82b12771013601180050002561c2e9807a80130984be740058046174c00080050bba013400481c5037e070c0dc85e7009e04640368279019a536429180fb2ada5a6419183910d961be48c193b505fe5f443af87632952159a036c52304f2083c0268465044e1974ad88f630076033c1cd8b29205e3dc2027c023000200142ee85d3009a179c2f48072809b1e543ba87d1009630dcc74400d801a5aac7cc400d8336069c6ff4009801a008c2f385dd0bd2001400097cf04c201340bd800912f62f2c0404009809e34fc0048124809b008c2f497cf04c200342f385dd000a0004039897b009a2cf4036812480e75f3c1308a8f074a5d5c4e1921f25a64a74624400d8002008c00685e70bba17a4be7826100e605ec040d5ad02b604d2039c0230bd25f3c130800d0bce1774000804d809a01b60f48af92f82183a026cffb009a3eb2027ca8f2f9e09841d297571386487c0048a791ff601360cc8e36803b0f6c13a927c801b008c2f385d30bba17a400280010a7200344bd8b3d003a05ec0e4828d2b362b14040807d01ae5f3c1308599041a056c7fd90d51e3e3dc4a9a90d108724a5cbde812322d500760008005001a25eca488b3d004601342f385d31f2a614c0bf8801308e013c0f4963509be2af401185dd15f2179c2f480010e721cdc37986f9221200740c0824100020e6c04f819713ad003601185e70bba17a4006800100da05fc01185e70bba17a4004406d804600040029179009a0f1415286d90bce174c2ee85e90fc201b40518009029d01b605a81d907c61be47598a252a56553a026c00500024602006c17b151e5f3c1d28261118500160028001004617a42e981c9037e15440ea8563001a0f1c0368162801b008c00281bf0392174c8bc8112800b00340028001004617a42ee85d30bce01341d683c7079a0aac03994cd01f655b40dc81eb230605b43ac875f033a1f440a14073809a00141e682ab0046174c0008073258e5a44b874073809a00141e682ab000201ccad69480809b) (ReplayFast.packedGroup 6 0x42ac05e81c11f4e046c71892f503a23a5412d885a83a30384019815f04b6086c858850503a212a427b90b8843710b409241d18092096c282850d09521a2ca36886f10b235e421590b52e32429a08dd0b703a2021c12d8d81003e177485881910be2046a0e8c0bd04b616fa0e0c1c9017a42ac03f94a7038206e47f941c19c623da412d80e1039e070401f8f6906d639c40009762817b02f485b41c18a7214f408dd3bd216902f68558049007e08c405e8e310066046c7f981bf1ed205540e890b12ed610b4926884b037222244358fa706ea042474a8d6b0382428a0e8c03f02363fcc0df8f6902aa02f471880332156123485381b91f4e04240e880d903863a520e8c42b009208c412d924d1112531c09f90b50a724ef208dc0bd1c6200cc23990ab009200fc118808302be038408d90b1091a429c21587b71f4e4644789824d1e31046e8558049085a1edca7b8fa710d6046cb268135839a3a5208dc1cd30f502f623990ab009200fc1b582310926125c85890a7086600e409a8ff302be03a405e811b109640e4254987b1166094c123948520c22a4416281d703a639c41104135a15600fc0df8f6902aa04bc12b811a825f070cc3d40bda1560f9c01c8433009200fc118808300fe021c0af80e91ab2212c48488b31d1e42e4a11906103de046c254987b290a0b1405e411b809210cc01c82311096244ca3c8083010e096c08d9603026a5cda05ec03f046260d410d8f6906b20744851403f810601fc043908f235a094412c9061207242e40f782671fe600fc09780bd21620874855823308e642dc24b90a707ce0fec48789071176244ca5c94d1058a12a4a42987a846742c412c812f04a240e403f8087010646b4830823100fe529c7d3823302a605647b491791e2508ce0748037008e212c4358375046508768478259007e04bc1289039006e01fc0438083235a418402382671fe602f485880e904620874000924e843b054c0b081591ed242d4b1d8f12817b00fc043825b017a013485b40bda11e096401f8201214e04bc1338ff3217201fc0438083235a418412d84a9017a1434239821d21560f9c48a94d0843b423c01f820100fe096c1338ff3233e02f6254825104b2429c0979039006e01fc0438083235a418402390b90462096c38392e30dee52f405e825d286e3e9c74a946d10de241448b885929a219cc0a9816121561e7c7b485972169080612d965f2b061bdc100412fa172096c21d84372162429cb2f8df32b0500fe84782671fe6094481c803700fe021c04191ad20c2011c12c90b91c6200fc09781d5039e075c7b48fa71d2a087421d843d086e10c485890b5214e21a4855421d81c208c403f808704b6212c14187b710d642c4239964d09521412097cff302a607547b4403f84ce3fcc7188251207200dc03f8087010646b483081ef04b208c4851803f1d2a04bc0e98f68825f08c403f8087010646b412c8251207241840f7803704ce3fcc71890a3007e3a5407090b902a604bc85a95ff11120794106c1cd1f4d04be0a990a31c62038412c90b900fe021c04191ad20c20944118825b025e3c4c126820d03c104be81c8037008e096c6c08145214e10dc926888903ca04bc7d3403f81c2418402390b9011a0b54b0d886f116e545c10e83630c862a447b4803f216a09a60b0979a84cf096c29140b184b63604058801f216d0996227942284c30914c2c425d81c2036c71894371d29096e85b825b0bfa42d212dd0b70ad2006212bc1c32f5d08ee0438231083e0f949b54233ac823a52114c4bb27010836c45889c84170ecc5514209887210b421990b52156429c266854d2701081e0e98e948403360407c848f2fc1007e743984729c60134367801e83fb0414a64834711b107ee2a18ab883eb0f54ab841e98126041444e889f10d6220c44788792bca26bc0c3812900261e3c2d341e7a31607c48eb96d283cb04241b1813c824b023402180e100660494aaa41df859e04420e3c587054106de25d8588836347149a541af8bd206420d6c8292ad106a6914884f129656342fb85f3187e492a0d3c889059e21c4af241a589fa171a0cfc1d524e1063e0008a8683072aec557819f155505fe55d81a7155d04662069352814b17f400c40798d9e46da00cc019014a16dc0008aae8033175c05285bb0002006403c817f0baa2aac289811882ff2b0456587cf03522a4a03cc0310032000405285bb1556174c03c411995462a545548789031d01e65538ab515462a5455683d30a5900c60008aba803318040528031000216ec55d8aa7014a00042dd80191556066c54a8a89156e0dbc1979181075a01e42e98aac80f3478c2b6811912b90066ab480188063000405285bb00622a9c0c18aab034a2ad2018c001014a16ec55395691576174c2ea817f15321f745558a95035a2ab45548a8926861dcc1978e1712e601e455940198d0201dc00c87d50412539c01841a986262b6c3b985130fba478c40d895c834b069455b418383062b720d2c6e1035d047e08f806e833b2aa45568e191565063e1e99696814b17fc052818f033a16d4557419d8bae063c55c818f014a06745558513275a0694bb085d315a10696300939b0f0a0694366956715650696bb085d50ba606920d3cab5300e2aa20d2cacf300e2b0a0d0ce171529067ebb08aac833b063c55d419b8efa))) (q (ReplayFast.packedGroup 6 0x5474a8017216207347d380e900563da40eb90a3316e423c0bb800329ce3bfa00bc0251fe600ac7b480151d2a000c00b817102ee3c4c847810500f6428c738803d1116221444188f310f222746c3852f301640e484f98391c6101ee00a81d71d2900ae1038015805600547d3807b2ae63c4c00181c91ed20414941809e805700547d3807b004a3fccab98f130002036c0158539039264047b4402b802a3e9c03d80251fe642dcab98f130002030c001825b1b02073c2d590a30106028c71883272d2245dc2df844b318e1dd4c6f848b05ee00ac0c5879123ae0402051c159011a2d9a04fd09f000200947f980db1a22423a03dc0151f4e073c04f85e90a7200947f990b700f642c45458e31011a428c0e48f69216a058400080db02225d8c1eb8aba813f00547d380251fe642dc03d90b1151638c404690b502c200045b38083802a3e9c85b81cf214616ac00080c30006096c25485ed26be2a1c93882d5045a418203dc0251fe642d400080db04b617c421c8117007714e40c84015804a3fcc0418f690002054c06d809f000600540128ff300f6020c7b4800126e6423c01d80a30de204241e7809301b62fcc0c3845b04c6000416280251fe6000c6bf8d7d2b4e1d0483091f325a2219c463903922960e0c5dd86bb05160eb41a182bb15c1028e0128ff301063da400081530831027e44895cc8107075403dc025002a05ec06181d90076428c16a9061058a000cac285e9044e09e43bf401582f600947f980db1e26614c00a807190f2227cc4e40159e2600947f9815902f6614c20c80251fe63c4c0bd985301b6627401d86f109523c4c0128ff329da05ecc2980151ed2041c04980c31afa227444f888f1b4a061c0c4859b0a2601c4c3d90b1295a237410092eb1c62257c520965b292501c612d85610bda4e040cf82b311b900567898107004a3fcc0ac803502f6614c01d809301b6010c0618d7d026e07641e78071113a227c451886b1106223c43c80c920fe00a40c386f10f1e07a419a801504c6482c47440719e2600947f9817b30a6036cc4e40158a7212a41098217249a0054214840907ca107c855405182ee539c2c8403b804a3fccaa0803b1ed2054c435889d01b600040f0403ba2f200947f9954110d622740bd80db007501068878f68807f0d74014403b9e26614cc4e402982a651c2012c1c3038a3a54851802520c20bd416a818e804b009429c81bf1ed206e47d38109038a070c74a80450006096c014803f005e07b40a181f11f2240e42138037215614f485a803b2d8500fe012853904b600fc02096c32169010601281bf1ed214f4855825b000607140e180290cb20b1474a8045045661a48eb94a90e121ccc85c8277004e59bc8588e312f5e00ccc1f886f1af6423c0b9964e807f00a41628025037e3da40dc8fa703863a540e28045000610a401f90b50a7a42ac2208445087e42c485c90a72f5e00e4af2886f1af64244847823f03f240e474d82fa807f070c00181b91f4e3a542268449088642c485390ab07ce4e441af40298006089c0dc81c504f200a201dc093089a112485890a706ea0f9c99e4029838a428c001822d24e21dfa012c1b91f4e070c74a8093037e3da408481c5214600a485a83bd111221c401290b12f5e0dd4b0d95e5019242ac83082c50952392c0dc8fa7037e3da40848029216a0ef4444887103863a5401290b12f5e071485180932c364184af282c5217257fc4339038804b06e47d38029004a42d2014c1bf1ed206e40e290a303863a540018175007e00ec07e8028807705d4001825b0076154c2a691768077070c85897af037e3da40dc8fa7021207148518e9504b636048558041025e10b401d830711123c4c6b58145211d00fe22684490886010201dc871123259341ba954b1c6242c410090a680534cfc044906105ea0b544f34025837e3da408483bd110a21e407e817b0ad2096c0f594dd29b22f0484780b11e26482c00994e9216e427c46e9039091a5fb431a82d90dee01ec399400380e2428c0148f13004a42d40018fa7007e0dac11881c91ed200ec082825300a242e2014c003013e3e9a012c083010e096c2cc80031f4e00fcab98f1300523da408282310f3e0094038c003039e3e9a014c0031f4e01c408a855c8007000c05e40259ed205541b590a31ce259446b54003804a000c0148081892642da014c071005242c412d85f1216a15349de402980523a54038825b0322000429c80db254a0742014c025000601c412d8d81292200a40518081099a5212040d0b115b20202051c48b216d0206069803f04b63604a6a94ff05e64184851835901023002014c095090a0afca8a863e804b000c239817b007e38c41338ff30d6a057c5208da5113e471a001c071007e01fc043825b0236014c74a826701463fcc06d815f02f608c4041807f010e42c40e080290176000c01284a928da21bc42c803502623c4a014cff31c621ad409240039fe6030405d8029083e14e400181d18ac23da2001c0db02be0424acf8003111234bca64909f056240e20e0c43b086610e485c90a7216a153433c411b810601fc12d811b03d63fca08dc07104b61f5c85896411c6208c40e98f6904120a0a038c071017b099c7f94071838242ac024803f0462057c08d8e3125ea00cc0708071092242c2038c08700e201fc0418231007e) (q (ReplayFast.packedGroup 6 0x368c118824f1ae235bc02a8d9d0f4610f400380ac80cf068c0cb8d551aca2a2c6cf4057837e359c03380570a7205540abd1791abe068c0cb8d551aca367c07b972a82ab359c6cd8d9d0be210e407481479b3a359c0208d9f003246220a1c0191561015e0e98d57008656146af8035037e359c6cd80671b3a17c421c80e92bba360c0208057008235ec42c8da3047a029e31a8d6e80cf06fc6b395dd1b06366c6a9816b0892019c6d18551029a54742ca406782d603a4020862b0c52091421d81431ade093c044953b01ee355c6aa8043006653dc0468067014e211a0a1c245006e019c0e495851aca357c05e94a323b9015601b862700aa019cafa891a820345e46af40c383a6355a060c44701fe01d2055c435015502f63158146815b189c3d18245087a19ba055c6290a4e0ff203dc2490249019e2aa8d970092010402a843124a5019607480e71b3635dc02dc2490315015631486270a7215546cb84310825010602a8d6702a6358c0ac8d5f02be01046c1405580aa06cc6b181512912357a02ac0551b0605540df8d6280ab359402d80550c5618a403d8d5f02ba05440838d9d1ac601944bc8847012606ec6ab4065a956368c03380650c4e15f4337407b80f645e46b1407b82ae3674a5f8da6802340c455a400d80222aec008800d0e0e05fc03d8aa9262e1774556407b9556003455489c3243e213456680ab0bba01ea055d2d315ad01ee4e4884f13862134555800d15522b34569964b0b9e2ac2008c00d08e6004405285c68023003455c801115521b8c81986bf00f62aac56689b9124a25fc329870d07ea199455b81c710621f54ac3911280f70034554903308e61c1c2818aab0fb2115c37186bf0e0e2b348928db1137224944bf89850ca611f4386871305020fd43328845311e2a0a008caa9001a004455586bf1572572455740118f3e003481984730e0e173428181aa801b2aa48198011001a01ec0558ab108ae1b8cbcc896d15565ef42f940ab905a4602006c011001a02942c0400d80220034383820680231de4008807b801a2ada008c3ad001a40cc239870700f6140c056801101565ef4555407b814a01ea056cab10af20c9c055407b801a2aa481980ad075a01ec2eb8aaf156e2ac48b68aaa815b40cc554800d075a178c03dcab715761df422b86e30d7e5fc408089c7060202f4492892f12fe0b1425884ad2e12030c20386650cce19ac36891fd08f62acc04691db0286233c111827f041d003655486e3206611cc38387750da20034401880b30ea20a42818ab115761f6c0b19553080e0304557807b1b6202b20b1c92f042d030635f80c10cca519c4c59139041903061d6877508ae1afc2ee8aad0f0e53bc08080bd102e2aca05ed031150e16c40b18aa2815b115c37186bf124a24bc4bf898508fa4be405680c0801b00340528ab0801b1b4455484570dc640cc0068abb2f32085a006c5ef0eea11cc4148805001a02f43328677156625d455685db0b7d085e4e3820da4662a52105c6b115450826426903a81531f8422f86f725c602a481b83c482470c64135975a815302a4091420790864602100c001155507e63b4857326fd07b637a807883d720a4ba5417f82fe2ae20f4c16b031504363b483b6816f043405b41d9821a41920a7c10d029d0746086979283830434bca410b821a042a0cfc10d13c1062e086926883130434b514187821a51d20a2c10d14b104f60869850826f043444a4135821a2582097c10d115904960868d98823f04344d6411b821a49d208ac10d238102260868088821f047c5d0410d8002277a080c6e11ef9034e83c835d218903263c585730231030637197b2817b1e44414941c81632adc1b78a888147000455a409f80022a8a041cab90ea6082c3a98a888103125c643407b92be271c8ac40478712623c3434041821a4d2a01dcd75025500aeac186f71d7d00a62f783e70072012411f806b123a240c74784e509ae043cb2b879f0a720c9a012c0472699005e74395c7003d005632684cb29b5000e00a8e95041a005474a8029216200947f9803b1c62038400b8da5000642d40158f6902a6096c0848199148211cc3eb90ab252a531a014c03b002e369400190b500563da400a8e95004a3fcc12d80291f4e51ac13985390a7a57b4855403b800642d40128ff3008242c42f8803a8083005474a8041000642d40158f690a7a42ac12d80810fad00ee12d803b0083005474a9641000642d40128ff300563da412d80291f4e09cc04090b08053005409a401780563da400a8e95004a3fcc442801720fe083200bc88500f6428c0158f6900520d8c8308017113e000c85a80251fe6054c00a8e9504b6360429c853d21561334a4282ed05e2010485880e90be2003c0f14041a9961f5a014c0251fe600ac7b480151d2a00a41064017913e00947f980151d2a38c40708017039a1ad200bc0251fe600ac0204003804a3fcc0158f6902a6005474a81cd0106227c0018e310d6a471a001c0151d2a00947f980172162075c0158f69039a3e9c08481530106221409e8e7102ee428c0f29061041203a4022800301da3bfc2a991b5089242e4853803910aa08fc81c81e72b31020ea25889110f236940158f69002a3a540128ff3002e42c40e68fa7021215a4789985329da55143b980831c62023c61d9431255e0622041c0251fe6) (ReplayFast.packedGroup 6 0x1c6b186272322359408480611b2e00640214061a98e53ac0ab404380c2002c01f8d9d0156357c314843507f611cc6cf80431ace001c6b191911aca042401c8045008218ac3eb844100e6355c2828d551b8e024c07f81991092211c6bb886d10aa21841028303307d0186005803f1b3a02ac6af80071ac646446b281090c4e015625480cf0976365a021c619178100fe00586290086366c226803f1ace05d430f805507f611cc43d8599034a367a02ac0431b36113401f8d6702ea03f404482312896357c21b842b00aa368c6cb88b503b258f44548d83017a35ba01fc0431b3600fc3088d9e807f010c6cd844d007e360c0bb85990f92369a01fcd9f0c52002c0308d55007e11cc1fd842b1b2e10dc6d180431b36120c070944b1abe019c0038d63020a01046a9980b2ce202cc44f834704fe0fdc6b782891aae1c5c15f403f81c2010c6cd80071ac6512c6af8105007200fc2158d970fae355c1fb8e2680c3512c6af80431b36019c226803900822a2ca718493009a35942548061007e10ac6cb87d70832355a030c6f71aa6039c06d8d771aae1c9c25c8a22807f019c0038d63008a0104c6e803f1aed010e0058039000e358c02280410c52189c21983fb08ea367c6aa80431b0618546b380e900c21e7c6d387c51b46091433f4061801618a421983fb08e6367c23a8d5500c23594a5380a52c5d0186005862908660feca258d5f1b3e11d46aa86151ace03a40218d83000e358c0cb8061064e17bc02c95fd06da463a030c0071ac618a431385390f8215346cb40438c52002c21983fb08ea35546cf80430c2a359a021c1771b3e01846d184510f96010c2cc406181d205dc314800b08660fec23a8d552896357c6cf8039000e358c02280410c4e1994030879f0cfe08c411c8243047e35c46bb8d6f01ee154c0f3406188e6001c6b18105008a010431586292c82355c03080bb294e022c6b28849032e227c43689c080c358bc021c6131b4d00fe30e8da68017243c4838909117621ac44f80431ace002c214806900c610d42198437085636746cd8da31b2e00fc6bb81471abe014407980f91aae3554c1f964d058a0b342548e4b1ae101460038d630c56189c0b8813d2846360cbef8d70807f002c2158d97086e368c2198d9b086a367407f872d1b3e18448cf400b8086359c4838883121e22bc0038d63001636740288d5f02e2018406b80e701d201940aa8d771b3635c46b280b7007e360a030c0391206002c6ce80071ac60114020806b00c235dc12082350486360c6b88da30f96517c8da4061800e358c0228041120600e40358231001636740288d5f02e224240c58d9b00c2355ca9d84511b4660f411f8d711ade0b944334061801636740288d5f02e2010c6b3890b10ca241c489803900c2365c06180f71aaa50c4ab98d6480c318a431380d480a300e448180431ace002c6ce8909113e241c4418913000e358c02280410c5618a43138105108e26bc29c806100d601440568d571aee02346aa80f7018e360c05b81351b36110c6cb80d589561042063c0071ac608f411b803d1ade35c4c408d9280c3010c6b3890f115e018407380e101d235dc6aa8d9b016e360c6cf80bd092636ec6b74051800e358c4d785392ba62204022804100d602b46bb80c71b26072c6b295450f6a0db42f780511b05031e07880071ac6574c0828d6b06c6360c6b882e5236a219c6d1823f1add02b612082431b0659fc6d1400b8086359c4818881000e358c0058d5f020a149c0008e588017189c0038d63120e244c0ab8d970072240c0218d6701aa3594441886b121e259445780450082040403e816f1b0602b46d1815500d608f411b82411ade35c46bb81f10caa02844cc82c505ca364c6ab8d6b0016031a0abc53d09890556315806101ce03846bb8d55051a510413f82031add040601c89071206010c6b380d50201053629c800e820346446b240d59106001c6b18045008218ac314907f021214e429e88471b2e022c049808f1aae355426680ed01aa075c6c981e51ae20b948d18d771b46039c121806a8187240c48780071ac6011402086270886154c118806b01be03ac6ab8d7731a6525409a824f1b4635c46c195f51add01560038d630c4e10d42198437085636746cd8da31b2e05d407e826503b258f46b88d831d1635ba009c0010025010e01c8907000e358c022862b0c5206e40e18d651aae042402a4007837e001c6ca80390c5618a46b391791abe074c0e48d571aca010c06d8093020e065c42398fc800f07246b28101000e024c0614007837e359c0618197000e35dc02081df03aa364a0a3c0673139015e1f484bd0c5a52a432a81f7260e1ae202ac093108d001e315862700ae111c07f80c11b06001c6b381670dbe04bca4a82311b4635c402a8d9d015a25e4459821f06b206f46c9405582ce354c02a814d296e253c6d3400780ae001cac28d5f00ce051c558814b8c16369a003c0570182360c22380551b3a001c0a3c5ef1b3e369c246814a80ab03fc0b581e9025e5254118824f1b4635c402a8d6e81830954060400780ae14e40038147087a368c0a4812e828f15a4020857f014f00646cf40078ad2015c22380071abe14e44aa88af12ca02b46d1814700d2029a0a3cd5f02ae076c0a38061014f02f405340078a7203fc020816503a204bc04494951b06)))) (q (q (ReplayFast.packedGroup 6 0x1640f192d5113a2284435973f295a43fc87a845104a610b41ba808931ba3aac078909e80ff01bc0e48fb900e63cb48058159006a05ac026806b00ca078c44e88a310d652b4b3f90f521fe0dd4a1c804f04863aac1189079213e54ec172909280e70134ac2405b8126402c862815f083204440ef84ab05aa427c87a805b20f101be03280668083431411e804080cf050c87e40418082412a026c04d22f23cb401a900b00d60524033404d80de154487c856121de10bc805853900d601942f385d3022e43f498694e7009901be8bc8f2d0aa243e42b090ef085e402c0b0853900d601940e481d503a6174c7dc90e71d56373c08b810703be4c3484f80c121d65c7401d406b81b6074c7554067a18a154487c856121de10bc024900b02c214e403285d3022e6374986909f025e493c12290fe80cb45e40e4806e80c756147964061a302171a015c435087a10bc01590eb21fe43bc24684bb036e27cc78b850280ab50dc13f80951b5641b414f82af2096582ca428507058a0c6417290ff30da41e487781ef20b6229ca5c40439b5603a407380db21ea427c755964129221b6c242829f2c165824a42403d824243140af8dab25aa049c02190e7007a220c44e910f238e035c07480e701b6390c87a909f1d560aa404b82e905c2534a021c2c502be010c83c835d046e221c450910f01b6072c7554043858a5864171827f008501460f8961910ce473c13f82c50087038c0014041a18a091401fc63521fd00de0e18eaa8067053c0a289f32a2229ca015c42f086a43bc1f490ea8017093c0924007800e00ac0534007800e358c0218d5f020a00ac6ce8037077a221401f862700aa18a431580071ac6010c6af810500660114424800b1b2a00fc223965f1aaa02346cf8d57091a215a015c0730086357c01f80611ace01040158d5700a2365c0038d63008a374c6d381cd0e521cbc6b28da31aee10c412180f480c300ac0e18d56808300fc01584c31aad00ae314862b000e358c0218d5f020a00cc022802b1aaa0234424888510da211c0288d97007e010403089af2ba660fc29c8409058a24041098d7110ce35bc056823d1aee02dc6c14061800e358c0218d5f020a00cc022802b1aaa023406c806680a300fc00588691b2900ae0058d95007e111c6a9848f01f201ccc49802b2fc1010ea25803f001636540038d631b3a00dc6cf848d10be57a46cb802d085e010ca80891d1ace223483f80631ac900de29c803f001636540038d630a7a08a46cb40338016365401f80351abe00dc6b780331aaa01446ce80f9091e189c5268447000e358c09d80cb1c1618d46cb81151866368c29e8d8309da1e8c53b405181f2111c0b880cb011100fe01f8d9d00a200d4a258d5e80a301840e6805080c301446cd80071ac6355c0308d5f020a01ac0468d551b3e00fc6ce8d9b001636540038d63092e5cacb308d9700ca14e42fe917680e7181c6d34061807e55cc6ce40519b36001c6b18d65021201446ab809300d501466b280510116023c6aa80ed001601846ca405180a2359c0038d630212002c6ca8045008218ac3148849113e19f46aa80ed012a0186b408d9e80a3002c6ca803f1b3a11246cd80071ac60114020862b0c5205d40308d65021201cc6aa803301ca023c424884710c201fc6ab80ef011208c402888551abe10b4b468d5d1b2d01fe0038d63021201aa028c6290c56001c6b180611aca04240398d55006601140478849116a366c072800b1b2a00fc6ce8449008201fc118885500a210ec6d14073807e367430a8d9e80c3002c6ca803f1b3a112403085390c125b0a030c0071ac652246af8105006a01143158629135e2214444884900e602046aa808d00c102060058d95007e3674a448d5f006a11246cd80071ac601140208189036a08c46ab80df249901ce0058d95000e358c6cd803f1b3a52246af80651b2e598423989af110a369444588af0c5601a421d8da3030e18d46bb8d6f04060a6413f82ef1aa901963148627093501860da8d56807f00fc6b38d9b001636540038d63008a0104315862900ca357c6cf9489010254046b28d55020600cc047884900d622146ab8061027d01ae06f800b1b2a001c6b18045008218ac314884900ce221425484ab027e365c29c938080cb002c6ca80071ac6011401a810500ca14e429e80611b2e355c9c080df0952019c04981b91ac9019e31586292fc901960038d63020a00d40058d95008a18ac31489af110a21240458d9f2d063554046808f1aae07346b2403f9b3610e407485f1007e357c0058d95000e358c0338d5500ca14f46cb9661092e367a032c0071ac626bc6cf80651119019e0d180071ac6041401a8045008218ac31481e3113a220c42389af011a01846ab40658ad201044ab80190afd01860058d95000e358c29c853d2bda365a01fcd9b007e15a405340438c52189c29e8412807f17c40748439196e5ef4670824b0ad2002c6ca80071ac6354c29c853d1b2e10fc1f4922b0eee588c0d884ec801718a4005803f1b3a10d405583fb1abe11cc6cf80431b3611d46aa8c871ace00642f885bf0bba0642021c03f1b3a001c6b1862700ca3594084804300c2365a032c00b007e367431484351b3e0fec239806380325782021c00b007e36740218629086a0fec239814b09760b62021c03f1b3a002c6cf80ab1abe) (q (ReplayFast.packedGroup 6 0x4b4120824525aa427c87f829b0511007e00585ef005200947bd80051e5a50ec00585ef003243bc22081b90055006600585ef000e43e40128f7b000a3cb40828151008a10bc29e8029003200dc07e801f21d600040128f7b000a3cb40828151007500de0028f2d004a3dec087943a8053001c002971d21fa12340304021801e3aac00390f9004a3dec0028f2d0952008425d875b21dd008600390f9085e12ec877401f888e00a2007c00b000e003c8778021003d00a6118804102e60222010c00721f200947bd853d01e6130c0e185ef000e001479680251ef6043c87e943b2e3a1234036400f801617bc00380051e5a00947bd84cd001e00840e1930d01e6110428290fd091a5c74a1d4021801e13342f7800721f200947bd80051e5a04140a885390ad657b4875812b10fa243400f80f3088214a428283e508e614da007c007001e007e0e1930c801f001408781cd0c1a1104015400b803e002c29c8021000a2e84052800e8043001c00f85390016001400780a50c1a1894068401f8016001c87c80251ef600147968105003e45ac005801f000e43e40128f7b000a3cb408290fd187a0294bde401f800e43e40128f7b000a3cb4082815100d210e421a843d085e43d487590ff21de043c0ec90c5003e0504445888511e621e431a92d51c9a15ec1bc401f804a3dec6d5835d00ae41e2005c067000f00947bd80051e5a04140a88da9000e002c2f7801f201600e4010802929fa078c44e889f110621e44d795d3025214e42888773065e0db4aad90c511ae59fc1a6823f21fd00a6005801f000a02945d040218016007c80580390bde00947bd80051e5a054401a80450052043c87a802110b222840b640298016007c80580390bde00947bd80051e5a054401a80452aaa008430290f48043002c00f900b007217bc0128f7b000a3cb40a8842d087610cc87790ff21d60fa401081e3113a220c4d795d30a720122010c01f000a249ca528ba0803f1824005c0210016007c87a80051e5a3ee4014900b01d2472a014cfb90016007c87a80051e5a00a4068861531e500a67dc80251ef60014796810502a204ac048887710d6223c0e181c51d56439c049802907a25c12014c0df2bc900860dc800b003e43d40128f7b000a3cb40828151201603a4000802c80330004ae7400b803e43d42b480251ef60014796800b010a021c21484490886114487590ef0a4a14ac01089af2ba614e429f8327003200a40ed80251ef636a40038191038a17dc873836112d500a600f900b000243fc87790eb21ea00947bd80051e5a054401a8045006e41e40f3904b047e00a47a94037806a011411c8f18804343fc87a80251ef600147968151006a222400c804f1d32098483c904b218a07c4023401981d2037c01b900a8017007c87a80251ef60014796810502a200d4022801902ea5b0c2cc85390f3e04fc445888911e60084862800b019a41e403d800301d60904926842d0b0a43ba010c0251ef600147968151006a011408f87cb000643fc075843b0991002e0128f7b000a3cb40a88035008a431496a800b000603ac120924d004210ec01f90ea803300040268fb9003e43d480580e921fa0064b48805f02ee00f2026d00b000a3cb40cb801f21ea03a40128f7b020a0544026853931fe04fa026d00b000a3cb40cb801f21ea03a40128f7b0fc6569c0128f7b20160014796819721ea03a486298b721ce0d7483c815b00a24b5200fc01f293a402a00fc44d00a600ac0218fb9004a3dec6d590fd003e390c04780051e5a0544026853922ee0c9c88280af08e6171c27e98d880ab0714873402b9f7200147968dab00560342029c1b900a614e40128f7b000a3cb40828151027e220c44e900b00aa602c7214055951643f2029c00500aa5274029405592a6043a029d00b008600942268f7b000a3cb408281510fc6443caf7803da18a00947bd80051e5a0414b38910f25aa00f444e88832ba60d74b5e402d80e204aa00bd0ff234641e2002d5b1000a029487e4005ab5a3ee4002944b21f2402c0128f7b1b5643f4558930d002e390c02685390a7a43bc25d8441083e00b4099404da0fe22146d28153011e290444984730b3616fa002d5ad00090066b4885ab186d0016a258dab1f72001487e8019002e402c87e8019004a3dec87c90f5261a05341394049804a3decb3f91a301a500e6074803921e9010e07080431c8500e607380e101b600e484f8e431d5613bc02a40399b56039c07080db213e390c7559641290a121424a96088057007cc794025837e402c032806b009a01242f7805921f24c3487e802b00b607240ea8fb921ce074c0b4816100a63aac04981df213e095406080ff025e01d487590ff088200e403195e510de00941349079047e412c0f3838680c70b1416a909320f1016e805805921f20584024930d0bde01ac03290c503923ee40ea81d321ce014c755809303c22d9c0ef88a10952427c53990ff2e8e1f5452b8d7a80b3074c0e48fb902d6402c0328eab012601cc796815900b2075487381df26b2427a02cc05921de07247dc8eab02d6019402d81d521cd01660b580490bde0134221859080930134805806b00ca012487781c91f7201bc0e98eab00b20564031405983c62274435946d09525fa2024c07f218a01bc0e48fb900e63cb48058159006a05ac024806b00ca) (ReplayFast.packedGroup 6 0x3455d804115462aa498b89c3109a08545444049801600340ca403780825ca41358aa7030a07e4554400d806e0032010c5eb004100de02085d7156201244178ab70f0215cc2f58aa90bc62abc086803726a61994be68ab2809317ac55485d71562010455a92db1555009e2eb8aba8017013c005882f0082009c55180491511013e005882f1575013655d822515462a54ad48a82801700f409b86cf04fe2a8c0268a8704c61e7c38381f500822a5455d878924761bbc9c789c71396232400592c904322aca026ca510df200f418c804d09a25bd40eb9766809330844e183b328e649948a740058bae1e640c88005009e1e5c3c885e30bd6000454d8a97153a032454f400580a21e4400280298ed21eca002c8191046014402787910ef61d7c2f180290ae6000400280b127621ea41d694608053206441180510fb2013c3c8875f0702000402480b11512364456a817b065e00a2028c0010081013e3cc800115590016011804b0009013637c86cf04d62b640c681228007000c0bf404b80060c42024c0032dc9011e00196e0808b000c41f401b8006006a021c003108101060018ab8807f000c2e1403b800607ec18894491545004e00180128063000c05c82ab01326302011c00307990056bcb89b912fe24bc35e84df2abe47343a5917a801b000c00083c701060012005c3d1066a098c42888eb05b647cc1b2836901ba09044774003816a002c01d800d000200540018abb004620cc55a8ab100622aa42ee8aad03ba2aaa018c5e100470034000800315762abc4198ab50dc22aac3b985130081003600080150eea00fc9988aa700062aec5588aab00862aa40068ab509fa0c4c559878500462ab43ca8030808700543ba803f26622aac553800315762ac43f084690bb22ab44048ab50d9613f437b86b900ee592406281f3233900fe00a803f0b7e4d9a01fc03f15522abc3ba932300860c4c05440439556144c3b9800315762ad43708041a88a2a5201fcaaf007e4b4c555403f80062aec91489c9262e2ab401f8ab30626083455a403f8f2a000c55d8785248e2ad427e803180964bf2001c003007e00c4414800115462abc19885eb03d62aa454382630082010c4af8963125e25dc933838d079e49c42f48ab305a22ab2021c5eb15524e64c1b4041875a63ac112403f801600ec00085df2ab2003409b8ab48063002c01d4003801600041ef8ab70f224b7441481ad0005002e00a8001001600c40d78ab50bc617ac5578aa922da0802018c00b0bd2000401f8031155900fe2f58aa8806300543cf8f670ae600c43c0800b0002178c08c8aae8063002c000803107be5ee45594031813e0804000805c801700c401f8001002a2ac4557800b155500fe2ee803f00022aec0008015155a1e7c55583270082178455440418a2215cc3ed80012fe201044e2403f800200fa020c79f0702569454a8d89281100ae4e2893d255a2aaa005c77d0eda558cbde800b067e00ac34d8424807f0054558403d878a08940024039acee4332010c00d1569005601088370146175c41a97cf0dc2002440786010b020eb43bc86d1106a00e400a803b80022ada00ac9c5016a24f446d97272be2005201ccb950bae20d4be78837180a00e45fe8c070da21de454a9785138a2fec0938532807300e40008a948073172401c85d7106a5f3c3ed88370c021b443bc93c50b020eb4100803b07ae063c01a80b500021dcc55a8ab7155e144cb568ab30f361bfc8b9866528fd00ee00497cf006a02d40008773156a2adca4692010cca271431d88db03fe005201cc5d7106a00e401d85d5074900ee2eb883500125f3c2f781950a121724be08a8e807320d42eb829c806f1e2c08c401b803620f201ac0012b4900b638091f880571db43be87db0a26563c12f874b0e9a03ea014c5150f1e4d84ac6401980322a52013c20b157500960d08aba80471444996840d0ad624b2010c0a526cd007e7888f05059a399a006c00d154d006655d819d150d000e9178002802326dc49e89bb0f0215cc09c81a880070c940088002802f1f7c04d40158eda5742009c0a52d21003e2eb81ae80171f74c1940079e6e3102002c005000e010c8054007800a035c6d581c31d56037c06c80dd21ea390c84f860d000e002ca6c802280173104538829f2995001e38f97e1090a2b22002c015218a002c00390f9002615ac00c930d001e3aac2f780251ef600147968105304e000c0dc81c5077a3ee40d390e6802b001400380132e3a002c87c856b003243d421c930d004a3dec7968105006a0dac02080bf00a9004e0128f7b000a3cb40828151003e001c87c80251ef6004c29e90ef0a72006487a8439000a3cb40a88035008a36ac43e924d002e43140fe8237048209148259079213e43fc0f8865501420054317913305ba1ae200bc0251ef601140028f2d006a054400390f9003243d421c887d249a004c29e90ef0a72002c98685ef304e000c1218235002d004e00390f9004a3dec0028f2d020a004c04e8876802700947bd800500263cb200fc0010255006600585ef004a3dec0028f2d020a054401480192016043c0164019801617bc0108029003243bc220800721f200947bd80051e5a04140a880451b5603f401385050d9a11cc00f85390ae24e0420f9131098e43ac1f286f304764dac1fc86b90112240c0b98881218a))) (q (q (ReplayFast.packedGroup 5 0x3c01a8a890036004c019801507b6001a009c0270336063c0129405138a239c00b80130422604c54a40178dde1e9c55b4013804e00940c7801b156e199454a9405138a252447381131566008c32f804f080e2ab49b48aaa801f17bc0074009801217ac3f3800900262a1ca88803507020114028803f21b1004e00484a907160b1401a8381008a0094ba281cf038a07540eb8fad1ff63dc474f810901b6024c532946c80132ac454480350702002400d80450062178c03383df0bd2004c0e6802d031e005c02683ad0019005e238803f07de00bc74e90c928ba08bc16a906a80272ac45448037001900260098aa9006a2adcbe7800900565fc2009c005003d00460119542801b010455b8aaf155a00a400887ee800f003401a83810026001c13c8017039a007200bc001004a4322009c0450042182c0094007870200d40008abb000e018c006826f0fce00ec00b806500720074c3781c12c8100e69ba818f004a42242f298d12909005e3328381006a0ac431a849f0072014c02d8178800f0034010826f0fce017c02480070086094c00b804d2af601841139641000263d200bc00d04de017c02487e70042001c021838104a658740318053039e0ea402b8339227a046ca588069017602d40c7807d0262005a016c015005901a65e380a2800b1c1c002401f803e028a033c1ed01450196bad80a280071c1c001406380f2028a00ec01d014501860be80a280bf5d54051405d94fe028a02dc68f0145016623580a280af042c0514055826e028a029caeb0145013eb3980a2809354f40514047ab16028a021cd5b0145006e383801a80771ca405140338df2028a018c6f50145008e37980a280431b3c05140158632028a009c735014500160108043002600140e6802c800b005401180430026001400a803b00360a9c45c401384ea1c041ee9429008e1b6c0cf40058086175c3f380330076006c3dc83dd002a00c40248005271617a408e801307da127a024d7110046005600a80490e02063a026d57b27620ce40e040498042010cb8086d3033d010e00a818e8043000401040158146175c2f585e3035e000405a8041155e1dc400a8aa880633634018402d87ba00b201ec183008100ee002922e806f0eb401d401f800a0f7c95c4017af76007c1a28e9d20d60b34845400d814a0112005caad00820604020800d15761e1c0058a87154623f44e1884d002e1cfc9e6401780162a1c551800d15761e1c47e89c51556144400b400b801a010429c800b0305005e00b8a94801700340248ab1007a013401b800b156d00f600680490fca010c027803d00a31c0c2349790809301242e5804f956a) (ReplayFast.packedGroup 3 0x4ccc553801100310026003800b04de00143f3800300122aa402c804708aa2a1c3779589155d00260028d69155d001e00385dd155d001e0028015000a1e2454a4005800a2aec2f4800a800b2aec2eb8ab10bc62a240028009000e012c006400980060152002c5e91575000e001800b000a2aec001800b00120f3c1ed8a87153250d44e1884d008212d454440098082000c0058005155a2aec3708787151200244078193138600dc1044009800600240054003802617a40014015a7362aaa009c0410bb62aec35e820d001f270c426951f1555000e2f380028013001401e40078002002401a8381000e029486c40078012)) (q (ReplayFast.packedGroup 1 0x1c55680050f0e000c00a8aae80071784001800515062aa4362800f262d000e0028787000e002c40680030012178402e80251512204c3b889c3109a) (ReplayFast.packedGroup 0 0x10082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41619 : (runProg 6 (evenMask 217) (s41619,get4 s41619 0) p41619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h111 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s41619 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3204,Z7446,(R u1 Z4 1)⟩,⟨Z885,(R Z4303 u90 90),Z885,Z885⟩,⟨(R u114 Z1744 114),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u111 Z2483 111),Z6780,(R u111 Z2483 111),(R u111 Z2483 111)⟩⟩,⟨⟨(R u68 Z170 68),Z3420,(R Z7619 u46 46),(R u68 Z170 68)⟩,⟨Z1079,Z4726,Z1079,Z1079⟩,⟨(R Z1950 u46 46),Z5565,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u114 Z2703 114),(R Z6945 u64 64),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z384,Z3611,(R Z7783 u46 46),Z384⟩,⟨Z1182,(R (R Z5116 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2076,(R Z5708 u106 106),Z2076,Z2076⟩,⟨(R u117 Z2847 117),Z7096,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z608,Z3801,Z608,Z608⟩,⟨(R (R (R Z1442 u90 90) u91 91) u96 96),Z5290,(R (R (R Z1442 u90 90) u91 91) u96 96),(R (R (R Z1442 u90 90) u91 91) u96 96)⟩,⟨Z2266,(R Z6492 u64 64),Z2266,Z2266⟩,⟨(R u57 Z3002 57),(R Z7264 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u111 Z3247 111),Z7474,(R u65 Z25 65)⟩,⟨Z942,Z4373,Z942,Z942⟩,⟨Z1814,(R (R Z5469 u91 91) u106 106),Z1814,Z1814⟩,⟨Z2499,Z6809,Z2499,Z2499⟩⟩,⟨⟨(R u65 Z218 65),Z3471,(R Z7656 u46 46),(R u65 Z218 65)⟩,⟨Z1107,(R (R Z4812 u78 78) u91 91),Z1107,Z1107⟩,⟨Z1973,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2732 53),Z6992,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z440,Z3672,(R Z7836 u64 64),Z440⟩,⟨Z1224,Z5176,Z1224,Z1224⟩,⟨(R Z2131 u106 106),(R Z5767 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2896,Z7128,Z2896,Z2896⟩⟩,⟨⟨Z660,Z3858,Z660,Z660⟩,⟨Z1481,(R Z5336 u90 90),Z1481,Z1481⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6556 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3062,Z7333,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3314 u96 96),(R Z7521 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4438 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z5507 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6846,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R Z280 u78 78),Z3531,(R Z7693 u46 46),(R Z280 u78 78)⟩,⟨Z1127,(R Z4848 u78 78),Z1127,Z1127⟩,⟨(R u111 Z2011 111),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2757 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z517,Z3713,Z517,Z517⟩,⟨Z1296,(R (R Z5236 u32 32) u96 96),Z1296,Z1296⟩,⟨(R Z2210 u47 47),Z5816,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2917 57),(R Z7166 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z739 79),Z3881,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1520,(R Z5360 u90 90),Z1520,Z1520⟩,⟨(R (R Z2397 u78 78) u106 106),Z6716,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3093,(R Z7387 u64 64),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3372,(R Z7577 u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1036 53),(R (R Z4463 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1903 117),Z5531,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2663 u113 113),Z6889,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u4 Z345 4),Z3570,Z7736,(R u4 Z345 4)⟩,⟨Z1158,(R (R (R Z5075 u32 32) u90 90) u96 96),Z1158,Z1158⟩,⟨Z2040,(R (R Z5635 u32 32) u96 96),Z2040,Z2040⟩,⟨(R u53 Z2808 53),Z7068,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3739,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1353,Z5259,Z1353,Z1353⟩,⟨(R u111 Z2233 111),Z6145,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2941 121),(R Z7223 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4002 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u79 Z1599 79),(R Z5399 u90 90),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6741,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7422 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3208,Z7451,(R u1 Z11 1)⟩,⟨(R u114 Z894 114),(R Z4322 u91 91),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1770,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1770,Z1770⟩,⟨(R u111 Z2487 111),Z6784,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3427,Z7634,(R u68 Z174 68)⟩,⟨Z1090,(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),Z1090,Z1090⟩,⟨Z1957,Z5583,Z1957,Z1957⟩,⟨Z2709,Z6965,Z2709,Z2709⟩⟩,⟨⟨(R u1 Z398 1),Z3633,(R Z7790 u64 64),(R u1 Z398 1)⟩,⟨Z1195,(R (R Z5120 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2080,Z5721,Z2080,Z2080⟩,⟨Z2871,Z7107,Z2871,Z2871⟩⟩,⟨⟨(R Z621 u15 15),Z3823,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1446 u90 90) u96 96),Z5297,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2275,Z6513,Z2275,Z2275⟩,⟨(R u57 Z3012 57),(R (R Z7289 u46 46) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3291,(R Z7484 u46 46),(R u65 Z30 65)⟩,⟨Z966,(R (R Z4425 u32 32) u96 96),Z966,Z966⟩,⟨Z1818,(R Z5478 u91 91),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6822,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z242,Z3489,Z7667,Z242⟩,⟨Z1114,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨Z1977,(R (R Z5603 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2739 117),Z6999,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z461,Z3680,(R Z7844 u46 46),Z461⟩,⟨(R Z1233 u96 96),(R (R (R Z5209 u32 32) u91 91) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2152,(R Z5782 u106 106),Z2152,Z2152⟩,⟨Z2902,(R Z7133 u46 46),Z2902,Z2902⟩⟩,⟨⟨Z669,Z3863,Z669,Z669⟩,⟨Z1498,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106),Z1498,Z1498⟩,⟨(R u111 Z2323 111),(R Z6567 u64 64),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R Z3075 u64 64),Z7343,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3319,(R Z7527 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4442 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2635,Z6857,Z2635,Z2635⟩⟩,⟨⟨(R Z303 u15 15),Z3540,(R Z7701 u46 46),(R Z303 u15 15)⟩,⟨Z1132,(R (R Z4859 u78 78) u106 106),Z1132,Z1132⟩,⟨(R u111 Z2018 111),(R (R Z5621 u32 32) u96 96),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z7043,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u79 Z526 79),Z3719,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1303,(R (R Z5240 u32 32) u96 96),Z1303,Z1303⟩,⟨(R u111 Z2216 111),Z5836,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2922 57),(R Z7184 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z3885,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5372 u90 90),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2428 111),Z6722,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3097,(R (R Z7394 u46 46) u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3380,Z7582,(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R Z4468 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1911 117),Z5538,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2673,(R Z6900 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u4 Z352 4),Z3577,Z7746,(R u4 Z352 4)⟩,⟨Z1165,(R Z5084 u90 90),Z1165,Z1165⟩,⟨Z2052,(R (R Z5645 u32 32) u96 96),Z2052,Z2052⟩,⟨(R u53 Z2818 53),Z7073,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3759,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,Z5264,Z1367,Z1367⟩,⟨Z2242,Z6329,Z2242,Z2242⟩,⟨(R u57 Z2947 57),(R Z7237 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4201 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1689 65),(R Z5416 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6746,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3158,Z7426,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3233 u64 64),Z7461,(R u1 Z15 1)⟩,⟨Z917,(R Z4344 u91 91),Z917,Z917⟩,⟨Z1788,(R Z5453 u91 91),Z1788,Z1788⟩,⟨Z2491,Z6791,Z2491,Z2491⟩⟩,⟨⟨(R u1 Z182 1),Z3443,Z7643,(R u1 Z182 1)⟩,⟨Z1098,(R (R Z4797 u78 78) u90 90),Z1098,Z1098⟩,⟨Z1964,(R (R Z5589 u32 32) u96 96),Z1964,Z1964⟩,⟨(R u53 Z2722 53),Z6976,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3641,Z7806,(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),(R (R Z5125 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 Z2086 57),Z5733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2882,(R Z7114 u46 46),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z640 79),Z3830,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1471,Z5311,Z1471,Z1471⟩,⟨(R Z2290 u106 106),(R Z6529 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3026 121),Z7298,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3296,Z7501,(R u65 Z34 65)⟩,⟨Z970,(R (R (R Z4430 u32 32) u96 96) u106 106),Z970,Z970⟩,⟨(R u4 Z1828 4),(R Z5489 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2600 114),(R Z6828 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨Z251,Z3496,(R Z7677 u64 64),Z251⟩,⟨Z1119,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1119,Z1119⟩,⟨(R Z2001 u47 47),(R (R Z5607 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2744 117),(R Z7008 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3691,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u57 Z1242 57),(R Z5219 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),Z5792,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2906,(R Z7141 u46 46),Z2906,Z2906⟩⟩,⟨⟨(R Z678 u46 46),Z3873,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1506,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1506,Z1506⟩,⟨(R u111 Z2336 111),(R Z6657 u46 46),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3085,Z7356,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3339,(R Z7556 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4452 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),(R (R Z5516 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2647,(R Z6870 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z321 79),Z3547,(R Z7722 u64 64),(R u79 Z321 79)⟩,⟨Z1141,(R Z4873 u78 78),Z1141,Z1141⟩,⟨(R u111 Z2023 111),(R (R Z5625 u32 32) u96 96),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7053,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3727,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1312,(R (R Z5245 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u111 Z2222 111),Z5852,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2929 57),Z7192,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z3985 u78 78) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1564,(R Z5383 u90 90),Z1564,Z1564⟩,⟨(R u111 Z2433 111),Z6732,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3101,Z7400,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3386,Z7588,(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),(R Z4578 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1919,(R Z5544 u106 106),Z1919,Z1919⟩,⟨Z2691,Z6911,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z366 68),Z3585,Z7754,(R u68 Z366 68)⟩,⟨Z1174,(R (R Z5102 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2059,(R (R Z5649 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u53 Z2822 53),Z7080,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3763,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1403,(R Z5269 u106 106),Z1403,Z1403⟩,⟨Z2247,Z6409,Z2247,Z2247⟩,⟨(R u57 Z2953 57),(R Z7247 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4254 u90 90) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5424 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6764,Z2472,Z2472⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7430 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u111 Z3243 111),Z7468,(R u65 Z21 65)⟩,⟨Z935,(R Z4366 u91 91),Z935,Z935⟩,⟨Z1803,(R Z5459 u91 91),Z1803,Z1803⟩,⟨Z2495,Z6800,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z207 65),Z3455,Z7647,(R u65 Z207 65)⟩,⟨Z1102,(R (R Z4804 u78 78) u91 91),Z1102,Z1102⟩,⟨Z1969,(R (R Z5594 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u53 Z2727 53),Z6983,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3647,(R Z7823 u46 46),(R u65 Z428 65)⟩,⟨Z1212,Z5158,Z1212,Z1212⟩,⟨(R u121 Z2123 121),(R Z5753 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,Z7122,Z2892,Z2892⟩⟩,⟨⟨Z654,Z3839,Z654,Z654⟩,⟨Z1475,(R (R Z5319 u90 90) u91 91),Z1475,Z1475⟩,⟨(R Z2294 u106 106),Z6544,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3037 121),(R Z7306 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3307,(R Z7511 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4434 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),(R Z5500 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6839,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3503,(R Z7687 u64 64),(R Z275 u78 78)⟩,⟨Z1123,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨Z2007,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2007,Z2007⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7023 u46 46),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨Z503,Z3707,Z503,Z503⟩,⟨(R u121 Z1280 121),Z5228,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z5798,Z2189,Z2189⟩,⟨Z2910,(R Z7157 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z3877,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1510,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1510,Z1510⟩,⟨Z2382,(R Z6687 u64 64),Z2382,Z2382⟩,⟨Z3089,(R Z7361 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3353,Z7567,(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R (R Z4458 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),(R (R Z5520 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2659,(R Z6879 u46 46),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z335 4),Z3564,(R (R Z7729 u46 46) u64 64),(R u4 Z335 4)⟩,⟨Z1154,(R Z4885 u78 78),Z1154,Z1154⟩,⟨Z2033,(R (R Z5630 u32 32) u96 96),Z2033,Z2033⟩,⟨(R u117 Z2788 117),Z7059,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3733,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1346,Z5250,Z1346,Z1346⟩,⟨(R u111 Z2226 111),Z6077,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2934 121),(R Z7201 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z752 79),(R Z3993 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5390 u90 90),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u111 Z2438 111),Z6737,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7411,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3413,(R Z7596 u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),Z4611,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1946 u46 46),Z5555,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u114 Z2696 114),Z6934,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u68 Z373 68),Z3593,(R Z7762 u64 64),(R u68 Z373 68)⟩,⟨Z1178,Z5111,Z1178,Z1178⟩,⟨Z2066,Z5662,Z2066,Z2066⟩,⟨(R u117 Z2836 117),Z7087,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z595,Z3793,Z595,Z595⟩,⟨Z1418,Z5282,Z1418,Z1418⟩,⟨Z2254,Z6455,Z2254,Z2254⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7253 u46 46),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6770,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3198,(R Z7440 u46 46),Z3198,Z3198⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3205,Z7447,(R u1 Z5 1)⟩,⟨(R Z887 u50 50),(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 Z1750 114),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u111 Z2484 111),Z6781,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u68 Z171 68),Z3422,(R Z7623 u46 46),(R u68 Z171 68)⟩,⟨Z1082,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1082,Z1082⟩,⟨Z1952,Z5568,Z1952,Z1952⟩,⟨(R u114 Z2704 114),(R Z6955 u46 46),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z387,Z3613,Z7785,Z387⟩,⟨Z1183,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1183,Z1183⟩,⟨Z2077,(R Z5713 u106 106),Z2077,Z2077⟩,⟨(R u117 Z2848 117),Z7098,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),Z5291,(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2267,Z6493,Z2267,Z2267⟩,⟨(R u57 Z3003 57),(R Z7279 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u111 Z3256 111),(R Z7475 u46 46),(R u65 Z26 65)⟩,⟨Z950,Z4405,Z950,Z950⟩,⟨Z1815,(R Z5473 u91 91),Z1815,Z1815⟩,⟨Z2500,(R Z6814 u46 46),Z2500,Z2500⟩⟩,⟨⟨(R u65 Z219 65),Z3472,(R Z7659 u64 64),(R u65 Z219 65)⟩,⟨Z1108,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨Z1974,(R (R Z5599 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u53 Z2735 53),Z6995,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z446,Z3674,(R Z7838 u46 46),Z446⟩,⟨(R Z1229 u96 96),(R (R (R Z5195 u32 32) u90 90) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2140,(R Z5770 u106 106),Z2140,Z2140⟩,⟨Z2899,Z7130,Z2899,Z2899⟩⟩,⟨⟨Z663,Z3859,Z663,Z663⟩,⟨Z1495,(R Z5339 u90 90),Z1495,Z1495⟩,⟨(R Z2320 u46 46),Z6561,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3072,Z7338,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3315 u96 96),Z7522,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4439 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),(R Z5508 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2613,(R Z6847 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z281,Z3533,Z7695,Z281⟩,⟨Z1128,(R Z4850 u78 78),Z1128,Z1128⟩,⟨(R u111 Z2012 111),(R (R Z5617 u32 32) u96 96),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2761 53),(R Z7036 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3715,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1299,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1299,Z1299⟩,⟨(R Z2212 u47 47),Z5819,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2918 57),(R Z7168 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z3882,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1535,(R Z5364 u90 90),Z1535,Z1535⟩,⟨(R Z2398 u78 78),Z6718,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3094,(R Z7388 u46 46),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3373,Z7578,(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z4464 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1905 117),(R Z5532 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2665 u113 113),Z6891,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u4 Z346 4),Z3572,(R Z7737 u46 46),(R u4 Z346 4)⟩,⟨Z1160,(R (R Z5078 u90 90) u106 106),Z1160,Z1160⟩,⟨Z2042,(R (R Z5636 u32 32) u96 96),Z2042,Z2042⟩,⟨(R u53 Z2809 53),Z7070,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3741,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,Z5260,Z1358,Z1358⟩,⟨(R u111 Z2234 111),Z6193,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2944 121),(R Z7226 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4137 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5401 u90 90),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6742,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7423,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3209,(R Z7452 u64 64),(R u1 Z12 1)⟩,⟨(R u114 Z897 114),(R Z4326 u91 91),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1777,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1777,Z1777⟩,⟨(R u111 Z2488 111),Z6786,(R u111 Z2488 111),(R u111 Z2488 111)⟩⟩,⟨⟨Z175,Z3428,(R Z7639 u46 46),Z175⟩,⟨Z1094,(R (R (R Z4789 u78 78) u90 90) u106 106),Z1094,Z1094⟩,⟨Z1959,Z5585,Z1959,Z1959⟩,⟨Z2710,(R Z6967 u46 46),Z2710,Z2710⟩⟩,⟨⟨(R u1 Z405 1),Z3635,(R (R Z7793 u46 46) u64 64),(R u1 Z405 1)⟩,⟨(R Z1203 u32 32),(R (R Z5122 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2081,Z5722,Z2081,Z2081⟩,⟨Z2878,Z7108,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z637 79),Z3826,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1447,Z5303,Z1447,Z1447⟩,⟨Z2276,Z6515,Z2276,Z2276⟩,⟨(R u57 Z3013 57),(R Z7292 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3292,(R (R Z7485 u46 46) u64 64),(R u65 Z31 65)⟩,⟨(R Z967 u91 91),(R (R Z4426 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1822 4),(R Z5479 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6823,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z248,Z3491,(R Z7672 u64 64),Z248⟩,⟨Z1116,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1116,Z1116⟩,⟨Z1984,(R (R Z5604 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2740 117),(R Z7000 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z462,Z3682,(R (R Z7845 u46 46) u64 64),Z462⟩,⟨(R Z1234 u96 96),(R Z5214 u91 91),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2156,(R Z5785 u106 106),Z2156,Z2156⟩,⟨Z2903,Z7135,Z2903,Z2903⟩⟩,⟨⟨(R Z675 u46 46),Z3864,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1499,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1499,Z1499⟩,⟨(R u111 Z2325 111),(R Z6568 u64 64),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3076,(R Z7349 u46 46),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3323,(R Z7530 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4444 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2639,Z6861,Z2639,Z2639⟩⟩,⟨⟨Z304,Z3543,(R Z7704 u64 64),Z304⟩,⟨Z1134,(R (R Z4867 u78 78) u106 106),Z1134,Z1134⟩,⟨(R u111 Z2020 111),(R (R Z5622 u32 32) u96 96),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2781 117),Z7048,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3722,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1305,(R (R Z5242 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2219,Z5837,Z2219,Z2219⟩,⟨(R u57 Z2926 57),(R Z7187 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z745 79),Z3886,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1551 u78 78) u90 90),(R (R Z5373 u90 90) u106 106),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u111 Z2429 111),Z6725,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3098,(R Z7397 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3382,(R Z7584 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),Z4488,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),Z5539,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2684,Z6902,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z353 4),Z3579,(R Z7747 u64 64),(R u4 Z353 4)⟩,⟨Z1166,(R Z5087 u90 90),Z1166,Z1166⟩,⟨Z2053,(R (R Z5646 u32 32) u96 96),Z2053,Z2053⟩,⟨(R u53 Z2819 53),Z7076,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3760,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z5265,Z1394,Z1394⟩,⟨Z2243,(R Z6333 u46 46),Z2243,Z2243⟩,⟨(R u57 Z2949 57),Z7238,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4202 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1692 65),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6747 u64 64),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7427,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3234 u47 47) u64 64),Z7462,(R u1 Z17 1)⟩,⟨Z922,(R Z4350 u91 91),Z922,Z922⟩,⟨Z1789,(R Z5455 u91 91),Z1789,Z1789⟩,⟨Z2492,(R Z6792 u64 64),Z2492,Z2492⟩⟩,⟨⟨(R u1 Z186 1),Z3445,Z7644,(R u1 Z186 1)⟩,⟨Z1099,(R (R Z4798 u78 78) u90 90),Z1099,Z1099⟩,⟨Z1965,(R (R Z5590 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u53 Z2724 53),(R Z6978 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3642,(R (R Z7814 u46 46) u64 64),(R u65 Z422 65)⟩,⟨(R Z1208 u32 32),(R (R Z5126 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2089 57),Z5734,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2883 u64 64),(R Z7117 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),Z3833,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1472,Z5312,Z1472,Z1472⟩,⟨(R Z2291 u106 106),Z6533,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3027 121),Z7301,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3301,Z7502,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z5490 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u114 Z2601 114),Z6829,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨Z254,Z3498,(R Z7678 u46 46),Z254⟩,⟨Z1120,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨(R Z2003 u47 47),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2745 117),(R Z7015 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z3692,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R u57 Z1245 57),(R Z5220 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2160,Z5794,Z2160,Z2160⟩,⟨Z2907,(R Z7144 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u79 Z732 79),Z3874,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1507,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1507,Z1507⟩,⟨Z2346,(R Z6660 u46 46),Z2346,Z2346⟩,⟨Z3086,Z7357,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3341,(R Z7557 u46 46),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R (R Z4453 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,(R (R Z5517 u32 32) u96 96),Z1865,Z1865⟩,⟨Z2648,(R Z6873 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u79 Z327 79),Z3548,(R Z7723 u46 46),(R u79 Z327 79)⟩,⟨Z1143,(R Z4874 u78 78),Z1143,Z1143⟩,⟨Z2026,(R (R Z5627 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7056,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3729,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1313,(R (R Z5246 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2223,Z5914,Z2223,Z2223⟩,⟨(R u121 Z2930 121),Z7195,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z3986 u78 78) u90 90),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1566,(R Z5387 u90 90),Z1566,Z1566⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6733,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3102,Z7401,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3388,Z7591,(R u68 Z163 68)⟩,⟨(R u117 Z1062 117),(R Z4579 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R Z5550 u106 106),Z1924,Z1924⟩,⟨(R Z2692 u50 50),(R Z6916 u64 64),(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u68 Z367 68),Z3586,(R Z7755 u46 46),(R u68 Z367 68)⟩,⟨Z1175,(R Z5105 u106 106),Z1175,Z1175⟩,⟨Z2060,(R (R Z5650 u32 32) u96 96),Z2060,Z2060⟩,⟨(R u117 Z2833 117),(R Z7081 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3786,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1404,(R Z5276 u106 106),Z1404,Z1404⟩,⟨Z2248,Z6412,Z2248,Z2248⟩,⟨(R u57 Z2956 57),Z7248,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4257 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1706 u113 113),(R Z5427 u91 91),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6767,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3183 u46 46),(R Z7433 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3244,Z7469,(R u65 Z22 65)⟩,⟨Z938,(R (R Z4369 u32 32) u96 96),Z938,Z938⟩,⟨Z1805,(R Z5461 u91 91),Z1805,Z1805⟩,⟨Z2496,(R Z6802 u46 46),Z2496,Z2496⟩⟩,⟨⟨(R u65 Z208 65),Z3458,(R Z7648 u46 46),(R u65 Z208 65)⟩,⟨Z1103,(R (R Z4805 u78 78) u91 91),Z1103,Z1103⟩,⟨Z1970,(R (R Z5595 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u53 Z2728 53),Z6986,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3649,(R (R Z7829 u46 46) u64 64),(R u65 Z430 65)⟩,⟨Z1215,Z5163,Z1215,Z1215⟩,⟨(R u121 Z2125 121),(R Z5754 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2893,Z7123,Z2893,Z2893⟩⟩,⟨⟨Z655,Z3840,Z655,Z655⟩,⟨Z1476,(R (R Z5320 u90 90) u91 91),Z1476,Z1476⟩,⟨Z2295,Z6545,Z2295,Z2295⟩,⟨(R u121 Z3039 121),Z7310,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3311,Z7516,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4435 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),(R Z5501 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z6842,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R Z276 u78 78),Z3505,Z7688,(R Z276 u78 78)⟩,⟨Z1124,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨(R u111 Z2008 111),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2753,(R Z7026 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z509,Z3708,Z509,Z509⟩,⟨(R (R Z1282 u90 90) u91 91),Z5232,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2193,Z5800,Z2193,Z2193⟩,⟨Z2911,(R Z7159 u46 46),Z2911,Z2911⟩⟩,⟨⟨(R u79 Z736 79),Z3878,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1517,(R Z5352 u90 90),Z1517,Z1517⟩,⟨Z2388,(R (R Z6697 u46 46) u64 64),Z2388,Z2388⟩,⟨Z3090,(R Z7366 u46 46),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3355,Z7568,(R u4 Z149 4)⟩,⟨Z1023,(R (R Z4459 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z5521,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2660 u113 113),(R (R Z6880 u46 46) u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u4 Z339 4),Z3566,Z7733,(R u4 Z339 4)⟩,⟨Z1155,(R Z4897 u78 78),Z1155,Z1155⟩,⟨Z2035,(R (R Z5631 u32 32) u96 96),Z2035,Z2035⟩,⟨(R u117 Z2789 117),Z7062,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3735,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1347,Z5251,Z1347,Z1347⟩,⟨(R u111 Z2228 111),(R Z6100 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2935 121),Z7217,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z758,(R (R (R Z3997 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨(R u79 Z1593 79),(R Z5393 u90 90),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 Z2439 111),Z6738,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7412,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3415,Z7599,(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),Z4656,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1947,Z5556,Z1947,Z1947⟩,⟨Z2697,Z6936,Z2697,Z2697⟩⟩,⟨⟨(R u68 Z377 68),Z3594,(R Z7764 u46 46),(R u68 Z377 68)⟩,⟨Z1179,Z5112,Z1179,Z1179⟩,⟨Z2068,(R Z5671 u106 106),Z2068,Z2068⟩,⟨(R u117 Z2843 117),Z7089,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z599,Z3795,Z599,Z599⟩,⟨(R Z1419 u32 32),Z5284,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2256,Z6456,Z2256,Z2256⟩,⟨Z2999,(R Z7256 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4264 u32 32) u90 90) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u50 50),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6773,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3199,(R Z7443 u64 64),Z3199,Z3199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3206,Z7448,(R u1 Z7 1)⟩,⟨(R Z888 u50 50),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R Z1760 u106 106),(R (R (R Z5439 u32 32) u91 91) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u111 Z2485 111),Z6782,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3424,(R (R Z7629 u46 46) u64 64),(R u68 Z172 68)⟩,⟨Z1087,(R Z4764 u78 78),Z1087,Z1087⟩,⟨Z1954,Z5570,Z1954,Z1954⟩,⟨(R u114 Z2706 114),(R Z6958 u64 64),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u1 Z389 1),Z3620,(R Z7786 u64 64),(R u1 Z389 1)⟩,⟨Z1186,(R (R Z5118 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2078,(R Z5716 u106 106),Z2078,Z2078⟩,⟨Z2857,(R Z7103 u46 46),Z2857,Z2857⟩⟩,⟨⟨Z619,Z3806,Z619,Z619⟩,⟨(R (R Z1444 u90 90) u91 91),Z5294,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2268,Z6497,Z2268,Z2268⟩,⟨(R u57 Z3010 57),(R Z7282 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u111 Z3257 111),(R Z7478 u64 64),(R u65 Z28 65)⟩,⟨Z956,(R (R Z4421 u32 32) u96 96),Z956,Z956⟩,⟨Z1816,(R Z5474 u91 91),Z1816,Z1816⟩,⟨Z2506,Z6819,Z2506,Z2506⟩⟩,⟨⟨Z225,Z3475,Z7662,Z225⟩,⟨Z1110,(R Z4825 u78 78),Z1110,Z1110⟩,⟨Z1975,(R (R Z5600 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u53 Z2736 53),Z6996,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z453,Z3675,(R (R Z7839 u46 46) u64 64),Z453⟩,⟨(R Z1230 u96 96),(R (R Z5198 u90 90) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2145,(R Z5772 u106 106),Z2145,Z2145⟩,⟨Z2900,Z7131,Z2900,Z2900⟩⟩,⟨⟨Z664,Z3860,Z664,Z664⟩,⟨Z1496,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1496,Z1496⟩,⟨(R Z2321 u47 47),Z6564,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3073 u64 64),(R Z7339 u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3316 u96 96),Z7525,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4440 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),(R (R Z5509 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2623,(R Z6852 u46 46),Z2623,Z2623⟩⟩,⟨⟨Z291,Z3534,(R Z7696 u64 64),Z291⟩,⟨Z1129,(R Z4852 u78 78),Z1129,Z1129⟩,⟨Z2013,(R (R Z5618 u32 32) u96 96),Z2013,Z2013⟩,⟨(R u53 Z2762 53),Z7038,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z520 79),Z3716,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1300,(R (R Z5238 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2213,Z5821,Z2213,Z2213⟩,⟨(R u57 Z2920 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z3883,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5366 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6719,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3095,(R Z7391 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3375,Z7579,(R u4 Z155 4)⟩,⟨(R u53 Z1039 53),(R (R Z4465 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1907 117),Z5533,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2666,Z6892,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z347 4),Z3574,Z7739,(R u4 Z347 4)⟩,⟨Z1161,(R Z5079 u90 90),Z1161,Z1161⟩,⟨Z2044,(R (R Z5637 u32 32) u96 96),Z2044,Z2044⟩,⟨(R u53 Z2810 53),Z7071,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3756,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,Z5261,Z1363,Z1363⟩,⟨Z2235,Z6253,Z2235,Z2235⟩,⟨(R u121 (R Z2945 u113 113) 121),Z7228,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4138 u32 32) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1659,(R Z5411 u90 90),Z1659,Z1659⟩,⟨(R u111 Z2444 111),Z6743,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7424,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3211,(R Z7457 u46 46),(R u1 Z13 1)⟩,⟨(R u114 Z903 114),(R (R Z4330 u91 91) u106 106),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1782,(R Z5447 u91 91),Z1782,Z1782⟩,⟨(R u111 Z2489 111),Z6787,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3430,Z7641,(R u1 Z176 1)⟩,⟨Z1095,(R (R Z4794 u78 78) u90 90),Z1095,Z1095⟩,⟨Z1961,(R (R Z5587 u32 32) u96 96),Z1961,Z1961⟩,⟨Z2717,(R Z6970 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u65 Z415 65),Z3637,Z7797,(R u65 Z415 65)⟩,⟨Z1205,(R (R Z5123 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2082,Z5724,Z2082,Z2082⟩,⟨(R Z2880 u64 64),Z7109,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z638 79),Z3827,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1469,Z5305,Z1469,Z1469⟩,⟨Z2278,(R Z6517 u46 46),Z2278,Z2278⟩,⟨(R u57 Z3014 57),Z7295,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3293,(R Z7488 u64 64),(R u65 Z32 65)⟩,⟨(R Z968 u91 91),(R (R Z4428 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5480 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u114 Z2598 114),Z6824,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z249,Z3493,(R Z7674 u46 46),Z249⟩,⟨Z1117,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨(R Z1998 u47 47),(R (R Z5605 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2741 117),Z7003,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z464,Z3683,(R (R Z7851 u46 46) u64 64),Z464⟩,⟨Z1235,(R Z5215 u91 91),Z1235,Z1235⟩,⟨(R Z2157 u46 46),(R Z5787 u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2904,(R Z7136 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z676 u46 46),Z3866,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1500,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1500,Z1500⟩,⟨Z2328,Z6581,Z2328,Z2328⟩,⟨Z3083,(R Z7352 u64 64),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3331,(R Z7535 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4449 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2645,(R Z6865 u46 46),Z2645,Z2645⟩⟩,⟨⟨(R Z306 u15 15),Z3545,(R Z7708 u46 46),(R Z306 u15 15)⟩,⟨Z1135,(R Z4868 u78 78),Z1135,Z1135⟩,⟨(R u111 Z2021 111),(R (R Z5623 u32 32) u96 96),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u117 Z2782 117),(R Z7049 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3725,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1310,(R (R Z5243 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u111 Z2220 111),Z5848,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2927 57),Z7190,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R Z3922 u32 32) u96 96),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R Z5378 u90 90) u106 106),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u111 Z2430 111),(R Z6727 u46 46),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3099,Z7398,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3384,Z7586,(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),Z4528,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z5541,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2689 u50 50),Z6904,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u68 Z361 68),Z3581,(R Z7750 u46 46),(R u68 Z361 68)⟩,⟨Z1167,(R Z5088 u91 91),Z1167,Z1167⟩,⟨Z2056,(R (R Z5647 u32 32) u96 96),Z2056,Z2056⟩,⟨(R u53 Z2820 53),Z7077,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3761,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1396,Z5267,Z1396,Z1396⟩,⟨Z2245,(R Z6345 u64 64),Z2245,Z2245⟩,⟨(R u57 Z2950 57),Z7242,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z811,Z4228,Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5420 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2448 111),(R Z6760 u46 46),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3180 u64 64),Z7428,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3235 u47 47) u64 64),(R Z7464 u46 46),(R u1 Z18 1)⟩,⟨Z926,(R Z4354 u91 91),Z926,Z926⟩,⟨Z1790,(R Z5456 u91 91),Z1790,Z1790⟩,⟨Z2493,Z6796,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z202 65),Z3451,Z7645,(R u65 Z202 65)⟩,⟨Z1100,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z1100,Z1100⟩,⟨Z1966,(R (R Z5591 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u53 Z2725 53),(R Z6981 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3644,Z7821,(R u65 Z424 65)⟩,⟨Z1209,Z5131,Z1209,Z1209⟩,⟨(R u57 Z2095 57),Z5751,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2890,Z7118,Z2890,Z2890⟩⟩,⟨⟨(R Z650 u78 78),Z3835,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1473,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),Z1473,Z1473⟩,⟨(R Z2292 u106 106),Z6537,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3028 121),(R Z7303 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3302,(R Z7508 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z5492 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2602 114),(R Z6835 u46 46),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z264,Z3500,(R Z7681 u64 64),Z264⟩,⟨Z1121,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1121,Z1121⟩,⟨Z2004,(R (R (R Z5609 u32 32) u96 96) u106 106),Z2004,Z2004⟩,⟨(R u117 Z2749 117),(R Z7018 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z3694,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z5222 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u46 46),Z5795,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2908,(R Z7148 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z733 79),Z3875,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1508,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1508,Z1508⟩,⟨Z2376,(R Z6673 u46 46),Z2376,Z2376⟩,⟨Z3087,(R Z7358 u46 46),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3351,(R Z7562 u46 46),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R (R Z4454 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,(R (R Z5518 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2649,(R Z6874 u46 46),Z2649,Z2649⟩⟩,⟨⟨Z330,Z3550,(R Z7726 u64 64),Z330⟩,⟨Z1146,(R Z4880 u78 78),Z1146,Z1146⟩,⟨Z2030,(R (R Z5628 u32 32) u96 96),Z2030,Z2030⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7057,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3730,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1314,Z5247,Z1314,Z1314⟩,⟨Z2224,Z5989,Z2224,Z2224⟩,⟨(R u121 Z2931 121),Z7197,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z3988 u78 78) u90 90),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1568,(R Z5388 u90 90),Z1568,Z1568⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6734,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3103,(R Z7407 u46 46),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3390,Z7592,(R u68 Z164 68)⟩,⟨(R u117 Z1064 117),Z4596,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,Z5551,Z1937,Z1937⟩,⟨(R u114 Z2693 114),(R Z6928 u46 46),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u68 Z371 68),Z3589,(R Z7758 u64 64),(R u68 Z371 68)⟩,⟨Z1176,Z5107,Z1176,Z1176⟩,⟨Z2064,(R (R Z5651 u32 32) u96 96),Z2064,Z2064⟩,⟨(R u117 Z2834 117),Z7083,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3787,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1409,Z5277,Z1409,Z1409⟩,⟨Z2249,Z6425,Z2249,Z2249⟩,⟨(R u121 Z2973 121),Z7251,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5428 u91 91),Z1712,Z1712⟩,⟨(R (R Z2476 u46 46) u47 47),Z6768,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3196,Z7434,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u111 Z3245 111),(R Z7470 u46 46),(R u65 Z23 65)⟩,⟨Z940,(R (R Z4370 u32 32) u96 96),Z940,Z940⟩,⟨Z1808,(R Z5462 u91 91),Z1808,Z1808⟩,⟨Z2497,(R Z6805 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R u65 Z213 65),Z3469,Z7650,(R u65 Z213 65)⟩,⟨Z1104,(R (R Z4808 u78 78) u91 91),Z1104,Z1104⟩,⟨Z1971,(R (R Z5596 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u53 Z2729 53),(R Z6988 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3651,(R Z7832 u64 64),(R u65 Z431 65)⟩,⟨Z1218,Z5165,Z1218,Z1218⟩,⟨(R u121 Z2126 121),(R Z5758 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2894,(R Z7124 u46 46),Z2894,Z2894⟩⟩,⟨⟨Z657,Z3841,Z657,Z657⟩,⟨Z1478,(R (R Z5323 u90 90) u91 91),Z1478,Z1478⟩,⟨(R (R Z2316 u46 46) u47 47),Z6549,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3050 u91 91),(R Z7328 u46 46),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3312 u96 96),(R Z7518 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4436 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),(R Z5504 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6843,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z277,Z3527,Z7691,Z277⟩,⟨Z1125,(R Z4838 u78 78),Z1125,Z1125⟩,⟨Z2009,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2009,Z2009⟩,⟨(R u53 Z2755 53),(R Z7027 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3710,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1290,Z5234,Z1290,Z1290⟩,⟨Z2198,Z5801,Z2198,Z2198⟩,⟨(R u57 Z2914 57),(R Z7162 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z737 79),Z3879,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1518,(R Z5355 u90 90),Z1518,Z1518⟩,⟨(R Z2395 u106 106),(R (R Z6700 u46 46) u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3091,(R Z7369 u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3357,(R Z7574 u46 46),(R u4 Z150 4)⟩,⟨(R u53 Z1027 53),(R (R Z4461 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1888 53),Z5523,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2661 u113 113),(R Z6883 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u4 Z340 4),Z3568,Z7734,(R u4 Z340 4)⟩,⟨Z1156,(R Z4902 u78 78),Z1156,Z1156⟩,⟨Z2036,(R (R Z5633 u32 32) u96 96),Z2036,Z2036⟩,⟨Z2806,(R Z7064 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),Z3737,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1349,Z5257,Z1349,Z1349⟩,⟨Z2230,Z6125,Z2230,Z2230⟩,⟨(R u121 Z2937 121),Z7220,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z771,(R (R (R Z3999 u32 32) u78 78) u96 96),Z771,Z771⟩,⟨Z1594,(R Z5396 u90 90),Z1594,Z1594⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6739,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7413,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3417,(R Z7601 u46 46),(R u68 Z168 68)⟩,⟨Z1070,Z4663,Z1070,Z1070⟩,⟨(R Z1948 u46 46),Z5558,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2698,Z6940,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z378 68),Z3595,(R (R Z7765 u46 46) u64 64),(R u68 Z378 68)⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,⟨Z2070,Z5691,Z2070,Z2070⟩,⟨(R u117 Z2844 117),(R Z7091 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z605,Z3797,Z605,Z605⟩,⟨(R Z1420 u32 32),Z5285,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2259,(R Z6489 u64 64),Z2259,Z2259⟩,⟨(R u57 Z3000 57),Z7259,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z859 u113 113),(R (R Z4274 u90 90) u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1736 u50 50),(R (R (R Z5434 u32 32) u91 91) u96 96),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u111 Z2481 111),(R Z6775 u46 46),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3200,Z7444,Z3200,Z3200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3207,(R Z7449 u46 46),(R u1 Z8 1)⟩,⟨(R Z890 u50 50),(R (R (R Z4320 u32 32) u91 91) u96 96),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1765,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1765,Z1765⟩,⟨(R u111 Z2486 111),Z6783,(R u111 Z2486 111),(R u111 Z2486 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3425,Z7633,(R u68 Z173 68)⟩,⟨Z1088,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨Z1955,Z5571,Z1955,Z1955⟩,⟨(R u114 Z2707 114),Z6961,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u1 Z392 1),Z3632,(R Z7787 u46 46),(R u1 Z392 1)⟩,⟨Z1189,(R (R Z5119 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2079,Z5717,Z2079,Z2079⟩,⟨Z2859,(R Z7106 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R Z620 u15 15),Z3809,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5296,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2274,Z6501,Z2274,Z2274⟩,⟨(R u57 Z3011 57),(R Z7283 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3259,(R Z7479 u46 46),(R u65 Z29 65)⟩,⟨(R Z964 u91 91),(R (R Z4422 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1817,(R Z5476 u91 91),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6821,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z228,Z3488,(R Z7666 u64 64),Z228⟩,⟨Z1113,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨Z1976,(R (R Z5601 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u117 Z2737 117),(R Z6997 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z459,Z3677,(R Z7842 u64 64),Z459⟩,⟨(R Z1232 u96 96),(R Z5207 u90 90),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2151,(R Z5773 u106 106),Z2151,Z2151⟩,⟨Z2901,Z7132,Z2901,Z2901⟩⟩,⟨⟨Z666,Z3861,Z666,Z666⟩,⟨Z1497,(R (R (R Z5341 u32 32) u90 90) u96 96),Z1497,Z1497⟩,⟨(R u111 Z2322 111),(R Z6565 u64 64),(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R Z3074 u64 64),(R Z7342 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3317,Z7526,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4441 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),(R (R Z5510 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2634,(R Z6855 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z302 u15 15),Z3538,Z7699,(R Z302 u15 15)⟩,⟨Z1130,(R Z4855 u78 78),Z1130,Z1130⟩,⟨(R u111 Z2014 111),(R (R Z5620 u32 32) u96 96),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2763 53),Z7042,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z523,Z3718,Z523,Z523⟩,⟨Z1302,(R (R Z5239 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2215 u47 47),Z5834,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2921 57),(R Z7172 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z742 79),Z3884,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5369 u90 90),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6721,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3096,(R Z7393 u46 46),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3376,Z7580,(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R (R Z4466 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),Z5534,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2671,(R Z6897 u46 46),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z351 4),Z3575,(R Z7740 u64 64),(R u4 Z351 4)⟩,⟨Z1164,(R Z5081 u90 90),Z1164,Z1164⟩,⟨Z2047,(R (R Z5643 u32 32) u96 96),Z2047,Z2047⟩,⟨(R u53 Z2817 53),Z7072,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3758,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,Z5263,Z1364,Z1364⟩,⟨Z2239,Z6309,Z2239,Z2239⟩,⟨Z2946,(R Z7234 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4196 u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u1 Z1663 1),(R Z5414 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z6744 u46 46),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7425,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3232 u47 47) u64 64),(R Z7460 u64 64),(R u1 Z14 1)⟩,⟨(R Z911 u90 90),(R Z4334 u91 91),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1787,(R Z5451 u91 91),Z1787,Z1787⟩,⟨(R u111 Z2490 111),(R Z6789 u46 46),(R u111 Z2490 111),(R u111 Z2490 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3441,(R Z7642 u64 64),(R u1 Z180 1)⟩,⟨Z1097,(R (R Z4795 u78 78) u90 90),Z1097,Z1097⟩,⟨Z1963,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2721 53),Z6972,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3639,Z7801,(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),(R (R Z5124 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2083,Z5731,Z2083,Z2083⟩,⟨(R Z2881 u64 64),Z7113,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z3829,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1470,Z5306,Z1470,Z1470⟩,⟨(R Z2289 u106 106),(R Z6519 u46 46),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3015 57),Z7297,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3295,(R Z7500 u64 64),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1827 4),(R Z5487 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2599 114),(R Z6825 u46 46),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z250,Z3495,Z7676,Z250⟩,⟨Z1118,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1118,Z1118⟩,⟨Z2000,(R (R Z5606 u32 32) u96 96),Z2000,Z2000⟩,⟨(R u117 Z2743 117),(R Z7005 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3684,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u57 Z1239 57),(R Z5218 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2158 u46 46),Z5791,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z2905,Z7139,Z2905,Z2905⟩⟩,⟨⟨(R Z677 u46 46),Z3868,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1505,(R (R (R Z5345 u32 32) u90 90) u96 96),Z1505,Z1505⟩,⟨(R u111 Z2334 111),Z6653,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3084,Z7353,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3337,(R Z7553 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4450 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2646,(R Z6868 u64 64),Z2646,Z2646⟩⟩,⟨⟨(R u79 Z315 79),Z3546,(R Z7719 u46 46),(R u79 Z315 79)⟩,⟨Z1137,(R Z4872 u78 78),Z1137,Z1137⟩,⟨Z2022,(R (R Z5624 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u117 Z2783 117),(R Z7052 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,Z3726,Z546,Z546⟩,⟨Z1311,(R (R Z5244 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u111 Z2221 111),Z5849,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2928 57),Z7191,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z3963,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1553,(R (R Z5381 u90 90) u106 106),Z1553,Z1553⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z6730 u64 64),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3100,Z7399,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3385,(R Z7587 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),(R Z4574 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R Z5542 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2690 u50 50),Z6910,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u68 Z365 68),Z3583,(R Z7753 u64 64),(R u68 Z365 68)⟩,⟨Z1172,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1172,Z1172⟩,⟨Z2058,(R (R Z5648 u32 32) u96 96),Z2058,Z2058⟩,⟨(R u53 Z2821 53),(R Z7078 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3762,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1398,(R Z5268 u106 106),Z1398,Z1398⟩,⟨Z2246,Z6361,Z2246,Z2246⟩,⟨(R u57 Z2952 57),(R Z7244 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4249,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5422 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,(R Z6763 u64 64),Z2454,Z2454⟩,⟨(R (R Z3181 u46 46) u64 64),Z7429,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3237 u47 47),(R Z7467 u64 64),(R u65 Z20 65)⟩,⟨Z928,(R Z4358 u91 91),Z928,Z928⟩,⟨Z1799,(R Z5457 u91 91),Z1799,Z1799⟩,⟨Z2494,Z6798,Z2494,Z2494⟩⟩,⟨⟨(R u65 Z206 65),Z3454,Z7646,(R u65 Z206 65)⟩,⟨Z1101,(R (R Z4802 u78 78) u91 91),Z1101,Z1101⟩,⟨Z1968,(R (R Z5593 u32 32) u96 96),Z1968,Z1968⟩,⟨(R u53 Z2726 53),Z6982,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3645,(R Z7822 u64 64),(R u65 Z427 65)⟩,⟨Z1211,Z5141,Z1211,Z1211⟩,⟨(R u121 Z2121 121),Z5752,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2891,Z7119,Z2891,Z2891⟩⟩,⟨⟨Z653,Z3837,Z653,Z653⟩,⟨Z1474,(R (R Z5316 u90 90) u91 91),Z1474,Z1474⟩,⟨Z2293,Z6541,Z2293,Z2293⟩,⟨(R u121 Z3036 121),Z7305,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3304,Z7510,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4433 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),(R Z5493 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2606 114),(R Z6838 u64 64),(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨Z270,Z3501,(R (R Z7684 u46 46) u64 64),Z270⟩,⟨Z1122,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1122,Z1122⟩,⟨(R u111 Z2005 111),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2751 117),(R Z7021 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z493,Z3696,Z493,Z493⟩,⟨(R u121 Z1279 121),Z5224,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2162 u46 46),Z5797,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2909,(R Z7154 u46 46),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z734 79),Z3876,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1509,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1509,Z1509⟩,⟨Z2377,(R Z6685 u64 64),Z2377,Z2377⟩,⟨Z3088,Z7360,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3352,(R (R Z7563 u46 46) u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R (R Z4457 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),(R (R Z5519 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2658,(R Z6877 u64 64),Z2658,Z2658⟩⟩,⟨⟨Z334,Z3563,(R Z7728 u46 46),Z334⟩,⟨Z1151,(R Z4881 u78 78),Z1151,Z1151⟩,⟨Z2032,(R (R Z5629 u32 32) u96 96),Z2032,Z2032⟩,⟨(R u117 Z2787 117),Z7058,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3732,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1344,Z5249,Z1344,Z1344⟩,⟨Z2225,Z6061,Z2225,Z2225⟩,⟨(R u121 Z2933 121),(R Z7198 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z3990 u78 78) u91 91),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1571,(R Z5389 u90 90),Z1571,Z1571⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6736,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3104,Z7409,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3412,(R Z7593 u46 46),(R u68 Z165 68)⟩,⟨(R u117 Z1065 117),Z4609,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1945 u46 46),Z5552,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u114 Z2694 114),(R Z6931 u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u68 Z372 68),Z3591,(R Z7759 u46 46),(R u68 Z372 68)⟩,⟨Z1177,Z5108,Z1177,Z1177⟩,⟨Z2065,(R (R Z5652 u32 32) u96 96),Z2065,Z2065⟩,⟨(R u117 Z2835 117),Z7085,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3789,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1415 u32 32),Z5278,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2253,Z6453,Z2253,Z2253⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7252,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1723,Z1723⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6769,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3197,Z7439,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3246,(R Z7473 u64 64),(R u65 Z24 65)⟩,⟨Z941,(R (R Z4372 u32 32) u96 96),Z941,Z941⟩,⟨Z1813,(R (R Z5466 u91 91) u106 106),Z1813,Z1813⟩,⟨Z2498,Z6808,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z214 65),Z3470,(R Z7651 u64 64),(R u65 Z214 65)⟩,⟨Z1105,(R (R Z4810 u78 78) u91 91),Z1105,Z1105⟩,⟨Z1972,(R (R Z5597 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u53 Z2731 53),(R Z6991 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z436,Z3671,(R Z7833 u46 46),Z436⟩,⟨Z1221,Z5173,Z1221,Z1221⟩,⟨(R u121 Z2128 121),(R Z5760 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2895,(R Z7127 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z658,Z3854,Z658,Z658⟩,⟨Z1479,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1479,Z1479⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6553 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3052,(R Z7331 u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3313 u96 96),Z7520,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4437 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),(R Z5506 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z6844 u46 46),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R Z279 u78 78),Z3530,Z7692,(R Z279 u78 78)⟩,⟨Z1126,(R Z4842 u78 78),Z1126,Z1126⟩,⟨Z2010,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2010,Z2010⟩,⟨(R u53 Z2756 53),(R Z7030 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3712,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1291,(R (R Z5235 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2209,Z5815,Z2209,Z2209⟩,⟨(R u57 Z2916 57),(R Z7163 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z3880,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1519,(R Z5356 u90 90),Z1519,Z1519⟩,⟨(R (R Z2396 u78 78) u106 106),Z6713,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3092,(R Z7384 u46 46),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3359,Z7576,(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),(R (R Z4462 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z5524,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2662 u113 113),Z6888,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u4 Z341 4),Z3569,Z7735,(R u4 Z341 4)⟩,⟨Z1157,(R (R Z5060 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2038,(R (R Z5634 u32 32) u96 96),Z2038,Z2038⟩,⟨(R u53 Z2807 53),(R Z7067 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3738,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1351,(R Z5258 u106 106),Z1351,Z1351⟩,⟨(R u111 Z2232 111),Z6129,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2938 121),Z7221,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z773,(R (R (R Z4000 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨(R u79 Z1595 79),(R Z5398 u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 Z2441 111),Z6740,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7419 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3418,(R Z7604 u64 64),(R u68 Z169 68)⟩,⟨Z1076,Z4672,Z1076,Z1076⟩,⟨(R Z1949 u46 46),Z5563,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2699,(R Z6942 u46 46),Z2699,Z2699⟩⟩,⟨⟨(R u68 Z379 68),Z3596,(R Z7768 u64 64),(R u68 Z379 68)⟩,⟨Z1181,(R (R Z5115 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2072,Z5706,Z2072,Z2072⟩,⟨(R u117 Z2845 117),Z7095,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z606,Z3799,Z606,Z606⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),Z5289,(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨Z2264,(R Z6491 u64 64),Z2264,Z2264⟩,⟨(R u57 Z3001 57),(R Z7261 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z864,(R Z4298 u90 90),Z864,Z864⟩,⟨(R Z1738 u50 50),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u111 Z2482 111),(R Z6778 u64 64),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3203,Z7445,Z3203,Z3203⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41619 ok41619)
