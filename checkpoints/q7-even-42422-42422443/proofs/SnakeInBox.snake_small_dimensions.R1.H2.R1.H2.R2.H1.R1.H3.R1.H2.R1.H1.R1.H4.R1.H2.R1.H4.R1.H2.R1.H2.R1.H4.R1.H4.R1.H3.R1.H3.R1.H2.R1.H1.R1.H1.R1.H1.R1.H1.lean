import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36177 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3260675) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 9150503889449974857772) (lf 12550758539) (lf 12550758539)) (node (lf 117661167575234) (lf 124806381666352) (lf 117661167575234) (lf 117661167575234)) (node (lf 62129454227529) (lf 8560145018799807512602) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5435957263) (lf 3424567) (lf 5435957263) (lf 5435957263)) (node (lf 62125695688749) (lf 123157785346106) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 127558583386192) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177957) (lf 7231952429390097743908) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416393365) (lf 3457381) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424645268) (lf 8855473095452583051340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930391) (lf 8191020979543525720078) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056403) (lf 140749300170800) (lf 2056403) (lf 2056403))) (node (node (lf 125906229502117) (lf 1474612) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911211163) (lf 1022405086409916438) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 8191147083631627206676) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445854497302812360888) (lf 107758314192964) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1188989886728962064) (lf 3162383) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 103915460059301) (lf 8265060175009817395246) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490512069) (lf 101161714286648) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 6936768493214165762080) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328744) (lf 131955086458956) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6241853523) (lf 17181925468) (lf 6241853523) (lf 6241853523)) (node (lf 8523735143) (lf 1044925280483508260) (lf 8523735143) (lf 8523735143))) (node (node (lf 120409073868939) (lf 3285391) (lf 120409073868939) (lf 120409073868939)) (node (lf 135802102669463) (lf 9298276031209849946212) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961290) (lf 8191183109130111352846) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980582645) (lf 7969876246530466807864) (lf 16980582645) (lf 16980582645))) (node (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980091067) (lf 1022425977399590938) (lf 16980091067) (lf 16980091067)) (node (lf 140752589668512) (lf 8191246162823429537812) (lf 140752589668512) (lf 140752589668512)) (node (lf 14020088513050675216444) (lf 1153043563685855302) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 10403029131) (lf 3195163) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 125356405981236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 981896882577490058) (lf 103360737542204) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909411) (lf 846764696245076000) (lf 909411) (lf 909411))) (node (node (lf 1243022086067363858) (lf 3260753) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 12282388643) (lf 136354072559706) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 8191075021639542636556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992464) (lf 8191246172719034187814) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 103364428988556) (lf 3449251) (lf 103364428988556) (lf 103364428988556)) (node (lf 66524279136281) (lf 124803965747212) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 140747018469390) (lf 8389369947) (lf 8389369947)) (node (lf 7986667575) (lf 140749837140024) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825541157) (lf 123158993305676) (lf 3825541157) (lf 3825541157)) (node (lf 1144019321196298414) (lf 87967574753312) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 134706081112293) (lf 8560009908611962896406) (lf 134706081112293) (lf 134706081112293)) (node (lf 115457101795695841518534718) (lf 1044957166320730204) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11610988683) (lf 3326247) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155279) (lf 125356540198966) (lf 105015240155279) (lf 105015240155279)) (node (lf 129756131049612) (lf 1022435875822960708) (lf 129756131049612) (lf 129756131049612)) (node (lf 1859787) (lf 1044923081460154400) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 3391835) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 136355548954736) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976533143) (lf 7969885229540465754124) (lf 122609976533143) (lf 122609976533143)) (node (lf 974931) (lf 846773492338098224) (lf 974931) (lf 974931))) (node (node (lf 11476967587) (lf 3506559) (lf 11476967587) (lf 11476967587)) (node (lf 1116994424494424216) (lf 1022399588717477908) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523604059) (lf 720657310414012436) (lf 8523604059) (lf 8523604059)) (node (lf 113643491687329514818043960) (lf 1044938474623041596) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (node (lf 6778593349) (lf 1044959919126413348) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563297027211302) (lf 1153024868766679062) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141304359002337)))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 9298167914032467279916) (lf 26941055131661) (lf 26941055131661)) (node (lf 126458200121538) (lf 140749300523056) (lf 126458200121538) (lf 126458200121538)) (node (lf 66528037642313) (lf 1153049058291286042) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288604689) (lf 3227961) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 138550948364346) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 17181925456) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 1153022670682914852) (lf 16980484325) (lf 16980484325))) (node (node (lf 14564139161) (lf 3424615) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930775) (lf 8855419057754612645974) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930329) (lf 720654011073822734) (lf 136904298930329) (lf 136904298930329)) (node (lf 9224480056518695862450) (lf 999895880608481328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1026919682631049378) (lf 102266795671606) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 9224218816401005428890) (lf 1022424877619511318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555735073) (lf 7969822183543728963604) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445854496202495295672) (lf 8560262135479863541828) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1384601) (lf 3178773) (lf 1384601) (lf 1384601)) (node (lf 130304007577765) (lf 8855419035764380090414) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 1044959920468590648) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803273) (lf 7969786161343779700768) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10134659219) (lf 3293509) (lf 10134659219) (lf 10134659219)) (node (lf 1080961228892078224) (lf 119861129461846) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6241853509) (lf 5903597691702104670220) (lf 6241853509) (lf 6241853509)) (node (lf 8523735087) (lf 7969786164642314584102) (lf 8523735087) (lf 8523735087))) (node (node (lf 12684894363) (lf 3457393) (lf 12684894363) (lf 12684894363)) (node (lf 105015642742935) (lf 138001326563388) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 855762000700489742) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980549813) (lf 891813886658396216) (lf 16980549813) (lf 16980549813))) (node (node (lf 127005875364007) (lf 1671244) (lf 127005875364007) (lf 127005875364007)) (node (lf 16980091053) (lf 1044959918455324698) (lf 16980091053) (lf 16980091053)) (node (lf 843875) (lf 999880487445594132) (lf 843875) (lf 843875)) (node (lf 141304224653501) (lf 1044953867785797712) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11476787339) (lf 3211553) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 138550545711156) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 140750105632828) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 1153024869437767712) (lf 811051) (lf 811051))) (node (node (lf 98966248267922) (lf 3424597) (lf 98966248267922) (lf 98966248267922)) (node (lf 6863008549520194945170) (lf 131956428636256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 792710505600253964) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303419314353) (lf 8191327237512327004198) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1297089471455625232) (lf 3375485) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11511308765289616048152) (lf 1022405085873045518) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 68725987057741) (lf 8560289127390813863950) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712130743) (lf 1153025970828460092) (lf 16712130743) (lf 16712130743))) (node (node (lf 7046897705) (lf 138552156323916) (lf 7046897705) (lf 7046897705)) (node (lf 1597507) (lf 140752723378208) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 6789194535126662774806) (lf 134705812644005) (lf 134705812644005)) (lf 141304358887647))) (node (node (node (lf 13758734477) (lf 3359023) (lf 13758734477) (lf 13758734477)) (node (lf 105015105904783) (lf 139650191573046) (lf 105015105904783) (lf 105015105904783)) (node (lf 6376005703) (lf 140752723673156) (lf 6376005703) (lf 6376005703)) (node (lf 9224444023323630321834) (lf 1153040262600785952) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893719) (lf 3539291) (lf 5972893719) (lf 5972893719)) (node (lf 99517816152213) (lf 139654889193596) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 999876089399083020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 8191210149419573297200) (lf 679987) (lf 679987))) (node (node (lf 12013887651) (lf 112161729380396) (lf 12013887651) (lf 12013887651)) (node (lf 34638710399003) (lf 1022418280415428628) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202833862871) (lf 6789140490831622602772) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905775456441) (lf 104459779309630) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3959808043) (lf 7527082324569524437036) (lf 3959808043) (lf 3959808043)) (node (lf 125907840344261) (lf 846767996055027750) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 8191246163922941165590) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304224751857)))) (node (node (node (node (lf 1597587) (lf 3293449) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 102266258800686) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973286983) (lf 855785090914435128) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 738678305993293856) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10805715087) (lf 3359035) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526761) (lf 8855419042361449857082) (lf 97318524526761) (lf 97318524526761)) (node (lf 679955) (lf 140751984681048) (lf 679955) (lf 679955)) (node (lf 16980484269) (lf 8560136017098110894116) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270064576834265106) (lf 3211625) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 93696104730989123407855638) (lf 8486529214475047567450) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117012018962432152) (lf 747675609643401230) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 991349) (lf 1153049059767681072) (lf 991349) (lf 991349))) (node (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723570860085) (lf 124804636835862) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944727638820388896) (lf 7010609506107596963860) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1007675) (lf 1153049061109858372) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1138699) (lf 3293461) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 8855473078959908634670) (lf 103915460010125) (lf 103915460010125)) (node (lf 630859) (lf 882808887701962812) (lf 630859) (lf 630859)) (node (lf 8855486620552901755048) (lf 1153018272367902752) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262711205956) (lf 8190993956846249820172) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16175194287) (lf 6936804525309719674918) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805747853) (lf 3424627) (lf 10805747853) (lf 10805747853)) (node (lf 9076653869361651925142) (lf 1022405085738827788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 1153029266276384782) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8121147495) (lf 999900278654894136) (lf 8121147495) (lf 8121147495))) (node (node (lf 1035927981531660455) (lf 1867876) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 69823216705591) (lf 1022418281220735008) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 1044916484390486036) (lf 1892579) (lf 1892579)) (node (lf 1153060609606910140) (lf 17180622928) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 7453250302387237781643) (lf 3195173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 9150611980239078457396) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827885064449117683724) (lf 1022424880303865918) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941731) (lf 882793494069411872) (lf 1941731) (lf 1941731))) (node (node (lf 10256777044238889312274) (lf 3408215) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 33538930286629) (lf 126459138850916) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110881943) (lf 7969822179145682452492) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153054011731837104) (lf 140748629180454) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1297089471455625232) (lf 3473789) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 136901614297241) (lf 1022420479036063758) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034775) (lf 6493929535256949604372) (lf 53332690034775) (lf 53332690034775)) (node (lf 16577781975) (lf 891816086486958140) (lf 16577781975) (lf 16577781975))) (node (node (lf 15637749927) (lf 139652339056726) (lf 15637749927) (lf 15637749927)) (node (lf 14161584323) (lf 1022418281489170468) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 1153018271696814102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 140203773386943))) (node (node (node (lf 95667176464522) (lf 3244337) (lf 95667176464522) (lf 95667176464522)) (node (lf 8781505959783715651750) (lf 8855464076158700388406) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920488879407054918) (lf 1022439174492110918) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7584194637) (lf 8560289137286418513952) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825475609) (lf 3408225) (lf 3825475609) (lf 3825475609)) (node (lf 134702591025317) (lf 8855419052257054507084) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 8560262104693537964044) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 1153029268558086192) (lf 2007267) (lf 2007267))) (node (node (lf 10773132750418941878306) (lf 100067235512366) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 94905178124558541550600218) (lf 1022424877485293588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139653010940122) (lf 6494001592850987663380) (lf 139653010940122) (lf 139653010940122)) (node (lf 136905641238745) (lf 1044939574134669374) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 125358017388738) (lf 124805710479398) (lf 125358017388738) (lf 125358017388738)) (node (lf 9076870067985174806694) (lf 999881586957320214) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482770506747171700960)))) (node (node (node (node (lf 335889) (lf 3244301) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 123156980039726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028805) (lf 101161714188344) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 7231871362397781671968) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879587985) (lf 3506491) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849681) (lf 119860458373196) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 127558583386204) (lf 14430134419) (lf 14430134419)) (node (lf 7584211047) (lf 8560181053094384680996) (lf 7584211047) (lf 7584211047))) (node (node (lf 12550627467) (lf 3391851) (lf 12550627467) (lf 12550627467)) (node (lf 105015777091751) (lf 8855473106447699329120) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 792711605917188110) (lf 52233044189211) (lf 52233044189211)) (node (lf 8389566517) (lf 1153024871048380472) (lf 8389566517) (lf 8389566517))) (node (node (lf 10847144912193109426215) (lf 1523770) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 103916399665325) (lf 1022407285701640218) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345441441) (lf 846758099980615700) (lf 141302345441441) (lf 141302345441441)) (node (lf 2056379) (lf 140750776565830) (lf 2056379) (lf 2056379)))) (node (node (node (lf 5033271307) (lf 3277079) (lf 5033271307) (lf 5033271307)) (node (lf 6936768500368374268044) (lf 112162266251316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 103360737443900) (lf 14698520779) (lf 14698520779)) (node (lf 909421) (lf 828750298540867616) (lf 909421) (lf 909421))) (node (node (lf 14161240211) (lf 3440975) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 123159932829786) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 8559982881516640485388) (lf 1761367) (lf 1761367)) (node (lf 1144046262788341934) (lf 7010609516003201613862) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 846764701211852940) (lf 3252619) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1515577) (lf 1022424876948422668) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 1153030365788028942) (lf 6510321755) (lf 6510321755)) (node (lf 8523800663) (lf 8191327247407931654200) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288670247) (lf 2064508) (lf 3288670247) (lf 3288670247)) (node (lf 140200551866551) (lf 1022424878290599968) (lf 140200551866551) (lf 140200551866551)) (node (lf 64328745918533) (lf 6493974572352735019030) (lf 64328745918533) (lf 64328745918533)) (node (lf 14093884496544902529118) (lf 999917870841036888) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1207006482650996746) (lf 3211559) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 97318524510351) (lf 112162400469046) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 1022439173955239998) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958115) (lf 1153030366995988512) (lf 1958115) (lf 1958115))) (node (node (lf 100065759912082) (lf 3178841) (lf 100065759912082) (lf 100065759912082)) (node (lf 93091568025198314593337380) (lf 139653278580836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631495) (lf 855760901188861964) (lf 122609976631495) (lf 122609976631495)) (node (lf 958563) (lf 8191183127821809025072) (lf 958563) (lf 958563))) (node (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (node (lf 1116994424628740264) (lf 124804099964942) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 69825498701911) (lf 6493974571253223391252) (lf 69825498701911) (lf 69825498701911)) (node (lf 66527500640313) (lf 1044938474622943292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416589993) (lf 125359358771296) (lf 12416589993) (lf 12416589993)) (node (lf 8338874188302428700867) (lf 1022425978070679588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 8560117995003019984918) (lf 1892455) (lf 1892455)) (lf 9445881521099197104318))) (node (node (node (lf 1187857) (lf 3424565) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 9298239977124063477814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 124809065988176) (lf 7583965261) (lf 7583965261)) (node (lf 7315693613) (lf 6936768495413189017636) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780631) (lf 3514795) (lf 10805780631) (lf 10805780631)) (node (lf 9002857885867424759972) (lf 9298167931624653324364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967257) (lf 1153049057351761932) (lf 8120967257) (lf 8120967257)) (node (lf 2023651) (lf 972874282441506864) (lf 2023651) (lf 2023651))) (node (node (lf 99517413499043) (lf 131953073193006) (lf 99517413499043) (lf 99517413499043)) (node (lf 105016045559979) (lf 124804502618132) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690051161) (lf 6936768486617095995412) (lf 53332690051161) (lf 53332690051161)) (node (lf 141303956185273) (lf 8191246189211708604484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745452195) (lf 126455380754476) (lf 11745452195) (lf 11745452195)) (node (lf 6912925767) (lf 1022418282294476848) (lf 6912925767) (lf 6912925767)) (node (lf 66528037642343) (lf 1153018271965249562) (lf 66528037642343) (lf 66528037642343)) (lf 1157564758855909600))))) (node (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 6862972516324592599178) (lf 9298077842039919706156) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 126457260597442) (lf 1044959919931719728) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129454227497) (lf 84668570009626) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731789) (lf 3522871) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688745) (lf 125356808634426) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192777) (lf 17180680272) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980517101) (lf 828752496758816804) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563877013) (lf 3506533) (lf 14563877013) (lf 14563877013)) (node (lf 1499191) (lf 9150621000632472748108) (lf 1499191) (lf 1499191)) (node (lf 136903762043081) (lf 1153002877996924942) (lf 136903762043081) (lf 136903762043081)) (node (lf 1859795) (lf 972874282710007856) (lf 1859795) (lf 1859795))) (node (node (lf 810742502202319010) (lf 112162266251316) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 9224227824150620029098) (lf 1022418280549646358) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332689952801) (lf 1153018271562596372) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445854497302812229816) (lf 999906875724660804) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1253521) (lf 3211535) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 8855355985369596788782) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 124806918537272) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 7010555469509138186272) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (node (lf 8855234388183685070992) (lf 136353133035596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973368901) (lf 1044959923018727518) (lf 5973368901) (lf 5973368901)) (node (lf 909415) (lf 140748494962724) (lf 909415) (lf 909415))) (node (node (lf 981886983751221386) (lf 3375473) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015642841255) (lf 9298240003512342544486) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 846754800640425998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114405) (lf 882806688208945208) (lf 16712114405) (lf 16712114405))) (node (node (lf 100617059360931) (lf 131953878499386) (lf 100617059360931) (lf 100617059360931)) (node (lf 12685058221) (lf 124804905173018) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564909216) (lf 1153030366190682132) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 114852565098911132447113276) (lf 1153049061244076102) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11476770955) (lf 3244315) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 126455917625396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 124807186972732) (lf 1679437) (lf 1679437)) (node (lf 909387) (lf 7969840204539308245024) (lf 909387) (lf 909387))) (node (node (lf 10268876947) (lf 3342673) (lf 10268876947) (lf 10268876947)) (node (lf 12282388627) (lf 138553095848026) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1153011673955860492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992432) (lf 972868784883367974) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 103364831641740) (lf 3473785) (lf 103364831641740) (lf 103364831641740)) (node (lf 11511025036863824265240) (lf 1022439170599796748) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718605901) (lf 8191327224318187470862) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114800375) (lf 8560289150480558047288) (lf 17114800375) (lf 17114800375))) (node (node (lf 7046766629) (lf 125358016593996) (lf 7046766629) (lf 7046766629)) (node (lf 139650796044470) (lf 124805307924512) (lf 139650796044470) (lf 139650796044470)) (node (lf 130307766132933) (lf 1153009475603660822) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358953199) (lf 140752387293276) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13758472331) (lf 3440941) (lf 13758472331) (lf 13758472331)) (node (lf 131404458762415) (lf 126456051843126) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062962225558880396) (lf 124807723843652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859755) (lf 140748226428960) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 3440987) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 138554572243056) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 1153030365653811212) (lf 135804653068439) (lf 135804653068439)) (node (lf 974899) (lf 1153024870511509552) (lf 974899) (lf 974899))) (node (node (lf 12013838499) (lf 3539327) (lf 12013838499) (lf 12013838499)) (node (lf 1531963) (lf 1022401787740766228) (lf 1531963) (lf 1531963)) (node (lf 8523604055) (lf 8191075026037589147668) (lf 8523604055) (lf 8523604055)) (node (lf 13872496542763149099064) (lf 140750105575484) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3154485291) (lf 138554572243056) (lf 3154485291) (lf 3154485291)) (node (lf 6778626117) (lf 140752723410980) (lf 6778626117) (lf 6778626117)) (node (lf 131407277777063) (lf 855766397941694486) (lf 131407277777063) (lf 131407277777063)) (lf 141304358969585)))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 8855473077860397006892) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 140754334122032) (lf 1646665) (lf 1646665)) (node (lf 66528037642281) (lf 6493992592248802672672) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436088337) (lf 3277113) (lf 5436088337) (lf 5436088337)) (node (lf 11216124826914795126800) (lf 139650460008506) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 712787) (lf 118753900331096) (lf 712787) (lf 712787)) (node (lf 15906676941) (lf 7010609514903689986084) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269787) (lf 3457383) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 8412724223781565628506) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117015867454570696) (lf 8191075022739054264334) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2007157) (lf 140749300269104) (lf 2007157) (lf 2007157))) (node (node (lf 1026919682631073957) (lf 1490998) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 9224227823600260169882) (lf 1022425977131155478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 828743701471100948) (lf 53332287299617) (lf 53332287299617)) (node (lf 1024123) (lf 999906875724759108) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646745) (lf 3195157) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 9298140893534214635566) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143177) (lf 140749837197368) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 792721501521838112) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 6241853461) (lf 7305550241306580729868) (lf 6241853461) (lf 6241853461)) (node (lf 909359) (lf 792724800056721446) (lf 909359) (lf 909359))) (node (node (lf 10403094669) (lf 3482023) (lf 10403094669) (lf 10403094669)) (node (lf 135801968320663) (lf 124807724097604) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 7305793436785970806798) (lf 122610245066907) (lf 122610245066907)) (node (lf 16443547829) (lf 8191246182614638837816) (lf 16443547829) (lf 16443547829))) (node (node (lf 819750800968704162) (lf 1753174) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1135011022429913260) (lf 1022407286104293408) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 811075) (lf 1044916484390387732) (lf 811075) (lf 811075)) (node (lf 1153060609606975724) (lf 140751984590928) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13624270987) (lf 3244321) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994343) (lf 139650057355316) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 140752723607612) (lf 51132727140365) (lf 51132727140365)) (node (lf 614443) (lf 8191210140623480274976) (lf 614443) (lf 614443))) (node (node (lf 1237015) (lf 3473749) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 136354475212896) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 792710506405560332) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153054011731837160) (lf 8560262118987189125158) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 158336117121048) (lf 3391869) (lf 158336117121048) (lf 158336117121048)) (node (lf 101717107974297) (lf 1022413881966198798) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369933) (lf 1153043559927758862) (lf 8389369933) (lf 8389369933)) (node (lf 17114783975) (lf 7969876248729490063420) (lf 17114783975) (lf 17114783975))) (node (node (lf 11342766245) (lf 119861129461846) (lf 11342766245) (lf 11342766245)) (node (lf 4765294659) (lf 140754333990944) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 792716003158392854) (lf 128108474179749) (lf 128108474179749)) (lf 141304358887615))) (node (node (node (lf 918828891648401546) (lf 3457327) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015105872015) (lf 8486466144289054965814) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436399631) (lf 140754334285892) (lf 5436399631) (lf 5436399631)) (node (lf 1941613) (lf 999887084515459104) (lf 1941613) (lf 1941613))) (node (node (lf 2214797333) (lf 3195229) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447589) (lf 8265123241897275113548) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 1044912086343876620) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 1153025970023153712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8338730055520019054755) (lf 117659287601196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576050203) (lf 846758100450377748) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612375) (lf 738671708118220820) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905775325369) (lf 999903577189777470) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3154468875) (lf 9150404810258172526636) (lf 3154468875) (lf 3154468875)) (node (lf 112163609419970) (lf 1022421580158320678) (lf 112163609419970) (lf 112163609419970)) (node (lf 9076870068535266394278) (lf 82469546754070) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304224751841)))) (node (node (node (node (lf 1597603) (lf 3326217) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 112161863598126) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028807) (lf 1022421581366280248) (lf 7047028807) (lf 7047028807)) (node (lf 136904835916005) (lf 8191093047033168429088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456911) (lf 3391803) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 9298185936127558189114) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 140752723837016) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 1153024869706203172) (lf 15906480301) (lf 15906480301))) (node (node (lf 1270064576834265098) (lf 3309929) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 93696104730988573316399126) (lf 9150612001129799385178) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9150593986187843141784) (lf 6936768483318561112078) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121131061) (lf 7010609525898806263864) (lf 8121131061) (lf 8121131061))) (node (node (lf 10846928735012546469922) (lf 125356540198966) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 68723570860077) (lf 140752723296278) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490649) (lf 7231970434992514236436) (lf 141302345490649) (lf 141302345490649)) (node (lf 2072827) (lf 972886377069412422) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1006739467) (lf 3162391) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 9298239972726016966702) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107537483) (lf 1022424880169648188) (lf 6107537483) (lf 6107537483)) (node (lf 9150634525732254580904) (lf 6936804522011184791584) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 12013723795) (lf 3375437) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 136353804124246) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262711205908) (lf 1152999579327774732) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 17114718439) (lf 828753596270444582) (lf 17114718439) (lf 17114718439))) (node (node (lf 12684894357) (lf 3473779) (lf 12684894357) (lf 12684894357)) (node (lf 9076626847213796245654) (lf 1022413881831981068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 7969885230639977381902) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8121147479) (lf 1044936275599687736) (lf 8121147479) (lf 8121147479))) (node (node (lf 1035927981531652258) (lf 1884262) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 69823216705583) (lf 846764697520144416) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 140747421220884) (lf 1859779) (lf 1859779)) (node (lf 1139548161054703804) (lf 1044957166320730192) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1155085) (lf 3260709) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 9150620987438333214772) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 104460249071678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056429) (lf 8560172043696106668064) (lf 2056429) (lf 2056429))) (node (node (lf 1252047979033067543) (lf 3424599) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 33538930286613) (lf 131956697071716) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 828739303424589836) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153054011731804336) (lf 1153049059096592422) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 15100813465) (lf 3506557) (lf 15100813465) (lf 15100813465)) (node (lf 136901614280873) (lf 1022424877082640398) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510338139) (lf 6789077440436839301140) (lf 6510338139) (lf 6510338139)) (node (lf 16577781943) (lf 1153030368875036732) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879653541) (lf 123159932829786) (lf 11879653541) (lf 11879653541)) (node (lf 13624729795) (lf 846766896543399972) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 6936804516513626652694) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 9445881521099734106334))) (node (node (node (lf 9664848010) (lf 3260721) (lf 9664848010) (lf 9664848010)) (node (lf 8781442908838841073806) (lf 9150611981338590085174) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879407054862) (lf 1044959921408114758) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7584194605) (lf 1153043561135718432) (lf 7584194605) (lf 7584194605))) (node (node (lf 5972959257) (lf 3440993) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025301) (lf 9150566957436944203852) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 999876089399181324) (lf 6510288983) (lf 6510288983)) (node (lf 2007251) (lf 891809488611885104) (lf 2007251) (lf 2007251))) (node (node (lf 10773348923201055662114) (lf 1425454) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 94905178115550791936065562) (lf 1022425976996937748) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 139653010940118) (lf 747678907372978196) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905641238713) (lf 140750239793214) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11611234467) (lf 119858310889516) (lf 11611234467) (lf 11611234467)) (node (lf 125358017413317) (lf 124805710577702) (lf 125358017413317) (lf 125358017413317)) (node (lf 1908841) (lf 140747555438614) (lf 1908841) (lf 1908841)) (lf 1157564759124410608)))) (node (node (node (node (lf 598033) (lf 3260685) (lf 598033) (lf 598033)) (node (lf 97318390292645) (lf 131953073193006) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973352521) (lf 124806918438968) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 747685504442744864) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 792721505079378060) (lf 3522875) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132503030833321) (lf 123158993305676) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569923) (lf 17180680284) (lf 14698569923) (lf 14698569923)) (node (lf 8523751535) (lf 999889283538616356) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698111115) (lf 3441003) (lf 14698111115) (lf 14698111115)) (node (lf 105015777091735) (lf 9150621013826612281444) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398278171) (lf 1153018271159943182) (lf 51133398278171) (lf 51133398278171)) (node (lf 958565) (lf 855785089639366712) (lf 958565) (lf 958565))) (node (node (lf 96218610196643) (lf 112162668904506) (lf 96218610196643) (lf 96218610196643)) (node (lf 12685107381) (lf 1022418280818081818) (lf 12685107381) (lf 12685107381)) (node (lf 140752589668568) (lf 8560136008302017871892) (lf 140752589668568) (lf 140752589668568)) (node (lf 2072701) (lf 972886377337913414) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1812062219) (lf 3293463) (lf 1812062219) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 124807186874428) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 8191183119025716002848) (lf 893027) (lf 893027))) (node (node (lf 7748434236364146507923) (lf 3457359) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 6493974566855176880140) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 1153024869840420902) (lf 1974385) (lf 1974385))) (node (node (lf 87971266199692) (lf 3375481) (lf 87971266199692) (lf 87971266199692)) (node (lf 31339772813353) (lf 1022425976460066828) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817037) (lf 972855590743834638) (lf 53332555817037) (lf 53332555817037)) (node (lf 8523800631) (lf 1153040264211398712) (lf 8523800631) (lf 8523800631))) (node (node (lf 3825541159) (lf 2080894) (lf 3825541159) (lf 3825541159)) (node (lf 140200551866543) (lf 1022425977802244128) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 6789122477532624715798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14093884496544902529086) (lf 1044953867785830488) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9887797121270329483274) (lf 3227943) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015240155303) (lf 117659958689846) (lf 105015240155303) (lf 105015240155303)) (node (lf 129756131049668) (lf 1044959920871243838) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056431) (lf 972865486348484640) (lf 2056431) (lf 2056431))) (node (node (lf 117657945956498) (lf 3227993) (lf 117657945956498) (lf 117657945956498)) (node (lf 93091568025198314593337364) (lf 131956831289446) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976631447) (lf 8191237151226128269324) (lf 122609976631447) (lf 122609976631447)) (node (lf 958547) (lf 8560118009296671146032) (lf 958547) (lf 958547))) (node (node (lf 2617548835) (lf 3408255) (lf 2617548835) (lf 2617548835)) (node (lf 1116994424628740248) (lf 1044959917650018318) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8523620447) (lf 6789122476433113088020) (lf 8523620447) (lf 8523620447)) (node (lf 13872496543863466164312) (lf 140750105477180) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15637815465) (lf 138553498501216) (lf 15637815465) (lf 15637815465)) (node (lf 1613893) (lf 124805576261668) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1153022669743390742) (lf 57731273252903) (lf 57731273252903)) (lf 9408965512754617893054))) (node (node (node (lf 1140973581) (lf 3473717) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 112162668904506) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 6644531280) (lf 7583965257) (lf 7583965257)) (node (lf 8389501005) (lf 792723700545093668) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393367) (lf 3375461) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759956) (lf 8486529206778466173004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901657) (lf 6493920524759159963662) (lf 8120901657) (lf 8120901657)) (node (lf 2023635) (lf 96763197915184) (lf 2023635) (lf 2023635))) (node (node (lf 125905692565667) (lf 138550143057966) (lf 125905692565667) (lf 125905692565667)) (node (lf 105016045559963) (lf 1022439171136667668) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051153) (lf 7010555462912068419604) (lf 53332690051153) (lf 53332690051153)) (node (lf 141303956054201) (lf 8560181070686570725444) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12550791339) (lf 131952938975276) (lf 12550791339) (lf 12550791339)) (node (lf 12027736550504451858498) (lf 846773493613166640) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 62129454243913) (lf 828746999200677914) (lf 62129454243913) (lf 62129454243913)) (lf 1157563659344281824))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 8265123224305089069100) (lf 1417261) (lf 1417261)) (node (lf 1035945575462789314) (lf 140749300326448) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500738633) (lf 140747823775770) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 3178809) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 126456320278586) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192721) (lf 17181728848) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 828752497564123172) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416458905) (lf 3359079) (lf 12416458905) (lf 12416458905)) (node (lf 31339772796951) (lf 9150666036628746534988) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043033) (lf 8191029986742780477454) (lf 136903762043033) (lf 136903762043033)) (node (lf 1859763) (lf 8560262124484747264048) (lf 1859763) (lf 1859763))) (node (node (lf 1026915284316102818) (lf 119858847760436) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 9224227824150620029082) (lf 846759199962005526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555800657) (lf 7231952420594004721684) (lf 53332555800657) (lf 53332555800657)) (node (lf 9187586568371679461560) (lf 1044942872669454404) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1384593) (lf 3244303) (lf 1384593) (lf 1384593)) (node (lf 103915728511141) (lf 8855401021365870575662) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012103) (lf 101163324899384) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 7231916398394055458848) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (node (lf 1080961229026328720) (lf 138552156323916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5973368853) (lf 140754334498910) (lf 5973368853) (lf 5973368853)) (node (lf 7449927727) (lf 1153049058962374692) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805797013) (lf 3408241) (lf 10805797013) (lf 10805797013)) (node (lf 105015642841239) (lf 9298276032309361573990) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 846754801445732366) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114357) (lf 8560172056890246201400) (lf 16712114357) (lf 16712114357))) (node (node (lf 127005338427555) (lf 138550948364346) (lf 127005338427555) (lf 127005338427555)) (node (lf 139100905971885) (lf 1022435873004388378) (lf 139100905971885) (lf 139100905971885)) (node (lf 140752589619360) (lf 972858889278717972) (lf 140752589619360) (lf 140752589619360)) (node (lf 14020088509751603462204) (lf 118753430536272) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13624254603) (lf 3277083) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 131953475846196) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 999902478013808700) (lf 44535388921869) (lf 44535388921869)) (node (lf 909355) (lf 846764697050382368) (lf 909355) (lf 909355))) (node (node (lf 12147925139) (lf 3375445) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 139652607492186) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038389123694614) (lf 747674509326467084) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312605488510795824) (lf 999890383050244134) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (node (lf 94300641405253634983526424) (lf 140752723214348) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510321741) (lf 999877188910809102) (lf 6510321741) (lf 6510321741)) (node (lf 16712130791) (lf 1153049060304551992) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825606697) (lf 126457528238156) (lf 3825606697) (lf 3825606697)) (node (lf 139650796044462) (lf 1022439171941974048) (lf 139650796044462) (lf 139650796044462)) (node (lf 130307766132901) (lf 6936723451720333836310) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358953183) (lf 140753058463836) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 11611021453) (lf 3457325) (lf 11611021453) (lf 11611021453)) (node (lf 131403519221903) (lf 131953610063926) (lf 131403519221903) (lf 131403519221903)) (node (lf 129756131000460) (lf 1022439174357893188) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056395) (lf 972865486616985632) (lf 2056395) (lf 2056395))) (node (node (lf 2214797335) (lf 3473755) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995749) (lf 139654083887216) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571270) (lf 972854491232206860) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 7305766433879904206896) (lf 811091) (lf 811091))) (node (node (lf 11476983971) (lf 100067101294636) (lf 11476983971) (lf 11476983971)) (node (lf 34638710399027) (lf 1022405086275698708) (lf 34638710399027) (lf 34638710399027)) (node (lf 123710025195735) (lf 8560009907512451268628) (lf 123710025195735) (lf 123710025195735)) (node (lf 141303956299993) (lf 1153043563014766652) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 3959791659) (lf 139654889193596) (lf 3959791659) (lf 3959791659)) (node (lf 11953940561512800755778) (lf 1022413883576811558) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 128108608413863) (lf 8560172038198548529174) (lf 128108608413863) (lf 128108608413863)) (lf 141304358969569)))) (node (node (node (node (lf 1597579) (lf 3227913) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 98967723868206) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 846777891659677752) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 6789140497428692369440) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436219409) (lf 3309881) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 9298077849736501100602) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 745555) (lf 124809066020952) (lf 745555) (lf 745555)) (node (lf 15906676909) (lf 846766895268331556) (lf 15906676909) (lf 15906676909))) (node (node (lf 1270046982567772170) (lf 3539303) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 34638307581975) (lf 8486511200076538052698) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 1153009475066789902) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389599349) (lf 8560289146082511536176) (lf 8389599349) (lf 8389599349))) (node (node (lf 1368103) (lf 112162400469046) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 124804636737558) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 8560117993903508357140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1040507) (lf 1044942872669552708) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646761) (lf 3227925) (lf 1646761) (lf 1646761)) (node (lf 130304812916909) (lf 8855446057362144362542) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044953874296258756) (lf 140752723574840) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9150666052579048063176) (lf 8191147090228696973344) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 12013707411) (lf 3162439) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 125358687682646) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 639588118269378572) (lf 5973254165) (lf 5973254165)) (node (lf 16175194343) (lf 8560081975002093977638) (lf 16175194343) (lf 16175194343))) (node (node (lf 12684845205) (lf 3359091) (lf 12684845205) (lf 12684845205)) (node (lf 7010591510958326464662) (lf 1022398488668962828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 882783597659455502) (lf 122610245001371) (lf 122610245001371)) (node (lf 1135043461982748852) (lf 972878680488017976) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1035923583082487970) (lf 1785946) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1564735) (lf 1022408385615937568) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 140747421122580) (lf 811043) (lf 811043)) (node (lf 9445872513900345131196) (lf 122052099670096) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11476885643) (lf 3277089) (lf 11476885643) (lf 11476885643)) (node (lf 26941189316623) (lf 8043699249423435006004) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132458639373) (lf 140750105829436) (lf 51132458639373) (lf 51132458639373)) (node (lf 109412288176133264657432618) (lf 8560145022098342395936) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1252030384833749010) (lf 3490133) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 31339638579237) (lf 138553498501216) (lf 31339638579237) (lf 31339638579237)) (node (lf 122610110881991) (lf 1153018271025725452) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445818464107210014896) (lf 1153040263003439142) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 158336117121040) (lf 3416479) (lf 158336117121040) (lf 158336117121040)) (node (lf 136901614297269) (lf 1022418280012775438) (lf 136901614297269) (lf 136901614297269)) (node (lf 12839492374438441861196) (lf 1153049057485979662) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17114783959) (lf 882808887232200764) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879653543) (lf 125358687682646) (lf 11879653543) (lf 11879653543)) (node (lf 13356277955) (lf 1022408385884373028) (lf 13356277955) (lf 13356277955)) (node (lf 134705543946405) (lf 7969786155846221561878) (lf 134705543946405) (lf 134705543946405)) (lf 141304358756543))) (node (node (node (lf 1215997189231337482) (lf 3178801) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 131404458745999) (lf 8855401025763917086774) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376005647) (lf 124807857963078) (lf 6376005647) (lf 6376005647)) (node (lf 7584194661) (lf 1044923081460252704) (lf 7584194661) (lf 7584194661))) (node (node (lf 3825410069) (lf 3318163) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447573) (lf 8412697194487219961932) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 140746884251660) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023669) (lf 882802289357127728) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 94905178124558541550665770) (lf 1022420479438716948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1144037465621479638) (lf 8560027921910960783380) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141303956283609) (lf 972881979291402302) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3959775267) (lf 102266124582956) (lf 3959775267) (lf 3959775267)) (node (lf 1026932878649893058) (lf 1022424878693253158) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8781695141208057757862) (lf 999881586957221910) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 141304224686305)))) (node (node (node (node (lf 106663500726410) (lf 3178765) (lf 106663500726410) (lf 106663500726410)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416069) (lf 1022424879901212728) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659625) (lf 8560027928508030550048) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10805715085) (lf 3440955) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 9298239979323086733370) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 140754334449752) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007367613317292) (lf 882795692287361060) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12550627475) (lf 3342697) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091763) (lf 8486529217773582450784) (lf 105015777091763) (lf 105015777091763)) (node (lf 1117015867454455960) (lf 7010555459613533536270) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389566565) (lf 846777890384609336) (lf 8389566565) (lf 8389566565))) (node (node (lf 10847144907794660253730) (lf 126456051843126) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 68723570810925) (lf 140754333909014) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025179297) (lf 846758099175309332) (lf 123710025179297) (lf 123710025179297)) (node (lf 2089211) (lf 108857825820742) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1812045835) (lf 3211543) (lf 1812045835) (lf 1812045835)) (node (lf 130303739076749) (lf 9150404814656219037748) (lf 130303739076749) (lf 130303739076749)) (node (lf 745547) (lf 891816086956720188) (lf 745547) (lf 745547)) (node (lf 9150666052579047833768) (lf 7231952427191074488352) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14161207443) (lf 3457357) (lf 14161207443) (lf 14161207443)) (node (lf 3959840787) (lf 138552827412566) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063285182484) (lf 666609716033650700) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16040911023) (lf 8560118003799113007142) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684894349) (lf 3506547) (lf 12684894349) (lf 12684894349)) (node (lf 9076653869361651826838) (lf 846753702403866636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 891790797719519246) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8121147447) (lf 140749837041720) (lf 8121147447) (lf 8121147447))) (node (node (lf 1384489) (lf 1966192) (lf 1384489) (lf 1384489)) (node (lf 69823216672815) (lf 1022420480244023328) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 1153049057888632852) (lf 1859747) (lf 1859747)) (node (lf 2089087) (lf 140752387293264) (lf 2089087) (lf 2089087)))) (node (node (node (lf 42334217707533) (lf 3309861) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 9150666023434607001652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939107644646129676) (lf 124807321092158) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941707) (lf 1153029267484344352) (lf 1941707) (lf 1941707))) (node (node (lf 118209782161559) (lf 3473751) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339638464533) (lf 136354743648356) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441649815) (lf 846753701934104588) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153054011597586608) (lf 6936804530807277813808) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 15100813457) (lf 3539325) (lf 15100813457) (lf 15100813457)) (node (lf 136901614280857) (lf 124804099866638) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825498701915) (lf 693635711844433940) (lf 69825498701915) (lf 69825498701915)) (node (lf 16577650871) (lf 972880879511273532) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416524453) (lf 138553095848026) (lf 12416524453) (lf 12416524453)) (node (lf 14161600707) (lf 1022420480512458788) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 828744800177422358) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 9445881521099734106302))) (node (node (node (lf 11678122127) (lf 3309873) (lf 11678122127) (lf 11678122127)) (node (lf 8781505959783715651726) (lf 9150620988537844842550) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879004368910) (lf 140752723689542) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 8389501029) (lf 1153049058693939232) (lf 8389501029) (lf 8389501029))) (node (node (lf 5973155865) (lf 3473761) (lf 5973155865) (lf 5973155865)) (node (lf 103915996881045) (lf 9298140910026889052236) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901719) (lf 1044912086343974924) (lf 8120901719) (lf 8120901719)) (node (lf 2007219) (lf 891809489417191472) (lf 2007219) (lf 2007219))) (node (node (lf 10773348927599102173218) (lf 112161863598126) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 94905178124557991190806554) (lf 124804502519828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139652943790294) (lf 1153012774004375572) (lf 139652943790294) (lf 139652943790294)) (node (lf 136905641107641) (lf 891820483728162884) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550774955) (lf 123156845821996) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 1044959919260631078) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1153049058022850582) (lf 62129454243941) (lf 62129454243941)) (lf 1157564759124410592)))) (node (node (node (node (lf 335897) (lf 3293453) (lf 335897) (lf 335897)) (node (lf 103915728511147) (lf 138550143057966) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047094345) (lf 972878681226281016) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915977) (lf 1153012774809681952) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 125358016593996) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 17181728860) (lf 14698569875) (lf 14698569875)) (node (lf 925807) (lf 1044925280483409956) (lf 925807) (lf 925807))) (node (node (lf 14698373275) (lf 3457387) (lf 14698373275) (lf 14698373275)) (node (lf 135802505339063) (lf 9298194966416557129828) (lf 135802505339063) (lf 135802505339063)) (node (lf 51133398212635) (lf 7305739393590442262542) (lf 51133398212635) (lf 51133398212635)) (node (lf 7852564533) (lf 855785090444673080) (lf 7852564533) (lf 7852564533))) (node (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (node (lf 12685107373) (lf 846761398985261082) (lf 12685107373) (lf 12685107373)) (node (lf 123709958062240) (lf 1153024868632461332) (lf 123709958062240) (lf 123709958062240)) (node (lf 14020088513050675347548) (lf 999907975236386886) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2885804043) (lf 3326231) (lf 2885804043) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 119858847760436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 972880880249536572) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 8560118000500578123808) (lf 893003) (lf 893003))) (node (node (lf 1220629) (lf 3211601) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 720652911562194956) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722499121) (lf 855775194034716710) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103364831690900) (lf 3408249) (lf 103364831690900) (lf 103364831690900)) (node (lf 66524279136309) (lf 124803965648908) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057755) (lf 78071500242958) (lf 68725987057755) (lf 68725987057755)) (node (lf 7986798679) (lf 999900278654992440) (lf 7986798679) (lf 7986798679))) (node (node (lf 7046766631) (lf 117661435084876) (lf 7046766631) (lf 7046766631)) (node (lf 140200551833775) (lf 124805307826208) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076773038304280612) (lf 7231844335302459260950) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 14093884496544902398014) (lf 140751984623704) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1207006484530044938) (lf 3260711) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 97318524477583) (lf 119858981978166) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713499443340) (lf 1022425980218163268) (lf 112713499443340) (lf 112713499443340)) (node (lf 1958091) (lf 87967104892960) (lf 1958091) (lf 1958091))) (node (node (lf 963870386017198226) (lf 3277145) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 93091568025196665124454420) (lf 136354877866086) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118211661586583) (lf 1153029266142167052) (lf 118211661586583) (lf 118211661586583)) (node (lf 958515) (lf 1153022671488221232) (lf 958515) (lf 958515))) (node (node (lf 2885984291) (lf 3441023) (lf 2885984291) (lf 2885984291)) (node (lf 9150418326558640242840) (lf 140752723230734) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6376087639) (lf 6936696429023057936404) (lf 6376087639) (lf 6376087639)) (node (lf 13872496543863466164280) (lf 972880879779774524) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15637881001) (lf 139653010145376) (lf 15637881001) (lf 15637881001)) (node (lf 6778560579) (lf 124805576359972) (lf 6778560579) (lf 6778560579)) (node (lf 108203214782563847118798918) (lf 7010609507207108591638) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 141304359002361))) (node (node (node (lf 2214731791) (lf 3359031) (lf 2214731791) (lf 2214731791)) (node (lf 26941189365801) (lf 117660227125306) (lf 26941189365801) (lf 26941189365801)) (node (lf 7584096337) (lf 15234465872) (lf 7584096337) (lf 7584096337)) (node (lf 8389500973) (lf 8560081973902582349860) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877015) (lf 3391845) (lf 14563877015) (lf 14563877015)) (node (lf 9002839869819446395028) (lf 9150611993433217990732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297584074776) (lf 7305577264003856629774) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023603) (lf 999895880608383024) (lf 2023603) (lf 2023603))) (node (node (lf 125906229436579) (lf 100067638165556) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399648923) (lf 140752723279892) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690051105) (lf 792714903646765076) (lf 53332690051105) (lf 53332690051105)) (node (lf 136904835801273) (lf 1153030369411907652) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11745452171) (lf 138550008840236) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 1022424879364341808) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755017) (lf 8560117997202043240474) (lf 66527500755017) (lf 66527500755017)) (lf 3162371))))) (node (node (node (node (node (lf 1161964990027153418) (lf 3383707) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 26941055131685) (lf 9298140892434703007788) (lf 26941055131685) (lf 26941055131685)) (node (lf 126458200129735) (lf 140752723509296) (lf 126458200129735) (lf 126458200129735)) (node (lf 66527500738601) (lf 140747823874074) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957261) (lf 3211577) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 131953878499386) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461164236816) (lf 17180876880) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177901) (lf 8560118002699601379364) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563942553) (lf 3408231) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930791) (lf 9298239989218691383372) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930377) (lf 6493974567954688507918) (lf 136904298930377) (lf 136904298930377)) (node (lf 1728691) (lf 1153040263674527792) (lf 1728691) (lf 1728691))) (node (node (lf 1026919682362613922) (lf 123157382692916) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 9224227824150619963546) (lf 1022421579084578838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800609) (lf 828743700665794580) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445854497302006923448) (lf 140750642348100) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1646737) (lf 3260687) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 8265123225404600696878) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270277) (lf 1022439173552586808) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 792721500716531744) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026295952) (lf 139651667968076) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6241804357) (lf 140753059471464) (lf 6241804357) (lf 6241804357)) (node (lf 1040495) (lf 6789194543922755797030) (lf 1040495) (lf 1040495))) (node (node (lf 10805797005) (lf 3441009) (lf 10805797005) (lf 10805797005)) (node (lf 100617327796375) (lf 9298276037806919712880) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584816600607743361050) (lf 1153024868229808142) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16980549861) (lf 1153029269094957112) (lf 16980549861) (lf 16980549861))) (node (node (lf 127005875298467) (lf 139650460008506) (lf 127005875298467) (lf 127005875298467)) (node (lf 16980091061) (lf 124804905271322) (lf 16980091061) (lf 16980091061)) (node (lf 827491) (lf 81370035126292) (lf 827491) (lf 827491)) (node (lf 141304224719037) (lf 999917870841004112) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10403045515) (lf 3178785) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349415) (lf 136351522422836) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132727140421) (lf 1044938474623098940) (lf 51132727140421) (lf 51132727140421)) (node (lf 811083) (lf 8560136014899087638560) (lf 811083) (lf 811083))) (node (node (lf 12147957909) (lf 3391829) (lf 12147957909) (lf 12147957909)) (node (lf 12550824083) (lf 125359358771296) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 7231916387398939181068) (lf 122610110882003) (lf 122610110882003)) (node (lf 141303419363505) (lf 140748629082150) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 158331889188880) (lf 3219847) (lf 158331889188880) (lf 158331889188880)) (node (lf 11511308765289750265880) (lf 1022398488803180558) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389402717) (lf 140747018567694) (lf 8389402717) (lf 8389402717)) (node (lf 16712130775) (lf 8191210156016643063868) (lf 16712130775) (lf 16712130775))) (node (node (lf 7046832169) (lf 136353133035596) (lf 7046832169) (lf 7046832169)) (node (lf 139650796011694) (lf 1044959918857977888) (lf 139650796011694) (lf 139650796011694)) (node (lf 134705812644037) (lf 747680006884605974) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304358953151) (lf 1153049062854688862) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13758505101) (lf 3522861) (lf 13758505101) (lf 13758505101)) (node (lf 105015105904807) (lf 138550679928886) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436432455) (lf 1044959921273897028) (lf 5436432455) (lf 5436432455)) (node (lf 1663147) (lf 8191327234213792120864) (lf 1663147) (lf 1663147))) (node (node (lf 3825410071) (lf 3490139) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995733) (lf 138555109113976) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191327264458147414166) (lf 76971988615180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 855780692398161968) (lf 811059) (lf 811059))) (node (node (lf 12013854883) (lf 1409068) (lf 12013854883) (lf 12013854883)) (node (lf 34638710399019) (lf 1022407285298987028) (lf 34638710399019) (lf 34638710399019)) (node (lf 140202833862875) (lf 1153009475469443092) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905775456473) (lf 1153049060572987452) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3154468899) (lf 98967589650476) (lf 3154468899) (lf 3154468899)) (node (lf 125907840311491) (lf 1022418281623388198) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1153029266813255702) (lf 131407143297191) (lf 131407143297191)) (lf 141304358904033)))) (node (node (node (node (lf 1335443) (lf 3260681) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 100067235512366) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 1022420481854636088) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205353373736) (lf 6936714450018637217824) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9731956877) (lf 3326265) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 8855401027962940342330) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 680003) (lf 1044959922616074328) (lf 680003) (lf 680003)) (node (lf 16980484301) (lf 846766896073637924) (lf 16980484301) (lf 16980484301))) (node (node (lf 1270064574753816586) (lf 3178857) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 93696104730989123407855654) (lf 9298167939321234718810) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1117015867454570648) (lf 8560027918612425900046) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121131109) (lf 1153043562209460272) (lf 8121131109) (lf 8121131109))) (node (node (lf 56628540153895) (lf 117659958689846) (lf 56628540153895) (lf 56628540153895)) (node (lf 33539064504365) (lf 1022435872735952918) (lf 33539064504365) (lf 33539064504365)) (node (lf 12986944728738600517664) (lf 1153022669609173012) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1007707) (lf 140750642446404) (lf 1007707) (lf 1007707)))) (node (node (node (lf 109962438312080) (lf 3277077) (lf 109962438312080) (lf 109962438312080)) (node (lf 130304007577741) (lf 9298167915131978907694) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 855787289937690684) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 8560081971703559094304) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161191059) (lf 3293511) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 126458199326806) (lf 3959857203) (lf 3959857203)) (node (lf 6241689621) (lf 7969633027961332547596) (lf 6241689621) (lf 6241689621)) (node (lf 17114734831) (lf 1153018272770555942) (lf 17114734831) (lf 17114734831))) (node (node (lf 12684845197) (lf 3391859) (lf 12684845197) (lf 12684845197)) (node (lf 9076653869361651925158) (lf 1022399588180606988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 8191237152325639897102) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8523817079) (lf 101161244426296) (lf 8523817079) (lf 8523817079))) (node (node (lf 1035927981128999074) (lf 1835104) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 34638576148527) (lf 1022413883174158368) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 999880487445692436) (lf 1876195) (lf 1876195)) (node (lf 1153060609606975676) (lf 127550328897616) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13624369291) (lf 3178789) (lf 13624369291) (lf 13624369291)) (node (lf 61026184060967) (lf 8265123228703135580212) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 140754334220348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958125) (lf 882793493264105504) (lf 1958125) (lf 1958125))) (node (node (lf 1252047977019793426) (lf 3359063) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 31339638579221) (lf 139653010145376) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653084887) (lf 828739302619283468) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919587504) (lf 999890383050342438) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1297089471455625232) (lf 3441021) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 136901614297257) (lf 846754801915494414) (lf 136901614297257) (lf 136901614297257)) (node (lf 1826911) (lf 5903633724897170210836) (lf 1826911) (lf 1826911)) (node (lf 17114783927) (lf 1153029269363392572) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416524455) (lf 138552827412566) (lf 12416524455) (lf 12416524455)) (node (lf 13624713411) (lf 1022413883442593828) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 8191147084731138834454) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 140204310257855))) (node (node (node (lf 96216999387275) (lf 3211569) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010555477762724118670) (lf 8486529194683838267446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6375923727) (lf 124807858061382) (lf 6375923727) (lf 6375923727)) (node (lf 8389533805) (lf 140748226527264) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972893717) (lf 3375457) (lf 5972893717) (lf 5972893717)) (node (lf 101716973625493) (lf 8486484170782192386124) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 8191327223218675843084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 882802290162434096) (lf 2056437) (lf 2056437))) (node (node (lf 55528894341157) (lf 126455380754476) (lf 55528894341157) (lf 55528894341157)) (node (lf 94905178124558541550665754) (lf 1022421578950361108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160269373654) (lf 1153011674492731412) (lf 123160269373654) (lf 123160269373654)) (node (lf 141303956283577) (lf 999903577189875774) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959775243) (lf 112161729380396) (lf 3959775243) (lf 3959775243)) (node (lf 125357748953282) (lf 1022425978204897318) (lf 125357748953282) (lf 125357748953282)) (node (lf 9076843046387410583718) (lf 140747555340310) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141303956250849)))) (node (node (node (node (lf 204817) (lf 3195149) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 119858445107246) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286981) (lf 1022425979412856888) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803303) (lf 1153011675298037792) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879456909) (lf 3473723) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849705) (lf 117661435084876) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 124809468690524) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 1153029267752779812) (lf 1957999) (lf 1957999))) (node (node (lf 14698111123) (lf 3359083) (lf 14698111123) (lf 14698111123)) (node (lf 101717107957911) (lf 8855464099248444571744) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 792711605111881742) (lf 1794139) (lf 1794139)) (node (lf 1024117) (lf 8560136028093227171896) (lf 1024117) (lf 1024117))) (node (node (lf 10847144912192706764834) (lf 138550679928886) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1423205656064114732) (lf 1022405086678351898) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 141302345490593) (lf 7969840197942238478356) (lf 141302345490593) (lf 141302345490593)) (node (lf 2056411) (lf 1044943972181082182) (lf 2056411) (lf 2056411)))) (node (node (node (lf 2885787659) (lf 3227927) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884109) (lf 102266661453876) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980291) (lf 1022425979681292348) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052578913616040) (lf 828750297735561248) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013756563) (lf 3490125) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 139652339056726) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262308438036) (lf 1153002877862707212) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 17114718383) (lf 1153022670817132582) (lf 17114718383) (lf 17114718383))) (node (node (lf 12684796045) (lf 3539315) (lf 12684796045) (lf 12684796045)) (node (lf 9076653868811560468630) (lf 1022421578413490188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 8560181040999756775438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8523800679) (lf 972878680756518968) (lf 8523800679) (lf 8523800679))) (node (node (lf 2751782949) (lf 2031736) (lf 2751782949) (lf 2751782949)) (node (lf 105015911309487) (lf 1022421579755667488) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139018789) (lf 8559982887014198624278) (lf 57731139018789) (lf 57731139018789)) (node (lf 69826438225983) (lf 140753058463824) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1206988890464952330) (lf 3162407) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 105015240155307) (lf 102266795671606) (lf 105015240155307) (lf 105015240155307)) (node (lf 112713566560397) (lf 1022435875420307518) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 8560181050895361425440) (lf 1941675) (lf 1941675))) (node (node (lf 118209782145171) (lf 3490135) (lf 118209782145171) (lf 118209782145171)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415255) (lf 1153024868095590412) (lf 135804250415255) (lf 135804250415255)) (node (lf 974965) (lf 828759094633889840) (lf 974965) (lf 974965))) (node (node (lf 123156108083344) (lf 3359103) (lf 123156108083344) (lf 123156108083344)) (node (lf 833265998702641304) (lf 1022435872199081998) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338135) (lf 6051252713483388846100) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 103360267681852) (lf 2039929) (lf 2039929))) (node (node (lf 15637749925) (lf 139652607492186) (lf 15637749925) (lf 15637749925)) (node (lf 14161633475) (lf 1022424878559035428) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 828744800982728726) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 9445881521099733975230))) (node (node (node (lf 11678113930) (lf 3375413) (lf 11678113930) (lf 11678113930)) (node (lf 8781505959783715618958) (lf 9298194941127789690934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223437) (lf 140754334302278) (lf 6510223437) (lf 6510223437)) (node (lf 7315693645) (lf 6789194542823244169252) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893333) (lf 3490145) (lf 10268893333) (lf 10268893333)) (node (lf 6936804533563976614036) (lf 8855446073854818779212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769431) (lf 140746884349964) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 1153030368069730352) (lf 2056439) (lf 2056439))) (node (node (lf 125905424130211) (lf 123156980039726) (lf 125905424130211) (lf 125905424130211)) (node (lf 105016045559987) (lf 1022435872601735188) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843297) (lf 6789194534027151147028) (lf 1843297) (lf 1843297)) (node (lf 141303956185305) (lf 891820484533469252) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11611234443) (lf 125355869110316) (lf 11611234443) (lf 11611234443)) (node (lf 6912811079) (lf 140752723427366) (lf 6912811079) (lf 6912811079)) (node (lf 66527500755045) (lf 8560009910810986151962) (lf 66527500755045) (lf 66527500755045)) (lf 1157564759124345056)))) (node (node (node (node (lf 598041) (lf 3326221) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 139649654702126) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047159881) (lf 1022435875017654328) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 6789194540624220913696) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 797232803100295312) (lf 126457528238156) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 981902380672499858) (lf 17180876892) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584210991) (lf 140748494864420) (lf 7584210991) (lf 7584210991))) (node (node (lf 120409073868947) (lf 3506539) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 9298240002412830916708) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 828740402130911246) (lf 52232909840411) (lf 52232909840411)) (node (lf 958517) (lf 882806687403638840) (lf 958517) (lf 958517))) (node (node (lf 100617059377319) (lf 119859250413626) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021037) (lf 1022424877887946778) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564909216) (lf 855765299235373076) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 14020088513050675347516) (lf 140750776664134) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 9597722763) (lf 3162395) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 123157382692916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 1022435875286089788) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 1153022670414479392) (lf 892971) (lf 892971))) (node (node (lf 3556974613) (lf 3244369) (lf 3556974613) (lf 3556974613)) (node (lf 12550856883) (lf 131956025983066) (lf 12550856883) (lf 12550856883)) (node (lf 52232641372183) (lf 720652912367501324) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129454063665) (lf 855775194840023078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103364831690892) (lf 3424633) (lf 103364831690892) (lf 103364831690892)) (node (lf 66524279136297) (lf 1022435872064864268) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869901) (lf 999877188910710798) (lf 6241869901) (lf 6241869901)) (node (lf 7986798647) (lf 1044936275599786040) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288670245) (lf 119860458373196) (lf 3288670245) (lf 3288670245)) (node (lf 105015844192430) (lf 1022435873407041568) (lf 105015844192430) (lf 105015844192430)) (node (lf 107598678076771388835266596) (lf 720658409120333846) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 14093884496544365527102) (lf 1153043564893814872) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1207006484530069517) (lf 3309863) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 131403519221927) (lf 123157516910646) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062962225558880396) (lf 124807723745348) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958059) (lf 999887084515360800) (lf 1958059) (lf 1958059))) (node (node (lf 117659959230615) (lf 3359067) (lf 117659959230615) (lf 117659959230615)) (node (lf 103916265447603) (lf 138553901154406) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653068487) (lf 891789697402585100) (lf 135804653068487) (lf 135804653068487)) (node (lf 974947) (lf 7305757426680649449520) (lf 974947) (lf 974947))) (node (node (lf 11208532131) (lf 3473791) (lf 11208532131) (lf 11208532131)) (node (lf 1116994424628641944) (lf 140754333843470) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 69825364451415) (lf 720657309608706068) (lf 69825364451415) (lf 69825364451415)) (node (lf 13872496543863466033208) (lf 1153040264479834172) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8560118009301034123428) (lf 136354743648356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167980613) (lf 1022439172210409508) (lf 5167980613) (lf 5167980613)) (node (lf 108203214782563847118798886) (lf 846759199492243478) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304359002353))) (node (node (node (lf 3288473615) (lf 3408183) (lf 3288473615) (lf 3288473615)) (node (lf 26941189365777) (lf 119859250413626) (lf 26941189365777) (lf 26941189365777)) (node (lf 7583965201) (lf 124809468690512) (lf 7583965201) (lf 7583965201)) (node (lf 7315497005) (lf 1153018272636338212) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805780629) (lf 3424613) (lf 10805780629) (lf 10805780629)) (node (lf 9002857884217955877012) (lf 9298185946023162839116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 666610815545278478) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056419) (lf 1044931877553176624) (lf 2056419) (lf 2056419))) (node (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911276699) (lf 140754333892628) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018385) (lf 792714904452071444) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445854497302812360920) (lf 972885277557784644) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550758563) (lf 139649520484396) (lf 12550758563) (lf 12550758563)) (node (lf 127008023044291) (lf 972874283179769904) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 1153024869035114522) (lf 66528037642341) (lf 66528037642341)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p36177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450e4a38816a2830c2c83f513f820e44da89ec65b0d9544ee32d86290d9544e60848780a26f026401751358a822bb2899c8c5096544c6428880aa25f121c46d8939117d44b614e802ea25704240ec802ea2531e543cc83c286e307941c98370a24f0a543588274a24b3f6c38b863d0f39448e24a912187aa100288fc0b1223b03ec06d511ba20614d4334849d093644660fb81f300293f7e1ce8fdea22f0b1c16290bea19f1e5435b90cea22b1e543a586b30fa920163c883b11009403e80788dea1d302640ab5091a1d21f52469c94111a5226e450889a921724ac48549578f220ec4848489192ae22443ddc78d0f761b8c1b648f191e2163a889d01512914446361827b04e1443e24985510a41443601682a8a21742e43345109929a23c22f0c5a90bc1441e39b86a10f7144160498072a20719843818534a2030fe42ee50ff83b20d8287ec429005d43ee2f986caa1f31e647e983891faa0b1416390c0a1ef1a0c3fc50078f321ebc3d886f5200d20fe4a2883ea1eb2134407c80f00413f4e3cc866703fe08047e950f39096222649c8888911b23b444650f18926130a877c79907761f62876c5e50c6543ae34286caa1d31bf41c150e78d361ee248ec91d0c99439635787d2a1c71d343e948039006252a870c4790d89437e0fd8668a1bb42fc33450db8f3207ec1dd86b70fb61bf41c550d78d26435a86cc1f5073a435e034823ea0fb256446f47bf8f1a1efa7ffc6a70f7d23de3cc8ffe900b1cec3de450f900a23da285c02120fa0d22276c4f309850a96285802b0a1d0a8615280250541139e27686fb09cd43563c687370d421eea869c67b0f4b1c5c3d250d18fbe1f52867c3bb0fa943361de87d4a19707440e585d0922f16c42da81ac900f201c48b864ca19319344a48959122d239e40288e6a18f19ec2a190c58ac21e34861879d1292201c46f89571fed430e2b084350d4e1e3436b86db0f72403429048e1929a2382860c43f087a005285fc43b086e0052806d00d11c142f61cf8691047542ee484895ca17316cc2da8014a16f1ce42b187b8a16b254445ac92b116942ce34787b0a1631b0c857c94b129a2492856cfd7124521a6339909b0d8621a44ac8922a1571a4c82850a9891a14fc29050a78d3642963c687baa14716bc39386890ba142860b382bf0365427e2d7868d20a14276843895692132504484509b83c60a0412a435b86b619322f0c3f90bc14266485892b11a9425e04b82a6a12b1934472892b1239424e0348240a1230ac41b644738c7e192c362824908e5423e24584c08f731e343dc508d91be2564459508b82120d82844c8df210f25644a4486b925621aa842c1ab0d6a06ba841c0a9019142060d586b5115941fe1a3802120fb222c407c921101d41ee1618709016a0cc22f1c3cd0805097e2f1825f035941e60e5815f030d0c0618d835685ef0bdc37a8300a0ef073412d81aaa0eb251c4244113892a14c2088c11300020442839c083028d41c605780ad0e1141be15c8382a0db03643aa80daa0d70adc1984fcf8ea63f3a834c6fd0e0e1392832c0ab07aa4192267c4c7099e1c22717d0691c3e07247175069838a071c71e506781724196295849ea0c7040401744df8bca109426f45e78b62179c334506182be06140c1872b05f5417e0af8184a0bb16bc2d983eca0b741443348797024541660e681cb0475415682a8e53082a398282bc3d30801099e133838102ca080a82ac41d0832393a7e6cfcd080e414e210845aa0a31e640fa8668a09f0424215904ca07b07c481e504d839e00ba825c3bf0d6e0f0a824c1c50685411e095812f1ab941162968668a08707c43499041887219a2811d023050d40fe4a3886e89bf06bc009840489b3137c26c8708a07b1ad4139503b884a00ba81cce750d7e398a81bc22b055140d66b387cd1ac540ce71687cd1c6140c62d887950e961c22817c35f06ae1c9417f502d824a04a417f502b85d60d5a814c6930475409e098813505fd40963bc86c906be00ac31a502390de21464a38850915b072c4565021820a055a456c15f035d22664a288ac8a4b1e2c4488899100e20144a488e70a46149436d863d0f45407e38b878d0e72122c80ed01d0f4625244038891125a0db432486eaa03b18ec31f86eb06da406e498894111294066011850c923f22dc3268805123d405e24584f3098140564ac8890a0271e34158873b06ea3fac3dd50119fe21632807c95911dd4036401895aa01711dc21884529fa33f4429b50098f1a0ecc35481e90f7e3fac1b84fe78b4e1c7433c8fe6a00f195c1c1500585720bfa801c4f30b1940062d785ce9fff0e141c386f50cae1eca7fec837127220927fdc7550e113fe63cb84390a693fde3c686a7086a1ee437085209feb1e4c34784390f661bcc29a4ff3884e1dfa7f8cfd711dd3fbe1f380149fdb1c6433e83950f3d3fae4ad8893929a224a7f4c2af06d93f9e0b785be9fcb11dc2c64fe3885218d27f0c78d11be238440388031292256c3ce86390f713f7e0fa83869fbb13e419e875e92330afc1e3435b929a24621acc35b00520d627edc78f091a15042904fd9879a108439183ee9faf25644ab4fd58a6a1c1c1c44fd38a6a3f4624d849d00293f3e2d886b5035217c27e6c3d308113f2e3a787da9f93155c21883f908e118be0118029055118b6316802d0c5d) (ReplayFast.packedGroup 6 0x421e1e68404a0ff03c483f506789ea1d6a496c4331259419638e9174a08f1e5c88d44738d5611ca80ec78b203940de2d49098a0571e2c8924869850221a27e8c7971fa1409639e9100a0271e548484ff783b240927eac7991fa93fa62b08ff69f930ec48094ca58d463f225afc5a9232125663ca9086929b1e5486649478f3232924a2c7911fd125062d48b5e927f076489b43718f220dc249cc78f221d0c0607d8300926f1a7c84d49358d26424a499c79521a124b63c790a89257131c8324929824e411a490c4c720cd24160ea902a91fb025c81b45bb8b4e16ea2eec5a90bb91ef63c687bc8bbf16a42ef48c7929a231a47cc94d11f920464ac8810919f256448248c192b2233a43ec95910f9001e490800690bb248442e48539242214a40dc921103521ce4908872904f248441348a792422302450c939114d216e49c885a906f24e441b482d927220b2441c8a11105219e450886691af23e446b48cd91f2233245bc8f9116d2476495891c922b24ac49448ff928224fa43cc94110f123264a088c89157250447f489f913e22aa489c89f1229230e44f88c29163227c45848ed91da244a43ac8ed10e9217e476885e90ab23b442a47ff928e1ffa475c94711d522964a388a49083251c42047fd928a1ff242bc94510ad1bae49b86ea923724d4375481392661baa408c92d0dd5193648d864c8043204c010480b90220082404c80b004120064048020800f200400347ff8ffe001a8d2c3e30cee1c6c22a80530482468e0b685be9fff1e347ff436d8f220db21bac79106e90dbe3c8836e86e71e441b9479d8f161e723d1c78b0f451f063c687c08a531e3c29445218f1e1482291c78f0a45149e3c785268b7b169c2de45bf8b4e16fa8c0c5b3230145c63ca917099131e5464450d98d2643627efc7991fbd449e0f89126a1cb1e5487250ef8d6e43ba871c79521c5097e0e6825ea103072c84050cb8b5e432a85ec1f5217942ce3c990b2a16f1a9c85b41138f2e044a837c79920dd417e0e5905e84cf013413344df83a2137a3ebc7950fad1f563ca87d48fb31e543ec47d38f2a1f4a3edc7950fb53f2e3ca8fca8a671e5c29945318f2e14c21c5c799071514de3cb85368a5f1e5c29745358f2e14d23d7c7930f5d05ae2da816a87b316cc1ec45f18b6217c22e8c5af0ba117562d785d48bdf16c42f745ed8b6217b22f5c5b10bd517a62d885e887071e641c143858f320e121c3c799070d0e263cc83889fdb1e2c7f645d38b5e174a2ebc5af0bad1ece3c987b28f631e4c3d847ad8f261eb23d5c7930f55173e34085cea2071e5c8814cc38422083466147fd8ffa001a8d0c0710092012c334519f80420304415880aa33b3c4478387591db9466e5718a1d050227f28ccc4050b660f5438451978cc608040ff87090933125c24c8014a32b050c09e9193808201aa8c8c6a10bbd463e1e98402a31b1bc437c877ea317012c0394c778b6206a463b51898e4616bc2e8878103aa45f28c3c7230c421dfa8c2c3810cd138ee33c816f04290d461a88e3a9ca339442db8e108f13139c27483d508051e1e3c386ed0f11460e8ad85a4a303108c21383d8a2b7141c8ad517f8dfa1bd48bec77f0f0204241ab4e3b869e00ba709cadf07f22ad26d0c7490c560d3c3c04d639c26358c16a8e3a9a0336a4680846b1b4145ee7eb88faa2f316a4352873f22f544260f483b322f1252e884894aa2f706442ef51798d5222463c58890a2ef03b483f51758b4e23ec43b85bd05b217cc19c8780a2e71c5433a879f8f161e7a8b8c743191145be3a190ce90cb24ac432516d9d26367416a8f189fb710d47ed516b8b2a055a8b4c1f504811e863c587a09fd307a47f44c778c2e1d1463b421d843a19a28b3c6ad0d99421e1dc8c8891231e7c8438890917724ac45d51658abe1ee28b1c2c90e1124063c881e9075e0db243dc901125621ea8aec8ff1282218a8acc41b2261406e80d86eaa27b0fe47bc513b836e2fd2898d1590041329612c826107153256010915900bd322635787d498ef1ab42f548ef8a8a400a46fc8df12b223bc2c64c6ba11a113a5e5c7470a021dfa2e7c5af0e4618842e74b95925624025bfca69141e0ecc52b4b5f8d421772406c939101a008251bc9730766266246dc021226205c2380c8ff1282253a37bc6ef0dee44ec89e862b0cb61b448af86170d761d5c6448bcb01162d7c3c18c95083603cc2c58701080e28dc63b8093005e418c07d8b7f22ba2e52380cc89192a106c38086f7097213f446d8939117e121c6358a3709d6024c650c0fb005d31ae2f18c6b088e32825afcc8922c61414017809316be28dc23684cd1949458e64487970f2a101c51b8c77012611a40178ca50a1215b28b0c25b0359457e89f91370f05457604f84bd11b313f406788d910672514419515b8a1200ba89bc105226d24be4a6892f0dd528de6448c7708d62d7a4f6ca3713da0e444f34a3787260e5451b514b829240fe8a588369057251c4154817902e40fc1475159a286202a8abc84b02a12bae2a58aea961f027c0674af98a822ae257acaf50a7214fc57c4af5961e151457a515581fa036283ad075102d22064a08880a2a71c74498c94112621baa8a8c93911b5453e4238821928a20828a6c14911b6452e49c884aa2930f0c1385147853200ba84cc73d098242642ee5145917a)) (q (ReplayFast.packedGroup 6 0x1954333823aa6cb1a449b1c7290f650cd60e080e7101d0cb619a86fd06594d861f9850d0a22189c8ad535f9216204a9aec85703294c76047931ca6b702dc3845359802210029abc163030d4d562e48186a6a7172c31b53518182000402b534f89aa036a9a6c321062e1c229a5c3270e11207642a881ca693172c1f75347a682016a9a2c00100b14d0e0cb8857109d421e1e690870c260fba9a0d14310454b9e06092e7019d4cfe12280709087029c08780cf106e210a99ed14300b14cee01a80572673043c41f8814a66f00fc0478072a66b1c1437c83328f771e44999891d112e257c3dd53338dbe1b9c998d0a5265f3fac1b6532d83a6061a858d0b10f394cae0ea8184a6531d2419753278e2e151c3d0532581324082991c5cb07e54c864f68a49263f27f41c78a88a63b00fc0354b0d95be151c2a08b0ca63723fc3ae53198abe232a98bc49f0e114c5639984f70aa21302989c6392149406e80d8944a623204449d501d85624072987c7010b754c3605380cca61701fc03e8e26a613040417683609a0f022c0408d06a60f106c640530582020bfa981c31b01bd183e40588ed0c1d4c0618d80fb06bd4bfe33e87170f3d4bf67158f030b163bea97dd1fb0f41250639b90d521762502843c421210d4be647f895ca5ef056c0b852f5844e0612979c31904b6442a978c6f507114b4e15f92d2a5df06bc13952ed81f2037a975c09100e94ba606092e7905620d2972c6a90f814b8e1569272a5c30afc19852df8386203a96ec3bb03f6433c37e838aa5b70afc1dc92c325894b661c283870dfa197c3ea52d78cee4a6a96ac023054d4b4e1db81fb07154b46219845482430eec09052cf8e421dfa957c749255d4b360d48336a28b021c243914500b54b2e05880daa5931b843218520a3a70d348e952c783ea0e741c152c58e9e0ee43ea52c38cbe0e2a960c6910f594afe15f8708a55f1c9495752bd885618da95dc16f0e3a16f295cc5a712614ade1c88944a3a70adc8e9494d8e9e1adc4a652b58e421e0a959c73112614ac616081aca55f0d343c152ad856e0d3417c52ab83e208fa954c1f104e94a9e3958708a54b07c433452a38106017a950c16f05b14a7e2468522a53b1adc1dd87daa5370f8c2df529983020bfa94bc39b20dd49c61cd9270a52b0ae48cb906ea5270df438451d78e56475a948c79d213a1ef2947d19707114a363a88708a5171a2c944c72b200148be391922e8c8f191c29052758e3219f493a48c7918e2342943c7430fad4a1601f8014a50719f43ce52818e8a17c293fc4f5096149f633d91d4a4f703dc06c52798302174293bc7510bd549d61ca87a2a4e716a439f8930a4e30ae41c2526f8be617aa8f6c33d23d949b64088948a4d7022c87ad0f5028d49a601680290a2913b624584eca37b1c348de52678cce08fa292c52506dd499607e80dea217073c0d841218d6e07ec809411f8242047c1c0910aa4c7041c28a802702ad498615c82faa3df0e748f74233846619a292fc0f901b149760c0868d0bad496e34583eea4b3047487c5257887248d292ac1e5071e0dca929c11d1ff14946348924f87521eca926c48b0961492e0fa8382a4930ae43845247871207ec1e352458d2601a423242cf919223fc49884b3059e1d7a465c72f0e1a232a921c8030f39490633a87150f3923de1d088f68093012403b523f83ea41ba91ec17904753f862468fe0a47710e4297522f8e8a48ba91cc3d107d548de3a586b30fa548d6349806908c13f8638b8541119740ac7f0852112b6232a919c79d0c721ee2465c6430f7123061f186770e36122c25888cb118a2e5446085bb098248c62f983f50bd148be30992238bd217bc32786b52196488c0d5522d89e21d6a915d09d0f3d48a635a85e8a44f058c0c15225919a254a911c15f0ba146ce1e684008a9315248de84772366254a910c79f22260dba90fc67709e61c6c245854507c64876258844f116a232a90dc6b30e96108c90cc42b0bd1485e359874b0be217a490ac1d10c6d484e0aa85a4a423150433a90c49cb339642358d0ca41f07440d5520d8e2e46f2905c89f0041482634487270f55481e812875b240b233c49d52038d160fa48005201925e256a8e6c689239947661f191d8a3ff011c03851fd8e4246ac2158782a3f7200c49e51f981f603628fbc1090a2947d639091b0a3e7077431851f18e1e17dc3ae51ef83ea0e22478c53d09e640ac47851ed8ebe23fc47151eb87360e228f4c1d906ad479e405885f0325479613a827703f206ba8f1c1fb070547860238076a3bf193c80051dd901621d414651db8bee434633b90d0a3b314fc8ba892ca3af060417c51d5a1121e8a815c8e1100640aa8e9c72505f5474606891cf906620028e6c7272001472e0239104a393011c03951c78d6e47163a187d2a3871adc87151c18d6e1f628dfc4b1119a240a8dec549237719ec3ce4ca588ee32928dcc70d236f19ec2a191af21121e728dac4f90a7216328d9c50f0b19400e2a39002a3631a3c3d551af8926150c2198520a35b19743e951ab8e421e028d4c1db0c61469e2469191886a14828bac4b11192238a89bc0b101b1449638884f90eb5446e4058875051d443e2b29101892a14ba868c3e30b75433633a87a2a15313dc3ad509b83d20dd284cc1db0c6922e645c909391a61302848c09300e9) (q (ReplayFast.packedGroup 6 0x2bd61d2936495d70f441f8426584ca2bd42a38aea84cb150457a425984b20994334481d897a033a02ec05d103a4bdaa5fc0a105aa0302a4dc1bb29354d4e2149352a97b172483c54bb81fa134406d54b9901622341a154b78826176c405885f032d52d6014802d07de004406454b38026003c1f7802b019152c6013802507de52be0098186a95b0394053914b019952ae26d80b501b552a60589154a033009c80c54a7836e056c0ba51b583ba07542e851b3884246ca3b7c2f30ede0d828a0c417101d416601d806c98b71ca43938186982741648b08331035d303e02390b897d70d345cc4b87891a46d259bcc5b166e304c5f58b870392020c078914096d326ec4cc83b113152d9e5b38bd1181e0b5c5b44b5580fa2d52a52c6bf1779528e5b280ef177d493e34886f1249d5286224808700bd527e16980ed01815276071809f0199526e1838342a91b17e45684b058b6252341f18b050bea2c0aa46c5ff0bee0f8c580513ba91a319c20a8c80979b2f3489d8be0a9330b5c97b54978d9218b2a4ac0f301d62ddaa49c31f035d52460479454a91f020c996c03500ad2f562d785b526592d9e5ea8b6d05a22d9a5eac2d305aa2f52982c359260a0d7a5e6c1c3037a2f32a46c41d0832317a46dc15b11b5522e041808b16795226406880910324d464159350a90f0984153548585de2e62a2ac03f00e1300e35f945497cb2f9460181b917e92f960e381bd17c9515e2119456a90704242118514a903247444b8372a8ff0094011836095bb00ac016836094ab31f435f8c0094a717d456e4a5194a629442fa8a54a8fb01ec407547b94820f8c51c5479810600d402b9477a0ea0522a3ac84710660332a39c40f10112e662d785b528992c665cc8b150bfe2c625ccc5f70bf22c5a5b1cb9b17320b545b154718b6e2ee2a37c0e5019d446e044911aa8db1be438185b10b66100c2754c2d994e324c3ac8c2ca8d710ac31954698b123202a33c6f90e0a16c42da81af035a0ef419854658f9a1fe2a28d463178651445df5463a8c6162c2c48c8ca8c731f42c38c78a8c316bc2da81d7030d517e63484ad1925148e2a884930a45517614e86d0a8b716bc2d983eea8b323b440554578b6216cc2668404a8ab09341445453a286015aa28c5851779513e0d68332a89b07540c3544b97622eac16a8b64a8930a5436654478156511602090b8a88716bc2d89441805600a4318543f8fbe4392a1ec3a928771c9c3d954398236045c00a54378d361cbc85252798e5649e2876c42521d94126405888d209150d60b382c8a86741e4a1094318d1a4002a17c0fd09aa50b62118510a1db0744876542b879a0fbaa14d39b01b1509e0a78849284b20ac0605423839e06ba9a5d06d26960362841c0f7210550860af8182a83f07340ed85eea62b124c98a42c5858a07fc1c1520f8be2483c2f4541d8bae075c800541b8d160f9c2eb53b18e1e4ec2a0cc09708bd505e21c85329fa3199c0ff82011fa150561dc8fcaa8271cec852541183aa062a93ec00f030d46be49d875e8a8746bc2a1927c8dab48ac3dc46d38daa193c36950258b524092a07c0f901b55036383852b1fa60e2aa05c79d211246428dac8df2321403e80791b4a8131ccc29e84f723f71e748fd875aa80f0ab43a08810a80b003c0d554038ad61f6aa00c7210fba46c29f0d3e10d81481e34e85a90bf2481a9ffc0fb01bd4ff64678948a7f7254448a86c0a7f3125427251658e72459287cc52b21f1455e4069156a57f1d2495f53f78bf21d6a9fac5ff0eb54afe3cc92bea7e7257447f875aa7e33f5c88353ef9136258c85253ed8aca044a9f5c7df0f594fa60e9829ea7cf159491d53e5810a0a1c02b914310dd4ebe9d7875aa40b1d6c90285dca7c74294322836c894b21e447f893105b612943af53e191fe249a9efc7510bd14f7615f8382a7b7184435686caa7b31abc87153d7923a204a9eacb9511c94f4e22a93d1916e240a7f9c3f308523fca9e7c5670fa54f360eb818aa79710a41f953c98fda46c29e3c3f9216e158c4af88bb08e14f1629e919111ce254c3d253c38f2a1d3c9e0c2b70e114efe0f2836ca77b155488353bb8be609ec36153b98ea61c229dbc15f03554ed60eb8630a7671bf417c48f991f2249298dd31b12b94ec62ff85baa75f23e449e53ad9fae42929d5c2bd018a0bea312c6270c4a00ba835c749069a41aa9d4c71907221e7a8d1c3db23454e9e08e93a5892a3fe293cc68d24f14a563cc9294a743151c38b879c94134e8407e80db22aa132c192939e940f282429c8547140d4e8e315802e941328142a08a08a74302cc05a939f8ee21d9c384539d84a6064a9cdc0b501661c229ccc00f0016024407c8071034603629cbd38d10014d3e07e934ea503193c32e845e88cb18c4940863688bb119432a845ca72b0aec1608356a7270b140ff8388a72303041a1888d10614e3e34685d0a71b215c99f8192a717021c40053898cae199c230538785de03229c2c72b0bad20f6458883ca7071acc3ed4289901621d4144535da6ba213a9c0c0290a254d1e019934700d94dfe0118512a5ab00a496a537d819a00140c9537b8afe15ec7de5379884a101a9bbc64f0cba11829bac1070a254dce35f8fc6a6e3074c12050b18cde42c29b7c41310194db601682a6a6d70adc99453698ea61ad40d485eaa6cf) (ReplayFast.packedGroup 6 0x3c0c6bf84ad1ddd575e34386d0a7671bb49d9523d83e648f2aeacb95122a16f410686c2aba706a43a99369065e17cc19c875ca7771ad413893bb0bd557462b491c2ab8f10e4342811ea60b19d438a85bc8337573c0f982bb02f205ac1de825b03364d9cae3852f0de64c12ae7d5cd287214c4299849d087e0052ae6c49b087a14ba855c4392155483e00983d5241d572e15c91eea34701a49c4845d234624d2ae3d5c70e0e14baae4c2f726ce08e40958534ab8f14cc29786f309360be40bc9438ab8b1a1cae1c1f504754c6e98d9436a90307a43528791290157060ee8636ab7f1f943a187d4a2231ad49b481a90be64442adec1f527b956ee7e7951526d14f9e38e85ff2b6d3fb624a93e692ab1ec43d7864f0dda1f52433c39503c60a047f68e3b10ce2552915d22b214956e69d49113256d4efe157838f277d56de19e87350eb9565e15f9596a74718a49d15361884e4d82947c799251d047e3cc811eab5f1994ad7405d836e0172a5bc1bd296d01160808044a78b154c9e2539181da4e42903c73d240d465e3cc9196a7df1cec9f741f7874607da926c717249954160539504aa6706f4a9953b9922e4ee2aadc72f2ab5531e01d94c6ab6b03940a453c78d4e4f1a999c641266523c62a888f0a3b31c6c8ec48698d3e21a2830c1cb20c1483e359920ea8271a6ca0955ab8d0656aaab5c3a92ad552fe07694bea54f16bc953481d81d2207202dc08100b552660db94988edf04043b750878852421a815c541205547c639891f0a87b1a2ca1e55a1812e5682acdc0fd2b35549e0eb9526ab0f075cac35363874e4d8a9aac1d726a953460ea94d0863b03dc18e535383ae4d4aa92c1dd2a49533621494cca76319b49d855b38d1250f29c3c101270d4dae1a6936aa04b1a8c81253db8d024f6a97ac1d325e94c2e040930a9a0f0234683530381f64c0a5afc73716bd2c3e0718b0ea2c307348b049338d5e24ca490c3d1124123f60ec88fc92b31d3c4ac55b18fd647d29dbc1cb276d50ae210942aa7071d2c9c1525d8e56497237bc6530ded42060af90808bc710842f153ef87624fbc4ab520f8e96483aad7d35b009e048aabcc2bd2af156b685f9117022a0e22955c295255556ae1d487df0f6156a61d487b0aaeb226c4aa87a0a8371d0caba46238c46480a0fbc72b030224d4a0d81f703e6005415e80c505fd18e631c863f2661569e3a985f0ab4b10ac28a55a3824a04ac04d55a183a6089c154559f83a6060aacec1db0c6d566e26b80dc90ff24bc43f830eaa930facaa483eeab33106c0468800ab2f0edc8f7829eab2b1a3c3d955278852549aac9c02d004e089c97a800b00d556463a885eeab1f00b401581ab001e0372ac6c0e910194a260c192890309562e0168027053e1ac415455898e461742273c50109cd4c8e2149322ab0f172c0c35585a0be50843959202ab071a1c3675217a42e18b2ac0c64f0cbe08eaabfc873109955f6027804d0cd155ee2219512aaf30aec00a55778e9a3222abac7e321c949263cc9248aae747bc82895718232045485c51a181264682926c54b249955be218844ea6ff42bc36249d193a215744eb4277804e4dfa137c2770cbe09baab6c61326d150ee344943aaad74b1c34886f50f6555a62998535092a15caab3d25b08c1559615f91e2aac702448e45561892a15ac297555f8e7a13d4903555d8cde4ea2aadc70d0da9556635685e8a06f0fe42fb9036aaaf41b4a558708aaab03ec18d80d891bb203c46e84fcaaa7022c8ab5551a286541aa2cd4590c194d6e05c935aaa9f112caa5c0332a9554ce1299532aa9b00a40128156aa9701ec02c55498d161742aa3c2230cd155160ad8192aa8710544075541a8ee0162a9fc423005d54f607290f4aa771dac3ba9070aa7322c4010553788860162a9ac7cd0ae154ce2ed8198aa631db43b2939a9a2711ac689552f8846041c26685950a1954b601a808722625432a95c00900e520c60608831111a0d22a94c42b2981090e3ab8358847308e432b8242907b20f41fd54c1820e53029dcc00f035606b416193b8aa4f172c319552582121df41ae5523835e42142f4552182120d7aa8fc42907dd54762128404aa37060ca188186aa3304243be951788561442a8ac425080151d6a3a8146a9e353c406052a7856e4a9aa89c3cd08420faaa88c4270a19543e4a686b7222a508c138550d810e112402c550b810e54262258058aa0f00d402c550581ca452c067550383ba00baa80c1070122055aa7fc0e7039203341a394fd911a20eaa7dc09502ad53e60488072a9ef188434086cca9eb4e6c06d54f3828e43cc1a354f1905621240a354ef8a32274aa76c0fd01b545c63f19170a9d7145c2b754e988461002a73c84902a10c7605480da862b0c7418a8708a9cb075c81d54e38e9e1f5aa70c1dd06c10bc60b182c885c30bc41708708a6a3450c9a854df889a0162a6ec023004e1452a6dc023004a0c5416f8356a9b34e6ca5d54d7879e0fb2a6ac7470e8a1012a69c62f03e24b52a68c2e1030d0bce0ee8632808b032417182f30e11010e02180450cd1533e26894c2a99b172c1f6534988524d22a65c25300d950860e59420a993212c0a354c7849a01b2a62c025005a01ac00683ea80b700cc224805aa8bb1a1ca2e54c381fa4b2aa60c095005d4d96421810f25ef005c422881b00b1)))) (q (q (ReplayFast.packedGroup 6 0xa548939337047d5c6eab0865d2dd55c669e586ceae2f1d3438456f5adea412cb7557158d061f7c3d54371a2260dc2172c2e50e114f4e3eb93d30fb55c4e24a856b0a6d5c4633385348f771a9c21887baae1f080c334570d8f661954ab0563d8d6e500e3a69402a7a71abc3fd50f78f5e43dc3d951a5916a2e542d386772c7a469294dc67707c61a0c3c986b1052a4a940f8842f26ce08fc0b6805327a64a6ab85cdb31f7a12b47c751a78ac2469ab84c93111c2191a375c78d0dd55c1e35490a4ae0b0474a0b57038bfe4ec4254875aa75b4eb44a457018dea0aac3d9838d06d9590644a96408dd719243758931113659064ae93e2a6674354b20895a8c9319249995575aaea25124eec12f08c1274e4ee856113a55bfe7af8f4f095a3672b7ed42b09c95bee0e6829ea1bf1e5435b90deadf3047493856f788725582b7ac74d0ad61f5a9b6c02726d9410e3ca86b720855bce34796eeade31ca48d84f9b87f23e6ab77c3a10f615bb608e8fd2add715ac87156e98e9e1f52b73c6110d9d59c621c8ff92206126c24e96710cd15b9615c839b2da95b8e14a96e183e2435aab9c3a3057207d4ab9893502f256b277cc5891df15b7e1cf95bca5d3027c07192e8a39f473c0675673ace64e0a925c39f2495403e23e8553201e5b4ab6ec3a1076d5b6e0838156adb305b4b6bc1f11269593ead2842b2c9d5b561dd91e2ada714e4b65434b856e031c1a582faada31acc2f456cf8e664c4483352a58d22493c95256cd884e0fca48fc91f2add237e2a288deaacb151427c87112cae17fcb668b950dc2250c3ad48df88ee154c46f892ca70b55949c256cd8e220f8c8df9656ad97154c8d351d9891a47628fbcadd23ed5b2634296c788721182b62c94f11fe57d2959c5a925655b0e27a96c1a0ce5afeb5184b0ad7b1ac41e35661a4f21b24b3056bba02a1b9ab5cc6610e115adeabc8708ad6b03cca3c56b38916591a373c6490dce0db2b58c55d1fb54eee0d293baad5f16dc1f256ad883a455ab55c5090a020372293c5410a4d5aa639195d8a3d70ae48f556a7883a2032b52c6f30a695a8e2f983db20015a8620b88dcad3f1d142f4569d81da12cab4dc6f50dfa1e12b4cc43112395a5e250875ead2b1aac48e569388d21772251c75b09464ec2b48c75b07ea13c49fc568f8cce08f2b46c19310ba20e280ec73520395a2e3a685692539129639a82ad09495a261ce9258ad0f057c199568582be06b2b41c6990bf21cc42ef5681873649629fcc74d27f159fe34685d2acfb04749f642db855a0b6ab3dd14f0291550601a80832a8159e63459000a5d34ba4066567781420302a13c0a101d6509ab3ac5f90e621d72961c2bf07724b0ca0a55e187725782434c18d10d1591e2d49646ace7153c49651638022004c8b1567183fa07e400a566f88f255bab08c71b0ce2584486852ad8e4a4ab2311c72b0c4559b61d180692cd74e2486b52d1a7a24b42466c4b1119a246a16dc71110f223fc25282db0ebe12ac61056698b521a8c48e5667a62257d2b32c4950e11598e2b293f8a5a314fc968566187461cac92e927903024a648eb91b5085208e40329062acbf004c1f395d8acbb0b0c00a50678e22419ab2dc7530bdd57d638895f4a4ff122c93f56418e225902b2cc69d2c95595e1f193b0acab0fbc22e56538ea606a419956518d1e4d8a833c73320cd593e0148636ac9b0f6c22d564b88f21b02b24c69d0bfe19b41f18479276223e647c86c0a35f30948d756478e7a24c212ac86b122a0954361926f831a49bab22c18d06720cbab21c06926ed59062d487312bb958fe359874b0bd558f60f0891cac7702ac06444a58e2212921f5c42707d558e60fb960c9e47159cae74d89a17e48d26c2cd891b0a3c8ab1bc6550cce0902b1ac3d12c5958362d7868d24ba5834b1655dfabbe048ab19c6b7077a3f2ab18c18d0bd558ae2b39416a70b4e14b1585d0ac5f497493c92a707a258aab16d25d24f258ae21483ea95ff19c43368afeac5300440915627a6b6048a94cc72b253158961f19612a0831a14820562381f65382b10c02900460a7ab0fc09700d558760958240ac3719fc48e561983b20a7ab0bc12b05de08e2790c0b12aa9362679184ab095e3c826c2cd850952362291fc069028543861cc923e9fdf1a748704b27804a008c1af4b238e563fba58fcb27163e17dc5914b258bfe2c92b0ac45708b219a243fc5a90e7e064443f56138cda17fc9d8961191f21b0ab07c81111f558361e78668ac17193cb04c65d08b5581e1e783f0ac0b07641af5603884e0fbab00c69f0d8557fe30995fd8e8a17aaafdc143012e46527f7c68b20023fbc2e8556582fa00521dbc3b72ac957e61e783eaa48f491c1c2522f8e46184c91795f78ba2175421083cd0d160faaafac73309ea1d7aa2cc41d28b157ce08180c8abe30ffc00a55ef839e06b2af6c02d0a214866288942d243157ae32e8536abb7417c138827903a6576a467c8cf12454b360ed82a89e6f1d4c9664c25984a30844084f239e6e362c2568f228a4f123429343d787ae127aaf4c271220a09e2af3d0692bcb455427755e3a19606b2af0d3dd0cbe3f2aaefc00d093d57763c7848d125d3f8e2e88fe30bad426634682250ba2175c2149098abb7024c154555f8e22557a7f7c17d1fdd57662eb941d0305477e8ef85e89aff) (ReplayFast.packedGroup 6 0x50ec3d892570942129c3f689b10b4e5dac49896971489129e47f8735135e13e42a2875f067a28e2250c735018e1a4425287b30de6192ca1d92570f621d5c181835907621ed4158836309421fb41e18f1d067a2904bb58a448943031c4ae88ff12be12943da87350eae1fe42508fdd135d128651c8a4125365e7450640c793725e944b389b90e1a0ac439a83b10dd64c4c063870d12b6200c4af8b95094a128455d86752e42468c54c44a1a4ae128419c80c70e1a256c401895f172a2574252873505621e448eb8a9d0b4e19d492085471262129c4d7848b0b7e2a5c0b697b105ed475e386895b10065c82250c0c70e1a256c401895d11fe1cd415887910ebe5c8454e85a709424902063c70d12b6200c4ae88ff07621cd415892790be61d7419c80c72626475a063c4a50e6a031a8ebd72103ee2a62063c18105ee031c8eb870724f24974214868d2b92076cbd9962d08725a8c49a57b3887a00bcbae806503c20902375c9b90dd60e44386895b10060ec439a82b126265c8451e925714715ec69f6910f025658dabd7c3cd07d95eae14a86cea8931a1c35894488d8b120433886c4940719c4501561b8d4e586a325c64b2f555b9e35696e6a7eb1cd43ad875f0eb2163c2c6808b083a4fd2abfd57f028d5a8e0f0975c88a31b04b518450af5b057cac356998cf65a62bcec5a70cee5e72bd5c42f2eb95e961c986eaaf471cd43888804af3b1e4435481e91239590639487aeac131c4cadb53f586820cfc87a480585621e4429c8555091a20129d6c70f27e94d7628886850856109cb0490ea8f7720ec06746eb8e6a1c34915463982b64d740ba44a5af4a0e34388979d07621cd415886eb2c8218e42528491091e23fc52497a30f762b8c34d94372ed64fbc4af8ad703de07b448a93ad24f11eee1c687112f3a5e9439a83b105625e8cb2088ff266228743da87570d621eec4d787f509f21d6c2f9868728915e8e1c697a313f91eeebd2838d0e225e7439a82b107621bac2468ac30916129452483a3156a3fb4552838d05620ec431c89fd03ca1eeabd4c83328dd5e961d397a4af4f13e44d74fe58ab63f92bd2c38d094a0ea41c689e72f47079435393eea57328f4520848d25715e862b18aa8af2f0794bcb579f8d4e15843e0579d8e6a48aabcdc6a70ac61f02bc1c103027548ae15883b10c721e7cbc1922aaf3307c413957978d364fba114c7510d6a17aa10dc21b045219a2bcac6c30d8256643ad535f815657ca8bcc5a926be45e230cc6190ea21ab41fe85e8919b169c1f188ccad2f0cf4b4b57938e2217fcbc8c75b09e21672bc7c06308761182bc5c68b217e5e2c00a578d81ee0372bc5c3e708b55b0e38896c2af1307d414f57878d4e4292bb6c7110b4e5db2bc2c681270b1cac9c244a391fe1c442d384a285b70b6c44a522b8c7248aa989c48d26255e0e4a48645202a255abc0c1e906d9128e2518930aeff1ad49ef576f8ea25dba324c6490f555c0e388970286db0db4889d1130f454c4e2a09312a75b17cc3fe931b0eb61b043618341067e5662989d3130c7619049d6879ca75f1c441f193aeaefb19bc3c587110f3a5dc44a8894f172a23fc25156318d661d2cb18577b8e565b02bbcc6ad2e595ddeaf885f085b71cd419e82daaeeb19bc3ce577380460a8abb8c5a724da4902b60c4f50e225b02b33c33d183a599abb7d0012a26488abb6d60f2cad5d16ba29436a51b125494646498de614ba252c33d07620ac439787912c821924252575d87620ac429785350a9e042cbae87bcaed75d34a1b57698dda24ca918c1e527dd191e21886c1246211c20a6c94f129224c483e86468297052c00b814caecb16a4bb25767a376427485b53bb83f24eeabb2c5f92d9d490e921893c89431284498574383d25d0abb1c56b27f12016402970912ba190449844a38e2217fc2515761894e4ebabafc1e507264bfc889836ca75f17fc9d793b0983311e460c561b8862586a8edc71123b55d767f58374aeb70644b415759867a3d02989c78b125e24c44ad894f26255d5e35387b8aeab1cbc87357098f1e1ee44ae970912b55b3e388848b2d9d5d4e2d8862d194d457682f83329c77457471d56c389165b0ab60c811118a24ecb6057518d5a1d4cb9644b589ea122c38888c911fe5d4425a533187661aa40f49330aea35a8c83351338e22122c27a881122650b362ff866d0e5e1c444af895d2e9a2e5447f85bd059a1d72ba7c93111c61482ba6c5ff0b4e1cbc3c6871112be25745ca88ff094624c29ebc78d0b521a849eb574ba02a23eaba4c729074e1eb2ba3d4030cba5582ba2c95b11264efaba1c6ab0862201ab4ac4352d295d062b787d6ae7f40fc0695093a1262572b9ec1c921e95cee32f823eae731fd47de5313a6261e72b9bc3e707b15cd608d843f0a6d5cce0d195e896bf17dc5af573183924e42b48d6910bb95cbe9c1854f2e59520e274948309dd2c562ff8b14a0930714824572d8e6613d424588d311fe13049189066ae5723fc38887310bf24acc250875aa5ff0e4c97f5575872255d2b94c2af24da4ea2b93c66d12395c962a0879d129241f47ed54818b525202b91c11d23dd5c862a591baae3f15acb19565d85825972860c6910f2e07c43588295254a08ec11f90c120f24cdc13950c1a49e1e5c393817b0e120b0c860571d8ad60e8c0cd512783e2)) (q (ReplayFast.packedGroup 6 0xc0cb288ab706b2292c27a8ff490fb238449c46eb8e561242325c7270d12124627c8711125e475a247d05f0dfa17aa229c94f0e560c4646488ff2d85066e063879105621cd43888ae5029a2adc27a848b1fba2b643ab818f15d21fcc90e8c9b24d9063e063814d156e122c39a875705621e4418187270d125b049b1835914960cf4610414d829a3c743a6856b031e558421c819b094e50fc16dc9af0a8a151c552419b829a3c741b1830306223c740a6818f0ad6558421c86610e220ac43c882db08a6066c5528ae30d3a11e433896492b9e2b5c0d2928d045229242f993e12b6d114e78e814d031e558421c83138a9626a216dc56b2ac2197487184390fc226bc2a289a883372a945718adf0d3a11e433891c2831f05341818f1d031e129c15882db135e1c4427c92e70d5e500c1b1819b077d07be8c7956083371abca0183ad2ebe1abca01875712ce5c744c0418f829a3c741b1830306223c7415882db029a15ac0c79383075a5d7c91b87570f361fec3888735136a5df4337879d129240544a88915116a09147f683ad0ad61254b9a956102261954217810b022e48841ba838d072219140f7819b147211e42298fee833757349c2819b13ed063e16d879b029a3c743ab83630606063c3fd96f4831f3c740a683630606063c188c3bf2e8d063e15882db029a3c74b1e83ad2ebe1c4439a89b50cde5df43ce8951129e252448588ff202a0c440c7810b27d9063e33787110e6a0ac491083911486063c9fb4311ac7a0eb435b856b0f2e1c44ab081130cce042c1ba8645062217e4b48431193f258e4568418f8bf21a642d4814d1e3a15ac3a684950e221cd4158879109e213ec9fc84e907ea032c2ee8907121a2424449892f1106249c1ba8491091e0c4c36086c303de07b43fe818f2b310b6eb51814d1e3a15ac3a684950e221cd43ab82b106060b6c35784a7287e500c4d78a49075a13e419e875f127a24ec449887d277e0c3c18889fd031a032c27484ef0846145401186ea85b7053478e836306065bd4b5189b91e3a1f844d7875706060d640a68f1d0ad6125491d97472ac2044c1d68655085e042c8d289a905b61204797833d13010b6e3ab830306b21e444fd8a450c960e3c16d51a589f21d5c18183590e220ac43c895b307524c4c4a1893d122a224c1ba863f0c8a5afc8d28a4115a60cf423e8f2ead7f2a8454e85ff27c95a8e0a68f1d2d46053478e856b0e9a50fc4dc56a38ad61d3424a87972d462b8c91d95cf154a16d415d87090e56592456b56a38e520e9cb8655dd87c65772b4bc951116a577248fc431123d577623b956ea85319543d9528d8f2e1cac15d928ca7cb1a7423e86c0a5f71a643605273929e23fc87d9124a3db1c44bb08fdca38717e4b9589270d8141a601d8842a03b1e543a6870909de41a407e9428829b3c740a689ac984b0f6c2f991cc829b1cd4388848d184a129c4d7853909f20ac43c8901d25ce5dc44c089b10e561a04aee863b0f3a154c0a644a78fce129a80ecc250e221cd44dc87df23861a0c4d7974909f226048f696d2984b1c4439a848d0f220ac461285412ee248740a6901d0aa626ba80ec79105621c4439a9771243a253c939879506c60c0c2b489b113661acc9c183ad077e5d7c80e8967072207c4b1c8980a43b1e743d091bb250619bc1c88ad3148a27ec0fb8aa0984b309429c92fb135d309697d89af137213e439a8711091a0ac43c88303136a30944d493e5086619c424087270d1257742d486412d2e4872612c4f90e6a1d5c158879106061a3cb2883591302309419e87271842577290ed76f20022a7c56d83db09024872aeec4f9091a1c44aee91d6a7cb13e49f285a711be2a72b4bc5f327c244929f2c48d0e2224c447196d2a6671c4446685ff154130963ab830306b212343888735262624f449d95dd184a169c19e8a40a6271cd43af833d148a4eb452052fb9372470e2b4874d06c60c0c3f091c3077e1f5a973c735067a0e4497d875ea57341f4b69529b95b22a9c52581f713fd114e3608453038e4f92480c2b11201475e408893d118a46beb5f9124a1ef2b644668aa69feb0cf48d74fdd8b4e4c449d64f1d818e26ea375c56b092a5cd4357940306c60efc0f8829500e609ca253c56927b1129604f92e6894319c47f740c787621cd4bc384a70e1e1b6438584a1018e257c25287912b2a50ec4fb8a9d03ca586a253c4a70942031c4ad889312ba12941d8873505621baca1d93630c9e19543418f1d03ca0dd40858fdd1362169cbb595dd157d3f7639a82b10f22443cbae84890df614cc49892b30a9e169c568972d15593c764fd976b13ed1bae25380c70e5212943da875721ed129e25080c712b6224c25283b105621baca1d84a72ed6192c608c6830fda1ec2375c3b112b6224c25082b10e6a12944ae80c712c2143c47f89af2f4613e43af833d13ce28f40f2837502163fd451c85451fc9192e4fd93bf1489129e4fb93bf148112860638af5018e1a4425284a10e161eca250c4a10a2e1d5c181835912ba23fc440895b07621ed439a82b10f220d8c25392b92666577419e95b70b4e304418795f50be62ab456883c1031a08a2253c0c7094a50ea250c0c70d22257447f84a507621cd415884a1147a0cf43af84f9157250ec3d88abb0fda5dac55f44a1818e1a444ae88ff094a0ec439a82b10f22) (q (ReplayFast.packedGroup 6 0x1dd42658708a4db056ca5b514f80fa56d48a79058a443025c154521d95fe0f8c96851edadda2a9a8ebc3c7258d470e982870124814696898948e8a8715742a151338d0a1b4287dc433123943de85194210bd543461d3943a8c7306dc31c50418b5e5d4a7fac4192d5d3fbeb8f95ba9fab1a2cb2f4f1d8f2e4102648c07f298d30ae34096e698431ce4bcd4c1d8e364b5a60cc7172e412f063c992a495ff1c6c8684ae38cde2bfa56cc679257519263f0864895a3058ca684aa7874204741c486f528523f52167c713059d292e0128636948b19dcaee46498ace29143d586490dda19749e74a458ace193c32a93cf0df614ba4fdc56921c527e6b75865d221d27c62a0854b15e124e632e852e921b1a44ad4464b8e965b4231dc46108ba4ddc21b951f21d5114e2138510868316842cd815326b9063e0eb82f6829b0c0c3c882b10e6a053448684530c9624e419e863b031e0d044d788cd8a8a28e21a0c341119924e627a848b0e221d5c49c48cd8c96122c31d8453121a063c38887350eae0ac43c8830306b2233451c854b14910d062299209068126164c2853f13050d06325848b0c76114c486818f0e221cd43ab82b10f220c0c1ac8f1d119a28e4520853f0b4e28f4b6785670bee0d0249cd5f5127a24bc6158c91021257b41ae463b8c96122c388873505621e4449c863b121a260249cc64b0916114c48687110e6a1d5c1588791060624e419e95f5127a24bc1ac8c2a9273192c78e8453121a063c39a82b10f2213d452492091482169c8f696cf12722912483c567247518ee19e95f5127a200c497863b2751233619e95f518564c42229c8cd121a063c0a687110e6a1d5c158879106060d644fc8453091613d448389af054a1514b338a38920f05340c788cd13f2114c48687e7120e152c51c89f11541114e54b85450a96114a4fcc757121a0c0c1ac88cd031e053438880c70e6a0ac43c88aa7156e292c2a2854b09160cf44d78ae92bea1fb449e8ae5183224ba229c453135d2336486814d0e221cd43ab82b10f220c0c1ac88cd135e0a9427c864b0916599c4c048cd9e3a063c39a82b10f220d8c18189f9119a192a4fccf1d0fce24340c7814d120e150451e8aa9157e27c619e96c52ab924e62f9833e921b063c48689af0a8e151427c8f1d0e6a0ac43c88939154a1ca41d3943b2e2a2a748f68aa09273063c48689af0a8e24c6b2889b8921b3c740c7814d0e6a0ac4181890d1272152c2a0879112622a6454b8f230ace004c005800f246e2a7c2d497652d9e2a842fb9785153924c61b189310ace48ec37d893b8fa6412c3eb49318a821e4455489310d5e43ac2f996cf0b4e16a455d93db157924e60c7890d0a96150478e814d0e6a0ac43c887e712722a6454b8aa11e46159c27a976523da004c54f8a9d2c5a4e0c4f783ad2ebd24e60a68f1d121a0ac439a818f0fce24c44d5879106c60c0c466c4f50ace48ec38187e7136a5d948f68f23136626c435988cd270524c62a0879115522afc27a976523da2af455d86b30e9607dc4f992ff2ebe253c1d6972e921b241c24889b8920f3c74479c7e1137123363ca84390d1619a40fc83be91074edcafb418f831e122c325c14d1355114e3f08ab4868348dc521433f8d5e43aa0cdc7e10fce2b8a0c7c883029a1d5c0c782a51916063c4d787110336220c97387350f220ac4bb8814d126224bc47188f3129e24f48dd92830f3a4874325866b0c7a24e49fa854f13625b0422986f3147248ec51e418f8e22066c44192e70e6a1e441589771031e053419f894f23764a0c3ce921d0c9619ac31d86af0fce5b3c2f990eb153a5dec51c433f8e22220c39a87910562232447f893109621d7c3ad841906820cfc64d85771916166463d95531781220e0a686eb89ea26aa325caad14762a5c0fb89f0891f1f9c55844538d021baa0cdc48f0336063c0a687110e6a1d5c15887910606114c325835914920cf43af893d125e307461587e70549192e229848f031e066c357814d0eae192c2d385a919162b5c56f82a50d0218443f386ca8c9705342298ab5091e063c0cd86af0e221cd415887912d9e192c2f989af0fce43ac55288cd15ae1a04bbd464b829a114c55a848f0e221cd41588791126224bc479893d0aae4fd2229c18f03361abc0a682b10f221a0c3ef8453193643ecb67448f831e066c0a684f909ea26bc3f384538eae0c0c55a86832e920d64bac8a3a8337066c0a6875708a6220c4d782a51372123c64587110e6a0ac43c8892f127a192c989448f8e6a0ac43c88729074e5944388943b26c62bd4645864f125e5b3c899893d0be64ccc05e95f515a60ce4bb282f705f6123c56848838e22063c0cd89b90e6a0ac43c887e10622326c497893d262612461d3964088a7066c0c7814d0e221cd43ab82b10f222ac455a8fdd155a1c9c3448311135e0a94645849086231f84904419b89f226bc27a818f029a1c4439a82b10f222ac455a87e12412326c556892f2eda24f454b93e72ca228ea0c7c0c7029a063c2458ab6831f0c440a68711018e1cd41588791156e2a9c27a90f70336063c574419b83361a04063814d156e13d438892e72e42114c5254311921a031c0a6819b120e0ac4441868508861c4439a879115d25dc49738ad914964a6c39592ff0622253a486c0c7029a2ada483c4f5156d220e38887350eae) (ReplayFast.packedGroup 6 0x4c3c4ced23b13910ad64ce89732c265b3c33a85472e3e254445a95dd13520b2c38586f3056a042c7fc89ac856b07a42a382b4933b584c33a85472e3e254445a95dd1352031c379899f200626721f0c3e10c0a16eab88c5530e16584c8ed9638ad3b42bc9f24fc7a46e3f1a902c73307f21a8c9024fd187023f42b33c7e7246d594e73787cd1cd542a639990a8aba7083c14350d58d3a4352adbc3db16bd556e2128402a5571a1c955530f8f225d0a3b1c2a51f7905760df820702ba05c227dc4fb2d3a1d8a8f8c9e11351478e33a930f2cad476e33a9724a3470cc4b2983c496bf1a1454bc43908b52786aad8afe931b199c22d40c7818e26ea4a0c09304ba5bea484c6750bfe1a7c3db82812b6d1ede2ff869f050242c21b3c5f307ea192a1b2caff20ce2a5a105c3b3076a295a063d71106ca153cb67872f0f1a584c2d3870b0dea1bcc1b387b7075a58e433a80c7247626a41f18c190a9625444a78b9511fe3074ae9820b12e6259c1d997231331031eb8883650a9e5b3c4c580c712111edeb1c87b72d9e1cbc35390a512b6200c60c89a88f6f0d942a786f324765c421b3c6f30e52584cb6783652e220d9c3db4909acce26623dbc54f137226ac27a9225085f48ec4d44367ae220d942a796cf2c261ca437a86f306ce10bc1d689b91212031c1da8973136626643db91e3071a45ca484c99512823064484494192a22e548ed8909a47626323dbc951129e242c47f8b5f060e47c2217c3672e220d942a796cf0f6e2654063966715090d9eb8883650a9e5b3c39786f306ce10bc3db86a7214a256c91d8803183227123dbc3650a9e5b3c4a09612885f27841b3c72913720d943db83ad2e22153c3c696cf2c26169c3798675136617dc48485df2e3e30648b989af0a5e468c21783670c9927861b2854f2d9e584c39489e1128317dc397870b0de61bb44a05711ae2226b2b95c4f524495c462b08364acaf1504920522587c63064912924c95632a5cb228ab0ac971ca455a52058bee4812b22d6572ab71c0460c522d8bee177a86ac5ff2c9525064a090d507ea257427288ff2459403610c808504291ee6b69900d0f71452e876833281a703948a580d286cb0d94b1c548fa91e5d52948c72915861bcc7f051a39fda4fb408e899aa2131cbcbab4fe1823a5c448f54365ad9e1cbc7f096130cea0d9438586a70daa0e344cc925913590d96b67872f2c261c2c37a80c706ca58e433a91732212556c4a789490d4223fc7eb87bd075a25cc4c595d31365242647f89092d9e584c37a86ed16be59148f850f381e20544879834286cb0d94b1c91278726259a55fc48d0a510d96b1c838d2d9e1cbcb09870b0cea0d9455f92910f7a152c4af8b95234626a255fc687075a0ecc893897286cb5b3cb098abf06ca26d4ba69754957f5b3c3978fe12c2619d438592910f7a152ca478aa124ae2afa97cc72f2eaa4be49d65721a13a1efab8fc6752741586e1d987be841722d4218820b2c355c760f49694ae273f6c2a091d4aca31f9cb2856f987c619dc2a296f8ae1b009c0158156adfb122cb7e5703891a0f8c29f84b6adfb13cc25856f988ee247ab73c8531115579637986ed2bca13927e3c62d1f8d42d6336854b07c642d460c4c6b8cda14e41f18433125a120463548058e762012b68c69b0f7d5b3e39289b6ad8b1fec86750038ad648ea4a5c47d2742252c80156c3a19e4a742b387faa16b42d4b3756c18a962bfc38087a2ad7f1e2c2d385412d2a25449205693ad261b02b57c553091a14e433a940aa9e30284915c0eb29e11d7639d922a8bbf253c47f895112161cc438586f50dda177cb22875cad471ac478e52b98d265a8a374c42503ae18da259c66f27410dd695c8948856b13e44a78949119223fc80a83750dd21b8c15a84b3224a5cc43af5089a11230621b8c37125fd5a8eb219572ad231a942d485410f1619bc2fc93fd0f3a42c44a882472d2952e62c7858d01e2022ca5c566dadf21f34b33c6f50de60e6c08e83890cce14dab2fc0690d2618eab28c6af279d24e637986ed0ace24e49e7563d89a20a92b09c72b13614ff6337968327fa1e723dcc6a70ac21ee2a47c95f12ba2e5447f948eabab19b42ff95b78d86584c49384a911fe4eb2573c72b0e4a1ca438586f30dda57540cd8ae72c72152c2a08ac115762a6434e95b720ce2aa42b493830fb62af4327865d0e625e4c2cc96fd08b556de3378943127a245440186c30f3e09ecadb56398e5226e2573d5f70a822b5c2ff8ae6abef2b042ff8aba83371f9c0cd8541157d575637986ed0ace14bc32e87daab6f2aec54c95d52cda27caad4c7f314b255764838a5c964317e42fa8b20950729fc54191d914f553467eb8c208417082c22a521f88ee10c490f54c78d5e50a2166c2cd2ea9523e3979702a023120480853d5925a4f5460e543f88461012a14c6810c421b2aa01d57d2c4d4fe604c82a8a7ef011c09153f58392455a9f3c6830fd24a6a477c4770aae23ba9f0c55927b71ce487353a988fa19bc2c6894b0f394e162ae91b6a6fb1fbc8c3535d8aaa3f82999c5550f7e40ac4ad416582ca0cca989c7e123614c4621c9712a5cf1b3c36986830fe9490e388866f0a82490c83352d7a0ce4be48b252d18e861f6a46dc1b711b54b1e41b885b26f94aee019806ca54b037c06c874727354a6e39087aaa51b))))) (q (q (q (ReplayFast.packedGroup 6 0x27e67d68d4508d63e724f1cfb51f4211ac6a549e1892a48ea4e7c32d0591272e30b969e934b1bf4af3499f8eaa0b04384499d815249ea4bdc6910f65255e2a28a4490f33d346cc84ad1eb90b764ad889312ba21e44af8865172a19e40f282af071e1c740b78ad912ae085416c900d05ba16fc20c81c722ed1b761c981e507661aa436e497983b20a8a4b8c691073e07d497887b2926f4fc44a44925855e1c641b645df8e7a177a484c0c70f2e198421f96b691671e5cb5c85368f831cdc3e048918d66220e0d395a690d7169cb9347b780c6118a3cfc7910f3e25444a496bb2e391cae2d38675219245ca394c5b10b5e18ca36ec8910e521b749974729a14a1b5c44847258762504a374c66f0f3d1a5e15793e28c0f17c42f583d32a290d760ee835c8bc3075c0c245df8d46178227dc1d10659130e3cb9664891f2664217c14d13150f7637485f0860b1d2c35983050c950d963089223060b220c2f5415d8d3e19bc3ce895110d60a0449b926f2161031eb09815d018e58e4b2b894920fa5ac20cdc7e721c9031eb0996cf02ba13d4b1c82cb0e16066c4d79225018e1bcc4cf419b8aae066a15acd97095e3d2a159c6a3206d081e2b387d68337122c39984f50f1619d4b8f85472ee225444a78953172a234c47f850f07c2130c83395f50c0e0c14a5c415d840e26ac06382b3262215ac0cd815d048a0ad439287290dda4f4c08e83be8567584cb1c819b135e5c7c4a888b50a8e19d4aee89a8840f26b4b09819b135e58e40f5c3752e3d079e2d396f88337066c15a96cf0e52081c0f3819b1356031c253815d056a5b3cb09870b0de60d94b2281eb029a2a1453d9691133907aeb0996cf056a066c4d580c7094e0d94b2281e702ba1c2c3798a6314b25a44aae41e78336031c4d58569094e057415a96cf2c261c94394870b0de648dc1b2866d0d3e081cb22842f13520a0c48381e714ae22ccad441e78f161a7c2ff866d0e6a053453f848d0a82595cb5f91e32ee225444a781e703d60f741598915119223fc3fe84fb2f2910be33685ff0d86249440196252482595caea87352b51066e06389ab094e26d40cd96390e16584cb67924112a22e540ae85ff0d3e59143db90b1260a09ec0b689a912ce07d41cc9028877b17fc2fb8ada833726ac06384a702ba091415a96cf2c261cac39287290dda0ef421785170a7e123c0cd8a67154a1a7c39a92b923365752247c569094e09143e992370fae193c34b862d13c617fc7e385191c12123c1bd91e12baa353413d919b049a48f40d98ed2891f1cc439a8a76885f4a441dec9ab018e129c0ae82b52d9e584c39287290e161bcc2a58541077a56a439a8fe10a82152c0cd8a9912124ae44f943bd8a82031c4d589f913590d964bc8a6482bb0ad4217815d06ca285406386ed21ca5b3cb0983bd091e1cd44b8448f894e5e9c4d7854f2e3e151c4a7895311fe143c892858d0be63ef436984cd21223e7c2358d4686cb031c21786ed02ba43942a786af056a5b3cb09872b219e0d9425396eb135e5e9c2478735029a0ef4b8f92730d0a2a0a247d613077a5c7c4a4907d2da629721b2c2b514b61bb4b6780c7085e433c0a68a7c82bb10bc0ae82b5018e5b3c3768365144a29b4867814d151d0d96b678365135e286c247814d14c9123e06396cf2c261ca438586ed219e5bd42ef96af15210d9606396cf2c261ca437995d10ad228cc91b8a310bee27841b28a23120e28a2217c15d056a031cb67842f0fce123c5328a1b2d1625e60a68a86885f0ad4b67842f12f2053452d4979885e25e44d7897b2c265c7c4a4907d2da62aa24bdc42f018e59b453e442f92f225ec063856b2c2626bcb8f8951116a151c33a86f32bba10ba4bdc979056a25ecb0989af2e3e252483e96d32d9e29740a68a7e92f7031cb72897292f31ca450e80c7056a5b3c39496e5040d177e53c814d1529057615a80c72d9e1c9439486ed0d76057450e82072d8a5a2c55a43bd818e5b3c39486ed143a433c103ca89029a299a0aec15d2c265b3cb2285ff0cda1aec10389af2d3a5c7a103c207018e5b3cb0986f30dda177c35b95d1279e2aa2103c2b5018e5b3cb0987250e521bccad485df029a081c554968b14fd081e06387250e521bcc37689072d8629ea0aec70b2c2619b4b6785ff2cae25445ca85bd122a15043c585a705961a7421a90b10d82247410381bf08fe408c0ae4365818e584c38586ed23b6153c8728978856b58e40638365077a0ee4b6782b5135e584c37986ed12f6269455489072ca22ac24d2c9af134a031c25389b4934b031cb6789af2c261bccb22899f935a241c4d4499d920e29fa2efca150bbe129cb228a1a92f725cc4cc8675116707a4b5f45df9426241c50b4365ac72031c15a89af11662b9cb09924106ca15a47e593830d2e26ccb67922d2c250d9606396cf056a26bc4598ae72c2649044a788ff12a22e5438586f3091e17fc34e85df06ca2abc48393831552153c8ed48b38dda031c15a89af0fae15a42b389cb2c2622cc06386ed0fae153c38591da9167031c15a89af0dda1f5c2b4964a856b0ad445986ed0e52031c2bb872527a615ac4d548b3ae2226b215ad7110606031c39483ad07720ef415a89d5139e25ec39480c7133e26942b596130de622cc33b899c933f1514ab08439139122ce2b585a7133e22ccaee899c933f) (ReplayFast.packedGroup 6 0x203a4f5cbd706721c142d785b10de229d45398a6f2bce0a6c4f5816f146a04cc17c566d941a2f5c0ad8099019609140dd829f040a21b4aeac3452dce05c2537cbd706721c143788b7105fa29ba8f3cbd706721be438286f1020e03fc07c878516e20bf499a8a6f85aa28d2530c099019609140ed8c690d920a9a506c0cb048a06ec2d785b503a64bd45ea8b3905960d144458a0d18d1290e0438c5e941b026415386c918be44ec043880e819731a406580e101e203d45dc8c611063166487440cbacda319caea8831067206342d785b1141a2e2499a8a4300f2032c5dc80ff14c2298c2fb8a6e9487575452181bb0b5e16d48f392cf25ea081459c88091002450c42b81930006015a506d5d5148620c40dd80a9217200c450696af23cf2f5c0ad91e6ad5f16bc2da92f5167244c4b2b4a0d831a1c1437c83392d5e0cbc41880f72baa01e45068bb902ae5a7c53756af933a20c2aead5d5106159b641885af0b62525cb4886c90eee510c8068c6101ea29bcaeac303061626745c44a6f98be0ce438285af0b6a1bc4b5782cb14de022c0438bb916724bd409a82f8948716bc2d8966c90630ce437c86f12d725adc1858b891062102c9f196bb18ce4bc43c191e318be103c62e4831906231a2506c07d01062d4c59c8261007e01e4038483190622ee419c96b92d6e0c1c6288b7117ae0b5438286f105fa03b40dd85af0b6228345208a4304c22d4c03e880f11b6222c10283492baa17dc63356bb8b5e16c420593e32cca319a9f1c40b27c6104c438d1e318b920c619c96b92d6e0c2c5c48b7117ae0b5407681bb013221c404e80f902ae5a7c41856b98e0a1bc47a582fb17a95ade5b880ed03762f5c0ad82d50326215c4428342ad5f06ec5ea8bd702b6064c42b88852d5e2ee443696b716e203b41a156b797aa2f5cb578bb910da02640dd815b0326215c44280ff21062e2407383452d3e055ab57cc5f011603c45eb815b037616bc2d8819310ae2004b36c40b2cda44ea8cfc09f233d21b61658bd517ae0b54436569fad22319c3ac969d98c2166463456918eae16bc2d8949718d129be62f81bb068a221444588570326056c4078bd72276103c0e9903b18b921c6181830b24be2e22436c2d116e204cc6194605810e2ce42fe808116a517f63308651050f116c98e40cb90e20ce40c680cb266a0c2c0dd8343068e0a1c5eb815b05aa0b440c98b711866215c42f886d0bfa020c09b8b388bfb1d5c2d785b11016102cb488c670bfa181453756918b5e16c431692f10d760a345fe48718616221441988572c7200140664287861606ec2d785b506860d1c1658bd5031251845fe820518ce0224143887110b606642fe880cacdb31a4b32c1db0d9218c2b2bd2cf040a015aae9c5b10b6a06bc0d988ad2b5206d412295d2ac9711b462f563983760c2c0c955d397ae574c5fe562584f256a413a56138b6216d4122825303662fb2abfc0f1011255fc1434b4b80fa02245a54adb8df21bc456d8780abcf17dc2fa8ae0abbb1b0c85786e8abab1b249664c0f8df216bc2d886f1181e1e02ad4c5b10b6a07340d755a78b6a16cc023958381560052aaec2b106db07941b6555b8a02037a966d00d259952e62d885b5294b07440d7547180da20844238146997f1bc465f545f805600b41af4fa1805600b41ab4ae59f422b929fdd3fb18d94fc69f88bbaa8271dec3fa5307a60e107c20e8c78a60f4c1c64753fb9902176c5f853f1975a176c5e34bf797ee329a9f1c419083e3182512c10114494f3e084877b06bd4e462d885b528454cbe2018c5ca633440c132529196722cfc2568b2c98eb194437887b297ef2fdc2ed8c74853b1964017829d2b0549ee2c389aea34b329c63485b717c545ce8b98bc696db12b45b64a8b8e3649ea534c6630e0a46921d7ca8b075e29a28afc77903ba1be42d785b10de247cc8af9290a6232b64ba593bea60b10ac978c1db0e514b3e2d785b51da54a5659c844b18bd4a4632c86510d9e1de4368527b8cea5b02939d45f16f9309e5988baf041e2eaa5efc18505d608fa5bdcb7b184e0b545ef526f88561ca291ec1cd122d48b60e081c5179d067e0cf81dea44716bc2da81d3225a06128f1c5b10b66135420251db9f8e09928d2d571071145de37c87050b6216d41989161266945cea388baaa1930b549c847b78cc219443db50c5885611927e3c5b50b663f1a858c08921e542965978b8d08922e2281bc6510de21eaa814c6510de204d43d9502397c6301c1078b44a01b16bc2d89003804e00943184ffb8b6216ccaad4fe19902328c2368b5a9f8f50e48814fab884e516a7d0ca1f050227fa7cec6bf180d3d2e2d785b5044a3b4e0e9818494ab295464c4e11978e52945d74d9997ba16dc6314d978cc216bc32885b308c20fc26a5cbb916722e7c04180eb234932fe9d580612171303e3c1842b23512b9e0588c0e95b71be42d785b10de218b40e88ab58f062ac62158630952b140496746cd8cae197c3664a91818e4a523ebc5690fad2a3e0758146950f0264b0c4a838cde431253ece111c56083c65f4a77942e0a044f94a6d9cde3ec42c18fc294b339bc7de858b1f61295e7808e9f041e33b2522c775099d28ce34686132b1128c62c48a298b0e3eaa512c2ed06ad288eb2e8ffa943b1d0c3f293ce9437124c98c4a158cf61c342fc93fb2375)) (q (ReplayFast.packedGroup 6 0x9148f049eb98be27ac1af91dc93d72984634486d8896017a2fec28b17fa0634428819917da0a348a186610ca217f459c81272052318c22d910309565a7413245fd80a6176c41d805e8bb716bc2da8205041e4cac5eb428b831a21440cc8bed051a450c1458b530bfa2ce4019886d1772015c10292cf0bb62f5a436c28b16a617f459c8033031a21440cc8bed051a0d7c62f914301d6595c5eb954b036e20344258477029117f61458b5303b20634428819917da0a341af85af0b6a4bd404b8bd7036e17f4115812f053e2e7c122803b026a2ee4075880d104a01b22fec5b50b5e4bd45eb828b03b206645f6818d10a220ac05e86590cc61c143788c3305fe0b5ca4c82050bfa01045cf80a1018203ac0718bb917122a1c18082788bfb1984328845b2c3d0a2e0c6885103322fb4146882b0bfa2f5c1458bb901d621b401f90b9013a0a1c619886f85ae0302143c6610ca208ac143486d83322fb40c68851051a17f45eb81b706be0a2c5dc80eb101a212c8398b3890774a5463145fd83b206348a185af0b6a2e640c292f50596081459c9351265a038c5cf8ae717110a2e0c6885103322fb45eb828b1672176e2ed8c33042652622edcb39031a21440cc8bed051a450c0948b9f18c64a54a83428b826a17f41458c32851b317c2d785b5011a0204043808b17fa2d4c59c8bb9026a4bd42fe8c3317ae0a2e102949883330d7c62f81cf122e0664046808117fa09745a9419983324e4418f8b8901c60c0c4078839293906660e78917048a16bc2da8199107620e443a882705162ff412e8b5325762ce423592f518ba2f5c7fd81c318cd0a2e0e78917048a4e442d785b10b6a06fc0e38bd718ce2fac0c2862d040a1aec145418d906a06340ccc9eb2721063605e8bed03320a345c480e3031a0d7c4048c5f010e2ce438285af0b6a02340458bfd1772076497a8135020a40ba1afc40b0b5e16c44378c5e853b01ec95d428d833203ec1468c5106be2ff4539829d1672290c5a9826100e2002406c429d90da0d7c5fe8a85081629cc0ec80fb03320d5cb028bed10b202f438285af0b6a4bd45eb902f02b606dc47e81952746319c2ed8c5d08460a72521c35f17fa2a1420580fb033258145f6807b01be140c63080ef14852a1653981d9194129ce2d885b3004e024c5a98c5f08d64cba1afc0fb03322fb432c86630b6216cc13d81b906be09cc06c800914e62a14013809108062ee462f8c5d01d651ca542c0fb0332198c32c827b06be09cca9580d894e701e4039435f86be01e4042807f167251545a9435f97da06e407d819906be29cc542880901d603bc5dc8c612ab6055a542c0fb08164f8ca818c6694e70a3462881990b5e16c4539880908164f8c1798c6694e7198c0778c6129520efc8f5835886bf03ec0cc802506be2fb41468c5101f6066432c8a7318ce4f8c41880ef18c21dec06f83c709a2438a539c77918d121b607d819917da16bc2d8824510da2ff40dc824d16a603640048071004e01e40488bb918be03ac404886f883644ec630877d05e521b6122828d18a20664436886f0f9a31a2437c28d18a20764980819917da1be432c85b10fa6506c7fb96bb279e0a9c6338c6100f203bc418486d848a0f1a146c0fb03322fb41d6828d048a584c1258b5317fa024c43689bb03b209141d6961906ae4384105486d83b258148b882a6851b2fb4437886d17fa06e462f808d18d20a34530c5af0b621aec35f8c670ef218b2436c86d18d1290e0c6880890db076407d819917da16c47fb96bb18ce0d5c9e781bd053b3184077880918be1c142d785b50de2022c0438bb916724bd4813419997da216437c86590b5e19442da830310da0c6c07d8a430fb626ec6348a6118ce4f8c0de81990bb63174539819302b62f5c5f581d5030a493c3f9829d0846317c3678c6125ea03bc59c8087101129ce62886f90cb21f6c4dd86630e0a0914129824b07662d4c5fe8093133247fc1c54a6f811605220cccc510b6206640cb824b0766056c5fe8a8517ae2f5487092ce94c3319463485af0b621de41798c5f084a11a462e4a438636314418188590b5e16c4521801d01d603bc5dc8c612a5e52ec62e800914c2319c3be842b05e52986a9985db16a60664048933e94870c6c628830310b216bc2da8a61031a290c63393e3106229cc0ad8bd7173207540c282eb21c230cc8f98b5300fe01ec53751f38b6216cc5738b9f06d22a142ed8c5d23cf13842044a73a73a064c5a9824500e9290e530831b18a203ec181885903ba29cc5eb815b273a064c5a9824500e200fc0178b390816290c4044a7383ba16bc2da802f0816317c4048087011a29be59c92f517f906360dc81bd17fa06346334a6181f616bc2d8802714c206dc0dc81bd17ae2ff4633922323e5298603c80270b5e16c440493e318ce0bcc3be8c610836317a436c303106a21b251ac4b90b6216cc25d84bf18c250fc62e4a0d84c242424f5c31f060621b6a4e8b88906306f4404418d8b5e16c46348779292d032e065824501320634181830b060e2e2462880f9077e055c06f83c714d20e7425382a0831b0634b48969f18ce1d646308605820e43a20c6cc69031a283453091e718ce0ce437c86f12cda18144f588310f0918160c68a0d14c2319c5eb815b03760ce437c870506664f8c62f886d068a575444582050c0a) (q (ReplayFast.packedGroup 6 0x21c598803f002a02a45c08fab177e176c04986f90e0616c40ec906308422eec9f884eb097a2aba02ecb391756176c5d6815b01262dc47d58bbf2b4e2f1c5de841d038616d42d9805d166200fc00a80a9170203a49cb830d173f2edc5c4c261292101765cb8bc7177a10745d581c30b5e16cc01a805d1012450ca9b83f080bb2e5c01a8bad1f562efc07a80e917622e040ec906308424fc45c4844321060b2c176805d04262ed25c4c5b11786112c54f4b719f562d765e18b6509562efa59ccb3916ba5ae45a98fab177d2d4e5d88bc70df21bc427887590f0a2d4a5aecb3917622f1c37c85af0b6a1bc47d595a7177e1e143ac8b5325ea3d2c09f4b538cb2194470886cf15c12ce62d785b503aa0614595c661246a21d2527c247149d2c660ee906296170bd4a304a4f949e032a573c0ff02ad294632c85af0ca216c431692f10da1293e5ae85fda66e365a123c0cb0cb2198438285af0ca216c42da85b30de2178c527945b07e2547c7d5802d150a091c2fe8ae70b2e1184875918d146a48d409a818505fe2b746168b6714a12b9e0658ab9ae1a516a542cc8108d631ca53cc5952db529ce04a96da94e30e8c0c244a581c61292530c55b13a5293e2d885e314872eec2358bbc946b04c46cb4a0581f2055a4f5c31f27211e8e1c987a2896f122c25b48758b5e16cc1f8487189a215ba42ec44307e120ee6538f9d190920a67fe8b0e90230c24a7f45fd98fe11ac638444581f24b2a144c0b12889091e236846f18d9015e9a08056819717f41448445048e0a242fe80cb18ca11162c98c688197317c065808b0889032e4088b89146a032c5b895a7173e0a242bb9505088b11145dc481198be032c5b885fd051a31942348c5d0846478a2fecc61088a2ee40798c63051215dc0658b7118be022c2fe8b9f2b4e04ac5a98b39252a51dcaa545fd8ca2198422d870318c6032c5b8810b0a6a17f409b8c750f771edc29f854b13a91ede4e48541137d17f61448445177231840798c630aee2ce494a9540888b318c14480cb16e2198438186510262049429a8463173e4a54634859718ca146454c428981962dc414480a901ee318c7e387b6851317f414486f90cc21c0c32886f1171213ac7e38c63088a1ecc132905328d911161448c6118c6032c5b885fd1f8e11145dc8587097204b409b8b9f1672020ca82472b8a6a1112144c5fd051213445c48fc718c6032c5b8810309721edc04e844517721cac07287ba8e57318c7e386610ca221d441480cb16e217f414484d11712318c7e384451772204441d86510de21ecc3958137182a2ce418580832ba62fb2222c6610ca21bc422247b78ca242e406487b726c60992408c5fd051213445c48fc718c6198432886f110221ecc414483b8ca217f414484d117121bc418188110f663f1c63186611053116c132481198c617f425c80cb16e204cc096813717722e7c59c80e50106029c01a80cd295a210c41a853b26791cae32886f126c61eac3bd91f6880b101456545fd9f8e15bc1444445826204cc23187b304c910162d785b116310f8605490b886bf039c1859639068e2174445428d815252ea144cc6518c60a245cf85190cc21c0c29780cb16e216bc32885b50de20a3492793630f6606240998bd7177215f41af428d8cc21944146846318c61c0c297826486bf2c2c527816f14090a366328c6305122e7c28c86610e0614bc0658b7102622ee42be8ab88513032c5b895a7048f2d4cb258c64831b15f4ada40d1af4e13f2065c0cb031a305405e81c503822ff4b5c8bd68197317c0c68c1501da032c5c4809f048e2ce414480c1105e0344429808d051a2ff45f691772b510a260c68c150b5e16d416582d505a62f5c619824f84620622123c0cb1712027c62f818d182a03b405e8b2b0cb216bc32885b5010e034406082cb05aa0b4c5eb96b920f251840c48bfd17da4cd4633913b0d9e0814927830b0d7e3254538828914f2111412782470e55034604f8c5f031a305407685b10b6620a44178833101e102c89d840f18ba101425c80d106060c2ca5c8bec8197317c0c68c1501da0d7c1f0882f019617f45a98809228620445eb82d5297e03045cf809d288a20ea408cc5f01960d7c0c68c1501da17f45a9880922860f8441785b50b66204416580c1013a028400a8b9f008220ee59c883b2a9520460c680bd2d722ff460a80ed0b5e16d483c946103122fb46338205180517f662f80cb07c220bc1af818d182a03b42d785b510222ff42fe8bd715ce2e7c05080c105960b4c83c9461031230cc5f68c67040a08c44188b39228602922fec3e1105e06342fe8c149023063460a80bd2d722f5c2fed4bf15ce2e7a065c18d182a03b403c808d0102021c0458bfd16a62ce45dc80cb007e2fb412e807087c3317c42983e1011a02041468bfd16a62fb42edc1cd04ba245a1f0cc5f06be063460a80ed101d0d7e205841b081e21c46304171841e029601a808500ad028e49e875a800b212c444884910a220ac07681c105aa03041a48343000a029405187350e2220340b88175102219e447d83e0851700cc02b419984c247fa0c6c18d10a206645f6828d05162ff40dc85fd177203ac4f58245049a2d4ca488a430bfa06645f6828b17fa06e41af8b390bb6352a521c28b17fa06645f6818d10a20a340dc85fd177203ac4f5824d16a6) (ReplayFast.packedGroup 6 0x47544964b89a13a5dd2380c3e30a961c02361c69b0d852dce1d883932ab91c0693a87011fcd2dc63a286170efd2d8e5ab909d23792d6e7f28ff122111b8637090e696af156c8844b558b4e454a5a3c66f27891e9633787a496871124aa54b3b9c1a0b5c7194b338e2e19bcb924b318cde252a597ce511cd9252e2ab894a965b3e147d484ad1b552b661fc908e955f1cc42fc9124952b1c34a04436d8cfa0db202bc03300f6015c95d4a93880613ba546cad9071e38ea526c7eb25350dbe157871f0a9619ec1b749cd8eaa031c15b84c292ff0f8c7f3436f8722444c1b748ed8fd62a5243ac4212f5d21be09d813d046e01aa42ac0e528e9214e0e290b0909f0b546cd473f8a8e4ea2395c73f22f105ce2a784f10b35032e0658f8308d63de2065c46f08da3dd2062c0cb003201741ed86610e06198c38286510de21cac098812b026e2e5c5e187b30a6a2ed41c4884f177a116c0408447169205cc0628853151a0da45cf4853976a214c1c88a7a90a71504526484f81961cac00c8131107b2ebc0468bbc8e57032c00c805d0e56049c41e8b648e571cac00c8b6500ba20f62578bc28e571c0c38280bb019640a441e80810e5520f602e8173168e12bc5ac414b80ba052c5bb84af19191cae38186610a6a01741ed865108b61eec63e414b80ba052c2548b7882e716d42d99284829712b402e40cb82e6032c0438019177a041c0a580cb02e6021c00c8bbd0b32321225dc6610ca2118a0b9c0cb010e31e402e84a918f9032e0658b3b02e61cac00c8b31097616645a244bb80ba0f6c330865108be2d0c59786f90e062cfc27484bb00ba16bc4e683e313791cae02e9457167e12a45a042878846100a0b9c019166201741ed86610e0605cc092872b168105ce02e83db01962cec0b98b4328ae4a420b9c0cb1676006459880790df21c0c2a781732db613a20b9c05d07b61be438286ff0b621bc48cc84232521032e0658b2d00ba12bc5a0414b80f2055a065cb3d019611a45a140cb80322cc407f807900ba2d04254916b167d006600c948a818720f4587401990ea022c03c805d07b6198c38285af0b6a1bc497a8aaf050e2f6c01f85db18762fc400c80cb17460e2406183e116aa0bfc5ba8c5505ae0da44bf40cb8b6a16bc97a8bdb00ba0f6c3308651288e2dd4a4c820508b601aa061c08b171a21d402e85b50b5e4bd45ed81730b6e32040ed8aaf007e42e403c87030e0a02ec0658833108e052c061802f0856518a065c08b10ea2abc01f90b9013a176c5f88017019a0c345994019811601742da88750b5e4bd45ed8aaf0bb62fc40ad803f217202741ed8287002e01e44278853105e21545c68019019521564378c3a82e7022c2da88750b5e4bd45ed8aaf0bb62fc40ad803f2172027402e83db050e30ec00b86630e0a215462a838302e6213c429882f00322e34437c3e110de2dd200cc01900f20c349c6417382b6006403c85af0de2529c0b98205072a0e3c03595951525215643a8b89155d006e0ad801b0032217c42a88ed032e529c19e860c96ab09840384b4bad1a033243ac875266e2d2a581c1b5038e07240e18b0317f1093e16585af0b6a0b4c16a8c3b049e2f6a5a9c08902a12d36207880e9673104c4074b3397123152065c07104c2315202ec0cb1f560172595c5af0b6a2f9497a8bcc9607198c2d786510b6a2f3c5ef8b9895733ff4a4e419981260662542d5511011293e0e381bf038a2f84a428c289417077487e405d819616bc2d9951f00b921d60448083166517f607980e5171d017602e80cb0b5e19442da85b30bfa03cca4a80e5171e02a400a978f07e117f6542805d028a2c0c2d2859d01962ae452785fd16562abc43a93070df21c0c59c8bcd0386071c9c88bcf1f8e516c18f802708420aa42758a0a96730174a319156950b17f40658b5b28b610845424b0380ba518c4d7487581962ae452785fd10e92ae6016945a949f19842d785b50b66061491a83f090eb01745578a4f260e518c43a8b5b27ea2d3243ac05d10ea293e0798a3581e2307a43ac87500ba2abc9839463019619842d786510b66293c51a812b08c20fb42108ab9150a070c8ab4ab997b611ac5ec4a4f80ba2c040a48245109a203c48bc1b5122e2f3251acba927ea2e6a43ac05d155e518c06586610b5e19442da8875292a118491a945b285600b40c28a4f048a2ae45808b030ca2032c43a978f2172027402e8aaf29ce509451a4b0396ce04bc5b14b01acf6416255ccb5716b212ac5a34aaf81162d52527c5af0cc2032c43a923528b600b4a15805d0b6a16bc0c28917179a52549839463146a554c63e84ab18f128d65a38b7308d62dd22fec5fd0195282e3f38574848f16bc12395e71539091e2d785b116022c0c2ff8afa80bb032c2fe805d149e091c0658b59146a2d1c55c859909562d5a02ec247019616bc2d98b492a3e017242ec5af0b62599202ecbc716722eac0e186590cc619442d885b5177a10745b88fab177e01745d78e110d9e2d4c046885d2b1a2e0405490b9007e309c11e8a0b155e073ca494aaf8b5e19442d993f108425e3c1f6485d811a22fc5e18fab177e16bc2d9858510ba121a02ecb711f562efc5de8bc70df216c42da85b30de2176c5d6805d010e2cc401f801501522e045578bb10f0a45dc3ac830b14ea178c9f84aaf96e216cc2da8bbd00ba)))) (q (q (ReplayFast.packedGroup 6 0x604b0e510b8502580287dc78f21f542c6031978aa05b0c2c42a4eef8eca1e72770c7470a024df276fc1d506ad332e1cd910a8f3b41c4af943b5876a1e72663c7472cc531a69e88fe69857094485848b986164ba2180c0fb06011a8e41780c088e31cf41fc86a30aba10d424988b908e10fb609283ec973f30ac5cf8efb08923bba5cfc44d173d30ae6658cc9088e331a1f6c1291dbe025404c809123a645ec1f683c707864aac1c08b9b04e6417c61588ac87db474c8bd8edf0132024401280270fc61b4ca2e86d10c2e195c0aa83ed173640b41df82bb25dd0fb68e9917b0fc61b4434286570da6531c3f48c690bc209cc00982bb077e0fb417d92590efa0994b854edf818e04a476f8ee10fc6506c3a187810efe16548104ee18252474c76f80c707862e6c84a81d520421fbc7709199a2b61dfa770c7ef078604743a3876b0aea166a76fc0c723a64e8c1aa810705f6425437e83c30fc61e0a3cec1910f39344e7708d131dbd45fe66b820f1d2545ee35796bc8883013c220510b94d24232866c715219942ee3ca97168f3b177c85d8c208c8b06c488581d10f0d18fe31f86452e421e728bcc0e701990d963568364a2d719d4b5f51678e8e4a32634cc69276d31860828c6090ab029c42a4b738cfa2dca5f0c2af17c10636041818c86bf06ec1af4cbf874632fa8b0c0ff21d124961c88924934b1c1c4d251538e1e48128a6c69b25ad449e38b9724a23b1c5cb8946479f56191a546c1e515191e8e33e87a294c31ed453046078cba181a4cfc5b5133d444e388927ea1d71c6cb8146778cee487286ec70d27f940b6063902c8183038c0604c518572314286ac1b72a8942c603e90588faf1d343eb434b818e0d2a84ac0c724c142360639248a0f7031ca5a5065818e4eaa831c0c727850be606382f885ff031c17f42fb818e0bea396c0c70e59414e06393548ddf1bbc37886f30dda011231dc6850c7540be39b93d6a0531a04b30502787465722802c0c7204d3ff63c596989ff71c64aba4ff78f1e5a527f8c3a32c2d3e76397931a9ef71984ad74b05960a01727bcc6712cdd3c5e21581db227d030604f80c08bcb17948cc4eed818e52f2744c31f23f12d360458b4c9ca311241cf4e3b9372449c4cc4e338ab626ea706c337065e02d488e4e0b8e421eca6cdd75522f64ec26cbc3a12875352e2a283e31f0134be37686f309d534b607980f10ebd34ae9048777239925be2c28e5e92d725bc1fc896a9a2348eca0b8fed2366448c211845d024e1672652c4b3213a4f82638c14d136d31a635888ad0c2e5124a14905e98cf0c943844c65860e283a17ec0c705f9318e268926498c351fc0ab40d1a29a034262fc0912041138e07d94ab269a036406f84e32735314e83d90dc8c37186c8b340a584220292580ca6113a6154c4eb494b854e0aa41228205268d241e03e8b0091eb03b416a83429107075438482e126aa172431b82f30d5a220a440c1d505de49f49c3486b820603240639387084e1444a8c876b2a920f4402246478206109c28a850d0eea1dac3be953b008a4e1c24b954888e7041c2ca85150a1a1daca9d84c7008911461a79328865b0cb49588330873f020ca834367882a10747bd411f935626d434e89a9086211e4338811f13761e342b193c7216e26cc4af88bb122a0d9c3a286470d6a25cc228847310d60e7c4d84367936a26a433889bb216e257c48a89b70fe643544d8943b074226d44d4867108f21a744dd90b712be245436085f308624f1c4d9899908a205349b4898a823f26d4338847913561a74440891506ce1b044d785f30fc21f944dc89b70e1a43542fc9385136226cc4d6811f2c7e159c0d295ce9103254444087e1183226e2440c9ab135e23d447743678aae19c41b3445192e626640f48791136a26a4338847908621a744dd83c5216e0ecc4af8c5312390e7e338847908621c8c34e888113761e342b193c7216e26cc4af895b0e8a191c45a88bb122a200c327865f094211cc228827b0502247402989670db208fc1cf838d0dd226e2440c6710fca1f744d7894b13710d9e45d8367194a26ca08fc973135626d4337879b0d3a1d5c38687f30ff622044d68567023e26a423c84a10d820a042f985f912ce49e44d9868d13024e0cb1f864b075a46ccadc85d313320ee49db411f8ace1e542d789ab0d16241cb158439093a126caaf89b30d664e0cabe811f002a0efc448905308012206337855d2e49191e34e8915117611e4323430f91fe220439a833d2c120c3c2f9963086cf120445d891527ca0d9c218869d08e13176063898098ab09441268ebe84973464688824b1a51085633981e305020852628c0c707320be2180c31b06024c0406392a4986703a40674c2d8d2208e411f8161030d307e3f786d2982b00bc89581db0f01300e35a956d2bfe50849174bfd866245841994bed861252725f2c64f0cbe09025f0c71907225e025efc2d51c152f669df816f202a41925ebcee3199a084c73f4bcf8dea036c1994bb9841e3a225dac71d2541213e4278f1705ae36325d7c957211a5b4a065c0cb1a5a34bc2348d2a97570c5438482df22fd2ea621a90952da52e8e39087eb0f5d2e7e2258eec9737031c8024b99855e4cc23f4c6830e421fa25cbc2d51b051fa63f487ac909f0b4442749cb8d5a272a5c7d08912592e362a087170cf6) (ReplayFast.packedGroup 6 0x4a4665e807b1a1132b6041808b00fa32b27bec7492521354e07880e51aa53bf677e8f090b063bea77ec5890afa3bf277cd4c30279023e047802e9af701f46a04d17a616341c68b4b158bf22c526b8cd711df23c0a6b8c58b0b0e3bea632c999076226ea514cf7d14da28a473146659ae235dc6bd866518c94ec64db85ff13614eae38a8542a7530c24974539782a60554017538d8b123c0267dc66f0e1a5772332cd7104a633ea329c6530cca1182516ce0529e2398a2e1c5c30d29288635d847d145a288203fc07f1a114816902847913dd481635d84792409470e55291c315394e16210802ea6fb0e9c3fd537ba63622b417f536f813600ba9aac0fb063e0372946c20f00bd47f6004806a943327d41408a18a32309ac9db517f81e2526c44494c8a253048c1df8047224301341394a1f8416287a81dc68d20031c8c8004801900220cc28684b9161d144e21184d501fa144a3f8c6c90eee1fc23fac1072a21196e3ca865b0ca61e4c3fa87f70eee1b3a088cb0f106a129442083910221156e2a9855b15893efe20a952c9efb4dec7df85851f853d0684180c718cd3ade06382e90e113ad6113961e9d5b3cf43e68f409cf739ec76b81bf1d0939ee0e081c51cf53a9e89483009d2f3a5c75381c703723ad2753ce971d4e06f476d4e97837607240e28eac9bcf3adc0dc8edc9adf19a429694029a730724b534d3184ba33760e681aa8687038c1848bed29fa0d0a65bc2c7134909367e795bb2366004caec4001849a0002633c4cb18cd2bae3ee87212e2a1eac34882a8863334c469c8cf7088e337203ac7dd0e421d0c18c87ab0c9e1f4c2ca87830efe077408286510f2656fc34887af24125c54ad8849102aa04d41ab82a92076253418a807515d632dc6988bb91a7311242258f8e996f279c62fccc31e01279e902896886331f743a187210f2632dc4f381052e2a1eac90487af0c9e194432a86570d2204d43ea8c5f02ae01442488027004a536c0c583570e120c640b58499266a1dfc89084649a633e1c676844d1f61338e1ec95789987346c2358ef693c7278c23684691a71279e4f387dd0e421d0c3c187ab24121a3cb664cb78fba1c849464bb9996611ac6714b9f9a0611ac6d149e78fba1c843a18783020e1eac90487af0d1e1a448748157026a0e9c09980250316279c7c38ced1d3e36b452b8f351f620b5422689e893cf1f7490487210f561a443a18783020e193c3e98157004a1ebc1d3818b012201e4099813521d21a3c8fe89e7196e2e7c1078cc31add2e7e3ee8d830fba2ee439087ab0d1e330c10782d5173e28e2661ce97095e3a8a5dccbb91db932de4fb8cc3196e3d042578f26996f32dc0e081c51cfd330e6d9844b12d132de0769335099a32dc7be846b1a6132de20a83e319292f5e6f984af1bcd279e67b8cb7095e3372372cbd7198645fa36dcf011d3e3cd44f38f5a8c831904b8446d98cfa078c3c584350d561b6448e88e512a2464436d92828db31b9436c940a8c4b1bf437a86250f01348e03e8d22984b0de41df4979812e25e2227c671122a22d42278c250d814d463f194c68ea7031c2d8875327814d362d7868d0cd10b9606382e4a68f1ad45e046dd8cfa1b7299fc0e9097a13f2917c4270ed61dd4568922f0e11237620f81c90eb22372111c22302c2060a46cc0a708365e9c46c505f839203b49b7425f8b165ad210dc15f04be10a42e5905f043642fca6b418d8116112c0c68847109220cc8a1934528dd4cf69cd940ea66b041c28653318f165ca227cc48d0e2213e2997d3b703a2284298bc0292ee5175e2d785d72d52003c0b19316a6570f6cb54501189e64f842ac9010a653157c496487b855e21ea978c00b25e14c6e0b381aea60f3a6c16a8f30a603024c01752fb8b964f32978c00905913a560b783e31d294bbe0e8802ea5cb0ab439552d782c606225ecc2af071e2f62634c57714c12ed64ab83e318d128b623c8a2c90f72ed443d8fe68427084c2db89f69023027c40852cb9bf2381435f8e08a593350414e8ceca57717d498852b18e8a184c87b52a18022004c1645299805a00a4286460f8b6e1064307415b82b60d7a745c5e105f136467458f1305aa364294ac2bb03094a46063834d0f014a3609487aea50b0ee4a71527f887a242293ec2b7069a0bf28dfc1ab039e07443c04c1d87c646fc60e4ab58e86322488a8ab50f0146de38a91b6a4c319c424092fa96ab0abc5aa52498a82152c54c49e7841a0b444f3522f87a20fba864c535015e032281fc6830d5e1f7c3654b5b81424322508c00305f20aec0d54a0f813e527a0a7c309029e40fc8bc48d981d22362321c55b16b5190632186412e9d082e1058a0f0762284290ec0a7021d48165508281142547e63f592088f7f16bc39187088f7b15543e087bd0f7e239c9644b4b8d1a5622001c2b705f100060dc92c7104a01b40008003169547ce0819510a3c701ecb3d829ca3bb0ecc97251af8e461e027ffc0c70f011f062aa89611ffd1a8635087c091e7193c3e9479f8aa626cc2a792370f3e23cc4d7479f8a9e4e0c1d692370d6650542d896330f3626644d789730aba1f943f381e9135626dc4da870d0cde56e43cf89811c76418c24b916b136207dcb1644f989f246ba8eac2b7069a0e9c19982f922f7072cb424043808601aa1ccc3992b9607d415c92990d1a)) (q (ReplayFast.packedGroup 6 0x11741f485cd0a2208f40818bde9b773a5c406414f85e21f942cc86bb27561d2c6db814f08ba109cbc185109b6f10ac31a8cb9805214420a7c2f10fca4eac3a794450b261bec298874b0f8e1f842cc8577040a0e8c09d95f30206420c04e8511285a109ca1886011cae36ec0a787bb28f233d20a7cdbb1c0237f465c8db70106053a9d5c2f10b321e549d55445821257b49e753ab87461e7409d531fa6da4b5428842f1a75604bc17852a9884e0f44aa442f1823e0a9417893ab0eda1d949bb87db06f6495c7bd92349b2b573454642f1a7561f343e482f10f2a07c480c91c9255208b4334852d0add0bc63e682a50eda1d949d592990ef61ddc80c86bb054e047c3499299054a1e54178903b263e117a178c693299e1e549ad892123661c24325837d1cda0e8c1788d9508c150d690d864b2c7e100400981aaa63f4d6c2968d9507ae4c7a9d5d3ab286701a408f4f97811243d47cb93fd9ab63eba6aecd5d133225cc4c095b913713b6e80c96da94bb29748938a669d0f021c64a421d845a08726e4cdc91d0e39dc0e18edaa7574064152876d0f2a0e8c77796db02754e0667380571a794c7e1728c269c5738ac72e52e1a3e604ea758c0fd1d61499e01693809167499c382865911660dec96852678f2a1c246fb837d2bd64b428dbc1db2601315662a824aa34326c44d489ab135a46dc4dc5057936617d44d8450b81e2142a508c1cd20aa0a4c5084f758ca2198c1204f13843e08bc3344ed58ca2198c11f4eb18f2a036c932874f2735388671086bf1c81398632a92669caf39c473084691cad353e327973a81471c4c49780a28bcf486c2f34b499aa6353a119c423080d088611082329487290c5a445e78f2a58fc32590570bcd01de34984608097012c03b4d77948235dc51c4c538582314a748c6b704e539e670f83332c66048c00581ac9af339e476a82d51af13a3635b91e49d07213c7488d6c9c3f0ee497049958c96265426693829ba7502417887be94c727b498f4a5b9ba63c4c1868eb0846b08d4aa344719336298c52e847114b5365632a968e9aef292451d93ab147935ae23e8a3e9abb19bc3368ad69ab710642098f749aaf03ac0788d76967703ac0788d8685a32cec6ab8d5b05a23572590cb211d06365416a8e8c97bf04ec115813c964b35645ef8e1e96433a0c16982d11ad5280e337867314052c765908b251639319e9cd8c6722a945ce23e8ac6a2c72a942408acc9e2b03c4a794e839d06361c16b8f14a2a707541b050b997aa074c11292270e1125de00589769f67339c2be8ce89f2f0d9c9354c27aa364d5c9fe4b1b984e2c6a2fdc5fb06ce37667cb840d1f0936ee07280f11bb1353e6dd8d4f01ce356a794c303286a266a75ec47d13813a16b6394029cfb11347c24dc79b8e3ca26e4ce871cf9371e07280f11b921afc6ec4cbd84c246848bb83be995b011c1358076984f02246564b1b995a02340428cbc951b0034b144a539a7a15f469f499393263ecc2be8fae93cf25cc140896693bf14ec4f34995ac7e40c4191c16706460b224c9c5830b123f02304d173184e27da300ca53291a277a1b3c40f06cd17ee30086090bf62c6a4c4ce8503820724750496592fa26544c48965132617d45464d5f9abe393c2578e5c9337266c78d8de306163af24cdc99b1baa0c1c6e3499b86120c347594983861221524bbc00f024525d64ba89c1130e26844bb89db0ce256e24bac4810b1225d44cd89831ff627224c6c65713193ca607280f11ba939b63a7832c817702ec85c4e3d8b66458a529c5ff14a524a6097812b1251370604580e51c79219e4d88967130226e443389729b7336e435f8dc09c5738ac35f8e6c938f022c0a4884b109a20345a68366938b022c71e49c388de3ca24dec9c7138a270c8a989bc9a2f022468b4d238116348aa14d3830d6e58cc8f24d659aca357a03fc07f1a2d24a659d8928823f1aec08f4d5381d6354aa12c0e52e7e051a726c7e1075637de3ca87c706ee1c225adc27b0d7e35946fd8dc11c2a37dc726830916b501fe046807e9d0f071c0df81c51e3e3a1a839c03320e651c4424828128a539f678f8e7ca81755f400a5409a5ae06249fec5b50e113cce51f848114713c7e0da94331d2d39f60e081c91cf938f620a915693b3270c24089d89b1b08344fb4d659ab21afc6b24d779aee1afc6c64dfb9c3e1afc71e4ccf9baa3ccc78f8e83199e3cbc6fd80e50832070c041844d15094fd69788122a1bf0b445204f3f88262002792c2d51171273e3ca870921be19a412b8169139d3a0679281c31d013a1674281c31e7d4f8e4288174a0ab07340174e0fa0aa107420791b31cad2cee59d82d305aa383a6b4d3e31b1a070c6b453e3838207246b649299252356c1688d56a7af162451f53d183a608940c182a1075650840fc86b706f609e2748ce8705a63a429e3c22b054248841d586b7039a07ec1dd8278a24302445024f3b877e44840914e3588fa26ba70cc0ed01de3cea58ac08700f63502565c47d162a2b2a6decdbd1c6a22e470c4d7b811635ea6ddc0ed01d6038c6dd53c58d6e500a65dc087197532be6728081195d4f0e1858344a6174c2c7db84131f314c2e20e840f1f454a460e981d905ed33fe831893a9993553c7854cbb80f633fa656ccad0106022c6644cad9976021c7134ca9995a4a4404380811951) (q (ReplayFast.packedGroup 6 0xdec3f28e56823f170439f87e507d209c408f864b24364e0c359874b2432100408495cd151a387c1dd9434823f17040a7873f0fca008c1f487e104e2047c8c9812f0446511484581092c665784063802f0d3a480c30089b713ce26e471d8cfa8447170408f8041025e053c39f87e50046464c35d83e905521f842cc857704e21e541118df7164a1f2cb198e1f177636540b28d172cba0bec1998e2528ce418400796151cf248ec54b86f30d16393a111c7e50fc21e5437686fd0df61be43e182fb2476088c3008f3284471a2c2e8967904465852592c12f164937dea14832d164b1f943f08e5724b238ba08fc73f0b32050c0a787e50b821f84138811f26ee2c9437d923b1c5d2c963ca87db06f62c9406383aa8b831cfc13885c10e963a0a2e0c73f0b3209c435d87e50fc204ec09e814f00460fa472685f3085636dc31b872927061acc2e094171e65170609e813b0fca1e540358043001a002c00485c11e46127c6fb4e4d8e7e09c43f287e1029e008c3ca8e830b62192c90d938308020034008801307aa01acbc5872d1bef1c247268df7056e395a741c7e50fc2047ca0b8e2f936e3ccc2fc89b29b7304ac6dc4e239f2e3bf26dcc45d023d35e60738e0e978b0efc5ad827303f2573a5ddce111c4237f4b0a83811c752d6e1df82731e76198c9ad4b2586f60eac22e8d951f56109c1f7935b06862c8a101c3bf14c649f415b817d1c4905961df820305820592531c39b077e49f415b915c947f3eac94a473f854a1f7421dd19f135d0d0e22e800d0876559a138c59304e20d0c39f91f30f9304ac22e473f8f9a09c4a678593054a28fc835814f0f921ddc3bd87dd068640648e486bb25320aa4592812f14c611749c491b304ea192c39f4b259c8e419417d8225057642c2531c14f0b26406435d9299055209c4b6d87cd299e0a9451f906b05961f143bb877b0eda0d0c3ca812f08ba3eac8d989210e120aec5314aab8b125ab251fc593054a1f740a782710f921ddc3bd876d0686265c1d590190d764a641548795044a2aac51d818b044616bcb0a967894770eac5908a4914762cc451f4aab8b262c94b3c818b15552c963e485930f2a3eacb0a8223155735ac510c3ab0eca1afc7414665955619921a1c593203209c48e494cf029e1aec94c82a9054a1f743b6877b0f921f143e6854f0f2a0d0c08191f301561434a9f95f3243641ac8f281b1164a099452e8a2113352c967e3852d19c50d0e2c982a50fba09c480c96db299e053c35d929905521dec3bb87cd132e46541d582cb164a0b6c7d78efb1ed23cbc6f58da7038e0d0a592c5931c69265e08e856e84e3164c15287dd0eda1dec3bb87c90f8a1f340a78795023e265c08191f30a1a486c94a8eef20e209c406e936b2b0a4ab409b845c84e3040c28692031c6a0a9483591f320321aec94c82a908ba263409b82710e7d263e4cd898e94cf41c417481850e12004c24f427184e2576c5e24a639692192c0d78a6293232d249358990932f053c2c987cd0f8a0a943bb877b0eda1f7408f8edb20321aec94c82a90f2a04ec09e80630ade3fe47e38707281a127424d94d906620eac00a8b49131e0b2c17e815f1d2e265c4cd4a5d94ba19bc53349919c5e2d6c4c84a639d2e265e23f8bba932335946dc8dfb164a4ea4711476594c635e239fc98f0362266a38ad17322c61d9438a873f1535263e4c889971662263a510ca21240a3b9a9c7c8ad26360bf294ac6510cc2116a723d29505f538867108e46a52b4a5417b52438cc65892510c6bb05422884902824b1d57094c755414fa866053a912c64b0bce46cc4c64f339e6626da05dc7050e0602ea8cfc9ab166226e27f0c0a92f193cce4d589b9248626b273bd5a1043e59fc65c934c978b4c6c17c4aab9af20b5c1698e768ecb458c2408aab244a2b1a11acdeb16424ba46d3417985f60bdc3828234829f053c0bc85990fca047c22e84270a22040c0a14179829e1e5415287650eda2f148f9811f0d26117c3309637087610dc777907102f20052707c30b00012eee5dd8e0f1aca467c6dc4e8184b60a9a5dbc6b7054e353a59bcb37176d338e08d852b19c61c225e2d019029e08925ddc47b21e90896b6d8142829f1aec0a785b10b5e2f145dd82251d021f9430093371fc13a0635d814f044a16c45e28bbb0456493c330870300d214bc1328a54978b1ddc6db4bbb829e08942d885b3287e16bc5dd87e50c02328c6408bbd88d231ca5ddc14f0df208949278fab0cc21c0c2d786510de21e5494c83a30a5e309c22f8bad84ca326463e8d9922e529ae2d88bc517622eec5c08bad27e212fc1858a6a8c0f43a409d42f1977a512c7994225829e164c7e3856e829f053c09782f10fca053c2c986bb023e01dc22e84271d024c7c1128db70e964e0c12d8606844b0bc42c986bb0fca053c08f845d084e3a0498f9633044a01dc21b83ef271e1bb49d5d29d1cad3a0622e8077086e0fbc34993890fca1e5411e85cd02f642fc9ad874f073a395e4cc842f136d394e0a488491056211c419809f019a0304257833b1d01393e72994c3169237f46e48e4e9ca753a43254e4f846617ec8ab4e25ac66513a700c9c71ab6455a6fecd651c5612bc7298e250d7e393a65cc4272bf10fa60168cb8829f50cc0a74023804e008c288414f85e21f943f08599029e047c396868d2712) (ReplayFast.packedGroup 6 0x3c46ed4d179bea374435f8dee977704ec03483aa80ff345c03f4885a6ee1f52112c0e7068e2214419949d019a029c6aa40ad823e02b411282a50046159c2ca813d027e040c5dd8d689c0b089cb3f4d69823e14442158db92436008c1f487950d764c7c15486b71cee1eec6b44bbb892224348fe80c88e2b142428387430ee2326a112c225015a047c2b38ba30e2928b604b915a93b31eec23f8ea31cde37cc76881b701ca455a38ac7bb1f6211e44d44225815a047c35d929920320894154871512971c849604715a0325b6c056813d0206143421580ad20325b6c11292990d760aa415386b7023e2534932813d0206143420587430faa3a04a43854f09e239f481d894b0a2e1c52420c78120e2011238ac7151cc638146f78ec71f6e35046bd80e5014e20c401d8841021d252e35d8265129656847518f8f1f623f142db89d8844b02b408f8e4f20325b6c08f822502060c74286840b085609c471a8f011bde3edc0448e82844b02b480c96db023e089499b8bbb0efa38d47318f5b1b5a3cd46bd82d314592eee80c96db0a9e02b41129337023e09c468b84f11776031c39187750e2a3d6c6d68f3505a626025ddd0192db6047c13892990e861e045dd81090a1a38d42058def1e023edc741c0e5038e43d273ec42707e6143439191389cf3047c99a80750856341a736c9a91de2111c7854e53841a25aa0b4c323059205a41394e4f8e421eba124c249136d2f7e0ea9226815b1aec5ef80ad07d2008c08f82a50ace0aa448683a31c9b0e342a14e1785424b741d54d698c023f121cfccf906320e7a5efcbdf020602b4a8b8d69023e39349048bdf063a16542bb80ad25960fa4b669309026e33e454b82711b8e550470b93b11cf939365ef8103015a545c6b485671c5f047c6dc4e1786321624aa04cf9999a33e435f8cec9bcb16248ab4d69815a0a926a9c94d1cd91c4e3898d8297bf1aec0568d53054a0fa42ca813b17be48826a9c0ad054a159c70b80ad054a16542bb802307d21aec08f92092d9a4af454b82710276124448693372116062c0358d17001a0024a7494ed0c9617ec6a991570c0235a472984af1bc9385e08f8db90be63cca6dcc7bb152d36d62ca93748e2736d435f8dac8a8726ac4c089ad136e26e44d487130a8527266e190351c7e38747928e16849326ac4d689b9237226a2056c11f0f2a1d0c1248e0304921e5408f8743139204dc2838df70ace0e342a780ad19ef0e8c65eca0315d502b6124811f1392159c2a780ac971b03945c840ad8f2a040c06480af0e8602b43df8ae3026e141c6fb838d15d70c644df4a3993722e344d649c9823e1d0c12489c902061e5435d91f3253240642868aeb0856333c099813721064db4867894d0d6e0eac8f4894b0faa08b465e8517195238d46dc494b8d760994ba09487195233dc18c894b1a8d27be51c8a9d14f64c444f74bd981ca33dc8398d46939309242a78bd90ace141c3a1811f0f2a2724701d0371649272608f87950e8604dc6fb8319071a27241d18a03137d27260818743071a1e5406480af015a1efc57189bf939244744df4df782060fac1f9923900221efc17380c897b3092418e81030e86047c3ca91f325321434205842b026604dc71a8bd9199f031c176878097b309c47808b1b17b2040c3ce80c90e461dd400781871b8e333c6f5c1c521e936e61d582051c0a37bc67680a72675341e1328a97952e3ec2592c721074e1e7254bcf0b0d7e3f12124c11f152e2c941244c9f8e42326e04b8c14964b4a6c32786910cd61c848fc849107421d0c3ea83ad1649315678582519b0612bc7784249952e142428385950e86047c35d824917be04ec98e8097182a031c9e34249952e14242ca85670e86153c3ca8249297652ac05987bf2341092609d93370aee047c128824910271eec7d842499a0e1eec78586bd2ca6351c7038c9b1b6637cc64f803b284e0284a5695b52a0a453c38f82ad108e1d042458249107e204c7fb810e84a304ec99b811f0aee315478087bb1cba380c6f58d3d04a23da262ac13b266e047c2bb8db90f7639bc6a38c551ee536e608f813b266e44541198cc298ab381c6f9825184a2453a5ecc6bb0b6216bc558883a9777047c07e8eb1005e10ac41d4a97823e1d0c54b872125364824327866b0d221f541d683a707422c964c089b112ce2f644cc4a97823e277e71a899185b63ec23e5c6bb1432277c53b47c3812630523a9c65d012e010a39fce631bde3814763902d1e6918de1a8965d0f024bbc19945c188f23af21b8c61f005d092e62a824b1d563b9a138d0391c61088e4dc896706e226620d3c707066505964d784831321053e2a385391585047e138873f0fca0fa4011811f020600bc90d84271b723a0a08fc73f0fca0fa4011811f01fa00bc21387e10b3209c40a794c301b6037c9618009016a0594035813d252a418c1d54165823e530c39f85990275047e39f87e5004617048e485c1029e1cfc3f280230d760fa43f082710f2a047c2f9842b2a3236dc31b872927061acc3a581a72326010434582232c66387c0b29615152e3cca111c73f0fca1aec08f814f0b8209c46db81a70e9617cc9d5812f27061f943f083bf24b23cca0d3c74b0d664e0c3f283e908561ca43f085990f2a050c1bd83ab1b2a031ca74935b0be2088c3a981a71e46127a111d3830286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1df43a18795222a5d043ea8ab50a5614b4327865f0d6e1efc1199097025e08ec2e5816307b250e2110c52b2bbd056e0c58771015a1e5435d842b0a1a510c3be94cf2532042c08f856f0a5614b49cf849b075a0dfc0ad940100ee088a0adc18b08564cd40a180ad03161e5435d842b0a1a510c2b7852b273e047ca67877d0ee24a6499a849b06fe1f4429687430be6153c11093cb2882263c0ad83a7075a27be18c89ee82b71d0c3ab87950d761a541d5866914c60b94133815a931f263c34887aa931f1f443ca935b07460dfc1d683230be21004950894d12e90886056818b0f2a1aec215850d288615bc295939f023e533c3be877125324cd424d837f0fa20eb43a187570a9e4824309822107564a9c9c782e5077e056e12282db1da23a8c0ad8df284434824296852b0f2a1aec9a6822129a607c4813897585b625a64b48fb08937445427d8ab52636482424d43b98e861dc43ca935b22de0dfc1dc939f241e127a0adc15b1d5913ee88a84fb1aa525a64ba8e6e910b0c6452b896883174a645098e77015a22140208edb0e86047c3ca86bb147e15bca00852b131e031c3918775132e495c910818b04e22a5c5108a3a931f4a643c0935b131e042400a91810a19288651093d6973f4d6c64d883a942702b44428041023e1aec09792992032464c7278b9f0fa215bc2968fc7022e284c1538257045e416a5cfc11f0e8602b40978e4f25321aec3ea86b7212e284a442cedb0e8602b408f8795173e39dc442929902860dec230845d00ee28fc34789210756031c5d54ccf85be0eaa5cfcccf173e1f44056879506f615bc295852d1a261bc40638721075608745cf80ad0ade14ac6898721023e284a689d2990e86047c3ca8fc717572eac3c04d0da7ee20ec9ad4ccf9db6050a5cfc743023e1aec3ea864f0d6e4a6c94c9019054e284e16d8a96931f1e04384810927291cfe94d8d068ba72a6454f8a13086a520224dce35131d02ce18c86e512d102b62a780ad0936159c2ca80b302062e7c3e787d10e7e545c081811f0f2a1aec1f48023285a48642888a3f084e117409b806921660aa42e9872d0c021e745338cce8ba71a2c2e9928b0306003caf94ccf9e223d9c7528e531f451cfe08f87950a0e28fc39f9337199e1dc4704879c999f28fc6898cce8e7f047c39f8795147e141c08183d50ee2187c3ce915b00ce38221eac7950c96100400883d50192031c420473f8f2a28fc35d82330e7e34343b881db0f3a382404b80690551343613d831d0f2a28fc28381030aee047c35d8d13199e025c09b806920aa374c1548781036a1bd4063907b066626341c489651aaa34324e3c9c722ae38046ec4d55a61635546bccd7b22ad343671f8dc306163872667c45d027e0fbc66780112be51cfe18e8795147e141c081811f1bea1df43b8879d1c12019c9778d0d00fe15dc39f8d5522b606d423d91569a1b1df403f90331a1a38fc6e18d791c393826838845d027e0b9c38483d1093d37d6ad8811f152e26b42a089b89ba71dd43ce835322b5344e391868b2b1241c49c38780973f126c05981030b2a02b408f91150466374c5cf933708a7114c22e4b9f8d76047c88a8db7063a040c2bb8b9f07d2008c288842708ba582c3ea86ed2406180403482a3048a35347048e75229e37d25cfc11f222a08cc08f810307d214445cf842708ba04dc03490b325b2344a6e9c6bb2b6256fc35b9377292204dc03492d90542344e4f38e3b1a2509464f3915701d6360a059c11f016602b424d85770b2a3cec99b83e90d7601a4910807f00ce159c2a78dd30fa2094407e926526060ca4017840b085609c43898e9701d6455a128c6bb00d215dc99b83e9244204f408f8251048a385c2f992bd06223cca70bd2cb04e21c4c07589071a8239f468d4dd3823e02cc0568f3b266e0fa435d80692442301e88a82331d622e7e88a894d1d192b7e6e995488baf1a2c7ea85d691fb1afc7c340b38936142428380ad2b621d0c2ca811f0f2a23f4a5d92652956004405987bf07de4a548318ade91fb047c056849b0b2a3cecad887430d7601a409e8b9f2442385c47e81db1ffd2e7e24d85950a9e159c79d80ad2b62141c2848069266e15dc7e287d1173d2eee7cb89ac973f4cdc03f811f00ce04f4034825122de2eec1658c070efa4bbc139873f131a46cc5cf8ee7184b1af44d691271371301e9658271284e1c4a128c07f0f2a279c60390331ba237e47858251295a58541818c249f8b047cadf91150d6e08cc7584f97a23a26e27c7cfab2c293dce22e868f2412118421b83ee9e77126c2ca813a9dcf3abc6e888b91db93b1e4b9899913723fec4c04e7d8d7e353273bc4390add126e1529019253202b408f86bb2db63b1c8b791f51cfa01a4154849b2a320424138850d084e26bc54b8e770b1204dc6d6849d895e3e1a24dd01925321aec0568e7d00d20aa40318ec70d6e0a943a1811f0f2a15bc7fc9671266e1bcc24d849d0cae1a2c3c080151d2210ac0d286309d8f1aec80c9299054e02b408f8e7d292201a42b78ff9093653a4758c9e718bd39f680c96db1cfa02b2755c2a5020657cc28680c708561e02741cff908ba5b1c24d842724b539f6970845c95bf0c7493292db177527f64f68adf15ae2a2452492bb13f939de71d8ddb935e3d6c72485891ec52eee5dd813c9ad31a4c11f4d5581ca) (ReplayFast.packedGroup 6 0x32a435d821d13920aa40a492d5040a211c42482451042450c96492a31771092e35d87d51aa61bb47f188ad04f2087484c9316843b09c474b8d54817302dc05686bb0172056c2b38a8d29d20874188824b04a310ac90b424b815a02dc0ad856701722a3410e8311023e53a4278864b07d60c644de421d82b616540a1838d015a02e42b38a8d016e153c08f83eb19ee39340a1415b816e0a9205cc0b90b2a050c1d0839b02b505e601191c882b7165405b8143071a159c2a140b9932e02b205bc0ad299e153c08f87950e86056c2bb85670b2a141c2848179008208745468123025e53a405c80b71c9e1efcb018251049628fc033923f2c164e7c15595be89f74c2c6bc42ab875a0104091800f025e41940c4802f036a192c5a49337055641545a4812f09f627f4691915706ce356c7ac44fb9ace24a427d84af1b790aae03f89c704e1092e3ca87430a0e14240208123049609463be8775173d092e54687950e86010409180b701721efcb01812f1c9e4cdc284850709e21aec1258771273e1c5432c900d15b656fc31b8b5a84970104091812f20ca2d2499b85770d760aac04b95a1005e06d4292421d82b608743be85090a0e05e412580ad00ce4134b1f8233023e1aec8b7812f0b2a48fc4bc8271266e01fc2bb802f036a4c2c12845d39302259c5dd83951371092e10e87750efa047c0ad8179015a142428385670e8604bc7278c9b1b7108760ad8179266e165408f87430a1245bc12587710a0e326c05694cf043a159c3ca806725de04bc91f90952b62174c3e883811f1e175c43345d38e86387c08f916f09e2445423882330a57279c661424b815a056c0bc821d025e4254ad8811f22de165491f811f0e861e043918866843b0874056815b0ace05e408f812f0a56045438a916f299e13c432f86b30fa20e0c11990a10495087608f815b0d7614ac2b381790a12165428380ad025e13c42a78e4f0ba60874a6787431c3e56fc3129195201a0ee4801462580ca4bbc52e8ead1be60c2c76845d3823e14ac0ad856702f202b409787150ee24254a6787431c3e45bc3ca84f10b5e184c313935b046606c412587d106fe0e049cf892107ae19a484f85c50db64814736424b8082425472787431c3e45bcadf82c508e2193c32f865d07061c1c125958707b20052125d337047625cc902824b0cca4924524452b823e02b40ad856702f204bc84a8e4f0b2a533c5a493370a12141c2bb87430a9e13c435d87810e460fcc1558a2d2b4206d404b90552c7e08cc292c21d09f6271c045807d1a7913ee494837d965e2902155ca97043b1edc9248ac323b22b5a0bcc15b0a0e159c3a180ad0f2a05e43ba82ab043a28fc1a19626843b056c056856705562a342ca814302f21dd43be85090e86047c3ca83eb06fa1f4424d821d092240dc116935b04420c5224dd1cb1a1908760ad8509023e02b4a6785950a0e05e43be87750556159c0a18a8d29d20fac1be854f0aee1d0c7bd87d1093608744a689050f2a1aec11683a30d2a4f1489d9391069f2764642422da2fa47a40e78b5a843b050c1d6838d02161e5435d91e1077e32a41a6834f075600bc04d93d1043a245c5218d77031608b407290a48937175481d82eb07550df61c685670a9e56fc3278524855705e40ad8595028602b408f87750efa159c3a1854f0f2a0e341bd837d2b7e193c32c937725361c24490849a82f3056c2ca80ad0ace0aac0a1838d02f24ddc54683eb023e193c94d854f197a056c0bc9377015a159c1558a8d07d616540a187d10cb2193c3a194cf0a9e047c3ca83a30a561dc427d935b27ea08849cf452b871a149694d849ba0022b8c57542ab82b616540a180ad06fa0e340ad81790d6e047c327929b26ee19642b3854f0f2a0aac9cf8921073a32f2155c6bb073a0a846dc417982b616540a180ad02b6159cadf837b151a05e4391960308ba1104a7487710e42031c3788595299e2d2408f87950756081410e8319163633e402f8819261636ec656809b192a06d48ad422d8f6e29ec54c8aa5055e14920bcc15b0b2a050c08f87430f02056cadf8595015a533c5a485670aee1aec1bd8a8d29d205e42d7805d018a2b6c86281b5031639bc2578b64831701748ab89c5081a31b20bcc15b015a159cadf837b151a141c3a1879526b6048c1a183eb023e1e04110939f280619ac35d94e9071a153c0bc818b0542096c0ed90c506222baa0c5c15b015a159c546850702460d0c1f585952b7e4fdc32b85f3075a14243a194cf023e1aec04d915b25de189430f91291d221a548ea89ee82f31e5408f87430f0202b40ad95bf06f64d6c110939f0556159c546850702460d0c1f594e927ee500c3358657071a042c1d1822d06463a442f883190ba629ea0b4c37d199d056e08f815b203202b40bc919323ea04bc3a1818b0ee21e5435d842b0a1a510c9ad929900821df4a67862f09361f442b7852b023a4e7c99b8765129a05a415d978b1c8d1d9635d83bf056e489c51d8d6b0eca466c4f6916c893747d409780410e861e5488a97410faa13ec55a852b023a1adc99b960b0f7e5e2c0d885cb057628ec6b589e70cc905e60ad80ad0e86062c3b887950d7610ac286944326b64cd494c877d299e047c24d87d1025e01a42b7852b0a5a04749cf933702f20c8c4ba92d5045e273a4bad79925820eb44ba449b8ee2)) (q (ReplayFast.packedGroup 6 0x471c04b82a1054e08ac0ec804080d7047c011806b266e48dc1198220824348dc1198121044101063a191c50a0e010432f90550dea0ccc1c4893a824328348e0909080d7047c090806b0046168413b8249239204ea124c11f004648dc11981210b4238d4124412180d6047c01186bb020e50b4090931f238209841104121823e01ac35d8023246e36dc0838511084e2a5c389812118aa12bc35f8f908443278c12441ad810a021c780406b8046047c3ca8743238a197c32c806b018e06b48e9893b211a0ae41c4935b04424a041e882a284431d0c03580c70046047c8e286590f2a06b48e982211276197c15c838926b62e6c84683530efa193c13382512512004c151c11d093d099e3be842724725b34170958884a3008c08f91c500d606b411083530c9e197c35d823f176e406404c85a084933e647da846f1a810886011811f00d606b48e990950407092494341ad8e86008c08f91c50cb201ac06382030f2a06b49408251069a088493e42518046047c943806b073609268e383be84430b941e880ac84071e5407e94f4835b01ac08f8023238e0e6c94381ad069a0efa0d6c06b023e008c06387430f0210ac1cd83a3018e471432c864f238e4a1c3a1923719fe298c1019239283902b6b019349235d01ae011811f238a4ddc011811f00d602b48e2865f0c9e471c35d815b02f3026415382a102524dc20add36d25aa02ce2d0850c815b01ac011811f250e02b40a1837b0e8647140ad865d2986193c94d83ab0cbe08f491b842b0d76075c318817b0efa24ec71287070a5e471c1d691e102f2456c03c9323016505e61328968816702cc62a87bb17b237ca0adc023023e4714327929b015a008c08f928700d6471432783ad238e050c1bd8d9507d640046ae40b39caa39bc2578d66815b02b4215933500d6008c08f91c5020e197c327812902aa08fc9b0815b279a02ca0adc627272d02b608f802300d601d494391c50cb2197c32787430f2a04a411f8a971db6141c05689390f7502b63c080ad20025044059412381d603c46c741219b5a12747d840b788de34f2035c06b027502b63be92392d9a0c548c4406b823e008c8e391c50cba14cc9758075246e08cc4f18812808314242838c14804702b4020812b004601040818453004602b402080ab0206032403591f308b901ae3a185670a0e11741a18a3f124242340914023808202b40558103019201ac08f812d2c820a9401191c90ace50b4128406b815a010409580ad0082047c03595a70e8602ac3ca91e1049245bc2b393f680d7047c05b85b50b62010405680ab020603243a1812d00d616bc382815b06a606b49c3877d28ae3eac090415b818e3a2c3c040b780d602b402080ab0e86047c3ca86bb049202dc0228dd30442568c8b782a0816f01040568795023e1d0c0bc82490ace01ac3e880ab02060324063812d02b61aec3c0826705f21c1c15c80b70b86159c2a78319140638ec4df4267818e02ac17481d70e12299c1eb82210b8a4612035c041015a04b408f86bb00d63dd476a9485181d01ae0568179008202ac08180c9024a1e5408f874302b6533c35d82490aee159c283806b0efa01149c3886b1fe20f5449592f310260d9c4ec406b8f2a1d0c12485070ace1f4405581030192031c096878104ce500c1108a8d0d1a1c24a74806b047228442f891a884cf1d0c063878107720e649da8c50849302ac7558997044201120bcc041015a02ac08180c9018e04b43ca811f0e86533c27886bb222a1f5483582330c9e197c32e86590d6e41bc12482670ace25dc11082a1237e01140bc4267808202b405581030192031c3a1811f0f2a1aec8f992992032143467182a308561cfa124c7430faa197c32780c71a9e09040e982ef03022ad20adc12d1c9d048618c91a517ee2bea05cc94d23d102de384837f280501ae17481d726ad010605c93370d76047c05680b7008210ac05c854f0f2a0a941f480232a3236dc2b38729257a4454359874b025e48240358069055204840ad82f70db6309462a415b9f1e46cc13385f082431a2c9a985c9131a116c9ad8d6f07ae445c384406b80821aec08f80b7054a159c1f492bd2412153c1244041817202dc35d804107d2488405680b9008202dc09783e902b616542bb94cf023e09c403f8a970e2603ac0a484af109220ac03587cf0fa204843259219236604245eb8f4f141e3c9a090c149109a08cc985880f18be071c142896b1f4501ae08f8c068083010403480b8808302b405c8041016e0484011806a8243047c05c890d02b6159c6dc821f045e04842f38232824302e40568041023e056c2b38595016e24346dc8eb50f2a11c43e885250e5a08bc09785772616047c01183e90f9e02b4a6787950d764c7c7408121069e4f12292c21f269a32e4702447182b6159c05680b9023e4454119812f12aa09463dd821d9a8e3ec42358f9e82f314ac23840b9815a02e405b8178817302e405b80ad023e1aec10e842b1b6e36d488a814306f636dc3a586b30b621e5422e82ab23660942155c45d0d16171c742421d823e02dc05c821d08ba46cc32586011f6e35342358fa28497109c22e421d8172110c05b80ad299e153c08f868b054a0fa401185770ace1654912814327124ddc22e84611f9a109c288810904961f3c1bd8f7b12ee173410e81ad835e25340d6421d81c2) (q (ReplayFast.packedGroup 6 0x49441d383a100c6019c0178047009e0a44715857b13a5013e0da9251009e50240cf8164809f1d5c8e683e70bc6597460192b12096279c1108efd13a5011e3848047285650244c6960b033e09d462989e701663bf46fe4047836a1d5c8e683e72196178cb2e8c032562412c03540058002131c0238005025e3fe429a86551c6a4a6c4c840058e8e00042638047120a04d48fa8721253648243948811046e3fcc71a83a725ae00146af4047871a011c35d87f70ad623f2023c65b0d7618dc0008047025e131c3a38ff90a6a440c65c843d12121c24695925125ae1b6a023c7dd0ae1000635d81a70446000402389df092a1d1cae6852f121214c402786610f2e141428187670c6e1fdc9ad8631144626540f7901c808f000411181a70ad61aec3fb89de8003088c24a87970e8e141428186bb09721c840d880012e3640dc94d91ab07d24824394935b0c62193c32a852f099a13441ec80470252026a023d1c9008e009400a816708c9026e94d86910cae193c04d802f25de075c13983c50bcd00060d88721044612543cb87470a0a140c3b380010a5e573432e8661009e2424511870926b618c44d282c90d16463a000c5050ece06c409487a90e42088c24a8797034e1d1c28184cd09a214b492883a71f8e1c2400091c9004a489c85196cd0db50006390879724a247b408b8b1b013600bc21f85c1000110fe39087971f8e1c249288d2b07b250243e89438800306d43ab83f31026432c1818b490f96000424e866a8003347c6ea80011d6506c63908223092a1e5c0d387470a0a1d5c29a91030a621954333865d197210fc21e856b099a134494d87671212288c2f486650276055ca808aa7004a0f0c8f281b08447069c11146db9c6a26044d489671d2a26c20cfc3c5033e0f0a111c4f1135e26a446f89ac834f28fc0d38e832d8e5bdc085868f0d264e9c1d589cd16d2088a2f3c2750db5150e95f92a4834f2414282892902ae0094094950108ba4e24329850306864ddc51f87470eae01d48fa87210d1e0e9c1d483a10ae21d9c23084372c06552447c90f7244e50840d385e3065e57a44f389af0f6e150c2f387ce925715f44e94929920a1d1c390868f08c20e847bd813a8db7279c73f86db172e3b72482c38d11f923e628288f885bb1d5c4cc89af130226ec4b389ad136626c416e93bc91fb26bc4dc89ad091a2d1a47cd2a50996288a479c7950a0a4a94265906290df131c7fc857090cf131c267831529b64bc443741239cde36cc7038a9710ce048c05095a5028e03f442397a91be5001603f85c11b5a320c79a8c871d3e001454748678112022c77d48139c7a2b7a408c3a92639047e3c9905d07e61c242e8811f298a489a3e5cdcb1afa3bcc79f8efe873f2c6c13892cb073e450c4248dc7028d05fe264817f1c46271a241c42702061454a2d87670eda3bbc17a82e709064aa485d47a78ee24e7c173879c8c4f1c8c31387808baf1f2c2eb87a68fa3059c0ef47cf9dca11ac68a47b79d2e01aa3d7d2392a2613ba0d3c50308ba4e249bb8461079e580caa492b12842100c13981a709dd1e9e7d68f090d7e3f023b3c7772b491d9613285c11f611cfe57c8acc8e531e4c8d5929b0ca24e7a38aceeb1ba20c2476e46db9ba212946c146958bd6100a345c1670bd519ae70d8dbf1c1e3422332cf1f1b9118de3d3876d0ff518c63cc9292834f069c1e045e78416179a312ca610bcf14e456245d78d762864572855514ed173658785c39066211c54745439e1234642378ef48a673e4447e8ef08a5700ec90e45258a4a14e42a38a2a8a4b289c2a08a2e893b071478a44858b1229ba241c3a70fed11c621587670a21114e7da93731e1d08861108ed887d348242138f732d9906c619681b10b8201aa1eac46908da33f21dcc8f90b790a8e1518fad19e611247c5437f9aae2cea119c2331cd50d3e6d48ce91a7e03ac8f1426d9e623b146d48e9b1e4a37b2134c3db00ba09b4134961485cb429c85686c285470a8c66d844719d10a8e225844d1f050a467388e2d0d7e397a13bcdfb1c6d099e349845d27124d4c11e42339a1608cc660424985260a440174233846200cc14e934129be553c7c14231810201ec6744225811601f469f42219b9e3ba46c088111e1905fe07880e51bad05e624284830b1243d483f815b81d6362a090ca9d0bea2a7a08fcb4b02fe08c49b740b3959e27d4540979714bd01ae4cd8b7f1336378c1128f1a808326644b38981262226c2011c11f00460484020811f00460a942d0806b026202cc020806b0206114a059c041054a008c08f85a1008201ac08f86bb004648dc6db8125026602cc6dc85310a661bec8d640b38f5e1ec437688f28083008c08f86bb00d6040c18e80b3008204ac0ad40b7816e3e520add1c704924db428640418d76047c011806b016601048e3815a80830c748e286590cbe193c8e3874302061e5404c813302f243a46e980408167008c08f80b3266e48dc11982208167008c08f91c7246e08cc05991e10443008c08f82208167008c08f91c50cba193c23082670046047c0358277020610ac059427784ce008c08f91c50cba14cc327929b0b42341a133c06b024a008c08f91c50c9e4a6c035831d0cb2197432f874302061e5429993771cf2141c0aa8dd31c5e1dc4977879d23d633fc0d3893a84a31b9499642498a12) (ReplayFast.packedGroup 6 0x8741d48453046e1f743bd862f0ece1ea43c98747164a1c8415083a7074209ec02784c709a21334267857121725dfc85180bf025e4d6c08d852d2d8e095cb6683d9144638d47948964817f15c409d886f0ea655a2027c21d046e1aec00083a908a61f7431787670f521e4c3a38b250e42140c1508245074202fc114812f26b608cc3d78179009e130a119c9e1075e500a114c0bf043a08dc35d80010752114c3ee877b0c5e1e4c3a38b250a0604ec08980972b422c0482a8e3504d902fe10e82370d7600041d484530fba1dec31787670f261d1c59287210a061d5c1508245074e0e8426584d52a6208a4952934b21721c2418190a3009e02fc0978d9505ea0fac0bccb011c6a08cc1518323069d02fe35d813b244206d458082dd017e358c4c040bf88f6022c0bc898722ae02fc68042dd9ed634fc72f8da91e623b1403e82dc86473ecc52982e7aa964d0414e42378d76000410e83a908a61d1c39085030c5e1f0c35d8001043a0ea422985030e8e18bc1918c9f0f262c941508245097208dc26883e906323af417342378d76000410e83a908a6140c3a38721046e18bc1918c9f07ce0fa418c89c0846f18bc04c8c148453135c633400d812644148e59091236e415400682490452100c1d58237128d0dee2f58a92843b000435d837b092a087431b87f70ff642ec3a6856b1166140c2829735220249fc32e843d07564b44b2e8249077d087610e89de86f70874000838d09e209ec34e82651c6a0dea10ec0010c0a1aec25c8905092a5bdc21c89e124ae14d43fb84d1099a0a8409791cb025a09144d782e7043a16241cf437b86f6275413889da88a718bca6e910d0a2910fe21b965487cf29b41f38e630afa3ed21f3c57b0b1239ca1d7c65d0c9e27721cfce591cc5095e12b82630cd10c8e1d491b10c5e0c8a1bdc66f26fe1e92191c7210a290b9e6d692c9105237ba061c40f01850aae10583af143d09c62a98b8683130b2c0c44267908e21244199143268a033a091d1432a190006173800100ba0f6c94a90370053476c64e4001800200a426880fd05ce498cad28a9704e2114c2be89ae80530004931812300520b9c4ef41238052000417386bb2412593c1738a9724120e9c8fb96cd0a66048c09b84af0e25048e90496cd073e04b438992092d9a2a5c25785328053000493180010d760b9c19183e7085612e4a6e95a52c9e00a408181090c6a1d44133812f274a001409142678d764ddc22e938904ce194c09d9353055647241bd85e687cf4824b27432380020b9c1918a9707ce04bc9d2800487cf0b9c68b827116361174213851502061c4c25c85cc864709c454b9209135e16249d88fb685eb04bc546965485cf000417a86610d761fe4ab082e685eb000435d82f50f2e12549be87f90e9a5584ba3856b29ba197408995cf231618dc08b811d133e42ec1918bc4864b597419842f580020b9e4d789b7201e26b216ed30722fd0b263838e0c85233eac4354275810e21b2137c1cd1d010956042928c846f0afc65b422d86363a9a111c411267d0886339910a83df19bc9f241df8ac25e820d8c1c111e9069e32c9242833f10dcb9b419d8a02331a0bfc0f921d105de3a388ec82d31a7c12a41658e1e3f7208fc8ab094502ce0418a8481371a6450a40778ea25dda03ac6932ae501ae33395ac809f12543cb852f2b9e573432e899f02ce1a544d24005829e1cfa000c0010efa1dec54b883b000a1dd43a3804f092a130c035812f1ff20b6a035c77d0ef62a5c16d84391d0601dc0b4406384ca3272027c905000b00043ba877b0e8e47d481b929b241219543488ff3000a1254261853515a204bc71a8884800b1d1c00087750ef647d49048ff325361954327806b206e1e4c3be850300c604d4097804f09c6131c2668a4507b217a416f80050742219c3ea406380021df43bd8a972536193c3a3806b206e1e4c3ba850500c60e9c1d080750fa61f5409d84c7062a126c11640638ae2114c31289d280031d1c2818001025a04cc031809b0f2e125408991031ff2134409b87a71bee0e7a04dc38d0002018c3a388fd00d71e4c7014063800204b435d80630fee01ac24a856b0a6101ae35d80010266018c3fb865b0c6e14143b3813709062c6c22e826514aa38ac77782f505ce23cc4c490bb099e05fa031c0010cb61d1c59287dd025a440c38185b10b66140c1d38047a10600162b88a92800300040978047000a044c0318765008e1d1c94d800100c61c849048ff3046e46ac1d393cd0db5018e023800502260e348fa88fc809f2a5c1388453259615f4a774047800204bc023800502262412023c001026a011c2658b4909921f742828767000a044c35d86370e8e140c99b807f009e49441d387af1c6a34ac6fe86650f96271c2eb89932452415a027c04709921f7428287670002001408986bb0c6e140c92883a70742018c0338499005e013c85181df033a0b72027c11302ee057cac882dc808f000409a86bb0c6e14143b387dd0f52011c03593370cb61d1c2819251074e047c695804e80d74cdc26a865b0a0a1d9c3a386bb147e1c249cd92a50a860c949a5899f2b2209bc85f8d8900c61ae4b874047800a196c35d86370e8e140c02387af1a5649441d3804fa8121b6a023c001026a1d1c00284ef0f521f7428287670226196c35d86370a0628fc99b8709071a)))) (q (q (ReplayFast.packedGroup 6 0x16a435290fa8ea7141c895473f8d3a17e4b4947298d0a1182110c5f304411c662d384668dd3239c4b09108842f19cc14081e3042d187e34187ed0f550b762d482dc846f031c11b45dd963a2c7a23fc1a10c3e57f211bc2370f05119e3c882af0e3e406a1fbc72f2e0d07b6391877e832716a43c5866f0e1a17e439886e919f625444a7890b122a23fcb4185dd0d8259d43ad81b907ee11fc23380f51016247442f81e903da05340c940a3855e028a0d2c6b5034a17c20c0c18114650f4e1e98440861f0ab41874713aeb6233c110470f8dfa1e0a383c5f919f51b7638c93308db707ecbc446a18d620a54aeb41e78766079c4a245cd9fd6173234fc0eb0945195632a865d0d951a5637986fb0f011a2e0dd81c51d5d19ae2e0866a8c5f18bc15083ab25a647a2335c47715410ef63008ad3077a2b820c1c1d50305196e4b389b9072a2602329c6f10df21e12327c035007632ca052c211102e029201fc03f2922068c00a46418d061ec231cc7490aa518de37a83328c6b0adc17d46318a5a1fda313c7730ed21c22312c6570cbe1b3a168c2cb05a23ad4113800b2b3d010e04b8f130085183e18491788c0f26044dc839113310a2e00c95a7288e2d641458b40856b0ad443c45e788d63d4215ac2b5095212ac6c943f387e60fc401694ae8baf50ec57a8c2c8ba7022c42a414781ca051a2e6c3b3213516de6b892fd1c4e16147144581804e292a2adca650762268a2a9c0c72781150e7d28f81095a369a117c22f208d0dde1bb82648a672b1c1f18a9a88a7114c4d7449d8b4e1e44157960f1fcd1196232849c8a0b1e445aa443d887a1412229c453135514b63d88e0b0ff1114e27989bb0ab215cc73384531f71120e2418a58846f0d5411b45059eba39142c58f568a071bcc37d877e893b140c24e85810b063e92281ce651cd615fc72e447ba7461dfa232c46508f510f621e85870b123d52251c1c30c1d12767d6858b1f71126e0e3880e890728c473485851cc511ee229896f1ccd11962bc857d0af6396a229c5870b123e9a18cc875063110fe39c87b8887b390c2c28e4084b318a412c44038b0616247b743e98a8e1514583420f85aa083c4f443e780ba11342238b3c875f14e42a28af2873f19643288a510d950dde02e83db00d212ea1bac5550a721234320436792ee2a34058940a864710ac36742f18206109c28a42df86ce4ff215dc05d08321034639422995a60f8c550400d8576003210ec5390a8a2bc20a7cb1707c62bda037c0c500de2e42006c00d1f8e0c8a05fc7c30da101be07380a7239d011e2b5941a801b26bc00683a1045100363a38229001a1254846821d0f3201bc1ce811d0c0a011c2b595690caa197405f879d0f4e1db4365404784520474089400d843a08a41ce839b001a506c2a789b912ce19f42e9400d80de08a41cd87990e8e053c3f8876d28261e7416f80470c0a0e6c28285030ae231a40068b49000a39ac7d68daf1f823cf46f88225083a0724400404784520e741c6804685bf1e6428284cb0a85053e114857105be31a40a78fc285bf0e741c682f0808f2c044eb804713c908a610e93e7043a01bc282850304da08a43a3821d0fc6322403785052836131c28183ab20c60a5c1df4229843a4f9c10e806f0a0a140c136821d137601bc1d58229139a0e344dc871713321d744c542298a0614144dc8229052e259c36e897284530e341144297852e451a114c14f151208a453f42bd875609b614d912c80df01bc13687950e8e08743f18c8928360ddc263939f0da501be03782bba7ce0872037c26d043a1abc3f186d1283613344e584c70d5e1f8ca7b874719121e5428286550cae1a1434396cd07560f640639063099e0efc16f82bd05761e04a528015274601bc139426d843a4f9c4d789bb043a0e3427889b90a8e4c9c4a9850f04da3f944d4426da64e25247eb86851c66441c13689b286a70dd49934323935e26b41c68322869f28e44d44323ada6239c4a9932713710bd629e822885e32ba4562855b008f011c4ff42dd8f1a1cdc900910684e32bbc1f18b1084db1ab430b86ce84b31a1431093a300ce05e2127c53904e108de1a9802e846712348ba96d28453430c3d0894920fa3f5c7f4421d800226d20f3cfeb23b9069e866909d0d4102e68da8626809f1a9c0f340478cfa4472000c04f00021aec114924f074e011c229924f054218bc3ee80b9181d011e0278229249e000435d8453009e08743bd850300021aec114924f05420914966862f0cc2194402e83db08b63d2c2d885b30806011c04b813720aa17046408bf118362f6c9fd8b75049e16dc31c4047809e16cc2d885030452000435d924f0c5e0e9c33086f90e06069c09690c9008d069e0278229043a1dec00086bb249e0a841d383a10cc2194402e83db08b63d2c119812905e208dc26891cb22ee0f0c0d342378cc2194402e83db08b644042e08c7d125631fa119c6bb0c5e181a10ec001009e3d2c10e4229809e16bc2d886bb04521fec8208acb190908a6000804f1e961984328805d07b6116c11485af0b621aec28191a92ac22eb2114c5af0b621aec3fb8c85043a2b2c820421d990a01741ed85af0b621aec28191a9234a45ca027c6bb000208741d482370f521e4c150804f0126462c12c404f8d76000410e83a90c5e43a40274179887e1182027c6bb0002) (ReplayFast.packedGroup 6 0x290c6548fc70aea008c2ed805d17ba2de434f8c988317141c28486f90de2326a0c4c1370975053e328929b23b616c42d9806f001a50fc02e8bc318de00642068c9d0ef61ddc6118c99039203c487a4121831601bc02e83db0cb216bc32885b1252a23d43678189029e0fa409b83e715422a6c708812128d1117e096931887d301741ed92950b5e0fa41f385331f8e14e454c43e9801a4a643bd805d07b64a5432885b5025e440c132924f0fba4a244dd856d10f1062647a805d07b644ec22f806f0eae16bc2da8bc31802295464c81c7193a1dec61180f1101e128c88d888b17ba08140c48348829f194432c88f50d9e01741ed929503164a6c41d8c9d07d2053a47ac18b00de003432c865108561ddc36894430a1923ce02e9157081a2e2c60b8ba1205a2fba0c5c8f3025a440c02e83db0cb216bc328929503161b3c48487eb11e92426328865903161b3c02e83db252a23cc0969103253620ec64e81370bb70f9c4f88b068317117c02e83db252a01bc479812d220615dc2d885b3001a50fc328877d0eee2c2c94d85db0f762f0c61180f1031523ce037805d07b6198438185af11e61ddc3f587ef0b264a5447ec52f11eb1eec114ca55045123ce02e8c9d095e2df246fc6610e0614bc3dd487d9f8e1eec64e400d8a02003237fc05d07b61be438186ff0b5e16d43788a71184d053e02e85af029d21e638282fd00ba16bca3d81df16f521ae3bd86630ca208f402e83db0b5e21aa317d4510c5d097e12f805c907b01745e18c7d174e2d04224954085d701741ed86f90e061bfc2d786f103aa0bac613406fa8a201bc317c05d07b64a542d7853281bf138406f460980ba0f6c32885b503aa4a2222fc01910790bb633187050ca208ec17c86630e0a0e2402e932104bf30fc2548c4280df01741ed86f90cc21c142d786510b6a16cc378825f05da1e0c32987eb0fde17cca21806f11fa511c22f963b05f205b4a1c87bb238631f42248b408bfb30ec5a8846b186d01be176865304be1c142d785b500de0be42f08cbf027d01be176865328c218bc37886f90f061fac02e83db252a440c03742ed921215dc2d885b505da0404a42860910f202acad38ca90b4a03243bc834d284626745e685fc90f3097c09f860984be31d4176805d07b64a5448485770b6216d409585a50ef218241a694231656267406285fd8bfa245a304d1030cc61c141c487bb0c0e310a176c2ed04be050a176c9090aee16c42da86090c5e0a24062887917d6508c59582ec90f318248c687eb04be1c1417f8a6910eb181c1d1462f84be04f21e0c6590cc616bc2d885b517d64bd4a119149078118263bc85a4874701745b68c3e85db23d48ab8b5c84bf237c09688df04be194c585805d07b61984328892b08be16943f787eb05da4b3488183a300df420c03742ed91be097c3298b0b0b4a21f449587e50aee1d5c58d859d220615d425c82ed0bb721e491681bf17a10bb648488f300b901be3dd806e84bf01741ed86610ca224ac22f88df0b4a1fbc3f589090aee16c42da8779290a0bb4096910321061824317820510ea176caf782450f764e046468bc31682097c5d348758bfa03145e689168bfb17f443a491780ba455c5df84a9178518261769083018a04b4a42805d07b6198c2d78651047a18241d585fd122e28940da8938922f17f406292d3122e24e64849156925704dc46f487d90fa28d45df48df8b4a1fac02e83db0cc219442da85b308b6237ca1c89298f761e9a46fc8df027523ceb5088f3177d242602e8415082e31e21e0c3c1137523e602e83db11f1241602e84a9095e2dda47ec5a50fd601741ed87a711f31984328845b1f8e1eea46fc05d07b61694330865108b61fac09787a722061eea1e0c3c10416237a47ad495294523ce02e88092d42450c63c8ba51ca22cfa476c4ad16f1237e02e8c57095a2dba467c05d07b649ca459cc9718fa160c5e1481d83ae2ac2037c0c500ba16c42d98c8d174e2f746118b91082e070419a80a7107201bc40e84b92a3a31ba442c6590ca25eaa43ec0f501e62ec243cd22d17f121d65df80e9170121be82b89b4844f089c9f44453854a114a436c68327d521ae8d2902313ed219e4338bb101ce2e02433c0e501e22e0a414d7a7136d205e3cb90448d171a2c6f3404b809619a219ec981136e0cf44c54813aed25c52400cf631ebe16147ad47abad4a1eaa107c449041d1fc600080228fab1abc2b847d18eaa0cca3b6c41b225e1db230dc1bd16710c963a3850125690c263aa8324860f0c1c52d8ddd06163ae20d9c1ab0c3606ca183ca5b06120c1c6e2415b8fa203c40ad47d19c7203b46b047cfa712118488b838a8f6f1cbc39d87b6865b1d5419644e98dda1bcc27447cb9b623eec2568f8c8f6f1cdc53a47a780ba2de42568c8c816f02dc234846d1a6909de710827705a635923d0c7a70f423ea420c8f7e8f63027c8e847a98d7e121a3d3c41b082a10747c447a58f4a3c140dc8eca8f4b06f40e38ea88f43105c20f8f848f335684137816a8c3b184c80043718c3a0dc23b4d24f0ed11e160e790848cd719ac2e08ac88edb106c27e476983ea1a446a78e610cd119e6084850c843305bc33c82188dd31ba48d3473d8e7a2b6231ed0a9152a24f431e887c8ec31ccc3b043b98cda0ee23b2c47915311d762b0856316111c4e2fc87128d4b)) (q (ReplayFast.packedGroup 6 0x18c062802922c25ae2014c0b300a200a40318f17018a3f1c02e83db252a01bc3288e0b04ca1c1417c805d07b616bc6218c2319322f746cc90de80c702cc7e3806f0ca2382c01480630eee01741ed9295031103160598fc700de00a43bd806380ba0f6c94a86511c16018a059c06f0ca2382c53480510052041c37c86630e0a1bc4283859902aa3054059822905f208ec0c540b38cb2194402880290b32141c08381550df21bc460a86d10b2a47144dd85011f8e01bc534877d06a220ec1e1855b0eba3162014c06f00a21be437880290f06194c53480b310ba00ac87480290ca61bc437c878300de29a47e380b310ba1094028805d07b64a543288e0b0b2e1eec05dcc7d18de11a464b40b38ca2382c32980510cc61c1405d82fb28c208ec05940bb8cc616bc32885b50262049411f85e105d900a60378051020a00a45348fc7017603148744121826223b2062c06f005229a47e380bb03b2014402e83db252a194470587ef27f203147ba948512510316028806f14d2194470580c481771de402e83db252a194470581890ca21de402e83db252a382c33187e5024208fc30480ba82431944705805102620f0405dc7bb025900a602e83db252a01bc3288e0b00521be4378877f00a2457c31481dd00de194470580bb27f204847ba9485119d0486028806f14d2031638285af0b6a4bd4098900510e902ee0378a690ca2382c33180bb047e38ec12f40bf8952324a059c70501660e8a05dc05100de29a42cd86f90de21dfc0ee86511c1616bc2da8131024e02fc5f58185078201842b493ff017502fe098805d07b6198c38286510476401499082b481670bfc990406f8166003402881070df21bc403780bf0f02166480c8156817f01bc05980510df2196432886f10ef60bac365929b026a3f1c435809903b24fe48cc8377193901be059805100ba0f6c38286510efa1ddc78b8229252a4a6c09981351f8e0bf43dd806e81670144099814a80df198c328823d00ba0f6c94a8c0118462f7463e8b41041e2de2028c06f017e1ddc0a780b300a201741ed86610e0a16bc32885b50242056c70580c505f24bd49678463040a44ec7e3813f04ca569c5e18c9918460a2c65480f1039244c2062c0510166056c03786511c163f1c5ea8121017e1ddc0a7805d07b64a5489d908304ca03145e18b91131254f2105c20b039206f45f3420b985206ec5fa415b829e02ccb5c805116ce1c14090806f017e1ddc02e83db0df2198c32885b10b6a44ec70592951f8e04f4afd814306ee0a241028c1317ba056c5f980c511b5048603780bf0eee053c05980510eae01741ed85af0b6a15dc28085090a0e1f942c9913b137629a4090821325ea4b3c124923d063a0f148bb820b166d084e2d885b3287e1c1417c95f3210602ac062886722ee56a45e688f314d5048633087030a5e26ec02e83db252a5ae443c40bf80a202fc02e83db252a048205fc0b30df21bc40a7878100de10ac60780510ca21eb432c87050b6216cc2808509287e02fc911826d05f217f45349320829f01bc3be877b057a521402886f1021202cc37c821300de1dec02886510de21eb43be86590d96053c02e83db252a0af4a4280b303b2198401382a91eea04ac11780628427326c109414f80de1df43bd805d07b60af4a4285b10b6a16cc2bb8501287e0b6c1a694231fc22f345e480c5029e271a16dc06f0a0e0af4084877b0166014437c86f12be602ac64d813e84273dd410942bd80a202cc38285af0b6a0af417f92f502850af602e83db252a02cc02895fb016601445ea8f7500de1dec32880b3012e014437887ad005201bc3be877b01660764084953f17aa1bc437c85770a0e1f0c6509055179a2f2429984fa842701742d78c4b194e2d141098be2816702cc15dc05d07b64a52114c6f90cb216bc32885b10de21b4440e878083174c84625412d8cc6194411d805d07b616bc6218c0119322f746cc8d8c816701443288e0b00de02cc3bd812d0eee1d5c02e818b04520b2c16d8bc3180232646118019149e1064285422980ba0f6c3788665210603147e38265178632645c884192a79062e02886511c1601bc3bd805d0e0a16bc17d82db28f6310c61182d316f1062632886590d9e01742d782db045104b63bb805d0cc21c0c2d787eb0fde164c47e41218ca21bc43d680288167014432886f10f5a21f2028c05d07b60af40c482bd0b6216cc037800d287e04847a5813700a21dec3bb82bb031602cc006845f20324a642b640b3825a02ca0c5c5b10b6601bc006943f00a21ddc15d81210ef60af409b8f4b0cc21c0c3f58593025a14bc3dd80b380ba2f0c63e8c2313122d045d380f1089202ca0a7c0e5172501460a782bd00de04b408186f90de2048428387c30cc6062c330805107c2440c2bb8651253616c42d9800d287e290c3dd8b8d10790af60378a3f00de00340908f4b0eae017415e877b0eee0fa480c92990ada3f1c1328bc317ba056c64c801909461aec3f887f68adb493c9f382a887d3048415e806f0ef600347a586610e061f942c9852f10f226ea15ec2bd0ca24a6c01442bd8cb219441f482bd0d9514ce07580e516c10af61f4806f0242062c09d85090a0e194494d877d1e961c1417e957105790fa603781210316142437c86f10a0e1f0c328929b0b6216cc006943f1e961d5c2d791a90b42) (q (ReplayFast.packedGroup 6 0x14ce60f87ef0b4a1424283826d0caa1ca4342845b012e456c0e9958907de0044895869520aa14042d086cb0d620cfcad896ab03a615d41e392531ff20aac095812f25224c841838d9112f9148e6828de908d637b227dc787150e169227cc7e10fad138e2259540861b029c18680cc89b31ad42f144cf861a2ae4a65418f885600bc0ee818e847f08fc8aa44c38a02008a138c7bf0e461754a18969b04e22f7a25dc6af282912768f789191fbd124e318890c88ff0ea43f444738e8e0af2025c6990e0d0126024804a830b1cc40c2445f91ce143c46b85230b1e16342e990f0849f11f412744498e7245942af8493212510666a284ab1a850fa638691fa8417082c4d643b5a9d23d4a09cc31d02710e464b9898b136626ac1da89ba83bf077c4e841a787d21a844eb8a7f07220ecc0d34391872228f2204d6211da6581417c44058c661b2a1f4ca9913e628f43808aba87670ecc50b43e7873642521f0c5f525c906464d9898b032225ca00cc019102d012e00c804a8087006402143c18032189a1d1c0191d6d0e7e00c863886ef0064b51436d8032154a1b3c01906cd095e00c825686a30064420432580323d02116c01904590c5600c933c86030064917421b8032086a17fc01906010bf600c879c85db006427142eb8032220a170c01908e50b6e00c89cc8593006451142bd8032130a15dc01922cd0aa600c957c852f0064821428b80323c72144c01921550a1e00c935a84e30064170425f80320c52022c0190089092600c953a848f0064aab423f80324e6a11ec01920c508ce00c8a08845f00649cf4229803241c210ec01909b1084e00c84ce84230064828420f803219a2106c0190e11082e86389a883671cc439f41af8ac21ba20d3cabb034e2af20c5c6d72ee9062632b865f0d9506162d485f90145056e8579658829f1bac4db414b8dea1c3a09bc0190ee6138a090ccdd0365031620e87a8817f1c7424e40bb8a7208ca028c0e700a102ce37d82c8814b1fac19240858d6a11fa037c53909f101760e2957e80a306ec9e140298e36307200cc029010a029402880190cb2194430286ce80533f1c052806f00a200a402e83db0ca21bc494a80b30f6640dc3fc87f1043a26ba059cfc7030a01ba042c019014a041c0288084814b02ec037c05100de029400c810700521964328851521d20c8a052c0a500523264202805d07b64a5463e847702b5029600c8107010b00a4ad2406f803201741ed806f097604c43d3406f80a2006432886f1014a32643d38133024a04c43d98ba7193a01bc35d91611682310c6008b030109029664680190052017433185af0ca216c43d381330262310c5a08c7d08923274a4b8c01047e5e9c1088a00810b021405240518032017432c8651057602cc02880b301770aec7e380190ca21bc448281330f661eea059c0bb0aee006402e8c8d082e02cc062805d191a105c2bb8019005216bc2d8862d01671aec63e80bf168211240438487117a450c05940bf80ba3234090801880a3166405f86cb00a2062205fc0290b6216bc31680190b3210ac1cf40b3895a54345bc8035024a2e9a00cc05d07b64a5400c80b3017e04dc4d740bf803202fc059802924d2052c5e38c810b1226ba00ccbc3003202fc059802900ba0f6c15294dd24d212e40a589af029e00bca9f8c6f18fa22cc1e5963d1722039423b929500ba326420c8bc300320f6c32c85af0ca216d40ad86cf035e4a24ac9818b040a22145a09485247a082c64a41af80ba10641ed8d9917ba0f940e1920a831716bc37f95930285053e02e814b193210642d885b501c2040c08480fd16f2308c5c8809f03924744181830b035e2fca0a5c02924dd04de2a2805d0b5e16c429c81371f8e053a09bc0291f8e0eba05fc62f016702cc81b86f10c3e19443d980bf0b26052c0c5805d07b64a540ad844707ce12bc09b8b74831700a42d885af0c5a32042d885b3050e00a42d885af0c5a2ef4651414ba06e164c02e83db252a00a42d885af0de2187c31686510f6631f464b8c9902b611245a0881108da2d6205fc05d016600a42d885af0de2187c31686510f66062c0a5805d07b64a540ad84a9017d062e02e83db252a00a42d885af0c5a31f464c87a702b6112409b8b40831300a4820815b8052091a0a7c2710bee2bb2059c05d07b64a540a788df0312196432880b30b261b2c0a7805d07b64a540148fc702b641020c4c029016619642d885af0c5a194498286d10b26053c33087030a5e061602e83db252a1eea0a7c0b3017716c42d9814f050e02ea0a7c593193904b62238486817f111c63c40b391f22f0c64680f30aee16c42d98c7d0b3a02cc05f812d23ce2e42096c01900ba16c42d98409097254145d3812b168211241338148817f23b402e40b38b3a2f0c64680f300ba105c00c80bf025a1f9c2bb83db0cb2194463787a7029e03dc4ce908306060b2c0598c990d9e10b414b9223247a2f749368bf28167006401485af0b62525c6008853184602cca4289eb18862f745f9820d11b5053e7e386f90e0613ac2ba412d80ba0f6c94a812d005216c42d7862d1f8e053c0adc0290b5e16c42ee8b050a9644d20a7c05d029712a4647412d805216c42d7862d018b326401485af0b620ef205fc05d017e3272059c1dd261101be01487fa80c70e4c1b64051888e3212014c0510166) (ReplayFast.packedGroup 6 0x91e08880371ba20494ab18d831a3603bc78394cf1e1e11b47804111806e37440888f07058e37e4a6782470b410b1e1238e3102223c1c78580371ba215dc78085a109c6134466680fd01b64cdc00894e91985091e0888f0704473c042ca8f0f006e374411184d5058d088e0888f070b2a3c3c01b8dd11e1611146fc8519281e003cae789ac822300e46c184f1048e00dc6e88039063a360a01cc4ab1e1500de01b81111b0600e40d6835a807315dc01c8f0b06be3c1c0888d8309523bc4780841b01fe37e41e48ef7084204c4666803508d6016468d8819103e02448a8958d1186088c0da84870c1643f4788442188960d6a1e4cf0b06be3c1c0888d8309523bc412391b2876f12e425e8ef723660eda1afc1111b063c2c01c8df9014e3c042ca8f0f0a3210641adc131199904467858f0109563c1c2ca8f0f02220b1e2348ef682233c2c01c8df9014e3c042558f070b2a3c3c28c8419199a02f462a85772a26110c8d984b9161e20d4475854d022204d4771410d824a360a01cd563024a360c78584ab1e0e16547878f0108d23bdc0868ef1024a360c78584ab1e0e0f3401c84b929d100e60928d831e16346c7808b0f106a450caa78038821b0f6c0928c548073049c66640378b4a38c40728f0b1e0216842428847109220cc8a1882b021a37e401b8d1b2a9e3334095812f1b063b8c04f80c1293a527c16582d706063b7473f81091dbd00de0728f0b090a2134453884911d6450c0458577181230141af9337199a112c13a826700b2121c25c8039006e008c34e867306b6201c2ba895b1292145c08e90b70a9a4bfc4d3410d9c6203947858f010b42153c2bb810b09c61084666851d0a360b1c0459505295a1d0425c80a701ca121442488a5108e20fc2788c09180a11ac01d89071dee130408686ab03d2108c8d9840111aa23441588ef1079224744978447082a16e41f244219c6203947858f01090a211c41f85771bf2138c666852b058d10660d6803507ab112c1ced33900b1091e2cd82471ba23c1c78584b91e0216941ce81251dee37e40538c33106a450c2358d1b29f24cdc0188ccd035a5422123cc0b015203dc84180c70b36267415b8246873b3c2c2558d83073a0ede2548ef0873b1084780841b09c2374407484b9024a37e40538c33106604c49cb8ccd036a4e2a1afc41b081e10547838ef71de213348d943218596420a163d3371a350a9e60580f301e203940758f071dba37446c18231933a02a418e8321062e1bbc265820c82f7076c87e415382a63484798846b1e55054e0a98d1d08d2347a0a9c46d138501ae1ce806b03ea24d40bd869321b2017c0a98069028605e401590e882c747140b141eb936226e40f589ac82c7438c1528a2882a70e740fa893502f601a40a9405f80d607d41ce893502f601a402f923f02a752cc22e405f873a07d449a806b02c6590c162939300164364882815f02f6056400981d324b201a40aa8153024a4e5c22e9349270a17b402f83bb054e1f9cb2f405f82aa054c1ce81f5126a43640e9806908ba4e14125840b0aee110c1408205058e1aec03396e32cbe2b748eb8597060608c468081df09720d7c65d805f103e230c2438d871b4a36ac07a88dc86bf0f5465a4231846212e41af83b700f6020465784ab19cd0ede1db8419090e22fc2738cd119e2417c67044e781de12ac4068cf50392334a20ccceb19ca337c66280ef296d0ede019954b228a20648a883b71e5a3e4c82f8fa8876f03bc25584fd1e5e1d647d7435f86be0edc20c8469010e34cc68e8d3701de1d643b6441988d232aa1dbcd3b095634f21afcd431a4232c46a48d3f01de0724743423183be036c11842c782aa054c1ce81f5126a43640e9806908ba4e14125840b08860a0410282a7048a0edc7d080d9058e56544868d2f0b2e077c68082318a46038c273835f083208c464a8cef192a12ac67944e79d9e12ac76442c7858e1fcc27385331da23b342558d748a6706ec0de8f4489cf139c6d18d0308d636b2273ce1909ce2ee467644e7962a3252163c7570f0e165c27381df058e148a1afc1bb037a3d0a163c533058e3b241af8f388a673b041af8f2a858f384c25e8aa9155a484455b4281858e04548f7406b873a01ac91a416983c60a040b445019fae442227dd4212cb5116ea4781ae8633152c86941a7925a238c46493d505ae43aa0bbc5010e8e1fbc27d8bcb0de6116c3c381050aa6031c37a8ee1094e019c37b81770ab6153c2b286d30132076449f91e90c32069c36d853305fe565c27581270631069e2a58b8f034d156e28087ef0b3505de27d81771371154e03389a88a670e2c09493dc89f718a4315939708b714041c3c7ef0b49019e03383870c421fbc31d406788b60e1c31587ef00ce460a22dc3870c5218ac9cb43878fde19543948c1f08b60e1c09a8749012e1a1436586b10cbe0cfc29986f509f60a7c09396fb08a20e241e244fb8fde195491a438788b6307c3f786550e52025c34286cb0d620cfcad882270aa60e1c14d915b0f0e04148f44387826a025c32f961909f6049c34a85010b2a14d40ef83c7070e0aac9908f46844f025c11345538fde307c32a8729012e031c29986fd200a116a299c77f0ea61e0222dcc1f0fde195439480970b4a142428390550a021a1422d915b2256074cac483ef002214cc3a48bcf1b41))))) (q (q (q (ReplayFast.packedGroup 6 0x1f744a5402d805a05e210ec069075259aa100c7df129907fe4e587450c2e031c5b88781099a4a6480c83552a7d079e29d84330902113a02fd2b900bd067e354961a82fb0e3c0f341218a7a1c3431e404d809a1f9c09087cd0f8a332ca06856f07362a42090c04d0fce1f8c25d812102fa067ca2f81ff043a08043c4421da4d24f3a100c04d09760484063929d06ca1abc3f387db04021f7c107c1eb135d07fe25d804d0fc6067c3f381fe84033f4414541ff854e2c9c8108465135d067e09086af0fb61e540cf8ccb018e0f9c114820103fe0f444c642018d0a0a2c1eb820e83ff0ae4063820103fe0de400a822905f5067e0be8121253a332c25d804d0fce1f8c15c80c7232e125c0cf83650c320fbc8f587c907cd067e4d783e7033e1e24013802b02ae11920cfc2b9018e465c17887c923d505f609086af0fb6332c25d899d016a55541f34121809a1f1c94b804d0fc61f9c3a689af054a1f1c342866708c211940939270809b0e6c15c80c70d5e1e54b6a8121009a4f643a6821300ea58840be82590efd05f615c96d502420134abb86af0e9a031c947879500ea58849ec821d258a05f4b0285f1265e192a090c6af2265013602680670e86506c66590f9047d013615c96d50d5e4b14342804d2726572c1c481212c421024333960505fe0be40e9829f2832549c365404d809a0ae406386850d5e1e541c095c7041e10dc0be874b20620a1c24f417d8f2a1abc3428381041e10dc15482b92daa4b1403a86852c42581417d82f90156074c00a829f02fa009c202404d85725b5435792c522e23224870911525b2404c16286fb009a1024b1086232c0a101c17d819f2b05064e34e8192870b1abc10743839d760c2c78c410d81ce04321b4c3a117450d761e0835c86bf19ecb4b93a086b712543cb87470f7d02de05b89f8865304fc9af8142864b1cbc9f994368603492c19485ef08564af4ace81d721790bfe308963e85ef1f8485942e3ac6a4972037c8c911fe01ba169c0c72af20832163c45f12350a9e933952084971c7cb5942479dda08320d2c74b034a22441df423f8ade506a0d6c55511ca257c370852083530e34b718e3a831f491c1e14135827a53ec0a04119847e135c93240778eaa44440d48fcf0d6a4eec0fe83ff00ee597406b8f36822b02c492f40dd81520374acd82c68223103c6f2410d83760c2c8e84039883603d4405403785de5082006c3cb0386008444f84771fe900160068d83000a00e4783400d9e02091c71881251bf23c2c0028f070222374401b8585076e2362002cf0b000a3c042bd8f0f001a133466182471c6200dca80400d848e38c40068037204200dc80c400d9dba003477182471c6204446e88037021a360c1698a0f25d222e441783030e2a3abc40d8f01022a29cc666411580a609d4aa786e52322346a086c2471c62043476e81111ba2039c0028037026204946668df9006a045428c853b1e1e53ac25c80cf106a450c0d68058822b00dc1238e31026233340928df9006a04340888dd101ce210c08784b9108a47cc40d8ef12a1a3c02006c005048e38c409a8ccd021a04a47808df90a721062002cf01006e091c7188107022237440068edd000a3b8c08a80950262360c16992e91172261c1818eaf05ee063c17d88ad0396420437e953f0bd1045677182471c6200dc666844b13824e248598d6913b625b41ca8393130e268484a812523d500161238e31006e043409481351bf2333420c844b0a2e27041258f73000900361238e31020e00dc08a9021004e003208ac037048e38c408a89c1089604646664115848e38c401b8c0b022a046422e86470281046604a9020822b3b8c01b82471c62041c6058127049611749c48f731ad2276c4b683930a2a1b941ca89a10efa0c044c3811502322c8a123cf0b006e4e344d742338a72043a118c103063a2674054908320da132c1b6400d8a2a0034286422381ca4c32086c1111ba2029c04f810d1bf104460888d8301f200dc60591211a36088c502954d00f2025417f8f01199a3b7407682471bf244dc78583292a9e1a2c40c82311a723c1c788823329b9091e01b9121140a3c0468d8095199a091c40c8cc8848f04446c18c0b044600dcaa682ff1dba03b45028f0100f220b469c94bf2cee3c4473f82cb18aa172ca584223806e448468d822301f23c042368f0f01be330a111c0f9006e088c2228157024e04a47808f0b1dc6091c15382db0c0e42cc320866a854f3c2c01b80052412393c8598641092216049318c61135e46741d74247857e401c1c1925927120992111c22313320afc1c2838b0cae00dc09a88f70f9e3c2c7e9826484473bac6fc81111b06028401b83691dc626bc09a8f01199a3c2c2c2846d08323c1c787851710e104460888edd181602a407c8223281e26748368131064a0ca46668f071e161a2c07a8246846301ec1184247806e281403c80911e02346c118d1592a9d088e77581251bf202a407c80c9026649c477183691331044660581251bf202a407c80372aaa3bac18e899d046241b409983171e0e3c2c771838506d2044478784db008904462bc89a0806f00dc6e8811104463c1c0778d83015203d476e80f31c62091c07080c9270e04c4099849105c608e4aaa8ee3070a38ea111c11104460a9c718424786b6091c718435b854e0442163c4cb0089) (ReplayFast.packedGroup 6 0x25ecab58971008603542cb8593023e1da40a1825721060f4c697411f805a1a4400a83a9174656ccab583ad12f61bb44b896dd001a26ec03591ed0f26047c13d825704c6096c1e985f10f6e055c30082e482af19c43368a9c823f0054016956b266e47b44b8812b075a26ec006869107522e8cad9804301aa153cb68895b11c25bbc2c9810b00d61aec85e907907e640f43168601022f2cb43b28435157d035600a89712ad60ea44bd96dd174601ac14091ed001a1a443c995e507a64d1c12b80698ed2014c06a4043802a00b4ab583ad07522e8c00695b3137601ac8f689a903be5b444af89150086014c99b8069217a41e481e80d58c0209ca034c27b0941010e00a91ed0aea01ac4d483a92b6607d4348824107e647b40ef82a2805b010c00640198d7211041084015803200544dd4019805a02dc4d7800d08fa0ea40068229016e56cc4bd8069022e1c2c34e8019157657dc54c83b92db2035208bc0b72b6626bc0069565136101a64d78ad51582495c2e08aa31a96487ca8996cd2ec62aca016c3a92b6608a405b89af0d22145c0348117005a2a8a08bcbaf15a901a605b89af201e0032016c06901aa5b84b6b802d030e25dc09f91610281035600686bb02f1032e1d6830e816f1f84486401587521a44705801480871aec11f4015936e494439389b1002a494438586f30e5e003434d87b50d760ea42ff823f00322bfc1f19611172a366c13d89430a9e5e442978531024e398200cd257135100560068015003229fc157804315325924ad98aba80871cbc00687570f1a0ea4a1e95f715765dac08f866d0766249c361827b2dc1006651e801593020034ad98561059a26c2006c00d136a0ea460889ae801b26d40f8800d002a0ea43638640802b1ab435886af08fe15dc1d4958122f6005400c92510eaa1ac435786f30dea1f4419b9483078a47b43ea401988fe0ea457a897b08a631843768636802b0ea46a780650d5e11fc2bb8015140a114a00ac5770752353c03280d502ae1ac4356958122f64cdc32f90d70d5e11fc57a897b2b66420c37a83f322a61d542bb832f078a47b4580857108ca135405b400d83e226d400a800d0032035406b85770d221e4c81f86cf052a43a413680cb2976138426d842d04b2420c1d486910f2656cc0a180692c0e010a065c57701aa43a48488af508ca420c26a8427019647b471983c5022e04d651b89ba822f3dac2018e4a819715dc58080b79a02032c25780b68033003400a89b50aee1a44367817f207e15dc23f8452801b26d41d48641002a26d423f85770fbe003414d92e6801b26d40f88015001a15dc08b92510fbe11fc1d486910dda1bd40f981a7066204d43b78453027a13a42b88019043e18920f9c7df08fe47b4b6f96dd093a049c229953509d1069e3ef847f078a0a549734117936a07c43ef847f0aee0ea49558116826b4c94973411787521a4457a897b2b661bb437a811706620ccc1e2907922d1045e630876f0285003623f8577022e145421392450aee11fc0068af523ed0036348857708fe045c28a8323052a49a48488427239a0a9430c94dd2a7e1d5493187df07520cb41e291ed050207d415f833317fa057c0018241019225ec5a486f30019045e2bb847f054a1d5425c92630fbe0c0c1d4869101c20d2c0848103022e004c00581f3058204d41848333052a42440af83c5126a428c12091ed07d625ec379800d099a069c10e82250b0608d2112cdf1044a5092006c4ef0a9e00320d3c1a705a223320d3c58916422332006c00d130a0b442c48b20801b0b7c10e81a71d1e348c7ab8f4d1ec200347a841a7935226044d881a713590876168837c822f040c084847f24c61f7c1d4814308fe0a94030849900d21d5493486910f261b3c14a8043022e0f14196830907fe556208bd1ed093a0f4c143401583e226d423f857707521a4410e87df0d92045c15292690ece03f43aa8109026a00542eb413583e60b04b43823a802b0184034847f054a1d549348499002a04d437a9250850f15c4277413588fe0ea43488793041a0ccc393905321da5c649b383d8802b12643aa87932cba0b24184801506661c9c14090ed28d63f3c1e2411795ea26d410e86c90fbe07c423f8577026a045c143828b075256cc229954d024e30b2143c47f0aee0ea4143828f053e55342eb954d08fe0ea403281572b6625ec01586ed0dea468c319429f8aee114a147c47f05171d541d4897b2b661bd48a58d2e822f1f7c08b4287adba127208bc47f0aee318456e947f1632045c2b88464822f15dc1d4869124a21bb43798727027a119422982f3022e006427583ff223104d64da847f2c4626d410e86c90fbe07c423f83a90d2204d48f6925124ae1bb437986f50e4e4304b8c83c5065e41e4876936704760f6429a81f3287104d6841821d0aee0ea43488793050e0d9c14580f902690a2e3c98691043a420c1438367075204f2143c9b50d921f7c0f883a9040a1e6c3c983632dba127403595c50ed252440939323087a16dc03f8d85038a0e5c1478873113909ce4d489b10cee26b20f8c9b5050e2bd41d482950d622f049b392ab03e24cdc13995b320f10a1e14387b5078e55ac4da847f1cad087610e89b4850f26d4ad589ba84b31d541b6421d875219020bcd43d00d21a4410e936d02f1013e3c6804e847f0ea434884928453)) (q (ReplayFast.packedGroup 6 0x2ca40dd81b7037a01c46068bd3188e1d5426584d5062e0aec21582ea80e306ec0de8059981a5464623403180b200c400b8ef8806300c402cc4d109aa311461a8469187100c618185ad0b5201645f4819710b2005c5b580fd165216ac2228b9d01421ffc018803b006a2d3c59a809100e253b46208011058612bc618842707d61444047826908a1016600b8b6b01622ecc02c8115084e4cd42cc8c4880b302c45d9831f181a0cac193801716d60c0c59484cb041a016408ac0f51861016626580fd1652109c02c8c47045e07442e395a5242a5304b6685990c7503760e6913e80b303f402c80dd115e01e4446802f0362072c5e940dd89aa30d40038059082654e2058c017063e18d46068b6b0606038408a8c31084e037454788471096226444481b117a6016405840dd81fa03742884115802e2dac07ac4af188103860458c3881bb1d5c78a40b1af5a311a04ecb29037607240e08be9188e2f4c193832b048d01662d585a90972135461a841307f5007e2138f172b0e4bec0eb801302c253046b494cc803b06e40de8bfb1e2e311a00bcb290461001e2d685a9003a001c5d980eb01e203945b58c0d170a005c181831f21062fa49a1809c802f001c5d980e5170a03ac5b580f1181a03cc61e80e116520372003c007002e04545c280e3024a2daa00bc007002e303407680e716d626745c24017973a005c5b580e3170a03bc61e80071652007c0638118803f2e7400b8b6b01c62e140778c3d0142007407085ad0b5602c459a8095003e243c42b87fd00762d3c0ad817917d1007e0039525188e007c00e85a90b4e0162058c007173a005c5b580ef187a549462380a1003e00742d685ab0b52169c01a87ff12220166121860c802f001c00b85ad0b5604c46208b35006a26745c280a70ffa205402c409d8b5a169c0584007802e00742d685a90606001c61e80ef01d203d45b58b85181a049418f8b9d17d2065c42c9143013902c616582ef016102760988c41166a00d402cc059089630e2003c09d170a038c5b580170b5a16ac092813118822e7459a80a7006a1ff40038815108a016429f810e830f00d40988b3482ff04945ce40b182ea2f4a04ec303003a16b42d585a9030e2d3c0bf809d016202a45ce8b6b007603b43ff8c0d10b20c7c0cb8be882ff0c0c00f801d01c22ca42d685ab0b52503c9a7906d0972132c61a836d07f622bc42f819702fd061e00f801d01c22ca42d585a9012254aca07934f20da12e42658c3506da0fec457885f02f205fe5f4831f181a420c0768b6a82f316b42d48195032e09141818071001245520adc091039e0c7c9cc904f2a7e4bb4a11878527bd055e2f98868823f25444af818b21cd045e338815b1831035683a848481a7022c55540b7806a021c1ea407f8f1e2ea2034c69b086614fc0f381ac80cb1c841d0959480c31254b9a82d2808704142d2402b846e00ac23d402d8e1a13dc2ab854880331d0c3f28206802b17340cf400d8d224d8c00686bb0752005400c8229016e26bc021874b0d662434ad9956b0776519401690bd20f20f74b1f4043803202dc1d48229135e005403591ed001a1aec3c9890d2b6655ac3e683bb00d200b69b692d521d214542324019801a26ec00a806b050247b435d83a90d2200b402180651c1625ecad9956b12e21bb437986f50e160eb4093812b23fe475c03080192b8609ec96a909704de43fc0da833301b61ae410883d300fe055c272854f2da2257c48a86010d8501fe35d862d09e201fc300884f064a291a03fc6bb0c5a0ef470a8d0f1ada3a647508e9d010203ac0884019ab66003435d83a90d22382c03083bd07521a4470595b3001a1aec030862d002a47b4035802d008601944bd823f12e20fcc06980190026316c2fd91ff024e089c03f81b5289a04acab583ad0aee1c2c4dd80d509e20c94523827706fe455a06ac0152ad60eb44dd800d0d220ea4705806b008625c409386bb23da018411f859d0a9e5b444ad88e12b660fcc095862d0216045a069c6910d720f4c1084061ab660054035800d0d760a040fa802d0086019403083a90d22382cab5897b0dda1bd44b891d701aa42f483c816d23fe47b40958127075a1c2c379823f137605e40698333023e05fc0ab818709ca56442a785f32da2257c5ca89150b7a596454e417f801a1aec0bf418789c21672069c3f320f205b42ec8303075a15dc35d833915ba07541b0831b21165134ae080e1002605642f787a100fe1674200854f09725b444af8b95030e034c0d384ab0f49034e6ac80d31aa1069e3d884ab1b99061e3d08187165a071c405885f032e35cc2558ec2830f1af435f8f9d0b7a2bf429f8b1282f356cc00a806b001a1aec14081f5005a010c032806107521a44705956b12f61bb437a897123ae035485e83f3025605e456e81d5211657043e585430d7e35fa0bcd5b3002a01ac00686bb050207d4016804300ca01841d486911c1655ac4bd86ed0dea25c48eb80d5217a41e48f6812702160eb411f89bb0666047c0bc817fa85e0c020bcc1570b3a1a6c2a784e12da256444af895b0be6245447086c1253e1d9208fc5752986167206ad2d50f32425c13790ff283e0cccaf880da808700b400a81f50502003435d83a90d221e4c3b4824126da4b540e980c9005e02640a1402d802a01ac8f683a90d221e4c01696ef2b66) (q (ReplayFast.packedGroup 6 0x248402c85771882112c24288491096099c0a19143111212e408180ab2be609d41488511059600fc1028c0d0eae01445fd894117d101660188bb3187226bc2c48c40807f031c0108c3d020630e40188bb301162ca4424884d2286229c12a80c517a6311c17483a3042611c201cd337002f00cc5a7803916d631040018b85013e00c45d98b4f1872006c6188007090a211c419946f097211ac00b403980622ecc61c800702562cd462080d52a9d00ce61c8003170a2e740538033169e00ec01f403380622ecc0018b85173a30e4045801b186200cc01a8b3518821624a8294ad0972005c61c80311766001c045801b1862008461e8427000604440da8059011e2feca48810904c20974183403380062e1405385ad0b561ffc42480311766000c5c28c390116051a018c01b1862008461e84271872000c5c280070b5a16ac0838031173a029c0198b35010e00d43ff87fd102a00e45a78091005e06d4404840f2a0e55ec61a403980062e14053803e806700cc0988b6a8067006c6188021187a310421394c100622e740388cb92d9a531491c943b0d1a14d413280330b2a00e2038c01b1862008461e8c41084e53040da809500622e740838c39000e16a42d3845908ae00cc01c8595266a145400e93a5099a1d5c7058b0d246a02141b8941f140e14946238bfb04fe516201cc01b1862008461e84271872000c5c28007188a146401c9069186a2d3c1e6942b29d252442f184c909a6136430a81a106f500ce083801b1862109c0018b8509724cd428885990b2a311425f8c35079a50ac7ec94d5017100c600d8c31004230f42138003170a00c425c93350b2a311425f80168063000c5c2812516d6027c2d685ab161e20d43ff8127166a00cc01840398b5616a40614031aac62d3a010c031176600e45b58003170a0084053817e804300c45d9803916d600840388125030e2e72038c003170a16b42d58c330ffe20d201fc01b1862000c5c280070b5a16ac3ff883508d6033c01bc09d186900c6018803e8043006c618800300422e12018cc390b16022c20d801b1862000c5c280070292211c44c8031186a544c22191b3097254141338037173900c62d585a9097a0fea010c4b9097a005a00ec50d0e8e145200dcc390b4e16ac00d80a107ca111c620401b814200745d980e101ea2dac44f8031187a001c01081b500362fec0e281c7037e30346238bd30efa0bbc845401b80062e14003889f004206d40188c3d01ea2dac081801d1766228c41988a51872006c5a78093260210ac623883103862fa45e991c904ba4edc5ce83030445006e0188c3d01ea2dac08188a1103211ac61a801b012e2d0c59a4059838a071c02c403782562cd200ec8a3003a30f4256807116d5007605088a11032227c4518003170a001c2d685ab187202c403c8099012202540108bfb169e2cd400e81c5037e016c0198be9181a2f4c10287fd006e027c5b540b19872041c050801b186a11a453c8c448037227c45480070b52169c211953f036a0084040808d169e2fec8db90552256074c6238be9181a006c5e940a1882a30e2038c003170a16b42d58131024a2cd45ce8035014e1ff2001cc39000601c49328c6309aa31142348c34813b12e48d940718006267461e803f96d600e62558c40802f46cc61a4003800e005c61e800317d200e407d831b185e01c4618803f036a06f40dc8c4717f643f404c8093012e30e45d98b4f166a162c12991e2807f000c5f48017187a0c0c00385ad0b52065c42b885f1872106c9c5880b166a020499b8b4e8073005c61e803916d600fc2568c30807f30340018be903760c0c2d685a9032e2164428803916d602745e98635002e30f44308913007e311c21485cb2b0e004c1f7409d8b5a169c16a81748073005c61e8c0d060616b42d4800317d206ec0cb8861122600fc6238857108e21648a180f700e230c42148c41013a2ecc0928131173a2cd401c81db03ae2fec0b88bd280730c0c2d685a900062fa40dd819710be005c61e802f00f200e461c409d800e161c5a9815117f601e40bd403f8b52169c3ac81c9083e1832001c31f181a005c61e8303000e16a42d38003188e1d640e4841f0c1a244c447834680070c7c606832b064e0c0c59485ad0b4e02740ad832b064e2ca437980b1023200fc5fd809d063e303400b8c3d0606001c2088c39011a028461883d12692000c5e9908316d60b5482440b1807e2fec04e8017187a001c2d585a90972137461a841107f62264acc8c38807f02d406b8c39022a137424b8c35016202040438b4f007e2cd208ac0b5013a0c7c606832b064e0c0c59485ad0b4e096408a820c816b027418f8c0d06560c9c1818b290b5a169c05a815b841a0db408aceed21062f4c5b582d502ea214444381b0816b0cac1938b290de602d408a80b1023330d421285e4822b0cac5948c3901160c545d940b1802e30f4208809d063e30340038b290b5a169c0508c310436000c5e9908316d6202416a93e28143005c61e84110606001c2d585a92282008444588b107f613d4256834506422daa04ec31f181a2ca404e81c1038a02d45e98bfb043630c4038c017187a00c62548c40802f2ca407e8017006201c45f4831f181a18d404e81c90382071437980b50996311c5e98bfb08564bbc83c942102be086c28882930b8a1874af140718062) (ReplayFast.packedGroup 6 0xe8c1a88f1704721b94503407d8262109cb0183eb0e460bf41a182d280db04940034051801e378400381251bfe029c01c8cd71ebe12e46198835228600d47ad950b1ec500e60988006802f105c2068f5f099a3d4a003c0071ebe392400b927b1ec5005e2d2800780da3d3c2138ddb1ec63d6c724803f0aee040c0078de101ca313c0038dff2a0a052425c884b0a2222243ab8051007254643b88f19002e0bf41658348807339240818ddb00fa3d6c7b1806d1e9e0144213803f0aee003c6f09505097214440728149109a313c7b3841d25be3a4c04980ad0d2a004401c80c880a3109c01f8577001e3784a8284b90a220394238876b1ece005c069400780da3d3c213807d1bb63d6c724803f0206003c6f080e5189e04ac055892106520b2c04b82910a223c6400b8757073e00e4238800727663d9c456841d1d76202c44680508073109c0818511018e003c6f08c4f06a20e8c8438e931ea6103c01c40979eb63d8c0958cd70896392401f857709720272036ce491bb600fc2bb800f1bc201b425c95051bfe04ac054406d9bb63d6c7b18447082a392401f85770206003c6f080e5015204ac6ff94ad02923704424884d036a22944538097025a3d4c1e5846b07ca349c301806c8153376c7ad8f631c9200fc2bb8cd7027e10540078de101ca05246e08849109a450c45394a12a9e04b4693828523963b8a03ece491eca01f42d089ae813b003c6f080e5029254141338dff0256335a04bc103189e50b40478f6703924b7c78c8e93012709249c3408f8606003c6f0951909be0e0a01dc03b1e9d01b6047842b1ecd00867f092af2105003e04980970042003c7b28f5b00da168a049c0970042003c2cf809300423be204bc0211c92003c7b2807d135d024e0108e49001e3d9403e8f5b063a12e40108e49001e3d9404584691ea613547af85a301e6106c0684021801e3d940108f5f01263d6c2bf8097024a11a42368f531a4e137404892eb231614dc4ce894d0b36274a04bc0210151024e01080b0811306e475d406d89aa015e2348f528043003c7b2802109aa3d4c2348f5a804303e406d800f1eca0024a7c80111a4e11bc1da400f8112003c78c80971bfe02d42ca84d1051a52ec6ce80ed1eb6008402b8a7319ad008678c81bb038a07240e080171d763b8c7b380211d25015e7df87f51e9d00ee2578f62801f022407c8c4f05da1bd40078ebb00ae00ec7a44057845a4c0c18d8f212a9a15a40c7400f85da031c37a86ed29560c7c0e78e8901be0d7400795228077024c69380971bfe00ec04480b9189e0bb406386f501f252ac129809d00da209402b830318c626741ae8f5f1b3a3d9c077841f1019015e0498d27012e37fc01d8253011202e4036882510b6313c17680f900ae335c0988d9d1ec602bc7b384ab2a663d7c7a985950eea144a05cc0811eb502be04a81dd141654a415a409d8112313c17680c701f206f47b3813729c1015e12980c700ae0a74102882510b643547499411030617240ac8f67037a4e7204bc089299e049405440938112558c62782ed0dda03e4a55933729f205040048044811339240448093012e3d7a049c0b9299e04f2044c09d01263d4c05e8e49013a022488f8dff26063d2401f8f5f01e605244238821015e349c01d89071856532c1228ee31d76076418f940526a902be99b81388113030c7af80891c92027401f831d015d030e04980c31ea502f621180bc8187108c04e80bda6b252ea049c0bd1e3202d4a678dff0172367472480eb01fa00fca13814922da212c82f8f671eb610ac0eb840f08d600bc6f58d2701263b8a05ec0b50172367472480eb01fa027401f8149109a54647ad8f6708d62d3430d81c71a4e06d475d8ee32602097418f958e8173027418e40b5813a02c618e80a8814302846ce40af9c923d7c07996ff22ae005e78c81c1002e3a4a04ec09d09a202a66ce8f5f014312ac7b1409d81ee02a426d8c4f01b2096484140978b0e3d8a044c41b1eb501f62be8f6280bb02f478c82cb22da01747a48bed1066211c01f814680bb0914078805d1d760c2c0dd92c71096051c044807d1dc60664693405d848a508412d820500b902160af9421276e41dc102824500bb017400240179e32313c0dd81c503923aec77180171ecd01c607381c102da04940988dff19ae029c02c810d10123aec8a180dd04a101660438f5a8073109c01c8e49007e313c02c8f5b23e6040c2bb85111ec61d5c0388dff01560a440648f1905960704285407181ca138c8ab8cd7036a06fc01780971dc501667ad842700723924072803f00b254647b38f630386034a02ccd9d02da3c648b683350d4500fe0458f5a8073165499a403789723d940928dff0262029c7b181131c9e335c28c8265006a043c421844325ed00ce2548f628063558c69340219e2e5bfc04c8eed03a6313c07f80af29ca4ee47a98f5b04ba11ac693401b83a644fa00bd3490022086a003c7450ea21442001cc3900622ecc045801b1862000c5c28007002e31142c1802116d6027c0a48847106611a401b946e804330e40188bb3002e31142c18039166a00cc045801b1862008461e842700062e140038b29020602ac6208149031a212c25c91f3052214442d08c0d0eee34e4623401780722cd400b8033187200c45d9808b003630c40108c3d084e000c5c280071652)))) (q (q (ReplayFast.packedGroup 6 0x1ce434795b1136e053c3888033136a4be4baa89b112ba481c39388d311fe26cc84795f50eb60fd42f985d121a2003427d833c80671a3c21c8c112d921fb409787aa806348dc4d94021936e12e427a8021054a5ce2010c9b7137626e450d89ad0e72008400dc563003500864db84f5136219d4b95924107d226a44a793b1119226d4adb91128037006c4dd8739097226e401089b7004e053c50d89ad091612c41ed8b5f2ece26a2013c8c511923f5c4a79232804312e431085cf00ce00141ed91b3135213c44e589b3249a231c39e40058fde00143c3401f87f216a4218867b0d4e1ce4245871712a2253c4a488b51176242c7fe88c911a63f5cab7845508ea177c01e84b7098a308404384ce803726ec4dc89b517124f6a008c7170ace15a44d689ab0a821234b5888e511c6239c5ca890b1192254c25884b709e2053c3f28743002226c401885f30c2640944d940118cea16ec2df90cd0be60b5c62e877e80131e541c240058fde1bdc0bb8387020a05549d185030036001437687490e8a4bb436986550b3600442ba40058fde0e1c08281552746006c00f86550da64f9c004803700ce05dc2cd8575000a04748e581290c0e0ad47ab8d252a26179a00dc387020a05549d187ef0e86007c01386d28023006c29a92eb0c8a008409380108043097c1e34011806e1fbc1c38105031224fc20580090022081401980211f420b2c87082ab1b3e34a47b48f711d7e3db466c80ef010206f4a4440218e921dfc37a8336802324fc543958b04f100263f785a5024a019c09887ef02ee008408080370dee1d5c35d93e7242604cc9d1850300761dfc8c38045003e1bd4440801100120fc401f8051006a4c840218dde806b1fbc0198be5006901461c481f50d9a07ec54340439d1e3d847ae8cd51e9a3494074807b094500fe3f7921300e500ee3f7810124264e8c281812502ee1d0c2cd86550a6a15d2002c7ef0a6a140c28380050075006e3f786d303b2062432a86b10532460c8ad93970a063e8429a83ed023604a4092937b2bd1001628387ef0b2a006c78b80dd127e0014ae7818902d500ee29a90c90de61bec64d813a80730c4c4dc403780ce26a49f3854b137100d636986cb0d0e2a1a019c7ef0d625124a2e93a280631d0c0f6402f8fce0cfa015c7e72265009e3f786af207e1e1c36581d90d0e009c0218356804f4b141d59321000500962f895150bd5007e063802a803b1e5c03040178a960d7a009c07500d5003e3c880a2800f1e3c1ba400582961bd437e8f170f01000e0018f5f000e0282001c00f1bc2001c6ce80e3189a000c00285770026392401f80170292211c424883310562c3ca4e80c10972122c38f82ad0676501c78c88772a320b640e18f66802f005c7ad80050026392401f8577001e37840038d9d01c6103c20e8f531ece05244238833161e527425c808e802f00140098e49007e15dc0078de1000e36740719156802700147b185951eca3d6c0038d9d095e3d3c02b80050b2a3d947b180131bfe1464a8994171359004e00285951eca3d6c2368030800b001c6ce8005084e00ea002cf5b001e37840038d9d013e038c0098107266a145425c80cf1072001400b84a4800b003c6f080071b3a038c49f877d000a3d9c046841d0935005e165800f1bc2001c6ce80e31e3245b400d8005011a07144079543083a3d3c00f8f6680273d6c0078de1000e36740718e490116005c6ff8f63090a211c4198b0f0972004a00bce49000e36747ad808b001e378404f80e3002e12e42e180ce802f39247ad808b001e378433c8855001e378472480071b3a3d6c0458f1913063d24181830b1d7653c4165808522d9004e33c8f19001e37840038d9d013e48ac0a3916d00ba211c419949d06060c2c9db8eba800f3d6c00b8007001e37840368dff003a01e404c8091012a00146938cd7005e3d7c074841b08d63d4c8d98f4f002620d441c9143104e51f402d827d20b1004e00b806d1bfe007403c8007013200140488d27005e3d7c013846b1ea61004009800f1bc203a401280a7019a0c0c0199059192209140d58eba8067001c00e809519ae005c0368dff0122349c2358f5323663d3c32781231045007600e802f801e37840368dff014e005c0038f63005e165409891f319ae3d3c01a950d102a20fc11989ae805f3d8c0078de100da37fc05380071eca146409880b719ad00767af841b001e3784074806d1bfe001c07f8f630072335c22580872a0e206440681b5005e3d7c20d8cd7010e3d8c225880100da37fca83881f1186121c0078de101d220644068837001e37847af80e9000e03fc01982e71a4e53e400e8009019100ce35d824505064db4771401d801e37846ff80a725d653e40fe800b23d600747a4860f061a033478c8ebb06063194698950e803b283413580890009005e00e8f4f002e00cc7af4017802e13fc0138ae7000d005e00381251bfe00747a784b9001e37846278f630262335c22680371eca0b8400b80591e3201c4a8380e71d262064406801b038a001201bc035014e14649b2401d800e014400e85951eb63d9401b84d300ad00de0038051024a37fc2138f63003a16547b28519001e37847ad80a70f5e04c42218cd7006a021c1ce401d989e001c02884271ec6049407f800f1bc20bc400e8e4f006e04c4263807d00220f3caf98535018e) (q (ReplayFast.packedGroup 6 0x506c8b893510a9e0eb44d8971f0cea253c49288d313021cf40ff89b2802b00944cc80010006001c00789b9135626d435789af135a23c40a2856f02c5003e4d5848b136a1abc3ef91f5136e1ccc0a6898b04025ba44b983ad21665bc4904838d13021c644d84007800226d40018999004a26bc003874d0d0a5bdc49989ad075a5b4c474889b001a4d8c4b393bf1301001e00196f7000600044da8999004a26bc00389b7085e26b44dc8001136a00944d7800f03520d4a007c025135e00044da8003000e20a44db89ad1372151c38b874d0d0a25cc00780150a9e5b4c05d86d911ce0f6c4b3895324ba181c9934015933226e42a387170d5e3f2c3e983ad1d8e031c15b902912ce1e8c031894f0dc601ba007c025041d001e9a881ea800700044da8999004a26bc4dd8003000e26e438b8547001e26b4246856126ba40ac46588050e6e256c4db898b13661ef463b8a36801f26bc4dc85470e2e26ec4cc89e1274a153c08586a7001e0b6c4c58c650c7e3f22007c9b91332260430382af264e40244a48973202a0ddc0f08372800f26ec4da8999135e001c24a8ff927ce042c4db8e5716ae0b6c4ad898111260abc006925512cd001e4da8685133226bc4d6936327ce26044db871f055e1cbc0034003804a26bc4d589bb0ab21ce400089b50d0a003c21c800313721c5c2a380272c9a5bf2007c9ab137626bc21f89ac800726ec0128001136a1a144cc93e71cae000c4ae90b6800726dc0a68711135e156439c848b11a623fcba884ed20ce26cc2fb82dd13620abc39392e9096900064cc8025135e1aec00789bb0d3600044d587390ab232949f089b912ba1a3c469901707ea14b41c6873909161e44006936312ce2604918817d0e3e0abc4c589732c8e3f3c4d94001801e26ec34d8025133226bc01989810e3e0abc00089ad0ac2001c01586df137200344b3867303ca01fa000c025001e00cc35d89af002a1fdc3038003274a04a40008482802b10e44cc8025001e00cc4c082af13761aec34789e10a5a4e942a7838d021600544b9800d12ce0794097837308c6225c44d83db172a258c7f391072eaa26c44d98c03136d00ce4dd8999135e031c01989ad05b6262c72b8c650e4a11cc4ad8893100612cc4dc868f2b2a5c041d281e512cd00ce4dd89af0ac224c4015c5390d36266438b866f023e4ccc9ae8805122a0eb451b8737131601dc4d9400f804a26bc007802b1372151c259894920fa5bdcb6589ac805f07940f48967052e25ca015c025001e26bc0159401105100aeb7b824f1359003e21d800d087626bc4d5802313321a3c279848b0d761e449b189810e3e0abc01589ad280226dc399814d030a05944c589b313621d3c35990f70e4e3f542f98fef001e0a844f38bfe805713cc29c8c8b0aa2122c3c88fbd0fba26dc399814d058d009601589b90e2e00cc4dd80250a9e159c00889ad07b615047ed88e712a600bc4cc87a3248a259a017c02b137200942a780331376159c4d68fdb11c623fc2b489ab0e2e00d44da80670fce01340178959136e053c19e85f30ec100d601589b9004a153c01989bb0ace2ccc4d64025806626ec01589b9006a1f943f389b7136a00f44c5814d133200dc4d986b30e964e0c94e83ad12e600fc7f695cd1a220a24012864b02ae259a01fc74b0d6605344cc8717135a15040ae805f12cd00de4db898b029a26642ec955f13565a2c4b98191006d00f601589b9006626ec01a87e7136a1f944db9633007a5054af086b3071a26cc025805f13cd00f601989bb2c6625cc01589b9006a1f9c4da866f0fca26dc01e89b3270600fc4d68d11034a3c8a01fc79f224d00f64cc81e91372557c4d581931fda38ec30389ad03ee45ac4d8403593721e2c91b89b3006a262cb19874f29c64a144b990e50fa60eb44cc89b50cde00f426192af13020abc95b8be1112a150412589ad1fda26aa01ec9b9133226dc0c996431c7500d618180351332080c6384035a46e26cc18190ef12e6064401a89b5006e00ee261859a806f26e44db90dd0e2615044b39689135900d63ca868500ce013435784a7005e0cf41ac804926f2054a019c02b137200cc4d68541150606bc4da8067136d00aead889b7006a26c401b89b518224f243f6863b071a031c0298981005626ec01989ad00760e844cc403b8ac210d4246872f0a0a218c471895d001a14a4bcf896706d60862015d3c9018e30443578813005600bc1d6822b0be60e840204037806a26c4ad889b7276200dc4dd864926261f8417b89ad018e0e342468981007626ac0a7855d056626cc88a800d07420eb4020403b8c9226b4246878f0fc226c42d389b70e2215a4ae884f9246e25cc1d689b307c21cc44c58467250a266201bc035136256c44db8033135a158422d4035ab6226dc38892090fc226ec0198035135a1234ad889b724121f844dd872f0f1a1fb44da943b071a1a3c6cb800d26c6266472b896713020abc5cc974503ca19cc4b983ad006e26cc16e92b3205e225428f8372806f1a6c03b89230ac2140201ad5b1136e1a3c01989ad1356053c01a92090e4e1fb44da869b229a11242f985f907ea17444d98d97001a4d8c27d8e56806b56c40a780330f6a077c4db89b125f226d43f68575068100ce7f680331fda26ac39c89b90e2e495c4b3867d0d4e158c36a838d24b238ea019c9ab0ac6) (ReplayFast.packedGroup 6 0x26b2004c9af0012002c00680011352000c4dc8007135a181c18c89491fae253c4c08999055e003c391800913761e5c33d878b00260ec44c5956d136616a439b824b220e1b744d5854f0912267cae74013855e00040018039137226a41b7901f02164fb44d5400f8012260400089a9000626e433d803912e600344cc813517c100364dd8007135a000c4dc8717000200e4b3e801b1355002e4d780091376001c4d6800313721c5c0008039135226dc01091bb135625247eb800b12e60fdcb3e8a36801700040018039137226a438b80092376252480a8fd7000e26b401089ab092a15944dd89b70e5e2604ae79735221e59f40fc865d1332181c72b8697075a5cca004c007135a159c00486b72c6628744c589b7029a266408e90da8013001c4d689810006000401c897300121f9c3f289b500165d1c1d6967d1d8d002e0008003007226e44d487172376253c4db878b1356008c0a7848b0e66322c1674009800e26b42b38001000600e44dc89a9246e26cc00486af136a11e404d803b136d00264fd87d30fb226ac3a783ad09160022003c0011352000c4dc8007183100264c0898b055a000c4dc87170f1648dc8e289b3067a21fa003c00b12e600240038001135210cc2468003137219ec38b878b007225444a78949116a41f4293892d0216153c00786b30d5e26cc4da85a91ef24c3c1ed899924ba4b0c0068980801f002c4b98009000e1e54000801313020e64171960d047a07841df800e802700044d4894920fa24b42a78951122a242c4a7848d00261f9c3f289b5136e00544d9879f2706032c4c54015800226a400189b90cf606ca009c00313721c5c3c592370fa626cc3a7800da5c6262a005c007000626e400089a91832252483e892d0016153c4db87e5238d00260038967001207940f1899912e60eec0064009800e00044d48003137200241d6800d12e63064007c0011352000c4dc867b12a22524352907d2ce626ca006c003137200044d486b72b7e26dc844800b800226a421980031372149c496810b0a9e58cc86d848e8013001c00089a90866000c4dc8009001630644a4907d0a4e24b4085854f21b5002e0038967000226a400189b912e6002c32d80c7183225cc00380011352000c4dc867b12a2252448a86a520fa26cc496874b0a9e1e7c0cd8305044226d2005c517000226a400189b90cf60d3c18c854f12a21a944d9874b0d66066c0b489b48013259c28b80011352000c4dc867b0e2e00e44cc8e3b0f46018c1a789510562153c4c596330f3e1a944b94007937600040018039234e00044d48003211226e2001c001135200344b380070d121c9c00189af062229346cb90d10c3e26ec4db89991cae26044da9745075a28dc00489ad0a7e06ba004c0090aca26ac126955f13650026ae7800b03f25ccc0d1865d221e02cc2974003800e1c9c00089a90aee151400189bb001220a4a1d9715136a12043f88fa48013000c4dd80070fba4822001c001135215142bb80070d1200344b3867f0f1a1ed400489b50902000c808869b135a26ac8f68999241250ec86881e50ff20e349f7835b18f6262c160932b123d00269f38001135215142bb89b71052190a003c001135226c400389af001e26041d38013135a00244dd80030ac226d48ec87e9105100260078981074e031c00389af136200044d4800910da1f744da9565136d004e0078981000226a400389af136200344b391ed133212449b181e50d0626d4ab289b70fba013c4dd400f800e26bc4d8800d12ce00045da89a88013001c4d789b1001a259c00089a90012240c4bf84911301002600089a9116e255a003c001135226c40068967000e26ec32487e1135a124429f848d130205bc9ea81730051001e00089a913620f8c0068967000e26ac2458739001212444c0897f017e23ec4cc907d23da4ca44d64009800226a43f587ed136e053c9d789b4800f26c400089a9000e1fac3f689b72c9226d2003c001135226c41f185a7001a259c248898112fe23ec4558b951fae250c00389b5001226dc052836917460ce44cc838d10f500264d8872f275a05ccbaa40078f1a00344b3867f0d065bbc4cc86a7086207943264003800226a4034856118d626c2000c00300025c140128007000600049d38572800f000c21c8001004a26bc00389b9001e15ac4d58b31136a1a14b768008801f00944d7800713720004001800f283626d459893a71355003e0018001274e009441489af000e26e42a389ab054a00aa003c00123da000e0128001000e000c4d789ad0a725b4c4738953001e26e425989b50d5e01344c092750026259a007c00100ca001a001c9ad135e26ec00196d311ce1f041d689530a721c5c9ae82f50e764a0c1c6898b2b7a259a003c9ad004a26bc00089b7000e26ec39787b8800f26dc4d78539201e26d4357804d13025b4c00988e712ce254c93a89b90fbe5bca001c0651371000601289af133200044da80030d5e001c4d5800f137200543f189b7054a05344c5874f004e26b42a88121205617cc468931507ea0fe42f489b2804f26bc4dc8547135613cc013802b8aae3ee2013c999136e05344c5874f135e153c4dc8547135613cc34280272ef2253c99392571c75009e4d589b31f9a3e6a00ac025135e26640008003000e003c4dc8547135613cc4da8015005e1d8c4d7854709e6))) (q (ReplayFast.packedGroup 5 0x1b1493090570be622d4003867b0f1600e400b8431201659a41ed82092076259a003c0050aee000c4dc8717000226a44db8829237a253c47f80090a92153c00389b50ff62abc0184007800226a40028003137226dc8de8951116a00e433d900b12a6143c2bb882908ee1644041800707be253c47f8717001644943af8d2d2e79002e0048003000a15dc4dc8001135220a438b85490a9e26dc01689ab0e9a4f4c1d691bd129241f4b6989ad092a001c1f189b100721cc439a89b3131618449b4823d09763b1a004c0011352001400189b9136e2d8c4dd4007800226a40028003002e26e2002c0011352000c4dc8717007226bc00389b1000a26dc3969645136a00242f985f713661ab400589bb004226ac3a8927704160af42b281672b9d002e00389b1000a26dc00485f71366000c4dc8001135259144da83e3135e0044b334009800626e400389b1000247c2002c9af001a05dc4d5800b13761ce400389b10002000c01c89a90ac6002435687450c2e23042788004801326bc00681771356002c4dd85630fde002400089a9000e26c41f18003007226e44d98391003e0fe418c800f000a3df428485070cb609b4369400fa7964de47bb400b801a00044d4800713620f8c4d7800313720044a0d4009800226a400389b1135e000c4dc800913021c044b3800d0fde1a82004c9af018e00340bb87ef13561a8400589bb0ac6002400796810ae9003e4d7817713561fbc00089a9000e26c41f180030072003c5b8800513664de49e5913c801f5b347c5400b800226a400389b107c626bc001800b1371003600089a9000e26c400189b9216a26d2005c011238d00264cc8007136226bc00189b90e2e000401c89a912ce38ec5b98a8b131617cc7be93690fde21ba003c9af0012002c0078999001a004c4da8003137200044d4800724f217cc08b4007802626d434e8001135210c44cc8007135a000c4dc867b0e2e1e2c01c89671c7607943d1895112923ff4b3490150dce26cc1d6956d00322da2009c6810d6218843f786ca801f26bc004800b1332003400189b90e2e000401c89730026259c00787a326a205dc4a489bb026a53444d54013801a001c4d68797000626e438b878b0002060492e927905c626cca8985f3073e06744c589ab0562122c395400f936a25cc4d780090016266400682cb000626e438b8001007226a44b38e3b0542279c3d189511292219480a8217042a2404029805502da262c956927d069a3b5c0998e7b21e629f2006c007135a1e5c00189b90e2e000401c89b7029a262c16d89ab029e00842b3874f2c665944b1789b50542279c0118f02801700244d780072d02) (q (ReplayFast.packedGroup 3 0x44d489bb1c6624dc906400b8012001c0028003137200044d489cb2a26173c4d883e3002d00260028003137200044d489b50966254445a800912ae26c2004c009000e001400584f313561d1c2788003137226d4259894920fa15dc00087230c261dfc3fb87950c965b4ca8983fd135a448c138400b800626e400289b50966254c28780011352120401c858d1c66000c4dc8005136a12cc4a9850f000200e44d484810b1a153c4a4907d12a2245445a80070e86002435980172da6255c47781ef07b626b44d889ab0be61c8caff903b23be1754a1083ff003900264da8005000226a400189b90966254448a89b30d32) (ReplayFast.packedGroup 1 0x48007000a00044d4800326a226c45d7921f135a011c4d54003801626cc00280031372)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36177 : (runProg 6 (evenMask 217) (s36177,get4 s36177 0) p36177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h96 h103 h104 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u39 := (R (R (R (R (R Z4980 u15 15) u32 32) u79 79) u96 96) u103 103)
  have u42 := (R (R (R (R (R Z4981 u15 15) u32 32) u79 79) u96 96) u106 106)
  have good : Claims4 f s36177 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3323,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),Z5135,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6478 u110 110),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2678,Z7368,Z2678,Z2678⟩⟩,⟨⟨(R u4 Z341 4),Z3575,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1186,(R (R Z5514 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2044,(R Z6666 u104 104),Z2044,Z2044⟩,⟨(R u117 Z2780 117),Z7514,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3780,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1340,Z5698,Z1340,Z1340⟩,⟨Z2274,Z6898,Z2274,Z2274⟩,⟨(R u121 Z2940 121),(R (R Z7677 u64 64) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z908,(R (R (R (R Z4939 u15 15) u32 32) u79 79) u96 96),Z908,Z908⟩,⟨Z1487,Z6174,Z1487,Z1487⟩,⟨Z2461,Z7115,Z2461,Z2461⟩,⟨Z3100,(R (R Z7804 u104 104) u110 110),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3382,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1107,Z5251,Z1107,Z1107⟩,⟨(R u68 Z1848 68),(R Z6517 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2703,Z7424,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z392 1),Z3620,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u96 96),(R (R Z5594 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u42 Z2137 42),(R (R Z6700 u64 64) u110 110),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u53 Z2817 53),(R Z7562 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z645,Z3823,Z645,Z645⟩,⟨Z1377,Z5860,Z1377,Z1377⟩,⟨Z2316,Z6989,Z2316,Z2316⟩,⟨(R u121 Z2973 121),Z7707,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z950,(R (R Z4972 u15 15) u79 79),Z950,Z950⟩,⟨(R u78 Z1536 78),Z6266,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2504 u104 104) u110 110),Z7155,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R Z3181 u64 64),(R Z7831 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3443,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,(R (R Z5346 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z1919 u103 103),(R Z6553 u110 110),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2726 53),(R Z7447 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3692,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u121 Z1276 121),(R (R Z5629 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z6790,Z2210,Z2210⟩,⟨(R Z2880 u64 64),Z7615,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z3861,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1404,(R Z6014 u110 110),Z1404,Z1404⟩,⟨(R u42 Z2354 42),(R (R Z7026 u64 64) u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u57 Z3015 57),(R (R Z7729 u64 64) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4995 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1601 u96 96),(R Z6333 u110 110),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2597,Z7200,Z2597,Z2597⟩,⟨Z3237,(R Z7849 u110 110),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3506,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1163,(R (R Z5437 u32 32) u96 96),Z1163,Z1163⟩,⟨(R (R Z1974 u104 104) u110 110),Z6610,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2747 117),(R Z7477 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,Z3735,Z546,Z546⟩,⟨Z1316,(R (R Z5647 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2233,Z6864,Z2233,Z2233⟩,⟨(R u57 Z2921 57),(R Z7646 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z843 65),Z3885,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1446 u96 96),Z6102,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u39 Z2415 39),(R Z7078 u110 110),(R u39 Z2415 39),(R u39 Z2415 39)⟩,⟨Z3076,(R Z7764 u110 110),Z3076,Z3076⟩⟩,⟨⟨Z1023,(R (R Z5049 u15 15) u79 79),Z1023,Z1023⟩,⟨(R u42 Z1726 42),Z6394,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2639,(R Z7256 u64 64),Z2639,Z2639⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,Z5176,Z1079,Z1079⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6491 u64 64),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2683,(R Z7397 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z351 4),Z3583,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1205,(R (R Z5519 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2083,(R (R Z6672 u64 64) u104 104),Z2083,Z2083⟩,⟨(R u117 Z2784 117),(R Z7521 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3787,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1347,Z5792,Z1347,Z1347⟩,⟨Z2287,(R Z6940 u104 104),Z2287,Z2287⟩,⟨(R u121 Z2945 121),(R Z7682 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z915 u66 66),(R (R Z4952 u15 15) u79 79),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1498,Z6202,Z1498,Z1498⟩,⟨Z2469,Z7123,Z2469,Z2469⟩,⟨Z3104,Z7810,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3412,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1115,Z5288,Z1115,Z1115⟩,⟨(R u68 Z1860 68),Z6526,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2709,Z7429,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z415 65),Z3639,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),(R (R Z5617 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u42 Z2147 42),Z6716,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u53 Z2821 53),Z7573,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z681 78),Z3829,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1384,Z5914,Z1384,Z1384⟩,⟨Z2321,(R Z7005 u110 110),Z2321,Z2321⟩,⟨(R u121 Z2979 121),(R Z7712 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z961,(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96),Z961,Z961⟩,⟨(R u78 Z1546 78),Z6286,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7160 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3199,(R Z7835 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3470,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1132,(R (R Z5350 u32 32) u96 96),Z1132,Z1132⟩,⟨Z1937,(R Z6565 u64 64),Z1937,Z1937⟩,⟨(R u53 Z2732 53),(R Z7452 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z3710,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1282,(R (R Z5634 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2217,(R Z6823 u104 104),Z2217,Z2217⟩,⟨Z2903,Z7624,Z2903,Z2903⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3873,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1420 u32 32),Z6042,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2362,Z7034,Z2362,Z2362⟩,⟨(R u121 Z3029 121),(R Z7740 u64 64),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5000 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1659,(R Z6346 u64 64),Z1659,Z1659⟩,⟨Z2601,Z7227,Z2601,Z2601⟩,Z3245⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3536,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1169,(R (R Z5442 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u39 Z1982 39),(R Z6626 u64 64),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u117 Z2752 117),(R Z7482 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3741,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1322,(R (R Z5652 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2238,(R Z6871 u104 104),Z2238,Z2238⟩,⟨(R u57 Z2928 57),Z7657,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4909 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1450,Z6126,Z1450,Z1450⟩,⟨Z2433,Z7084,Z2433,Z2433⟩,⟨Z3087,(R (R Z7783 u104 104) u110 110),Z3087,Z3087⟩⟩,⟨⟨(R u53 Z1038 53),Z5076,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1750,Z6409,Z1750,Z1750⟩,⟨Z2660,Z7275,Z2660,Z2660⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3357,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R (R Z5222 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u4 Z1827 4),Z6497,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R Z7407 u110 110),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z365 68),Z3589,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1209,Z5562,Z1209,Z1209⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6685 u64 64),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u117 Z2788 117),Z7529,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3794,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1364,Z5823,Z1364,Z1364⟩,⟨(R Z2292 u106 106),(R Z6967 u110 110),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7687 u64 64),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z935,(R (R Z4959 u15 15) u79 79),Z935,Z935⟩,⟨Z1507,(R Z6218 u110 110),Z1507,Z1507⟩,⟨(R Z2480 u64 64),Z7128,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7817 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨Z175,Z3418,Z175,Z175⟩,⟨Z1119,Z5303,Z1119,Z1119⟩,⟨(R u53 (R u39 Z1874 39) 53),Z6537,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨Z2715,(R Z7433 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z424 65),Z3651,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z5621 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2157 42),Z6728,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u117 Z2836 117),Z7578,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z689 78),Z3837,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1390,Z5970,Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R Z7015 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u57 Z3001 57),(R Z7720 u104 104),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z968 u67 67),(R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1566,Z6306,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7168 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3208 u110 110),(R (R (R Z7839 u64 64) u104 104) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨Z225,Z3489,Z225,Z225⟩,⟨Z1137,Z5405,Z1137,Z1137⟩,⟨Z1947,Z6570,Z1947,Z1947⟩,⟨(R u117 Z2738 117),(R Z7464 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z517 u3 3),Z3718,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1299,(R (R Z5638 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2222,Z6834,Z2222,Z2222⟩,⟨(R Z2909 u104 104),(R (R Z7629 u64 64) u110 110),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3877,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1430,Z6062,Z1430,Z1430⟩,⟨Z2402,Z7041,Z2402,Z2402⟩,⟨(R u121 Z3039 121),(R Z7750 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5028 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1694 65),Z6358,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R Z7237 u64 64),Z2608,Z2608⟩,Z3257⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z3547,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1177,Z5495,Z1177,Z1177⟩,⟨(R u39 Z1998 39),Z6642,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u53 Z2756 53),Z7486,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3759,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1329,Z5683,Z1329,Z1329⟩,⟨Z2242,Z6876,Z2242,Z2242⟩,⟨(R u121 Z2932 121),(R Z7666 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z4922 u15 15) u79 79),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1471,Z6138,Z1471,Z1471⟩,⟨(R (R Z2451 u79 79) u103 103),Z7095,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3092,(R Z7792 u110 110),Z3092,Z3092⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z5118 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z6426 u104 104),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2665,(R Z7287 u110 110),Z2665,Z2665⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3375,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R (R Z5240 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u4 Z1834 4),(R Z6509 u104 104),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,Z7415,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z377 68),Z3595,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1218,(R (R Z5590 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u121 Z2125 121),(R Z6694 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2807 53),Z7550,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3803,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1372,Z5843,Z1372,Z1372⟩,⟨Z2299,(R Z6978 u110 110),Z2299,Z2299⟩,⟨(R u57 Z2953 57),(R Z7696 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z942 u3 3),(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1531,Z6238,Z1531,Z1531⟩,⟨Z2499,(R Z7133 u110 110),Z2499,Z2499⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7822 u64 64) u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3427,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1123,(R (R Z5340 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u117 Z1905 117),(R Z6545 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2721 53),(R Z7440 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3683,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R (R Z5625 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6777,Z2189,Z2189⟩,⟨(R Z2857 u103 103),Z7588,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z699 78),Z3854,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1394,Z5998,Z1394,Z1394⟩,⟨(R u42 Z2349 42),(R Z7021 u64 64),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u57 Z3011 57),Z7724,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1592,Z6318,Z1592,Z1592⟩,⟨Z2577,Z7190,Z2577,Z2577⟩,⟨(R Z3232 u64 64),(R Z7843 u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3500,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1158,(R (R Z5431 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1969,Z6590,Z1969,Z1969⟩,⟨(R u117 Z2742 117),(R Z7473 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z3725,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1310,(R (R Z5642 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2226,(R Z6852 u110 110),Z2226,Z2226⟩,⟨(R u57 Z2916 57),Z7640,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z811,Z3881,Z811,Z811⟩,⟨(R Z1442 u96 96),(R Z6086 u110 110),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2407,Z7070,Z2407,Z2407⟩,⟨Z3072,(R Z7757 u104 104),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5036 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1706,Z6374,Z1706,Z1706⟩,⟨Z2613,Z7246,Z2613,Z2613⟩,Z3261⟩⟩,⟨⟨⟨Z334,Z3566,Z334,Z334⟩,⟨Z1181,Z5504,Z1181,Z1181⟩,⟨(R u39 Z2033 39),(R Z6654 u104 104),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u53 Z2760 53),Z7502,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3763,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1336,Z5691,Z1336,Z1336⟩,⟨(R u42 Z2254 42),(R Z6883 u64 64),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z2936 121),(R Z7673 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z895,(R (R Z4933 u15 15) u79 79),Z895,Z895⟩,⟨Z1475,(R Z6154 u110 110),Z1475,Z1475⟩,⟨Z2455,Z7108,Z2455,Z2455⟩,⟨Z3096,Z7800,Z3096,Z3096⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u39 Z1782 39),Z6450,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2671,(R Z7342 u64 64),Z2671,Z2671⟩,(R Z3315 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3331,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1070,Z5136,Z1070,Z1070⟩,⟨(R (R Z1814 u67 67) u103 103),Z6486,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2679,(R (R Z7384 u104 104) u110 110),Z2679,Z2679⟩⟩,⟨⟨(R u4 Z345 4),Z3579,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1189,(R (R Z5515 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2047,(R (R Z6669 u64 64) u104 104),Z2047,Z2047⟩,⟨(R u117 Z2781 117),(R Z7516 u104 104),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3782,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1341,Z5699,Z1341,Z1341⟩,⟨Z2276,(R Z6900 u64 64),Z2276,Z2276⟩,⟨(R u121 Z2942 121),(R Z7678 u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z4940 u15 15) u79 79),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1495,Z6190,Z1495,Z1495⟩,⟨Z2463,(R Z7117 u64 64),Z2463,Z2463⟩,⟨Z3101,(R Z7805 u104 104),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3384,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,Z5254,Z1108,Z1108⟩,⟨(R u68 Z1853 68),(R Z6518 u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,Z7425,Z2704,Z2704⟩⟩,⟨⟨(R u1 Z395 1),Z3632,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1231,(R (R Z5595 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u42 Z2138 42),Z6702,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u53 (R u39 Z2818 39) 53),(R (R Z7563 u64 64) u110 110),(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩⟩,⟨⟨(R Z651 u79 79),Z3826,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1378,Z5864,Z1378,Z1378⟩,⟨Z2318,(R Z6995 u104 104),Z2318,Z2318⟩,⟨(R u121 Z2974 121),(R Z7708 u110 110),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z954,(R (R Z4975 u15 15) u79 79),Z954,Z954⟩,⟨(R u78 Z1543 78),(R Z6270 u104 104),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2505 u104 104),(R Z7157 u64 64),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3183,(R Z7832 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3445,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1128,(R (R Z5347 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1924,(R Z6554 u110 110),Z1924,Z1924⟩,⟨(R u53 Z2728 53),Z7448,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3696,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1277 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,(R Z6805 u64 64),Z2212,Z2212⟩,⟨(R Z2881 u64 64),(R Z7618 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z3862,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1415 u32 32),Z6018,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2356,Z7028,Z2356,Z2356⟩,⟨(R u121 Z3026 121),Z7730,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4996 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6334 u110 110),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2598,(R Z7201 u64 64),Z2598,Z2598⟩,⟨Z3242,(R (R Z7850 u64 64) u110 110),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3530,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1164,(R (R Z5438 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z1975 u110 110),(R Z6614 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2748 117),(R (R Z7478 u64 64) u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3737,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,(R (R Z5648 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2234,(R Z6868 u64 64),Z2234,Z2234⟩,⟨(R u57 Z2922 57),(R Z7651 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z845 65),Z3886,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1447,Z6106,Z1447,Z1447⟩,⟨(R u39 Z2418 39),Z7079,(R u39 Z2418 39),(R u39 Z2418 39)⟩,⟨(R Z3078 u64 64),(R (R Z7765 u64 64) u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5052 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u42 Z1729 42),(R Z6398 u64 64),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2646,(R Z7259 u104 104),Z2646,Z2646⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,Z5183,Z1082,Z1082⟩,⟨Z1818,(R Z6492 u64 64),Z1818,Z1818⟩,⟨Z2684,Z7399,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z352 4),Z3585,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1206 u32 32),(R (R Z5520 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6673 u110 110),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2785 117),Z7522,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z599,Z3789,Z599,Z599⟩,⟨Z1349,Z5817,Z1349,Z1349⟩,⟨(R Z2289 u106 106),Z6943,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2946,(R (R Z7684 u64 64) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R Z916 u66 66),(R (R (R (R Z4953 u15 15) u32 32) u79 79) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1499,Z6206,Z1499,Z1499⟩,⟨Z2472,(R Z7124 u110 110),Z2472,Z2472⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7812 u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3413,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,Z5290,Z1116,Z1116⟩,⟨(R u68 Z1864 68),(R Z6529 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2710,(R Z7430 u110 110),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z418 65),Z3641,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5618 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u42 Z2149 42),Z6724,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u53 (R u39 Z2822 39) 53),(R Z7574 u110 110),(R u53 (R u39 Z2822 39) 53),(R u53 (R u39 Z2822 39) 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3830,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1387,Z5923,Z1387,Z1387⟩,⟨Z2334,Z7009,Z2334,Z2334⟩,⟨(R u121 Z2981 121),Z7715,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z964 u67 67),(R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R Z1548 u96 96),Z6294,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7161 u104 104),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3205 u110 110),(R (R Z7836 u64 64) u104 104),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3471,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1134,(R (R Z5351 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1939,(R Z6566 u64 64),Z1939,Z1939⟩,⟨(R u53 Z2735 53),Z7458,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z493,Z3712,Z493,Z493⟩,⟨Z1288,(R (R Z5635 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2219,(R Z6825 u110 110),Z2219,Z2219⟩,⟨(R Z2906 u104 104),Z7625,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3874,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1423,Z6054,Z1423,Z1423⟩,⟨(R u42 Z2365 42),(R Z7035 u64 64),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u121 Z3036 121),Z7743,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5021 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u1 Z1663 1),(R Z6348 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z7232 u104 104),Z2602,Z2602⟩,Z3246⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3540,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1172,Z5476,Z1172,Z1172⟩,⟨(R u39 Z1984 39),(R Z6628 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2753,(R Z7483 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z557 4),Z3743,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1325,Z5680,Z1325,Z1325⟩,⟨Z2239,(R Z6872 u104 104),Z2239,Z2239⟩,⟨(R u57 Z2929 57),(R Z7659 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z859,(R (R Z4912 u15 15) u79 79),Z859,Z859⟩,⟨Z1461,Z6129,Z1461,Z1461⟩,⟨Z2439,(R Z7089 u104 104),Z2439,Z2439⟩,⟨Z3088,(R Z7784 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u53 Z1039 53),Z5099,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R (R Z1760 u66 66) u106 106),Z6414,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2661,(R (R Z7279 u104 104) u110 110),Z2661,Z2661⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3359,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,(R (R Z5235 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u4 Z1828 4),Z6498,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2694,Z7408,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z366 68),Z3591,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,Z5575,Z1211,Z1211⟩,⟨(R u57 Z2095 57),(R Z6686 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2789 117),(R Z7530 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3799,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1367,Z5825,Z1367,Z1367⟩,⟨Z2293,Z6972,Z2293,Z2293⟩,⟨(R u57 Z2950 57),Z7688,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z4960 u15 15) u79 79),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1509,(R Z6230 u64 64),Z1509,Z1509⟩,⟨Z2486,Z7129,Z2486,Z2486⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7818 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3422,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1120,Z5308,Z1120,Z1120⟩,⟨(R u53 Z1879 53),Z6538,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2716,Z7434,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z427 65),Z3671,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),(R (R Z5622 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 Z2159 42),(R Z6730 u64 64),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u117 Z2843 117),(R Z7582 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z690 78),Z3839,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1391,Z5982,Z1391,Z1391⟩,⟨(R Z2345 u110 110),Z7017,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u57 Z3002 57),(R Z7721 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z969 u67 67),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1568,Z6309,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7169 u64 64) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3209 u110 110),(R Z7840 u104 104),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨Z228,Z3493,Z228,Z228⟩,⟨Z1146,Z5409,Z1146,Z1146⟩,⟨Z1948,(R Z6577 u104 104),Z1948,Z1948⟩,⟨(R u117 Z2739 117),Z7466,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z3719,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1300,(R (R Z5639 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2223,(R Z6835 u110 110),Z2223,Z2223⟩,⟨(R Z2910 u104 104),(R Z7632 u64 64),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u78 Z797 78),Z3878,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1435,Z6070,Z1435,Z1435⟩,⟨(R u39 Z2403 39),Z7042,(R u39 Z2403 39),(R u39 Z2403 39)⟩,⟨(R u121 Z3040 121),(R Z7753 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5029 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u65 Z1698 65),Z6361,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,Z7238,Z2609,Z2609⟩,Z3258⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),Z3548,(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨Z1178,Z5496,Z1178,Z1178⟩,⟨(R u39 Z2001 39),Z6646,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u53 Z2757 53),(R Z7487 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3760,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1330,Z5684,Z1330,Z1330⟩,⟨(R u42 Z2243 42),(R Z6878 u110 110),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2933 121),(R Z7667 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z887 u2 2),(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1472,Z6142,Z1472,Z1472⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z7101 u104 104),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3093,(R (R Z7793 u64 64) u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u117 Z1056 117),(R (R Z5119 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1764 u66 66) u106 106),(R Z6434 u110 110),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨Z2666,(R (R Z7289 u64 64) u110 110),Z2666,Z2666⟩,(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3376,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1103,(R (R Z5243 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u4 Z1836 4),(R Z6510 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,(R Z7417 u104 104),Z2699,Z2699⟩⟩,⟨⟨(R Z384 u104 104),Z3596,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1221,(R (R Z5591 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u121 Z2126 121),(R (R Z6697 u64 64) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2808 53),(R Z7554 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3805,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1373,Z5854,Z1373,Z1373⟩,⟨Z2302,(R Z6981 u64 64),Z2302,Z2302⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7699 u104 104),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z944,(R (R Z4967 u15 15) u79 79),Z944,Z944⟩,⟨(R u78 Z1532 78),Z6250,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7135,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3158,(R Z7823 u110 110),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3428,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1124,(R (R Z5343 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u117 Z1907 117),(R Z6546 u104 104),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),Z7441,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z436,Z3684,Z436,Z436⟩,⟨(R u121 Z1270 121),(R (R Z5626 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z6781,Z2196,Z2196⟩,⟨Z2859,(R Z7596 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z3858,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1396,Z6002,Z1396,Z1396⟩,⟨Z2350,(R Z7022 u104 104),Z2350,Z2350⟩,⟨(R u57 Z3012 57),(R Z7726 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1594,Z6322,Z1594,Z1594⟩,⟨Z2581,Z7191,Z2581,Z2581⟩,⟨(R Z3233 u64 64),(R Z7844 u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3501,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1160,(R (R Z5434 u32 32) u96 96),Z1160,Z1160⟩,⟨(R (R Z1971 u104 104) u110 110),Z6594,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2743 117),(R Z7474 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z3727,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1311,(R (R Z5643 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2228,Z6860,Z2228,Z2228⟩,⟨(R u57 Z2917 57),Z7641,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z814 1),Z3882,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1443 u96 96),Z6094,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u39 Z2409 39),Z7071,(R u39 Z2409 39),(R u39 Z2409 39)⟩,⟨(R Z3073 u64 64),(R (R Z7758 u64 64) u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5040 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1712,(R Z6378 u104 104),Z1712,Z1712⟩,⟨Z2623,(R Z7247 u64 64),Z2623,Z2623⟩,Z3263⟩⟩,⟨⟨⟨(R u4 Z335 4),Z3568,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,(R (R Z5509 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u39 Z2036 39),(R (R Z6657 u104 104) u110 110),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u53 Z2761 53),(R Z7508 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3775,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1337,Z5693,Z1337,Z1337⟩,⟨(R u42 Z2258 42),Z6889,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 Z2937 121),(R (R Z7674 u104 104) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z897,(R (R Z4935 u15 15) u79 79),Z897,Z897⟩,⟨Z1476,Z6158,Z1476,Z1476⟩,⟨Z2456,Z7109,Z2456,Z2456⟩,⟨Z3097,Z7801,Z3097,Z3097⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z5123 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1789 u3 3),Z6453,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2672,(R Z7347 u104 104),Z2672,Z2672⟩,(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3337,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,Z5165,Z1076,Z1076⟩,⟨(R Z1815 u67 67),(R Z6489 u64 64),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2680,(R (R Z7387 u64 64) u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z346 4),Z3581,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1195,(R (R Z5516 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2050,(R (R Z6670 u64 64) u104 104),Z2050,Z2050⟩,⟨(R u117 Z2782 117),(R Z7518 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3784,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1344,Z5702,Z1344,Z1344⟩,⟨Z2278,Z6914,Z2278,Z2278⟩,⟨(R u121 Z2943 121),Z7680,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z913 u66 66),(R (R Z4944 u15 15) u79 79),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1496,Z6193,Z1496,Z1496⟩,⟨Z2465,Z7120,Z2465,Z2465⟩,⟨Z3102,(R Z7806 u104 104),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3385,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1113,Z5281,Z1113,Z1113⟩,⟨(R u68 Z1854 68),(R Z6519 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,Z7426,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z396 1),Z3633,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1232 u96 96),(R (R Z5596 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u42 Z2140 42),(R Z6708 u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u53 Z2819 53),(R Z7566 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z679 78),Z3827,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1379,Z5866,Z1379,Z1379⟩,⟨Z2319,(R Z6997 u110 110),Z2319,Z2319⟩,⟨(R u121 Z2976 121),Z7710,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z956,(R (R Z4977 u15 15) u79 79),Z956,Z956⟩,⟨Z1544,Z6274,Z1544,Z1544⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z7158 u104 104),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨(R Z3184 u64 64),(R (R Z7833 u104 104) u110 110),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3446,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,(R (R Z5348 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1928,Z6557,Z1928,Z1928⟩,⟨(R u53 Z2729 53),(R Z7449 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3707,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1279 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2215,(R Z6812 u104 104),Z2215,Z2215⟩,⟨(R Z2883 u64 64),(R Z7620 u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z758,Z3866,Z758,Z758⟩,⟨Z1418,(R Z6026 u64 64),Z1418,Z1418⟩,⟨(R u42 Z2359 42),(R Z7031 u110 110),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u121 Z3027 121),(R Z7732 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4997 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6338,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2599,Z7217,Z2599,Z2599⟩,⟨Z3243,(R (R Z7851 u64 64) u110 110),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u78 Z268 78),Z3531,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1165,(R (R Z5439 u32 32) u96 96),Z1165,Z1165⟩,⟨(R (R Z1976 u104 104) u110 110),Z6618,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u117 Z2749 117),(R Z7479 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3738,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1319,(R (R Z5649 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2236,(R Z6869 u104 104),Z2236,Z2236⟩,⟨(R u57 Z2926 57),Z7653,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4906 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1448,Z6110,Z1448,Z1448⟩,⟨Z2428,Z7080,Z2428,Z2428⟩,⟨Z3084,(R Z7767 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5056 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1735 u2 2),Z6402,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2649,Z7270,Z2649,Z2649⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3353,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,(R (R Z5195 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u4 Z1822 4),Z6493,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z7400,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z353 4),Z3586,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1207 u32 32),Z5530,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6674 u110 110),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2786 117),(R Z7525 u104 104),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3792,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1358,Z5818,Z1358,Z1358⟩,⟨(R Z2290 u106 106),(R Z6945 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2947 57),Z7685,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z917,(R (R Z4954 u15 15) u79 79),Z917,Z917⟩,⟨Z1500,(R Z6210 u104 104),Z1500,Z1500⟩,⟨(R Z2475 u64 64),Z7126,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7813 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3415,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1117,Z5294,Z1117,Z1117⟩,⟨(R Z1865 u104 104),(R Z6530 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2713,Z7431,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z421 65),Z3642,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5619 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),(R Z6725 u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u117 Z2833 117),Z7576,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3833,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨Z2336,(R Z7010 u104 104),Z2336,Z2336⟩,⟨(R Z2998 u106 106),(R Z7718 u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z966 u67 67),(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1553,Z6298,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7162 u64 64) u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3206,(R (R Z7837 u104 104) u110 110),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3472,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1135,Z5355,Z1135,Z1135⟩,⟨Z1942,(R Z6567 u64 64),Z1942,Z1942⟩,⟨(R u53 Z2736 53),Z7459,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z3713,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1290,(R (R Z5636 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2220,(R Z6828 u64 64),Z2220,Z2220⟩,⟨Z2907,(R Z7626 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3875,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1424,Z6058,Z1424,Z1424⟩,⟨(R Z2372 u14 14),(R Z7036 u64 64),(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R u121 Z3037 121),(R Z7744 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5023 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2606,Z7233,Z2606,Z2606⟩,Z3247⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z3545,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1175,Z5477,Z1175,Z1175⟩,⟨(R u39 Z1986 39),(R Z6630 u104 104),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u53 Z2754 53),(R Z7484 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3756,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1326,Z5681,Z1326,Z1326⟩,⟨Z2240,(R (R Z6873 u64 64) u104 104),Z2240,Z2240⟩,⟨(R u121 Z2930 121),(R Z7661 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z864,(R (R Z4914 u15 15) u79 79),Z864,Z864⟩,⟨Z1469,Z6130,Z1469,Z1469⟩,⟨(R Z2448 u103 103),Z7093,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3090,(R Z7787 u110 110),Z3090,Z3090⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z5102 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1761 u66 66),Z6418,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2662,(R Z7280 u104 104),Z2662,Z2662⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3372,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1098,(R (R Z5238 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u4 Z1831 4),Z6502,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2696,Z7409,Z2696,Z2696⟩⟩,⟨⟨(R u68 Z371 68),Z3593,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1212,Z5582,Z1212,Z1212⟩,⟨(R u121 Z2121 121),(R Z6688 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2805,(R Z7540 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z631 78),Z3800,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1368,Z5838,Z1368,Z1368⟩,⟨(R Z2294 u106 106),Z6973,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2951 57),(R Z7691 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z940 u3 3),(R (R Z4961 u15 15) u79 79),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1518,(R Z6232 u64 64),Z1518,Z1518⟩,⟨Z2487,(R Z7131 u104 104),Z2487,Z2487⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7819 u104 104) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3424,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1121,Z5324,Z1121,Z1121⟩,⟨(R u53 (R u39 Z1885 39) 53),Z6541,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨Z2717,Z7436,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z428 65),Z3675,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),(R (R Z5623 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2160 42),(R Z6742 u104 104),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u117 Z2845 117),Z7586,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3840,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1392,Z5989,Z1392,Z1392⟩,⟨(R Z2346 u110 110),(R Z7018 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u57 Z3003 57),(R (R Z7722 u64 64) u104 104),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z970,(R (R (R (R Z4987 u15 15) u32 32) u79 79) u96 96),Z970,Z970⟩,⟨Z1571,Z6310,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3211,(R (R Z7841 u64 64) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z244,Z3495,Z244,Z244⟩,⟨Z1151,Z5412,Z1151,Z1151⟩,⟨Z1949,(R Z6578 u104 104),Z1949,Z1949⟩,⟨(R u117 Z2740 117),(R Z7467 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z529,Z3721,Z529,Z529⟩,⟨Z1302,(R (R Z5640 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2224,(R Z6844 u110 110),Z2224,Z2224⟩,⟨(R Z2911 u104 104),Z7633,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u78 Z799 78),Z3879,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1436,(R Z6078 u104 104),Z1436,Z1436⟩,⟨Z2404,(R Z7062 u104 104),Z2404,Z2404⟩,⟨(R u121 Z3041 121),(R Z7754 u104 104),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5034 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u65 Z1700 65),Z6362,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,(R Z7242 u104 104),Z2610,Z2610⟩,Z3259⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),Z3550,(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,⟨Z1179,Z5500,Z1179,Z1179⟩,⟨(R u39 Z2003 39),(R Z6650 u64 64),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u53 Z2758 53),(R Z7488 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3761,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1331,Z5685,Z1331,Z1331⟩,⟨(R u42 Z2245 42),(R Z6879 u110 110),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 Z2934 121),(R Z7669 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z4925 u15 15) u79 79),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1473,(R Z6146 u104 104),Z1473,Z1473⟩,⟨(R (R Z2453 u79 79) u103 103),(R Z7106 u64 64),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3094,(R Z7797 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z5120 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,Z6442,Z1765,Z1765⟩,⟨Z2667,(R Z7292 u64 64),Z2667,Z2667⟩,(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z3378,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1104,(R (R Z5245 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u4 Z1837 4),Z6513,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2700,(R Z7422 u64 64),Z2700,Z2700⟩⟩,⟨⟨Z387,Z3602,Z387,Z387⟩,⟨Z1224,(R (R Z5592 u32 32) u96 96),Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R (R Z6698 u64 64) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 (R u39 Z2809 39) 53),(R Z7555 u104 104),(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3806,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1374,Z5855,Z1374,Z1374⟩,⟨Z2304,Z6985,Z2304,Z2304⟩,⟨(R u57 Z2955 57),(R Z7701 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z947,(R (R Z4970 u15 15) u79 79),Z947,Z947⟩,⟨(R u78 Z1534 78),Z6253,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7136 u64 64),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R Z3179 u64 64),(R Z7827 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3430,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1125,(R (R Z5344 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u117 Z1914 117),Z6549,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),Z7442,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z440,Z3690,Z440,Z440⟩,⟨(R u121 Z1271 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z6787 u104 104),Z2198,Z2198⟩,⟨Z2875,(R Z7599 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z3859,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1398,(R Z6006 u104 104),Z1398,Z1398⟩,⟨Z2351,(R (R Z7023 u104 104) u110 110),Z2351,Z2351⟩,⟨(R u57 Z3013 57),(R Z7727 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4993 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1597,(R Z6326 u104 104),Z1597,Z1597⟩,⟨Z2582,Z7194,Z2582,Z2582⟩,⟨(R Z3234 u64 64),(R (R Z7845 u64 64) u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z3503,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1161,(R (R Z5435 u32 32) u96 96),Z1161,Z1161⟩,⟨(R (R Z1972 u104 104) u110 110),Z6602,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u117 Z2744 117),(R (R Z7475 u104 104) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z543 u67 67),Z3729,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1313,(R (R Z5644 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2230,(R Z6862 u64 64),Z2230,Z2230⟩,⟨(R u57 Z2918 57),(R Z7642 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z817 1),Z3883,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1444,(R Z6098 u64 64),Z1444,Z1444⟩,⟨(R u39 Z2412 39),Z7072,(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨(R Z3074 u64 64),(R Z7759 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5041 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u42 Z1720 42),(R Z6386 u110 110),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2634,Z7248,Z2634,Z2634⟩,Z3291⟩⟩,⟨⟨⟨(R u4 Z339 4),Z3572,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1183,(R (R Z5512 u32 32) u96 96),Z1183,Z1183⟩,⟨(R u39 Z2038 39),(R (R Z6658 u104 104) u110 110),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u53 Z2762 53),Z7510,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3776,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1338,Z5695,Z1338,Z1338⟩,⟨Z2267,Z6894,Z2267,Z2267⟩,⟨(R u121 Z2938 121),(R Z7675 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z899,(R (R Z4937 u15 15) u79 79),Z899,Z899⟩,⟨Z1479,(R Z6166 u64 64),Z1479,Z1479⟩,⟨Z2458,(R Z7112 u104 104),Z2458,Z2458⟩,⟨Z3098,(R Z7802 u64 64),Z3098,Z3098⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1799,Z6462,Z1799,Z1799⟩,⟨Z2674,Z7351,Z2674,Z2674⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3341,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1077,Z5170,Z1077,Z1077⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z6490 u64 64),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2681,(R (R Z7394 u64 64) u110 110),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z347 4),Z3582,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1203 u32 32),(R (R Z5517 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2056,(R (R Z6671 u64 64) u104 104),Z2056,Z2056⟩,⟨(R u117 Z2783 117),Z7520,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3786,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1346,Z5703,Z1346,Z1346⟩,⟨Z2285,Z6934,Z2285,Z2285⟩,⟨(R u121 Z2944 121),(R Z7681 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z914 u66 66),(R (R Z4945 u15 15) u79 79),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1497,Z6198,Z1497,Z1497⟩,⟨Z2467,(R Z7122 u104 104),Z2467,Z2467⟩,⟨Z3103,(R (R Z7807 u64 64) u104 104),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3386,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,Z5285,Z1114,Z1114⟩,⟨(R u68 Z1859 68),Z6522,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,(R Z7428 u104 104),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z398 1),Z3635,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1233 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u42 Z2141 42),(R Z6710 u64 64),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u53 (R u39 Z2820 39) 53),Z7567,(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩⟩,⟨⟨(R u78 Z680 78),Z3828,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1381,Z5869,Z1381,Z1381⟩,⟨Z2320,(R Z7000 u64 64),Z2320,Z2320⟩,⟨(R u121 Z2977 121),(R Z7711 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z958,(R (R Z4978 u15 15) u79 79),Z958,Z958⟩,⟨(R u78 Z1545 78),(R Z6278 u110 110),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7159 u104 104) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3197,(R Z7834 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3469,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1130,(R (R Z5349 u32 32) u96 96),Z1130,Z1130⟩,⟨Z1935,Z6561,Z1935,Z1935⟩,⟨(R u53 Z2731 53),Z7451,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3708,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1280 121),(R (R Z5632 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z6821,Z2216,Z2216⟩,⟨Z2894,(R (R Z7622 u64 64) u104 104),Z2894,Z2894⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3868,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1419 u32 32),Z6030,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u42 Z2360 42),(R (R Z7033 u64 64) u110 110),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u121 Z3028 121),Z7738,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z4999 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6342,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2600,(R Z7221 u104 104),Z2600,Z2600⟩,⟨Z3244,(R Z7852 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u78 Z269 78),Z3534,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1166,(R (R Z5441 u32 32) u96 96),Z1166,Z1166⟩,⟨(R u39 Z1978 39),Z6622,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u117 Z2751 117),Z7480,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3739,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1320,(R (R Z5650 u32 32) u96 96),Z1320,Z1320⟩,⟨Z2237,(R (R Z6870 u104 104) u110 110),Z2237,Z2237⟩,⟨(R u57 Z2927 57),(R Z7656 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4908 u15 15) u32 32) u79 79) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1449,Z6114,Z1449,Z1449⟩,⟨Z2430,(R Z7081 u64 64),Z2430,Z2430⟩,⟨Z3086,(R Z7768 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u53 Z1036 53),(R (R Z5075 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1744,Z6406,Z1744,Z1744⟩,⟨Z2658,(R Z7271 u64 64),Z2658,Z2658⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3355,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5209 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u4 Z1825 4),Z6494,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2692,Z7401,Z2692,Z2692⟩⟩,⟨⟨(R u68 Z361 68),Z3587,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1208 u32 32),Z5555,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6682,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u117 Z2787 117),(R Z7527 u110 110),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3793,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1363,Z5821,Z1363,Z1363⟩,⟨(R Z2291 u106 106),Z6957,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2948 57),(R Z7686 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z926,(R (R Z4957 u15 15) u79 79),Z926,Z926⟩,⟨Z1505,Z6214,Z1505,Z1505⟩,⟨(R Z2477 u64 64),(R Z7127 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7814 u64 64) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3417,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1118,Z5296,Z1118,Z1118⟩,⟨Z1871,Z6533,Z1871,Z1871⟩,⟨Z2714,Z7432,Z2714,Z2714⟩⟩,⟨⟨(R u65 Z422 65),Z3649,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R (R Z5620 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2154 42),Z6726,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u117 Z2834 117),(R Z7577 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3835,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z7013,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3000 57),(R (R Z7719 u104 104) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z967 u67 67),(R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1564,Z6302,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7167 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3207 u110 110),(R (R Z7838 u104 104) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3488,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1136,Z5390,Z1136,Z1136⟩,⟨Z1945,(R Z6568 u64 64),Z1945,Z1945⟩,⟨(R u117 Z2737 117),(R Z7462 u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z3716,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1291,(R (R Z5637 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2221,(R Z6833 u104 104),Z2221,Z2221⟩,⟨(R Z2908 u104 104),(R Z7627 u110 110),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3876,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1429,Z6061,Z1429,Z1429⟩,⟨Z2401,Z7038,Z2401,Z2401⟩,⟨(R u121 Z3038 121),(R Z7747 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5027 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1692 65),Z6354,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,Z7235,Z2607,Z2607⟩,Z3256⟩⟩,⟨⟨⟨Z310,Z3546,Z310,Z310⟩,⟨Z1176,Z5494,Z1176,Z1176⟩,⟨(R u39 Z1995 39),(R Z6638 u110 110),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u53 Z2755 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3758,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1328,Z5682,Z1328,Z1328⟩,⟨Z2241,Z6875,Z2241,Z2241⟩,⟨(R u121 Z2931 121),(R Z7663 u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z882,(R (R Z4916 u15 15) u79 79),Z882,Z882⟩,⟨Z1470,Z6134,Z1470,Z1470⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7094 u64 64),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3091,(R Z7791 u110 110),Z3091,Z3091⟩⟩,⟨⟨(R u53 Z1043 53),(R (R Z5115 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R (R Z1762 u66 66) u106 106),Z6422,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2663,(R (R Z7282 u64 64) u104 104),Z2663,Z2663⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3373,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,(R (R Z5239 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u4 Z1833 4),Z6506,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2697,(R Z7410 u64 64),Z2697,Z2697⟩⟩,⟨⟨(R u68 Z372 68),Z3594,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1215,(R (R Z5589 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u121 Z2123 121),(R Z6690 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2806,(R Z7545 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z632 78),Z3801,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1370,Z5839,Z1370,Z1370⟩,⟨Z2295,(R Z6976 u104 104),Z2295,Z2295⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7695,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z4964 u15 15) u79 79),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z1524 u14 14) u32 32),Z6234,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2490,Z7132,Z2490,Z2490⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7821 u104 104),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3425,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1122,(R (R Z5327 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u117 Z1903 117),Z6542,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2718,(R Z7438 u104 104),Z2718,Z2718⟩⟩,⟨⟨(R u65 Z430 65),Z3677,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2161 42),(R Z6747 u64 64),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u117 Z2847 117),(R Z7587 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3841,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1393,Z5994,Z1393,Z1393⟩,⟨Z2347,Z7020,Z2347,Z2347⟩,⟨(R u57 Z3010 57),(R Z7723 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R (R Z4988 u15 15) u32 32) u79 79) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1590,Z6314,Z1590,Z1590⟩,⟨Z2576,Z7186,Z2576,Z2576⟩,⟨Z3231,(R (R Z7842 u64 64) u104 104),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3498,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1157,(R (R Z5418 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1957,Z6582,Z1957,Z1957⟩,⟨(R u117 Z2741 117),Z7472,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z535,Z3722,Z535,Z535⟩,⟨Z1305,(R (R Z5641 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2225,(R Z6847 u64 64),Z2225,Z2225⟩,⟨(R u57 Z2914 57),(R Z7639 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z3880,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1441 u96 96),Z6082,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u39 Z2406 39),Z7068,(R u39 Z2406 39),(R u39 Z2406 39)⟩,⟨Z3052,(R (R Z7755 u104 104) u110 110),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5035 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1703 65),Z6370,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,(R Z7244 u110 110),Z2611,Z2611⟩,Z3260⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),Z3563,(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,⟨Z1180,Z5501,Z1180,Z1180⟩,⟨(R u39 Z2032 39),(R Z6652 u64 64),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u53 Z2759 53),Z7501,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3762,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1335,Z5689,Z1335,Z1335⟩,⟨Z2248,(R (R Z6880 u64 64) u110 110),Z2248,Z2248⟩,⟨(R u121 Z2935 121),(R Z7672 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z894,(R (R Z4930 u15 15) u79 79),Z894,Z894⟩,⟨Z1474,Z6150,Z1474,Z1474⟩,⟨Z2454,Z7107,Z2454,Z2454⟩,⟨Z3095,(R Z7799 u110 110),Z3095,Z3095⟩⟩,⟨⟨(R u117 Z1059 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u39 Z1771 39),(R Z6446 u64 64),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2668,Z7305,Z2668,Z2668⟩,(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z3380,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,(R (R Z5246 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u4 Z1838 4),Z6514,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,Z7423,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z389 1),Z3613,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u96 96),(R (R Z5593 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2131 u106 106),(R (R Z6699 u64 64) u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2810 53),(R (R Z7556 u64 64) u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z644,Z3808,Z644,Z644⟩,⟨Z1375,Z5858,Z1375,Z1375⟩,⟨Z2310,(R Z6986 u104 104),Z2310,Z2310⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7706 u104 104),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z948,(R (R Z4971 u15 15) u79 79),Z948,Z948⟩,⟨Z1535,Z6262,Z1535,Z1535⟩,⟨(R Z2503 u110 110),(R Z7141 u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R Z3180 u64 64),(R (R Z7829 u64 64) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3441,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1126,(R (R Z5345 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u117 Z1917 117),Z6550,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),(R Z7443 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3691,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u121 Z1274 121),(R (R Z5628 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2207,(R Z6789 u110 110),Z2207,Z2207⟩,⟨Z2878,(R Z7601 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z3860,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1403,Z6010,Z1403,Z1403⟩,⟨(R u42 Z2353 42),(R Z7024 u104 104),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u57 Z3014 57),(R Z7728 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4994 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6330,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2585,(R Z7196 u104 104),Z2585,Z2585⟩,⟨(R Z3235 u64 64),(R Z7847 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3505,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1162,(R (R Z5436 u32 32) u96 96),Z1162,Z1162⟩,⟨(R Z1973 u104 104),(R Z6606 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2745 117),(R Z7476 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z3733,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1315,(R (R Z5645 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2232,(R Z6863 u104 104),Z2232,Z2232⟩,⟨(R u57 Z2920 57),Z7645,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z840 65),Z3884,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1445 u96 96),(R Z6100 u64 64),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2413,(R Z7076 u104 104),Z2413,Z2413⟩,⟨(R Z3075 u64 64),(R Z7762 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1018,(R (R Z5044 u15 15) u79 79),Z1018,Z1018⟩,⟨(R u42 Z1723 42),Z6390,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2635,(R Z7253 u110 110),Z2635,Z2635⟩,Z3292⟩⟩,⟨⟨⟨(R u4 Z340 4),Z3574,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1185,(R (R Z5513 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u39 Z2040 39),(R Z6662 u104 104),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u53 Z2763 53),(R Z7511 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3778,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1339,Z5696,Z1339,Z1339⟩,⟨Z2273,(R Z6895 u104 104),Z2273,Z2273⟩,⟨(R u121 Z2939 121),(R Z7676 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z903,(R (R Z4938 u15 15) u79 79),Z903,Z903⟩,⟨Z1485,(R Z6168 u64 64),Z1485,Z1485⟩,⟨Z2459,(R Z7114 u110 110),Z2459,Z2459⟩,⟨Z3099,(R Z7803 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z5126 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1805,Z6473,Z1805,Z1805⟩,⟨Z2677,(R Z7361 u64 64),Z2677,Z2677⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36177 ok36177)
